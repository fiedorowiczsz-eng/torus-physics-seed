import SeedCore.V5.YangMills.B1YMKinematics
import SeedCore.V5.YangMills.B1YMEnergy

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Statyczne lokalne cechowanie SU(2) w cechowaniu czasowym.
Nie wymaga ono żadnej szczególnej konfiguracji Higgsa ani redukcji
grupy strukturalnej do okręgu. -/

variable {n : Fin 3 → ℕ}

abbrev Gauge (n : Fin 3 → ℕ) := {G : GaugeField n 2 // ∀ x, IsSU2Mat (G x)}

theorem Gauge.unitary (g : Gauge n) (x : Sites n) : IsUnitaryMat (g.val x) :=
  adjoint_unitary (g.property x)

def Gauge.dagger (g : Gauge n) : Gauge n :=
  ⟨fun x => (g.val x)ᴴ, fun x => su2_dagger (g.property x)⟩

theorem cancel_dagger {G : Mat2} (h : IsUnitaryMat G) (A : Mat2) :
    Gᴴ * (G * A) = A := by rw [← Matrix.mul_assoc, h.1, Matrix.one_mul]

theorem cancel_unitary {G : Mat2} (h : IsUnitaryMat G) (A : Mat2) :
    G * (Gᴴ * A) = A := by rw [← Matrix.mul_assoc, h.2, Matrix.one_mul]

theorem conjugate_product {G H L : Mat2} (h : IsUnitaryMat H) (A B : Mat2) :
    (G * A * Hᴴ) * (H * B * Lᴴ) = G * (A * B) * Lᴴ := by
  simp only [Matrix.mul_assoc, cancel_dagger h]

theorem conjugate_difference (G A B : Mat2) :
    G * A * Gᴴ - G * B * Gᴴ = G * (A-B) * Gᴴ := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

theorem conjugate_dagger (G H A : Mat2) :
    (G * A * Hᴴ)ᴴ = H * Aᴴ * Gᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

def adjMap {G : Mat2} (h : IsUnitaryMat G) : Color →L[ℝ] Color :=
  LinearMap.toContinuousLinearMap
    { toFun := adj h
      map_add' := by
        intro A B
        apply Subtype.ext
        simp only [adj, Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro c A
        apply Subtype.ext
        simp only [adj, Submodule.coe_smul, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }

def gaugeMom (g : Gauge n) : Mom n →L[ℝ] Mom n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (fun a x => adjMap (g.unitary x) (p.1 a x),
        fun x => adjMap (g.unitary x) (p.2 x))
      map_add' := by
        intro p q
        apply Prod.ext
        · funext a x
          exact map_add (adjMap (g.unitary x)) _ _
        · funext x
          exact map_add (adjMap (g.unitary x)) _ _
      map_smul' := by
        intro c p
        apply Prod.ext
        · funext a x
          exact map_smul (adjMap (g.unitary x)) c _
        · funext x
          exact map_smul (adjMap (g.unitary x)) c _ }

theorem gaugeMom_apply (g : Gauge n) (p : Mom n) : gaugeMom g p =
    ((fun a x => adj (g.unitary x) (p.1 a x)), fun x => adj (g.unitary x) (p.2 x)) := rfl

theorem gaugeMom_inverse (g : Gauge n) (p : Mom n) :
    gaugeMom g.dagger (gaugeMom g p) = p := by
  apply Prod.ext
  · funext a x
    exact adj_inverse (g.unitary x) _
  · funext x
    exact adj_inverse (g.unitary x) _

theorem gaugeMom_surj (g : Gauge n) : Function.Surjective (gaugeMom g) := by
  intro p
  refine ⟨gaugeMom g.dagger p,?_⟩
  have he : g.dagger.dagger = g := by
    apply Subtype.ext
    funext x
    exact conjTranspose_conjTranspose _
  have h := gaugeMom_inverse g.dagger p
  rwa [he] at h

theorem metric_gauge (g : Gauge n) (p q : Mom n) :
    metric (gaugeMom g p) (gaugeMom g q) = metric p q := by
  simp only [metric_apply, momentumForm, gaugeMom_apply, adj, trPair_conjugate (g.unitary _)]

variable [∀ a, NeZero (n a)]

def gaugeFields (g : Gauge n) : Fields n →L[ℝ] Fields n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (nonAbelianGaugeTransform g.val w.1,
        (fun x => adjMap (g.unitary x) (w.2.1 x)), fun x => isoTensor (g.val x) (w.2.2 x))
      map_add' := by
        intro w z
        apply Prod.ext
        · funext a x
          simp only [nonAbelianGaugeTransform, Prod.fst_add, Pi.add_apply,
            Matrix.mul_add, Matrix.add_mul]
        · apply Prod.ext
          · funext x
            exact map_add (adjMap (g.unitary x)) _ _
          · funext x
            exact map_add (isoTensor (g.val x)) _ _
      map_smul' := by
        intro c w
        apply Prod.ext
        · funext a x
          simp only [nonAbelianGaugeTransform, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply,
            Matrix.mul_smul, Matrix.smul_mul]
        · apply Prod.ext
          · funext x
            exact map_smul (adjMap (g.unitary x)) c _
          · funext x
            exact map_smul (isoTensor (g.val x)) c _ }

theorem gaugeFields_apply (g : Gauge n) (w : Fields n) : gaugeFields g w =
    (nonAbelianGaugeTransform g.val w.1,
      (fun x => adj (g.unitary x) (w.2.1 x)), fun x => isoActSpinor (g.val x) (w.2.2 x)) := rfl

def gauge (g : Gauge n) : Phase n →L[ℝ] Phase n :=
  (gaugeFields g).prodMap (gaugeMom g)

theorem gauge_apply (g : Gauge n) (s : Phase n) :
    gauge g s = (gaugeFields g s.1, gaugeMom g s.2) := rfl

theorem Physical.gauge {s : Phase n} (hs : Physical s) (g : Gauge n) :
    Physical (gauge g s) := fun a x =>
  su2_mul (su2_mul (g.property x) (hs a x)) (su2_dagger (g.property (after a x)))

theorem dirac_gauge (c : Couplings) (g : Gauge n) (w : Fields n) (x : Sites n) :
    dirac c (gaugeFields g w) x = isoActSpinor (g.val x) (dirac c w x) :=
  jrDiracH_su2_gauge_covariant c.m c.r c.gY g.val g.unitary w.1 (asMatrices w.2.1) w.2.2 x

theorem matter_gauge (c : Couplings) (g : Gauge n) (w : Fields n) :
    matter c (gaugeFields g w) = matter c w := by
  refine Finset.sum_congr rfl fun x _ => ?_
  change (jrInner (isoActSpinor (g.val x) (w.2.2 x)) (dirac c (gaugeFields g w) x)).re = _
  rw [dirac_gauge, jrInner_unitary (g.unitary x)]
  rfl

theorem covariantDiff_gauge (g : Gauge n) (w : Fields n) (a : Fin 3) (x : Sites n) :
    covariantDiff (gaugeFields g w).1 (gaugeFields g w).2.1 a x =
      g.val x * covariantDiff w.1 w.2.1 a x * (g.val x)ᴴ := by
  simp only [gaugeFields_apply, covariantDiff, nonAbelianGaugeTransform, adj,
    conjugate_dagger, conjugate_product (g.unitary _), conjugate_difference]

theorem bosonic_gauge (c : Couplings) (g : Gauge n) (w : Fields n) :
    bosonic c (gaugeFields g w) = bosonic c w := by
  have hw : wilson (gaugeFields g w).1 = wilson w.1 := by
    simp only [wilson, gaugeFields_apply, wilsonPlaquetteAction_gauge_invariant g.val g.unitary]
  have hs : spatial (gaugeFields g w).1 (gaugeFields g w).2.1 = spatial w.1 w.2.1 := by
    simp only [spatial, covariantDiff_gauge, conjugate_dagger, trPair_conjugate (g.unitary _)]
  have hq : quartic c (gaugeFields g w).2.1 = quartic c w.2.1 := by
    simp only [quartic, gaugeFields_apply, adj, trPair_conjugate (g.unitary _)]
  rw [bosonic, hw, hs, hq]
  rfl

theorem potential_gauge (c : Couplings) (g : Gauge n) (w : Fields n) :
    potential c (gaugeFields g w) = potential c w := by
  rw [potential, bosonic_gauge, matter_gauge]
  rfl

theorem hamiltonian_gauge (c : Couplings) (g : Gauge n) (s : Phase n) :
    hamiltonian c (gauge g s) = hamiltonian c s := by
  simp only [hamiltonian, kinetic, gauge_apply, metric_gauge, potential_gauge]

theorem number_gauge (g : Gauge n) (s : Phase n) :
    number (gauge g s).1.2.2 = number s.1.2.2 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := congrArg Complex.re (jrInner_unitary (g.unitary x) (s.1.2.2 x) (s.1.2.2 x))
  simp only [jrInner_self, Complex.ofReal_re] at h
  exact h

end SeedCore.V5.B1YM
