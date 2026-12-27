import SeedCore.V5.LiePotential.LieARadialGlobal
import SeedCore.V5.LiePotential.LieAMoment

/-!
# Lokalna symetria z niejednorodną amplitudą Higgsa

Na całym układzie radialnym cechowanie jest afiniczne i kanoniczne.
Nie zmienia φ ani p i zachowuje energię nawet przy gY różnym od zera.
Dla początkowych punktów stałych działa także na pełnych realizacjach.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {c : Couplings}
variable {q : ℝ} {z : ℝ → Radial n}

def radialGauge (u : SeedPair) (q : ℝ) (h : Sites n → ℝ) (s : Radial n) : Radial n :=
  (axisGauge u q h s.1, s.2)

def radialGaugeLinear (u : SeedPair) (q : ℝ) (h : Sites n → ℝ) : Radial n →L[ℝ] Radial n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => (gaugeDifferential u q h Y.1,Y.2)
      map_add' := fun X Y => Prod.ext (Prod.ext (funext fun x =>
        map_add (isoTensor (SeedCore.L5_HopfEmbedding.residual u q h x))
          (X.1.1 x) (Y.1.1 x)) rfl) rfl
      map_smul' := fun r X => Prod.ext (Prod.ext (funext fun x =>
        map_smul (isoTensor (SeedCore.L5_HopfEmbedding.residual u q h x)) r (X.1.1 x)) rfl) rfl }

theorem radialGauge_affine (u : SeedPair) (q : ℝ) (h : Sites n → ℝ)
    (s Y : Radial n) (r : ℝ) :
    radialGauge u q h (s+r • Y) = radialGauge u q h s + r • radialGaugeLinear u q h Y :=
  Prod.ext (gauge_affine u q h s.1 Y.1 r) rfl

theorem radialGauge_symplectic (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ)
    (X Y : Radial n) :
    radialArea u (radialGaugeLinear u q h X) (radialGaugeLinear u q h Y) =
      radialArea u X Y := by
  have hh (x : Sites n) := adjoint_unitary (residual_stabilizes hu q h x).1
  change symp (radialLift u (gaugeDifferential u q h X.1,X.2))
    (radialLift u (gaugeDifferential u q h Y.1,Y.2)) = symp (radialLift u X) (radialLift u Y)
  simp only [symp,radialLift,state,gaugeDifferential,axisGauge,spinArea_apply,
    jrInner_unitary (hh _)]

theorem radialGauge_fields (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ)
    (s : Radial n) :
    bundled q (radialIn u (radialGauge u q h s)).1 =
      gaugeFields (⟨SeedCore.L5_HopfEmbedding.residual u q h,
        fun x => (residual_stabilizes hu q h x).1⟩ : Gauge n) (bundled q (radialIn u s).1) := by
  rw [gaugeFields_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact axisGauge_links hu q h s.1
  · funext x
    apply Subtype.ext
    let G := SeedCore.L5_HopfEmbedding.residual u q h x
    change (s.2.1 x) • blochHiggs u = G * ((s.2.1 x) • blochHiggs u) * Gᴴ
    have hg : G * blochHiggs u * Gᴴ = blochHiggs u := (residual_stabilizes hu q h x).2
    rw [Matrix.mul_smul,Matrix.smul_mul,hg]

theorem radialEnergy_gauge (hu : normSq u = 1) (c : Couplings) (q : ℝ) (h : Sites n → ℝ)
    (s : Radial n) : radialEnergy c u q (radialGauge u q h s) = radialEnergy c u q s := by
  let g : Gauge n := ⟨SeedCore.L5_HopfEmbedding.residual u q h,
    fun x => (residual_stabilizes hu q h x).1⟩
  let w := bundled q (radialIn u s).1
  have hm : magEnergy (radialIn u (radialGauge u q h s)).1.1.1 =
      magEnergy (radialIn u s).1.1.1 := by
    change magEnergy (paint u (gaugeLinks h s.1.2.1)) = magEnergy (paint u s.1.2.1)
    simp only [magEnergy_paint hu,flux_gauge_invariant]
  have hs : spatial (gaugeFields g w).1 (gaugeFields g w).2.1 = spatial w.1 w.2.1 := by
    simp only [spatial,covariantDiff_gauge,conjugate_dagger,trPair_conjugate (g.unitary _)]
  have he : couplingEnergy c (gaugeFields g w) = couplingEnergy c w := by
    rw [couplingEnergy,couplingEnergy,hs,matter_gauge]
    simp only [gaugeFields_apply,quartic,adj,trPair_conjugate (g.unitary _)]
  rw [radialEnergy,radialEnergy,energy,energy,potentialEnergy,potentialEnergy,hm,
    radialGauge_fields hu]
  exact congrArg (fun r => kinetic (radialIn u s).2 + (magEnergy (radialIn u s).1.1.1 + r)) he

theorem radialVector_gauge (hu : normSq u = 1) (c : Couplings) (q : ℝ) (h : Sites n → ℝ)
    (s : Radial n) :
    radialGaugeLinear u q h (radialVector c u q s) =
      radialVector c u q (radialGauge u q h s) := by
  let L := radialGaugeLinear u q h
  have hi : Function.Injective L.toLinearMap := by
    intro X Y e
    apply radialArea_ext hu
    intro Z
    rw [← radialGauge_symplectic hu q h X Z,← radialGauge_symplectic hu q h Y Z]
    exact congrArg (fun D => radialArea u D (L Z)) e
  have hs : Function.Surjective L := LinearMap.surjective_of_injective hi
  apply (radialHamilton_iff hu _ _ _ _).mp
  intro Y
  obtain ⟨Z,rfl⟩ := hs Y
  have hd := (radialHamilton_iff hu c q s _).mpr rfl Z
  have hw (r : ℝ) : radialEnergy c u q (radialGauge u q h s + r • L Z) =
      radialEnergy c u q (s + r • Z) := by
    rw [← radialGauge_affine,radialEnergy_gauge hu]
  change HasDerivAt (fun r => radialEnergy c u q (radialGauge u q h s + r • L Z))
    (radialArea u (L (radialVector c u q s)) (L Z)) 0
  rw [funext hw,radialGauge_symplectic hu]
  exact hd

theorem RadialMotion.gauge (hd : RadialMotion c u q z) (hu : normSq u = 1)
    (h : Sites n → ℝ) : RadialMotion c u q (fun t => radialGauge u q h (z t)) := by
  apply (radialMotion_iff hu _ _ _).mpr
  intro t
  have he := (radialGaugeLinear u q h).hasFDerivAt.comp_hasDerivAt t
    ((radialMotion_iff hu _ _ _).mp hd t)
  have hh (s : ℝ) : radialGauge u q h (z s) =
      radialGauge u q h 0 + radialGaugeLinear u q h (z s) := by
    simpa only [one_smul,zero_add] using radialGauge_affine u q h 0 (z s) 1
  rw [← radialVector_gauge hu, funext hh]
  exact he.const_add _

theorem Grading.gauge_spin (T : Grading n c) (hu : normSq u = 1) (q : ℝ)
    (h : Sites n → ℝ) {y : JRState n} (hs : T.spinSymmetry u y.1 = y.1) :
    T.spinSymmetry u (axisGauge u q h y).1 = (axisGauge u q h y).1 := by
  funext x
  let G := SeedCore.L5_HopfEmbedding.residual u q h x
  have hg := adjoint_unitary (residual_stabilizes hu q h x).1
  have hc : G * blochHiggs u = blochHiggs u * G := by
    have e := congrArg (· * G) (residual_stabilizes hu q h x).2
    rw [Matrix.mul_assoc, hg.1, Matrix.mul_one] at e
    exact e
  change isoActSpinor (blochHiggs u) (onSpin (T.op x) (isoActSpinor G (y.1 x))) =
    isoActSpinor G (y.1 x)
  rw [onSpin_comm (T.spin_linear x), ← actSpinor_mul, ← hc, actSpinor_mul]
  exact congrArg (isoActSpinor G) (congrFun hs x)

theorem RadialMotion.full_gauge (hd : RadialMotion c u q z) (hu : normSq u = 1)
    (T : Grading n c) (hs : T.spinSymmetry u (z 0).1.1 = (z 0).1.1) (h : Sites n → ℝ) :
    orbit c q (radialLift u (radialGauge u q h (z 0))) =
      fun t => radialLift u (radialGauge u q h (z t)) :=
  ((hd.gauge hu h).full_of_fixed hu T (T.gauge_spin hu q h (y := (z 0).1) hs)).1

end SeedCore.V5.LieA
