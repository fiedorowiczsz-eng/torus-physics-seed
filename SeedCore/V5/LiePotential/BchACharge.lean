import SeedCore.V5.LiePotential.BchAWard
import SeedCore.V5.LiePotential.BchAGauss
import SeedCore.V5.LiePotential.BchAHamiltonian

/-!
# Osiowy Gauss z pełnym dynamicznym Higgsem

Potencjały i pędy elektromagnetyczne mają po jednej składowej.
Higgs, jego pęd i dublet JR są nieograniczone. Składnik z nawiasem
Higgsa i pędu jest potrzebny, gdy Higgs opuszcza centralizator osi.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

open SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {u : SeedPair}

def axialGauss (u : SeedPair) (q : ℝ) (b : Sites n → ℝ) (Φ P : Scalar n)
    (Ψ : DoubletField n) (A E : LinkArray n) (x : Sites n) : ℝ :=
  jrGauss u q b (Ψ,A,E) x - q * torque u Φ P x

theorem gauss_radial (u : SeedPair) (q : ℝ) (b : Sites n → ℝ) (Φ P : Scalar n)
    (Ψ : DoubletField n) (A E : LinkArray n) (h : ∀ x, Commute (blochHiggs u) (Φ x).val) :
    axialGauss u q b Φ P Ψ A E = jrGauss u q b (Ψ,A,E) := by
  funext x
  have he : bracket (fromSeed u) (Φ x) = 0 := by
    apply Subtype.ext
    simp [bracket, fromSeed, (h x).eq]
  rw [axialGauss,torque,trPair_torque,he]
  simp [trPair]

theorem axialGauss_gauge (hu : normSq u = 1) (q : ℝ) (h b : Sites n → ℝ)
    (Φ P : Scalar n) (Ψ : DoubletField n) (A E : LinkArray n) :
    let g := axialGauge hu q h
    axialGauss u q b (moveHiggs g Φ) (moveHiggs g P) (moveSpin g Ψ) (gaugeLinks h A) E =
      axialGauss u q b Φ P Ψ A E := by
  intro g
  funext x
  have hs : adj (g.unitary x) (fromSeed u) = fromSeed u :=
    Subtype.ext (residual_stabilizes hu q h x).2
  have he : trPair (adj (g.unitary x) (bracket (Φ x) (P x))).val
      (adj (g.unitary x) (fromSeed u)).val =
      trPair (bracket (Φ x) (P x)).val (fromSeed u).val :=
    trPair_conjugate (g.unitary x) _ _
  rw [hs] at he
  have hj : jrGauss u q b (moveSpin g Ψ,gaugeLinks h A,E) = jrGauss u q b (Ψ,A,E) :=
    SeedCore.V5.BchA.gauss_gauge hu q h b A E Ψ
  rw [axialGauss,axialGauss,hj,torque,moveHiggs,moveHiggs,bracket_gauge,he]
  rfl

def axisFields (u : SeedPair) (q : ℝ) (A : LinkArray n) (Φ : Scalar n) (Ψ : DoubletField n) :
    Fields n := (project q (axialField u A),Φ,Ψ)

def axisForce (u : SeedPair) (q : ℝ) (c : Couplings) (A : LinkArray n) (Φ : Scalar n)
    (Ψ : DoubletField n) : LinkArray n :=
  magnetic A + q • source u c (axisFields u q A Φ Ψ)

/-- Dla Higgsa radialnego źródło pokrywa się dokładnie z prądem JR z v4. -/
theorem axisForce_radial (hu : normSq u = 1) (q : ℝ) (c : Couplings) (A : LinkArray n)
    (Φ : Scalar n) (Ψ : DoubletField n) (h : ∀ x, Commute (blochHiggs u) (Φ x).val) :
    axisForce u q c A Φ Ψ = magnetic A -
      jrChargeCurrent u c.r q (project q (axialField u A)) Ψ := by
  let U := project q (axialField u A)
  have he (i : Fin 3) (x : Sites n) : linkResponse U Φ i x (fromSeed u) = 0 := by
    have hz : bracket (fromSeed u) (Φ x) = 0 := by
      apply Subtype.ext
      simp [bracket, fromSeed, (h x).eq]
    have hU : IsUnitaryMat (U i x) := adjoint_unitary (link_su2 _ _)
    rw [linkResponse_eq U Φ i x (fromSeed u) hU,trPair_torque,hz]
    simp [trPair]
  have hs : source u c (axisFields u q A Φ Ψ) = jrCurrent (blochHiggs u) c.r U Ψ := by
    funext i x
    change linkResponse U Φ i x (fromSeed u) + jrCurrent (blochHiggs u) c.r U Ψ i x =
      jrCurrent (blochHiggs u) c.r U Ψ i x
    rw [he,zero_add]
  change magnetic A + q • source u c (axisFields u q A Φ Ψ) =
    magnetic A - jrChargeCurrent u c.r q U Ψ
  rw [hs,jrCharge_eq_axis hu,neg_smul q (jrCurrent (blochHiggs u) c.r U Ψ),sub_neg_eq_add]

theorem divergence_force (u : SeedPair) (q : ℝ) (c : Couplings) (A : LinkArray n)
    (Φ : Scalar n) (Ψ : DoubletField n) (x : Sites n) :
    divergence (axisForce u q c A Φ Ψ) x =
      q * divergence (source u c (axisFields u q A Φ Ψ)) x := by
  have he (J : LinkArray n) : divergence (magnetic A + q • J) x =
      divergence (magnetic A) x + q * divergence J x := by
    simp only [divergence,diff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [axisForce, he, divergence_magnetic, zero_add]

variable {q : ℝ} {c : Couplings} {A E : ℝ → LinkArray n}
variable {Φ P : ℝ → Scalar n} {Ψ : ℝ → DoubletField n}

/-- Wystarczą cztery równania układu osiowego. Znak E odpowiada A' = −E.
Nie zakładamy równań Wilsona ani zaniku poprzecznych źródeł. -/
theorem axialGauss_conserved (hu : normSq u = 1)
    (hΦ : ∀ t x, HasDerivAt (fun s => Φ s x) (P t x) t)
    (hP : ∀ t x, HasDerivAt (fun s => P s x)
      ((force c (axisFields u q (A t) (Φ t) (Ψ t))).2 x) t)
    (hψ : jrEvolution c.m c.r c.gY (fun t => project q (axialField u (A t)))
      (fun t x => (Φ t x).val) Ψ)
    (hE : ∀ t a x, HasDerivAt (fun s => E s a x)
      (axisForce u q c (A t) (Φ t) (Ψ t) a x) t)
    (b : Sites n → ℝ) (s t : ℝ) :
    axialGauss u q b (Φ s) (P s) (Ψ s) (A s) (E s) =
      axialGauss u q b (Φ t) (P t) (Ψ t) (A t) (E t) := by
  funext x
  refine fixed_on_line (f := fun τ => axialGauss u q b (Φ τ) (P τ) (Ψ τ) (A τ) (E τ) x) ?_ s t
  intro τ
  let w := axisFields u q (A τ) (Φ τ) (Ψ τ)
  have he : HasDerivAt (fun v => divergence (E v) x)
      (divergence (axisForce u q c (A τ) (Φ τ) (Ψ τ)) x) τ :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hE τ i x).sub (hE τ i (before i x))
  rw [divergence_force] at he
  have hb : HasDerivAt (fun v => torque u (Φ v) (P v) x)
      (torque u (Φ τ) (force c w).2 x) τ :=
    (testMatrix (fromSeed u)).hasFDerivAt.comp_hasDerivAt τ (bracket_rate (P := fun v => P v x) (hΦ τ x) (hP τ x))
  have hs : HasDerivAt (fun v => jrChargeDensity u q (Ψ v x))
      ((-q) * spinRate (fromSeed u) c w x) τ :=
    ((hψ τ x).observable (blochHiggs_hermitian u)).const_mul (-q)
  have hu' (i : Fin 3) (y : Sites n) : IsUnitaryMat (w.1 i y) := adjoint_unitary (link_su2 _ _)
  have ht (i : Fin 3) (y : Sites n) :
      w.1 i y * blochHiggs u * (w.1 i y)ᴴ = blochHiggs u := by
    simp only [w,axisFields,project_axis hu]
    exact (embed_stabilizes hu q (A τ) i y).2
  have hw := source_ward c w hu' ht x
  refine ((he.sub (hs.sub_const (q * b x))).sub (hb.const_mul q)).congr_deriv ?_
  change q * divergence (source u c w) x - (-q) * spinRate (fromSeed u) c w x -
    q * torque u w.2.1 (force c w).2 x = 0
  linear_combination q * hw

end SeedCore.V5.BchA
