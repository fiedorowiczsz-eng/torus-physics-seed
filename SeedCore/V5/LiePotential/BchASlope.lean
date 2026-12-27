import SeedCore.V5.LiePotential.BchACharge
import SeedCore.V5.YangMills.B1RestrictWilson

/-!
# Siły osiowe są pochodnymi rzeczywistej energii

W kierunku pojedynczego łącza zmiana wynosi +∂H/∂A, gdy A' = −E.
Siła Higgsa to −∂H/∂Φ. Dowody dotyczą funkcjonału total i nie wymagają
istnienia krzywej rozwiązania.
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

open SeedCore.V5.B1Restrict (spike linkPair faceSum coDiv_pair faceSum_derivative flux_derivative)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)

theorem real_magnetic_rate (hu : normSq u = 1) {A : ℝ → LinkArray n} {D : LinkArray n}
    {t : ℝ} (hA : ∀ i x, HasDerivAt (fun s => A s i x) (D i x) t) :
    HasDerivAt (fun s => energy (axialField u (A s))) (linkPair D (magnetic (A t))) t := by
  simp only [energy,curl_axis,axial_length hu]
  have hf (i j : Fin 3) (x : Sites n) : HasDerivAt (fun s => (flux (A s) i j x)^2)
      (2 * (flux D i j x * flux (A t) i j x)) t := by
    refine ((flux_derivative hA i j x).pow 2).congr_deriv ?_
    norm_num
    ring
  refine ((faceSum_derivative (F := fun s i j x => (flux (A s) i j x)^2)
    (V := fun i j x => 2 * (flux D i j x * flux (A t) i j x)) hf).div_const 4).congr_deriv ?_
  have he := coDiv_pair D _ (flux_skew (A t))
  rw [← magnetic] at he
  simp only [faceSum,← Finset.mul_sum] at he ⊢
  linarith

theorem spike_slope (hu : normSq u = 1) (A : LinkArray n) (i : Fin 3) (x : Sites n) :
    HasDerivAt (fun s => energy (axialField u (A + spike i x s))) (magnetic A i x) 0 := by
  have hd (j : Fin 3) (y : Sites n) :
      HasDerivAt (fun s => (A + spike i x s) j y) (spike i x 1 j y) 0 := by
    by_cases h : j = i ∧ y = x
    · simpa only [Pi.add_apply,spike,ite_eq_left h] using
        (hasDerivAt_id' (0 : ℝ)).const_add (A j y)
    simpa [spike,h] using hasDerivAt_const (0 : ℝ) (A j y)
  have he := real_magnetic_rate hu (A := fun s => A + spike i x s) (D := spike i x 1) hd
  refine he.congr_deriv ?_
  have hz : spike i x 0 = 0 := by funext j y; simp [spike]
  rw [hz,add_zero,linkPair,Finset.sum_eq_single i]
  · simp [spike]
  · intro j _ hj
    simp [spike,hj]
  · simp

omit [∀ i, NeZero (n i)] in
theorem project_spike (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) (i : Fin 3)
    (x : Sites n) (t : ℝ) :
    project q (axialField u (A + spike i x t)) =
      replaceLink (project q (axialField u A)) i x
        (turn (fromSeed u).val (q*t) * project q (axialField u A) i x) := by
  rw [project_axis hu,project_axis hu, show (fromSeed u).val = blochHiggs u from rfl, turn_hopf hu]
  funext j y
  by_cases hj : j = i
  · subst j
    by_cases hy : y = x
    · subst y
      simp [spike,replaceLink,embed,hopf_add hu,mul_add,add_comm]
    simp [spike,replaceLink,hy,embed]
  simp [spike,replaceLink,hj,embed]

theorem source_rate (u : SeedPair) (c : Couplings) (w : Fields n)
    (i : Fin 3) (x : Sites n) :
    HasDerivAt (fun t => fieldCost c (linkCurve w i x (fromSeed u) t).1 w.2.1 w.2.2)
      (source u c w i x) 0 :=
  ((spatial_link_rate w i x (fromSeed u)).add_const (quartic c w.2.1)).add
    (jrEnergy_current (fromSeed u).val c.m c.r c.gY w.1 (asMatrices w.2.1) w.2.2 i x)

theorem axis_electric_slope (hu : normSq u = 1) (q : ℝ) (c : Couplings) (A : LinkArray n)
    (Φ : Scalar n) (Ψ : DoubletField n) (p : Mom n) (i : Fin 3) (x : Sites n) :
    HasDerivAt (fun t => total q c (axialField u (A + spike i x t)) Φ Ψ p)
      (axisForce u q c A Φ Ψ i x) 0 := by
  let w := axisFields u q A Φ Ψ
  have hd : HasDerivAt (fun t => q*t) q 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul q
  have hs : HasDerivAt (fun t => fieldCost c (linkCurve w i x (fromSeed u) t).1 Φ Ψ)
      (source u c w i x) (q*0) := by
    rw [mul_zero]
    exact source_rate _ _ _ _ _
  have he := (hs.comp 0 hd).congr_deriv (mul_comm _ _)
  simp only [total,project_spike hu]
  exact ((spike_slope hu A i x).const_add (kinetic p)).add he

theorem axis_higgs_slope (u : SeedPair) (q : ℝ) (c : Couplings) (A : LinkArray n)
    (Φ : Scalar n) (Ψ : DoubletField n) (p : Mom n) (x : Sites n) (K : Color) :
    HasDerivAt (fun t : ℝ => total q c (axialField u A) (Φ + t • (scalarTest x K).2) Ψ p)
      (-trPair ((force c (axisFields u q A Φ Ψ)).2 x).val K.val) 0 := by
  let w := axisFields u q A Φ Ψ
  have hd := (potential_deriv c (scalarCurve w x K 0)).comp_hasDerivAt 0 (scalarCurve_rate w x K)
  rw [scalarCurve_zero] at hd
  have he : fderiv ℝ (potential c) w (tangent w (scalarTest x K)) =
      -trPair ((force c w).2 x).val K.val := by
    rw [← scalarTest_pair,force_pair,neg_neg]
  rw [he] at hd
  have hfun : (fun t : ℝ => total q c (axialField u A) (Φ + t • (scalarTest x K).2) Ψ p) =
      fun t => (kinetic p + energy (axialField u A) - wilson w.1) +
        potential c (scalarCurve w x K t) := by
    funext t
    simp only [total,fieldCost,potential,bosonic,scalarCurve,w,axisFields]
    ring
  rw [hfun]
  exact hd.const_add _

end SeedCore.V5.BchA
