import SeedCore.V5.YangMills.B1RestrictTangent
import SeedCore.V5.YangMills.B1RestrictGauss
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Podniesienie drogi z warunkiem początkowym

Brak ciągłej sekcji globalnej nie przeszkadza w podnoszeniu rozwiązań.
Przy osiowym polu elektrycznym jedną wartość A(0) przenosi całka z E.
Na ciągłych drogach uzyskujemy jednoznaczność wyboru gałęzi w czasie.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix

variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

/-- Ciągłe podniesienia o tej samej wartości początkowej pokrywają się.
Nie zakładamy pochodnej żadnego z nich. -/
theorem continuous_lift_unique (hu : normSq u = 1) (hq : q ≠ 0)
    {A B : ℝ → LinkArray n} (hA : Continuous A) (hB : Continuous B)
    (h₀ : A 0 = B 0) (he : ∀ t, embed u q (A t) = embed u q (B t)) : A = B := by
  funext t a x
  let f : ℝ → ℝ := fun s => |q * (A s a x - B s a x)|
  have hc : Continuous f := (continuous_const.mul
    (((continuous_apply x).comp ((continuous_apply a).comp hA)).sub
      ((continuous_apply x).comp ((continuous_apply a).comp hB)))).abs
  have hn (s : ℝ) : Real.cos (f s) = 1 := by
    obtain ⟨k,hk⟩ := (embed_eq_iff_mod hu _ _ _).mp (he s) a x
    dsimp only [f]
    rw [Real.cos_abs]
    exact (Real.cos_eq_one_iff _).mpr ⟨k,(mul_comm _ _).trans hk.symm⟩
  have hlt : f t < Real.pi := by
    by_contra! h
    have hz : f 0 = 0 := by simp [f, h₀]
    obtain ⟨s,hs⟩ := intermediate_value_univ 0 t hc
      (show Real.pi ∈ Set.Icc (f 0) (f t) from ⟨by rw [hz]; exact Real.pi_pos.le, h⟩)
    have hh := hn s
    rw [hs, Real.cos_pi] at hh
    norm_num at hh
  have h0 := (Real.cos_eq_one_iff_of_lt_of_lt
    (by have hp : 0 ≤ f t := abs_nonneg _; linarith [Real.pi_pos])
    (by linarith [Real.pi_pos] : f t < 2 * Real.pi)).mp (hn t)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (abs_eq_zero.mp h0)).resolve_left hq)

/-- Wspólny lewy generator daje stałą macierz względną. -/
theorem relative_constant {U V X : ℝ → Mat2}
    (hX : ∀ t, IsSu2Alg (X t))
    (hU : ∀ t, MRate U (Complex.I • (X t * U t)) t)
    (hV : ∀ t, MRate V (Complex.I • (X t * V t)) t) (t : ℝ) :
    (V t)ᴴ * U t = (V 0)ᴴ * U 0 := by
  have h (s : ℝ) : MRate (fun a => (V a)ᴴ * U a) 0 s := by
    have hh := ((hV s).adj_turn (hX s)).mul (hU s)
    simpa only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      neg_smul, neg_mul, neg_add_cancel] using hh
  ext i j : 2
  exact is_const_of_deriv_eq_zero (fun s => (h s i j).differentiableAt)
    (fun s => (h s i j).deriv) t 0

def axialMotion (u : SeedPair) (q : ℝ) (U : ℝ → NonAbelianLinks n 2)
    (E : ℝ → LinkArray n) : Prop :=
  ∀ t a x, MRate (fun s => U s a x)
    ((((-q : ℝ) : ℂ) * Complex.I) • (axisLinks u (E t) a x * U t a x)) t

theorem motion_of_velocity (hu : normSq u = 1) (q : ℝ)
    {A E : ℝ → LinkArray n}
    (h : ∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t) :
    axialMotion u q (fun t => embed u q (A t)) E := by
  intro t a x
  have hv := embed_velocity hu q (A := A) (E := E t) (h t) a x
  rw [Complex.ofReal_mul, mul_right_comm] at hv
  rw [axisLinks, axisSite, Matrix.smul_mul, smul_smul]
  exact hv

/-- Kinematyka sama w sobie nie wyprowadza z ustalonego stabilizatora,
jeśli prędkość jest stale osiowa. -/
theorem embed_follows_motion (hu : normSq u = 1) {U : ℝ → NonAbelianLinks n 2}
    {A E : ℝ → LinkArray n} (hU : axialMotion u q U E)
    (h₀ : embed u q (A 0) = U 0)
    (hA : ∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t) :
    ∀ t, embed u q (A t) = U t := by
  intro t
  funext a x
  let X := fun s => (((-q * E s a x : ℝ) : ℂ) • blochHiggs u)
  have hX (s) : IsSu2Alg (X s) := axisSite_alg u (fun _ : Sites n => -q * E s a x) x
  have hv (V : ℝ → NonAbelianLinks n 2) (hm : axialMotion u q V E) (s) :
      MRate (fun z => V z a x) (Complex.I • (X s * V s a x)) s := by
    have he := hm s a x
    rw [axisLinks, axisSite, Matrix.smul_mul, smul_smul] at he
    unfold X
    rw [Matrix.smul_mul, smul_smul, Complex.ofReal_mul, ← mul_assoc, mul_comm Complex.I]
    exact he
  let W := fun s => embed u q (A s)
  have hr : (W t a x)ᴴ * U t a x = 1 := by
    rw [relative_constant hX (hv U hU) (hv W (motion_of_velocity hu q hA)), ← h₀]
    exact (embed_stabilizes hu q (A 0) a x).1.1
  have hh := congrArg (fun M => W t a x * M) hr
  change W t a x * ((W t a x)ᴴ * U t a x) = W t a x * 1 at hh
  have hw : W t a x * (W t a x)ᴴ = 1 := (embed_stabilizes hu q (A t) a x).1.2.1
  rw [← Matrix.mul_assoc, hw, Matrix.one_mul, Matrix.mul_one] at hh
  exact hh.symm

/-- Rozwiązanie równania A' = −E jako całka orientowana. -/
def liftedPotential (A₀ : LinkArray n) (E : ℝ → LinkArray n) (t : ℝ) : LinkArray n :=
  fun a x => A₀ a x - ∫ s in (0 : ℝ)..t, E s a x

theorem liftedPotential_start (A₀ : LinkArray n) (E : ℝ → LinkArray n) :
    liftedPotential A₀ E 0 = A₀ := by
  funext a x
  simp [liftedPotential]

theorem liftedPotential_rate (A₀ : LinkArray n) {E : ℝ → LinkArray n} (hE : Continuous E)
    (t : ℝ) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun s => liftedPotential A₀ E s a x) (-E t a x) t := by
  have hc : Continuous (fun s => E s a x) :=
    (continuous_apply x).comp ((continuous_apply a).comp hE)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub _

theorem liftedPotential_continuous (A₀ : LinkArray n) {E : ℝ → LinkArray n} (hE : Continuous E) :
    Continuous (liftedPotential A₀ E) :=
  continuous_pi fun a => continuous_pi fun x =>
    continuous_iff_continuousAt.mpr fun t => (liftedPotential_rate A₀ hE t a x).continuousAt

/-- Odzyskanie równania dla każdej ciągłej gałęzi. -/
theorem velocity_of_motion (hu : normSq u = 1) (hq : q ≠ 0)
    {A E : ℝ → LinkArray n} (hc : Continuous A) (hE : Continuous E)
    (hU : axialMotion u q (fun t => embed u q (A t)) E) :
    ∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t := by
  have h₀ := liftedPotential_start (A 0) E
  have hd := liftedPotential_rate (A 0) hE
  have he := embed_follows_motion hu hU (congrArg (embed u q) h₀) hd
  have hv := continuous_lift_unique hu hq (liftedPotential_continuous _ hE) hc h₀ he
  rw [hv] at hd
  exact hd

end SeedCore.V5.B1Restrict
