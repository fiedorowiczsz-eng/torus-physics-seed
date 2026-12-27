import SeedCore.V5.Optics.B5ShapiroStack
import SeedCore.V5.Optics.B5ShapiroIntegral

/-!
Powrót do całki Shapiro. Jedna komórka ma długość fizyczną `h = 2L/N`.
Parametr `dt` pozostaje krokiem w jednostkach kratowych, więc fizyczny
krok czasu to `h dt`. Granice dotyczą pierwszej wariacji fazy transmisji.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology
open SeedCore.L5_WeakFieldOpticsIntegrals

/-- Każdy skończony stos jest fizycznie dodatni w otoczeniu próżni. -/
theorem positive_near_vacuum (L : List Layer) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ weights L t, 0 < z.1 ∧ 0 < z.2 := by
  induction L with
  | nil => simp [weights]
  | cons c L ih =>
    have he := c.smoothE.continuousAt
    have hp := c.smoothP.continuousAt
    filter_upwards [ih, continuousAt_const.eventually_lt he (by rw [c.e0]; exact zero_lt_one),
      continuousAt_const.eventually_lt hp (by rw [c.p0]; exact zero_lt_one)] with t h he' hp'
    change ∀ z ∈ (c.electric t, c.magnetic t) :: weights L t, 0 < z.1 ∧ 0 < z.2
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨he', hp'⟩
    · exact h z hz

/-- Wielkość mierzona przy ustalonej częstości. W jednostkach przestrzennych
SEED przeliczamy drogę przez pomnożenie opóźnienia przez długość komórki. -/
def scaledDelay (γ GM b L k : ℝ) (N : ℕ) : ℝ :=
  2 * L / N * deriv (excessDelay (radialStack γ GM b (radialNodes L N)) (omega 1 k)) 0

def scaledYeeDelay (γ GM b L dt k : ℝ) (N : ℕ) : ℝ :=
  2 * L / N * deriv (yeeExcessDelay (radialStack γ GM b (radialNodes L N))
    dt (yeeOmega dt 1 k)) 0

theorem scaledDelay_eq {k : ℝ} (hc : 0 < cos (k / 2)) (hs : sin (k / 2) ≠ 0)
    (γ GM : ℝ) {b : ℝ} (hb : 0 < b) (L : ℝ) (N : ℕ) :
    scaledDelay γ GM b L k N = ((cos (k / 2)) ^ 3)⁻¹ *
      (2 * L / N * ((radialNodes L N).map (shapiroIntegrand γ GM b)).sum) := by
  rw [scaledDelay, (radial_stack_delay hc hs γ GM hb (radialNodes L N)).2.deriv]
  ring

theorem scaledYeeDelay_eq {dt k : ℝ} (ht : dt ≠ 0)
    (hc : 0 < cos (k / 2)) (hs : sin (k / 2) ≠ 0) (h : |dt * omega 1 k / 2| < 1)
    (γ GM b L : ℝ) (N : ℕ) :
    scaledYeeDelay γ GM b L dt k N = (clockCos dt (omega 1 k) * ((cos (k / 2)) ^ 3)⁻¹) *
      (2 * L / N * ((radialNodes L N).map (shapiroIntegrand γ GM b)).sum) := by
  rw [scaledYeeDelay, (stack_shapiro_yee ht hc hs h _).deriv,
    (yee_shapiro_group_index_derivative ht hc h).deriv, radial_contrast]
  ring

/-- Błąd przestrzennego próbkowania pierwszej wariacji. -/
theorem scaledDelay_error {k : ℝ} (hc : 0 < cos (k / 2)) (hs : sin (k / 2) ≠ 0)
    (γ GM : ℝ) {b L : ℝ} (hb : 0 < b) (hL : 0 < L) {N : ℕ} (hN : 0 < N) :
    |scaledDelay γ GM b L k N - ((cos (k / 2)) ^ 3)⁻¹ * shapiroIntegral γ GM b L| ≤
      ((cos (k / 2)) ^ 3)⁻¹ * ((2 * L) ^ 3 * (|(1 + γ) * GM| / b ^ 3) / (12 * (N : ℝ) ^ 2)) := by
  rw [scaledDelay_eq hc hs γ GM hb, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < ((cos (k / 2)) ^ 3)⁻¹)]
  exact mul_le_mul_of_nonneg_left (radial_sum_error γ GM hb hL hN) (by positivity)

theorem scaledDelay_limit {k : ℝ} (hc : 0 < cos (k / 2)) (hs : sin (k / 2) ≠ 0)
    (γ GM : ℝ) {b L : ℝ} (hb : 0 < b) (hL : 0 < L) :
    Tendsto (scaledDelay γ GM b L k) atTop
      (𝓝 (((cos (k / 2)) ^ 3)⁻¹ * shapiroIntegral γ GM b L)) := by
  refine ((radial_sum_limit γ GM hb hL).const_mul ((cos (k / 2)) ^ 3)⁻¹).congr' ?_
  exact Eventually.of_forall fun N => (scaledDelay_eq hc hs γ GM hb L N).symm

/-- Przy liczbie falowej w jednostkach kratowych dążącej do zera oba
czynniki dyspersji znikają. Pozostaje dokładnie całka słabego pola SEED.
Nie narzucamy tempa `k N → 0` ani warunku periodycznego dla otwartego stosu. -/
theorem yee_low_frequency_limit {dt : ℝ} (ht : dt ≠ 0)
    (γ GM : ℝ) {b L : ℝ} (hb : 0 < b) (hL : 0 < L)
    {k : ℕ → ℝ} (hk : Tendsto k atTop (𝓝 0)) (hs : ∀ᶠ N in atTop, sin (k N / 2) ≠ 0) :
    Tendsto (fun N => scaledYeeDelay γ GM b L dt (k N) N) atTop
      (𝓝 (shapiroIntegral γ GM b L)) := by
  have hc : ContinuousAt (fun z : ℝ => cos (z / 2)) 0 := by fun_prop
  have hm : ContinuousAt (fun z : ℝ => |dt * omega 1 z / 2|) 0 := by unfold omega; fun_prop
  have h1 : ∀ᶠ N in atTop, 0 < cos (k N / 2) :=
    hk.eventually (continuousAt_const.eventually_lt hc (by norm_num))
  have h2 : ∀ᶠ N in atTop, |dt * omega 1 (k N) / 2| < 1 :=
    hk.eventually (hm.eventually_lt continuousAt_const (by norm_num [omega]))
  let F := fun z => clockCos dt (omega 1 z) * ((cos (z / 2)) ^ 3)⁻¹
  have hF : ContinuousAt F 0 := by
    unfold F
    simp_rw [clockCos_eq]
    unfold omega
    fun_prop (disch := norm_num)
  have he : F 0 = 1 := by simp [F, clockCos_eq, omega]
  have hu := (hF.tendsto.comp hk).mul (radial_sum_limit γ GM hb hL)
  rw [he, one_mul] at hu
  refine hu.congr' ?_
  filter_upwards [h1, h2, hs] with N hn hn' hs'
  exact (scaledYeeDelay_eq ht hn hs' hn' γ GM b L N).symm

end SeedCore.V5.B5Shapiro
