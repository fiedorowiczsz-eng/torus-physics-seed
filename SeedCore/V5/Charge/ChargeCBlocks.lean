import SeedCore.V5.Charge.ChargeCWeyl

/-!
# Dwa skoki i blok lokalny

Wykorzystujemy oba znaki rzeczywistego hop z L5. Suma skoków odzyskuje
rβ także w punkcie m + 3r = 0. Zmiana pola z zera na oś Z oddziela
Yukawę od masy. Warianty Y = axial i Y = betaSpin pozostają rozróżnione.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix

/-- Wspólny zapis dla macierzy Yukawy obu konwencji SEED. -/
def siteBlock (Y : DiracSpinor → DiracSpinor) (m r g : ℝ) (Φ : Mat2) (X : IsoSpinor) :
    IsoSpinor :=
  ((m + 3*r : ℝ) : ℂ) • onSpin betaSpin X + (g : ℂ) • isoActSpinor Φ (onSpin Y X)

/-- Oba skierowane skoki i pełny lokalny blok dla dowolnego Higgsa. -/
structure Blocks (Y : DiracSpinor → DiracSpinor) (m r g : ℝ) (T : Internal) : Prop where
  colour : ColourEquivariant T
  forward : ∀ a X, T (onSpin (hop r 1 a) X) = onSpin (hop r 1 a) (T X)
  backward : ∀ a X, T (onSpin (hop r (-1) a) X) = onSpin (hop r (-1) a) (T X)
  local_eq : ∀ Φ, IsSu2Alg Φ → ∀ X, T (siteBlock Y m r g Φ X) = siteBlock Y m r g Φ (T X)

/-- Wynik klasyfikacji, z dokładnym warunkiem na niezależne skalary. -/
def NormalForm (m r g : ℝ) (T : Internal) : Prop :=
  ∃ l d : ℂ, (∀ X, T X = onSpin (weylScale l d) X) ∧ (l = d ∨ (m = 0 ∧ r = 0 ∧ g = 0))

/-- Obie macierze L5 wiążą połówki Weyla. -/
def MixesWeyl (Y : DiracSpinor → DiracSpinor) : Prop :=
  ∀ l d : ℂ, (∀ p, weylScale l d (Y p) = Y (weylScale l d p)) → l = d

theorem axial_mixes : MixesWeyl axial := fun _ _ h => axial_forces_equal h

theorem beta_mixes : MixesWeyl betaSpin := fun _ _ h => beta_forces_equal h

theorem hop_difference (r : ℝ) (a : Fin 3) (p : DiracSpinor) :
    hop r 1 a p - hop r (-1) a p = (-2 * Complex.I) • alphaSpin a p := by
  apply Prod.ext <;> simp only [hop, alphaSpin, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, Complex.ofReal_neg, Complex.ofReal_one] <;> module

theorem hop_sum (r : ℝ) (a : Fin 3) (p : DiracSpinor) :
    hop r 1 a p + hop r (-1) a p = (-2 * (r : ℂ)) • betaSpin p := by
  apply Prod.ext <;> simp only [hop, betaSpin, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Complex.ofReal_neg, Complex.ofReal_one] <;> module

variable {Y : DiracSpinor → DiracSpinor} {m r g : ℝ} {T : Internal}

theorem spin_commutes {f : DiracSpinor → DiracSpinor} (h : ColourEquivariant T)
    (hf : ∀ X, T (onSpin f X) = onSpin f (T X)) (p : DiracSpinor) :
    firstBlock T (f p) = f (firstBlock T p) := by
  have e := hf ![p,0]
  rw [equivariant_spin h, equivariant_spin h] at e
  exact congrFun e 0

theorem Blocks.spin_alpha (h : Blocks Y m r g T) (a : Fin 3) (p : DiracSpinor) :
    firstBlock T (alphaSpin a p) = alphaSpin a (firstBlock T p) := by
  apply (smul_right_inj (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero)).mp
  rw [← map_smul, ← hop_difference r, map_sub,
    spin_commutes h.colour (h.forward a), spin_commutes h.colour (h.backward a), hop_difference]

theorem Blocks.spin_wilson (h : Blocks Y m r g T) (hr : r ≠ 0) (p : DiracSpinor) :
    firstBlock T (betaSpin p) = betaSpin (firstBlock T p) := by
  have hc : -2 * (r : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
    (Complex.ofReal_ne_zero.mpr hr)
  apply (smul_right_inj hc).mp
  rw [← map_smul, ← hop_sum r 0, map_add,
    spin_commutes h.colour (h.forward 0), spin_commutes h.colour (h.backward 0), hop_sum]

theorem zero_alg : IsSu2Alg 0 := by simp [IsSu2Alg]

theorem z_alg : IsSu2Alg (diag₂ 1 (-1)) := by
  constructor
  · ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, diag₂]
  · simp [Matrix.trace_fin_two, diag₂]

theorem Blocks.mass_term (h : Blocks Y m r g T) (p : DiracSpinor) :
    ((m + 3*r : ℝ) : ℂ) • firstBlock T (betaSpin p) =
      ((m + 3*r : ℝ) : ℂ) • betaSpin (firstBlock T p) := by
  have e := h.local_eq _ zero_alg ![p,0]
  rw [equivariant_spin h.colour, equivariant_spin h.colour] at e
  simpa [siteBlock, onSpin, actSpinor_apply] using congrFun e 0

theorem Blocks.spin_yukawa (h : Blocks Y m r g T) (hg : g ≠ 0) (p : DiracSpinor) :
    firstBlock T (Y p) = Y (firstBlock T p) := by
  have e := h.local_eq _ z_alg ![p,0]
  rw [equivariant_spin h.colour, equivariant_spin h.colour] at e
  have e0 := congrFun e 0
  have hm := h.mass_term p
  simp at hm
  simp [siteBlock, onSpin, actSpinor_apply, diag₂] at e0
  rw [hm] at e0
  exact (smul_right_inj hg).mp (add_left_cancel e0)

/-- Argument konieczności obejmuje osobno czysty człon Wilsona,
czystą masę, samą Yukawę i wszystkie ich kombinacje. -/
theorem Blocks.normal (h : Blocks Y m r g T) (hy : MixesWeyl Y) : NormalForm m r g T := by
  obtain ⟨l,d,he⟩ := alpha_commutant h.spin_alpha
  refine ⟨l,d,fun X => ?_,or_iff_not_imp_left.mpr fun hne => ?_⟩
  · rw [equivariant_spin h.colour]
    exact funext fun i => he (X i)
  · have hb : ¬ ∀ p, firstBlock T (betaSpin p) = betaSpin (firstBlock T p) := by
      intro hk
      apply hne
      exact beta_forces_equal (by simpa only [he] using hk)
    have hr : r = 0 := by
      by_contra hr
      exact hb (h.spin_wilson hr)
    have hm : m = 0 := by
      by_contra hm
      apply hb
      intro p
      have hc : m + 3*r ≠ 0 := by simpa [hr] using hm
      exact (smul_right_inj (Complex.ofReal_ne_zero.mpr hc)).mp (h.mass_term p)
    refine ⟨hm,hr,?_⟩
    by_contra hg
    apply hne
    exact hy l d (by simpa only [he] using h.spin_yukawa hg)

end SeedCore.V5.ChargeC
