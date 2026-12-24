import SeedCore.Spine

/-!
# P3. Symbol Cayleya i relacja dyspersji dla bispinora

Symbol wymierny daje przybliżenie pędu z błędem O(a²) przy ustalonym p.
Osobny moduł generatora oblicza pochodną rzeczywistego złożenia warstw.
Nierówność dla członu Wilsona w jednym punkcie nie rozstrzyga o całym widmie.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.Bridges.TDM240_ContinuumDiracWalk_Bridge

open SeedCore

/-- Czterokomponentowy bispinor oparty wyłącznie na kanonicznej parze `L0_Seed.SeedPair` (zero cieni AST). -/
abbrev SeedBispinor : Type := L0_Seed.SeedPair × L0_Seed.SeedPair

/-- Kwadrat normy bispinora na `SeedPair × SeedPair`. -/
def bispinorNormSq (ψ : SeedBispinor) : ℝ :=
  L0_Seed.normSq ψ.1 + L0_Seed.normSq ψ.2

/-- Efektywny pęd na kracie wyindukowany przez dyskretny krok Cayleya `L0_Seed.cayleyQ (a * p / 2)`. -/
def cayleyLatticeMomentum (a p : ℝ) : ℝ :=
  p / (1 + (a * p / 2) ^ 2)

/-- Związek pędu sieciowego `cayleyLatticeMomentum` z urojonym współczynnikiem pozadiagonalnym `L0_Seed.cayleyQ`. -/
theorem lattice_momentum_from_cayleyQ (a p : ℝ) :
    a * cayleyLatticeMomentum a p = (2 * (a * p / 2)) / (1 + (a * p / 2) ^ 2) := by
  unfold cayleyLatticeMomentum
  ring

/-- Dolna składowa obrazu (1,0) jest dokładnie i razy bezwymiarowy pęd. -/
theorem seed_momentum_readout (a p : ℝ) :
    (L0_Seed.cayleyQ (a * p / 2) (1,0)).2 = Complex.I * ((a * cayleyLatticeMomentum a p : ℝ) : ℂ) := by
  rw [lattice_momentum_from_cayleyQ]
  unfold L0_Seed.cayleyQ
  dsimp only
  push_cast
  ring

/-- Jednostkowy krok cegiełkowy Ziarna jest dokładnie unitarny dla każdego parametru kraty `a`. -/
theorem cayley_brickwall_step_unitary (a : ℝ) (u : L0_Seed.SeedPair) :
    L0_Seed.normSq (L0_Seed.cayleyQ a u) = L0_Seed.normSq u :=
  L0_Seed.cayleyQ_preserves_normSq a u

/-- **Błąd dyskretyzacji rzędu `O(a²)`:** różnica między pędem sieciowym `TDM/Cayley` a pędem ciągłym `p`
nie przekracza `(|p|³ / 4) * a²`. -/
theorem cayleyLatticeMomentum_quadratic_error (a p : ℝ) :
    |cayleyLatticeMomentum a p - p| ≤ (|p| ^ 3 / 4) * a ^ 2 := by
  have hden1 : 1 ≤ 1 + (a * p / 2) ^ 2 := by linarith [sq_nonneg (a * p / 2)]
  have hden : 1 + (a * p / 2) ^ 2 ≠ 0 := by linarith
  have hdiff : cayleyLatticeMomentum a p - p = -(p ^ 3 * a ^ 2 / 4) / (1 + (a * p / 2) ^ 2) := by
    unfold cayleyLatticeMomentum
    field_simp [hden]
    ring
  rw [hdiff, abs_div, abs_neg, abs_of_pos (by linarith : 0 < 1 + (a * p / 2) ^ 2)]
  have hnum : |p ^ 3 * a ^ 2 / 4| = (|p| ^ 3 / 4) * a ^ 2 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg a), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  rw [hnum]
  exact div_le_self (by positivity) hden1

/-- **Twierdzenie granicy ciągłej (`a → 0`):** dyskretny pęd sieciowy Ziarna zbiega punktowo do ciągłego pędu `p` z dokładnością ε przy dostatecznie drobnym kroku `|a| < δ`. -/
theorem cayleyLatticeMomentum_tendsto_continuum (p : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, |a| < δ → |cayleyLatticeMomentum a p - p| < ε := by
  intro ε hε
  by_cases hp0 : p = 0
  · subst hp0
    refine ⟨1, zero_lt_one, fun a _ => ?_⟩
    simpa [cayleyLatticeMomentum] using hε
  · have hcpos : 0 < |p| ^ 3 / 4 := by
      have hpabs : 0 < |p| := abs_pos.mpr hp0
      positivity
    let δ : ℝ := Real.sqrt (ε / (|p| ^ 3 / 4))
    have hδpos : 0 < δ := Real.sqrt_pos.mpr (div_pos hε hcpos)
    refine ⟨δ, hδpos, fun a ha => ?_⟩
    have ha_sq : a ^ 2 < ε / (|p| ^ 3 / 4) := by
      have h1 : |a| ^ 2 < δ ^ 2 := by nlinarith [abs_nonneg a]
      rw [sq_abs] at h1
      have hδsq : δ ^ 2 = ε / (|p| ^ 3 / 4) := Real.sq_sqrt (div_pos hε hcpos).le
      linarith
    have hmul : (|p| ^ 3 / 4) * a ^ 2 < ε := (lt_div_iff₀' hcpos).mp ha_sq
    exact lt_of_le_of_lt (cayleyLatticeMomentum_quadratic_error a p) hmul

/-- Kanoniczny chiralny operator Diraca `H_D(px, py, pz, m)` działający na `SeedBispinor`. -/
def seedWeylDiracOp (px py pz m : ℝ) (ψ : SeedBispinor) : SeedBispinor :=
  let (l, r) := ψ
  (((-(pz : ℂ) * l.1 + (-(px : ℂ) + Complex.I * (py : ℂ)) * l.2 + (m : ℂ) * r.1),
    ((-(px : ℂ) - Complex.I * (py : ℂ)) * l.1 + (pz : ℂ) * l.2 + (m : ℂ) * r.2)),
   (((m : ℂ) * l.1 + (pz : ℂ) * r.1 + ((px : ℂ) - Complex.I * (py : ℂ)) * r.2),
    ((m : ℂ) * l.2 + ((px : ℂ) + Complex.I * (py : ℂ)) * r.1 - (pz : ℂ) * r.2)))

/-- Dyskretny operator Diraca na kracie TDM-240 o krokach Cayleya `(px, py, pz) ↦ p_lat(a, p)`. -/
def latticeWeylDiracOp (a px py pz m : ℝ) (ψ : SeedBispinor) : SeedBispinor :=
  seedWeylDiracOp (cayleyLatticeMomentum a px) (cayleyLatticeMomentum a py)
    (cayleyLatticeMomentum a pz) m ψ

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Dokładna kwadratowa dyspersja ciągłego operatora Diraca na `SeedBispinor`. -/
theorem seedWeylDiracOp_norm_dispersion (px py pz m : ℝ) (ψ : SeedBispinor) :
    bispinorNormSq (seedWeylDiracOp px py pz m ψ) =
      (px ^ 2 + py ^ 2 + pz ^ 2 + m ^ 2) * bispinorNormSq ψ := by
  rcases ψ with ⟨⟨⟨lx1, ly1⟩, ⟨lx2, ly2⟩⟩, ⟨⟨rx1, ry1⟩, ⟨rx2, ry2⟩⟩⟩
  unfold bispinorNormSq L0_Seed.normSq seedWeylDiracOp
  rw [complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq,
    complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- **Dyskretna relacja dyspersji operatora Diraca z pędów cegiełkowych Cayleya:**
`‖H_lat(a) ψ‖² = (p_x,lat² + p_y,lat² + p_z,lat² + m²) ‖ψ‖²` dla dowolnego kroku `a`. -/
theorem latticeWeylDiracOp_norm_dispersion (a px py pz m : ℝ) (ψ : SeedBispinor) :
    bispinorNormSq (latticeWeylDiracOp a px py pz m ψ) =
      (cayleyLatticeMomentum a px ^ 2 + cayleyLatticeMomentum a py ^ 2 +
        cayleyLatticeMomentum a pz ^ 2 + m ^ 2) * bispinorNormSq ψ :=
  seedWeylDiracOp_norm_dispersion (cayleyLatticeMomentum a px) (cayleyLatticeMomentum a py)
    (cayleyLatticeMomentum a pz) m ψ

/-- **Poprawka Wilsona w punkcie π:** na brzegu strefy Brillouina (`θ = π`) człon Wilsona
ściśle podnosi efektywną masę doublerów ponad fizyczną masę `m`. -/
theorem wilson_boundary_mass_shift (m r a : ℝ) (hr : 0 < r) (ha : 0 < a) :
    m < m + (r / a) * (1 - Real.cos Real.pi) := by
  rw [Real.cos_pi]
  have hpos : 0 < r / a * (1 - (-1 : ℝ)) := mul_pos (div_pos hr ha) (by norm_num)
  linarith

end SeedCore.Bridges.TDM240_ContinuumDiracWalk_Bridge
