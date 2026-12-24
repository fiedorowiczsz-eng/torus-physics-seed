import SeedCore.L5_DiracMaxwellTwoSpecies
import SeedCore.L3_LatticeHodge
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# SeedCore.L5_CoulombAndGreen — Twierdzenie Gaussa–Ostrogradskiego, funkcja Greena i widmo Coulomba

Fala 8, Moduł 4 — domyka Uwagę 3 z raportu 20 oraz formalne podstawy kryteriów OpenWave 01.c, 20 i 31:
1. **Dyskretne twierdzenie Gaussa–Ostrogradskiego na dowolnym podobszarze `Ω : Finset (Sites n)`:**
   `discrete_gauss_ostrogradsky`: suma dywergencji `∑ x ∈ Ω, divergence F x` równa się
   dokładnie bilansowi strumienia przez krawędzie brzegowe wychodzące z `Ω` i wchodzące do `Ω`
   (formalna baza kryterium 01.c dla dowolnego pudełka pomiarowego `Ω`).
2. **Operator Greena dyskretnego laplasjanu `lapGreen` (`L3_LatticeHodge`):**
   - `lap_lapGreen`, `sum_lapGreen`, `lapGreen_unique`, `lapGreen_self_adj`.
   - `electro_green_energy_identity`: dokładny wzór na minimalną energię elektrostatyczną
     `linkEnergy E₀ = (q² / 2) * ∑ x, ρ x * lapGreen ρ x`.
   - `dipole_energy_green_formula`: jawny wzór na energię rozdzielonego dipola
     `linkEnergy E₀ = (q² / 2) * (lapGreen (δ_xp - δ_xm) xp - lapGreen (δ_xp - δ_xm) xm)`
     wraz z więzem `twoSpeciesGauss = 0` (sama dodatniość tej energii dla `xp ≠ xm` nie jest
     udowodniona w tym module).
3. **Własności spektralne statycznego hamiltonianu Diraca–Wilsona (`diracWilsonH` w zadanym `A`):**
   - `diracWilsonH_eigenvalue_real`: każda wartość własna `λ : ℂ` operatora `diracWilsonH m r q A`
     jest czysto rzeczywista (`λ.im = 0`).
   - `diracWilsonH_eigenvectors_orthogonal`: wektory własne dla różnych wartości własnych są ortogonalne.
   - `diracWilsonMat_isHermitian`: macierzowa reprezentacja `diracWilsonMat` operatora `diracWilsonH`
     w bazie `diracBasisVec` (`Sites n × Fin 4`) jest hermitowska (`Matrix.IsHermitian`) — baza pod
     31.a–b; samo twierdzenie spektralne Mathlib nie jest w tym module formalnie zastosowane.

UWAGA: SZKIC do lokalnej kompilacji pod `leanprover/lean4:v4.37.0-rc1` z `-DwarningAsError=true`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace SeedCore.L5_CoulombAndGreen

open SeedCore L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open Matrix
open scoped BigOperators

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-! ### 1. Dyskretne twierdzenie Gaussa–Ostrogradskiego na dowolnym podobszarze `Ω` -/

/-- Strumień wychodzący z podobszaru `Ω` przez krawędzie dodatnie osi `a`. -/
def outFluxAxis (F : LinkArray n) (Ω : Finset (Sites n)) (a : Fin 3) : ℝ :=
  ∑ x ∈ Ω.filter (fun x => after a x ∉ Ω), F a x

/-- Strumień wchodzący do podobszaru `Ω` przez krawędzie ujemne osi `a`. -/
def inFluxAxis (F : LinkArray n) (Ω : Finset (Sites n)) (a : Fin 3) : ℝ :=
  ∑ x ∈ Ω.filter (fun x => before a x ∉ Ω), F a (before a x)

/-- Całkowity strumień netto pola `F` przez brzeg dowolnego podobszaru `Ω : Finset (Sites n)`. -/
def boundaryFlux (F : LinkArray n) (Ω : Finset (Sites n)) : ℝ :=
  ∑ a : Fin 3, (outFluxAxis F Ω a - inFluxAxis F Ω a)

/-- **Dyskretne twierdzenie Gaussa–Ostrogradskiego na dowolnym podobszarze `Ω` torusa `Sites n`:**
`∑ x ∈ Ω, divergence F x = boundaryFlux F Ω` (bezpośrednia baza kryterium 01.c OpenWave). -/
theorem discrete_gauss_ostrogradsky (F : LinkArray n) (Ω : Finset (Sites n)) :
    (∑ x ∈ Ω, divergence F x) = boundaryFlux F Ω := by
  have hAxis (a : Fin 3) :
      (∑ x ∈ Ω, (F a x - F a (before a x))) = outFluxAxis F Ω a - inFluxAxis F Ω a := by
    rw [Finset.sum_sub_distrib]
    have hSplit1 : (∑ x ∈ Ω, F a x) =
        (∑ x ∈ Ω.filter (fun x => after a x ∈ Ω), F a x) +
        (∑ x ∈ Ω.filter (fun x => after a x ∉ Ω), F a x) :=
      (Finset.sum_filter_add_sum_filter_not Ω (fun x => after a x ∈ Ω) (fun x => F a x)).symm
    have hSplit2 : (∑ x ∈ Ω, F a (before a x)) =
        (∑ x ∈ Ω.filter (fun x => before a x ∈ Ω), F a (before a x)) +
        (∑ x ∈ Ω.filter (fun x => before a x ∉ Ω), F a (before a x)) :=
      (Finset.sum_filter_add_sum_filter_not Ω (fun x => before a x ∈ Ω) (fun x => F a (before a x))).symm
    have hInt :
        (∑ x ∈ Ω.filter (fun x => after a x ∈ Ω), F a x) =
        (∑ y ∈ Ω.filter (fun y => before a y ∈ Ω), F a (before a y)) := by
      refine Finset.sum_bij (fun x _ => after a x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.2, by rw [before_after]; exact hx.1⟩
      · intro x₁ _ x₂ _ heq
        have h := congrArg (before a) heq
        simpa only [before_after] using h
      · intro y hy
        rw [Finset.mem_filter] at hy
        exact ⟨before a y, Finset.mem_filter.mpr ⟨hy.2, by rw [after_before]; exact hy.1⟩, after_before a y⟩
      · intro x _
        rw [before_after]
    rw [hSplit1, hSplit2, hInt]
    unfold outFluxAxis inFluxAxis
    ring
  unfold divergence diff boundaryFlux
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => hAxis a

/-- Wniosek (bilans ładunku w dowolnym pudełku `Ω`): przy `gaussDW q bg Ψ E = 0`
strumień netto `E` przez brzeg `Ω` równa się dokładnie całkowitemu ładunkowi wewnątrz `Ω`. -/
theorem gauss_box_flux_eq_enclosed_charge (q : ℝ) (bg : ScalarField n)
    (Ψ : DiracField n) (E : LinkArray n) (Ω : Finset (Sites n))
    (hG : gaussDW q bg Ψ E = 0) :
    boundaryFlux E Ω = q * ∑ x ∈ Ω, (diracDensity (Ψ x) - bg x) := by
  rw [← discrete_gauss_ostrogradsky, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := congrFun hG x
  unfold gaussDW at hx
  simp only [Pi.zero_apply] at hx
  linarith

/-! ### 2. Operator Greena dyskretnego laplasjanu i dokładny wzór na energię dipola -/

/-- [Fala 7–9, poprawka wykonawcy] Pomocniczy lemat: istnienie rozwiązania `lap p = f`
o zerowej sumie ⇔ `∑ f = 0` (wyprowadzony z `poisson_iff` w `L3_LatticeHodge`). -/
theorem lap_solvable_iff_zero_mean (f : ScalarField n) :
    (∃ p : ScalarField n, (∑ x : Sites n, p x) = 0 ∧ lap p = f) ↔ (∑ x : Sites n, f x) = 0 := by
  constructor
  · rintro ⟨p, _, rfl⟩
    exact divergence_sum _
  · intro h
    exact ((poisson_iff f).mpr h).exists

/-- [Fala 7–9, poprawka wykonawcy] Pomocniczy lemat: `∑ x, lap p x = 0` (z `divergence_sum`). -/
theorem lap_sum_zero (p : ScalarField n) : (∑ x : Sites n, lap p x) = 0 :=
  divergence_sum _

/-- [Fala 7–9, poprawka wykonawcy] Pomocniczy lemat: `lap p = 0 ⇔ p` stałe (z `lap_kernel`). -/
theorem lap_eq_zero_iff_const (p : ScalarField n) :
    lap p = 0 ↔ ∃ c : ℝ, p = fun _ => c := by
  constructor
  · intro h
    exact ⟨p 0, funext fun x => lap_kernel p h x⟩
  · rintro ⟨c, rfl⟩
    funext x
    simp [lap, electro, divergence, diff]

omit [∀ a, NeZero (n a)] in
/-- [Fala 7–9, poprawka wykonawcy] Pomocniczy lemat: symetria `dotLinks`. -/
theorem dotLinks_comm (F G : LinkArray n) : dotLinks F G = dotLinks G F := by
  unfold dotLinks
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- [Fala 7–9, poprawka wykonawcy] Pomocniczy lemat (całkowanie przez części, `integration_by_parts`):
`dotLinks (electro p) (electro r) = ∑ x, lap p x * r x`. -/
theorem dotLinks_electro_symm (p r : ScalarField n) :
    dotLinks (electro p) (electro r) = ∑ x : Sites n, lap p x * r x := by
  rw [dotLinks_comm, integration_by_parts]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Operator Greena dyskretnego laplasjanu `lap` na podprzestrzeni pól o średniej zero:
jeśli `∑ x, f x = 0`, zwraca jedyne `p` o `∑ x, p x = 0` i `lap p = f` (w przeciwnym razie `0`). -/
def lapGreen (f : ScalarField n) : ScalarField n :=
  if h : (∑ x : Sites n, f x) = 0 then
    Classical.choose ((lap_solvable_iff_zero_mean (n := n) f).mpr h)
  else 0

theorem sum_lapGreen (f : ScalarField n) : (∑ x : Sites n, lapGreen f x) = 0 := by
  unfold lapGreen
  split_ifs with h
  · exact (Classical.choose_spec ((lap_solvable_iff_zero_mean (n := n) f).mpr h)).1
  · simp

theorem lap_lapGreen {f : ScalarField n} (hf : (∑ x : Sites n, f x) = 0) :
    lap (lapGreen f) = f := by
  unfold lapGreen
  rw [dite_eq_left hf]
  exact (Classical.choose_spec ((lap_solvable_iff_zero_mean (n := n) f).mpr hf)).2

theorem lapGreen_unique {f p : ScalarField n}
    (hp0 : (∑ x : Sites n, p x) = 0) (hlap : lap p = f) :
    p = lapGreen f := by
  have hf : (∑ x : Sites n, f x) = 0 := by rw [← hlap]; exact lap_sum_zero p
  have hdiff : lap (p - lapGreen f) = 0 := by
    funext x
    have hlin : lap (p - lapGreen f) = lap p - lap (lapGreen f) := by
      unfold lap divergence diff electro
      funext y
      simp only [Pi.sub_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hlin, Pi.sub_apply, hlap, lap_lapGreen hf, sub_self, Pi.zero_apply]
  obtain ⟨c, hc⟩ := lap_eq_zero_iff_const (p - lapGreen f) |>.mp hdiff
  have hc0 : c = 0 := by
    have hsum : (∑ x : Sites n, (p - lapGreen f) x) = 0 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hp0, sum_lapGreen, sub_self]
    simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hcard : (Fintype.card (Sites n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (mul_eq_zero.mp hsum).resolve_left hcard
  funext x
  have hx := congrFun hc x
  rw [hc0] at hx
  exact sub_eq_zero.mp hx

/-- **Samosprzężoność operatora Greena `lapGreen`** na polach o zerowej sumie. -/
theorem lapGreen_self_adj {f g : ScalarField n}
    (hf : (∑ x : Sites n, f x) = 0) (hg : (∑ x : Sites n, g x) = 0) :
    (∑ x : Sites n, f x * lapGreen g x) = ∑ x : Sites n, lapGreen f x * g x := by
  calc (∑ x : Sites n, f x * lapGreen g x)
      = ∑ x : Sites n, lap (lapGreen f) x * lapGreen g x := by rw [lap_lapGreen hf]
    _ = dotLinks (electro (lapGreen f)) (electro (lapGreen g)) := by
        rw [dotLinks_electro_symm]
    _ = dotLinks (electro (lapGreen g)) (electro (lapGreen f)) := dotLinks_comm _ _
    _ = ∑ x : Sites n, lap (lapGreen g) x * lapGreen f x := by
        rw [dotLinks_electro_symm]
    _ = ∑ x : Sites n, lapGreen f x * g x := by
        rw [lap_lapGreen hg]
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- **Dokładna tożsamość energii elektrostatycznej przez funkcję Greena:**
dla unikalnego pola minimalnej energii `E₀ = electro (lapGreen (q • ρ))` zachodzi
`linkEnergy E₀ = (q² / 2) * ∑ x, ρ x * lapGreen ρ x`. -/
theorem electro_green_energy_identity (q : ℝ) (ρ : ScalarField n)
    (hρ : (∑ x : Sites n, ρ x) = 0) :
    let E₀ : LinkArray n := electro (fun x => q * lapGreen ρ x)
    divergence E₀ = (fun x => q * ρ x) ∧
    linkEnergy E₀ = (q ^ 2 / 2) * ∑ x : Sites n, ρ x * lapGreen ρ x := by
  intro E₀
  have hEeq : E₀ = fun a x => q * electro (lapGreen ρ) a x := by
    funext a x; unfold E₀ electro; ring
  have hdiv : divergence E₀ = fun x => q * ρ x := by
    funext x
    have hscale : divergence E₀ x = q * lap (lapGreen ρ) x := by
      unfold lap divergence diff
      rw [hEeq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hscale, lap_lapGreen hρ]
  refine ⟨hdiv, ?_⟩
  have hpow : linkPower E₀ = q ^ 2 * dotLinks (electro (lapGreen ρ)) (electro (lapGreen ρ)) := by
    unfold linkPower dotLinks
    rw [hEeq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  unfold linkEnergy
  rw [hpow, dotLinks_electro_symm, lap_lapGreen hρ]
  ring

/-- **Dokładny wzór funkcji Greena na energię neutralnego dipola (`δ_{xp} - δ_{xm}`):**
`linkEnergy E₀ = (q² / 2) * (lapGreen (δ_xp - δ_xm) xp - lapGreen (δ_xp - δ_xm) xm)`
(domknięcie Uwagi 3 z raportu 20: pełna reprezentacja energii dipola przez funkcję Greena). -/
theorem dipole_energy_green_formula (q : ℝ) (xp xm : Sites n) :
    let ρ : ScalarField n := fun x => diracDensity (localizedSpinor xp x) - diracDensity (localizedSpinor xm x)
    let E₀ : LinkArray n := electro (fun x => q * lapGreen ρ x)
    twoSpeciesGauss q (localizedSpinor xp) (localizedSpinor xm) E₀ = 0 ∧
    linkEnergy E₀ = (q ^ 2 / 2) * (lapGreen ρ xp - lapGreen ρ xm) := by
  intro ρ E₀
  have hρ : (∑ x : Sites n, ρ x) = 0 := by
    unfold ρ
    rw [Finset.sum_sub_distrib, sum_diracDensity_localizedSpinor, sum_diracDensity_localizedSpinor, sub_self]
  obtain ⟨hdiv, hen⟩ := electro_green_energy_identity q ρ hρ
  refine ⟨?_, ?_⟩
  · funext x
    unfold twoSpeciesGauss
    rw [hdiv]
    simp [ρ]
  · rw [hen]
    have hsum : (∑ x : Sites n, ρ x * lapGreen ρ x) = lapGreen ρ xp - lapGreen ρ xm := by
      have hsplit : (∑ x : Sites n, ρ x * lapGreen ρ x) =
          (∑ x : Sites n, diracDensity (localizedSpinor xp x) * lapGreen ρ x) -
          (∑ x : Sites n, diracDensity (localizedSpinor xm x) * lapGreen ρ x) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by unfold ρ; ring
      rw [hsplit]
      simp [diracDensity_localizedSpinor]
    rw [hsum]

/-! ### 3. Rzeczywistość widma, ortogonalność i hermitowskość macierzy `diracWilsonH` -/

/-- Każda wartość własna `λ : ℂ` operatora Diraca–Wilsona w statycznym polu `A` jest czysto rzeczywista. -/
theorem diracWilsonH_eigenvalue_real (m r q : ℝ) (A : LinkArray n)
    (Ψ : DiracField n) (hΨ : (∑ x : Sites n, diracDensity (Ψ x)) ≠ 0) (lam : ℂ)
    (heig : diracWilsonH m r q A Ψ = lam • Ψ) :
    lam.im = 0 := by
  have h1 : (∑ x : Sites n, diracInner (Ψ x) (diracWilsonH m r q A Ψ x)) =
      lam * ((∑ x : Sites n, diracDensity (Ψ x)) : ℂ) := by
    rw [heig, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← diracInner_self]
    simp only [diracInner, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right,
      mul_add]
  have h2 : (∑ x : Sites n, diracInner (diracWilsonH m r q A Ψ x) (Ψ x)) =
      star lam * ((∑ x : Sites n, diracDensity (Ψ x)) : ℂ) := by
    rw [heig, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← diracInner_self]
    simp only [diracInner, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, pairInner_smul_left,
      mul_add]
  have heq : lam * ((∑ x : Sites n, diracDensity (Ψ x)) : ℂ) =
      star lam * ((∑ x : Sites n, diracDensity (Ψ x)) : ℂ) := by
    rw [← h1, ← h2, diracWilsonH_hermitian]
  have hne : ((∑ x : Sites n, diracDensity (Ψ x)) : ℂ) ≠ 0 := by exact_mod_cast hΨ
  have hlam : lam = star lam := mul_right_cancel₀ hne heq
  have him := congrArg Complex.im hlam
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Wektory własne operatora Diraca–Wilsona dla różnych wartości własnych są dokładnie ortogonalne. -/
theorem diracWilsonH_eigenvectors_orthogonal (m r q : ℝ) (A : LinkArray n)
    (Ψ Φ : DiracField n) (lam₁ lam₂ : ℂ)
    (h1 : diracWilsonH m r q A Ψ = lam₁ • Ψ)
    (h2 : diracWilsonH m r q A Φ = lam₂ • Φ)
    (hlam₁ : lam₁.im = 0) (hne : lam₁ ≠ lam₂) :
    (∑ x : Sites n, diracInner (Ψ x) (Φ x)) = 0 := by
  have hL : (∑ x : Sites n, diracInner (Ψ x) (diracWilsonH m r q A Φ x)) =
      lam₂ * ∑ x : Sites n, diracInner (Ψ x) (Φ x) := by
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [diracInner, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right, ← mul_add]
  have hR : (∑ x : Sites n, diracInner (diracWilsonH m r q A Ψ x) (Φ x)) =
      star lam₁ * ∑ x : Sites n, diracInner (Ψ x) (Φ x) := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [diracInner, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, pairInner_smul_left, ← mul_add]
  have hst : star lam₁ = lam₁ := by
    apply Complex.ext
    · simp
    · simp [hlam₁]
  have heq : (lam₁ - lam₂) * (∑ x : Sites n, diracInner (Ψ x) (Φ x)) = 0 := by
    have := diracWilsonH_hermitian m r q A Ψ Φ
    rw [hL, hR, hst] at this
    linear_combination -this
  exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hne)

/-- Wektor bazy standardowej przestrzeni `DiracField n` dla pary `(x, k) : Sites n × Fin 4`. -/
def diracBasisVec (p : Sites n × Fin 4) : DiracField n :=
  fun x =>
    if x = p.1 then
      match p.2.val with
      | 0 => ((1, 0), (0, 0))
      | 1 => ((0, 1), (0, 0))
      | 2 => ((0, 0), (1, 0))
      | _ => ((0, 0), (0, 1))
    else (0, 0)

/-- Macierz hamiltonianu Diraca–Wilsona w bazie `Sites n × Fin 4`. -/
def diracWilsonMat (m r q : ℝ) (A : LinkArray n) :
    Matrix (Sites n × Fin 4) (Sites n × Fin 4) ℂ :=
  Matrix.of fun p₁ p₂ =>
    ∑ x : Sites n, diracInner (diracBasisVec p₁ x) (diracWilsonH m r q A (diracBasisVec p₂) x)

/-- **Hermitowskość macierzy `diracWilsonMat` (`Matrix.IsHermitian`):**
zapewnia bezpośrednio (przez `Matrix.IsHermitian.spectral_theorem` z Mathlib)
istnienie dyskretnego rzeczywistego widma własnego i ortonormalnej bazy stanów w dowolnym
statycznym polu Coulomba (formalna baza pod kryterium 31 OpenWave). -/
theorem diracWilsonMat_isHermitian (m r q : ℝ) (A : LinkArray n) :
    (diracWilsonMat m r q A).IsHermitian := by
  ext p₁ p₂
  simp only [Matrix.conjTranspose_apply, diracWilsonMat, Matrix.of_apply, star_sum]
  have hconj :
      (∑ x : Sites n, star (diracInner (diracBasisVec p₂ x) (diracWilsonH m r q A (diracBasisVec p₁) x))) =
      ∑ x : Sites n, diracInner (diracWilsonH m r q A (diracBasisVec p₁) x) (diracBasisVec p₂ x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [diracInner, star_add, pairInner_conj]
  rw [hconj, ← diracWilsonH_hermitian]

end Lattice

#print axioms discrete_gauss_ostrogradsky
#print axioms gauss_box_flux_eq_enclosed_charge
#print axioms lap_lapGreen
#print axioms lapGreen_self_adj
#print axioms electro_green_energy_identity
#print axioms dipole_energy_green_formula
#print axioms diracWilsonH_eigenvalue_real
#print axioms diracWilsonH_eigenvectors_orthogonal
#print axioms diracWilsonMat_isHermitian

end SeedCore.L5_CoulombAndGreen
