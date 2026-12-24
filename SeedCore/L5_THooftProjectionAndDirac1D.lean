import SeedCore.L5_MonopoleBianchiBridge
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# SeedCore.L5_THooftProjectionAndDirac1D — Rzut abelowy ’t Hoofta (`SU(2)` → `U(1)`), uniwersalne wymuszenie antymonopola i pełne jądro 2-składnikowego operatora Diraca 1D

Fala 14, Moduł 1 — zamyka wprost punkty audytowe §5.1, §5.2 i §5.3 z `47_RAPORT_FALA13_BRIDGE_WILSON.txt`:

1. **Uniwersalne wymuszenie antymonopola na dowolnym okresowym 3-torusie `Sites n` (§5.2):**
   - **`monopole_forces_antimonopole`**: dla DOWOLNEGO pola łączy `A : LinkArray n` i dowolnego węzła `x`,
     jeśli `0 < latticeMonopoleCharge A x`, to istnieje `y ≠ x` taki, że `latticeMonopoleCharge A y < 0`.
   - **`antimonopole_forces_monopole`** oraz **`nonzero_monopole_forces_opposite`**.
2. **Rzut abelowy ’t Hoofta dla pola cechowania Georgi–Glashowa `(U, u)` (§5.1):**
   - `blochProj u := (1 / 2 : ℂ) • (1 + (normSq u : ℂ)⁻¹ • blochHiggs u)` — kowariantny rzutnik `P² = P`, `Pᴴ = P`, `Tr P = 1`.
   - `tHooftInner U u a x := pairInner (u x) (spinorAct (U a x) (u (after a x)))` oraz
     `tHooftLinkPhase U u a x := Complex.arg (tHooftInner U u a x)`.
   - **`tHooftLinkPhase_su2_gauge_invariant`**: ścisła niezmienniczość punktowa pod dowolnym lokalnym cechowaniem `U(2)`/`SU(2)` (`U ↦ G U Gᴴ`, `u ↦ G u`).
   - **`tHooftMonopoleCharge_su2_gauge_invariant`**, **`tHooftMonopoleCharge_isInt`**, **`tHooftMonopoleCharge_no_half`**, **`tHooftMonopoleCharge_forces_antimonopole`**:
     ładunek magnetyczny `latticeMonopoleCharge (tHooftLinkPhase U u) x` jest ściśle niezmienniczy względem `SU(2)`, całkowity, bez połówek i wymusza ładunek przeciwny na torusie.
   - **`tHooftLinkPhase_trivial_gauge`**: dla `U ≡ 1` redukuje się dokładnie do `seedLinkPhase u`.
   - **`tHooftInner_unbroken_photon`**: na jednorodnym tle `u₀` i ogniwach nieprzełamanego fotonu `hopfRot (A a x) u₀` zwraca dokładnie `rot (A a x) * ‖u₀‖²`.
   - **`tHooftInner_hopf_phase_shift`**: pod lokalną fazą Hopfa `u x ↦ rot (χ x) • u x` transformuje się kowariantnie jak ogniwo `U(1)`.
3. **Pełna charakteryzacja 1-wymiarowego jądra zespolonego 2-składnikowego operatora Diraca 1D (§5.3):**
   - `IsJR1DDiracZeroMode v κ ψ`: jawne równanie macierzowe `((-i) • σ_x) *ᵥ ψ'(x) + (v tanh(κ x) • σ_y) *ᵥ ψ(x) = 0` dla `ψ : ℝ → Fin 2 → ℂ`.
   - **`jr1d_dirac_kernel_iff`**: dla `v > 0, κ > 0` zbiór rozwiązań `IsJR1DDiracZeroMode v κ ψ` zanikających przy `x → +∞` to DOKŁADNIE 1-wymiarowa przestrzeń zespolona `span_ℂ {jr1dSpinorMode v κ}` (z niezerowym generatorem `jr1dSpinorMode_ne_zero`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_THooftProjectionAndDirac1D

open Real Finset Filter
open SeedCore L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat sigmaMat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_MonopoleChargeBianchi
open SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_MonopoleBianchiBridge
open Matrix
open scoped BigOperators

/-! ### 1. Uniwersalne wymuszenie antymonopola na dowolnym okresowym 3-torusie `Sites n` -/

section UniversalAntimonopole
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- **Uniwersalne wymuszenie antymonopola na dowolnym okresowym 3-torusie `Sites n`:**
dla DOWOLNEGO pola łączy `A : LinkArray n` i dowolnego węzła `x`, obecność dodatniego ładunku
`0 < latticeMonopoleCharge A x` wymusza istnienie innego węzła `y ≠ x` o ładunku ściśle ujemnym. -/
theorem monopole_forces_antimonopole (A : LinkArray n) (x : Sites n)
    (hx : 0 < latticeMonopoleCharge A x) :
    ∃ y : Sites n, y ≠ x ∧ latticeMonopoleCharge A y < 0 := by
  by_contra hno
  push Not at hno
  have hsum := sum_latticeMonopoleCharge_eq_zero A
  have hsplit :
      (∑ z : Sites n, latticeMonopoleCharge A z) =
      latticeMonopoleCharge A x +
      ∑ z ∈ Finset.univ.erase x, latticeMonopoleCharge A z := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hrest : 0 ≤ ∑ z ∈ Finset.univ.erase x, latticeMonopoleCharge A z :=
    Finset.sum_nonneg fun z hz => hno z (Finset.ne_of_mem_erase hz)
  linarith

/-- Wersja symetryczna: ujemny ładunek w komórce `x` wymusza dodatni ładunek w innej komórce `y ≠ x`. -/
theorem antimonopole_forces_monopole (A : LinkArray n) (x : Sites n)
    (hx : latticeMonopoleCharge A x < 0) :
    ∃ y : Sites n, y ≠ x ∧ 0 < latticeMonopoleCharge A y := by
  by_contra hno
  push Not at hno
  have hsum := sum_latticeMonopoleCharge_eq_zero A
  have hsplit :
      (∑ z : Sites n, latticeMonopoleCharge A z) =
      latticeMonopoleCharge A x +
      ∑ z ∈ Finset.univ.erase x, latticeMonopoleCharge A z := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hrest : ∑ z ∈ Finset.univ.erase x, latticeMonopoleCharge A z ≤ 0 :=
    Finset.sum_nonpos fun z hz => hno z (Finset.ne_of_mem_erase hz)
  linarith

/-- Każdy niezerowy ładunek topologiczny w komórce `x` wymusza ładunek przeciwnego znaku gdzie indziej. -/
theorem nonzero_monopole_forces_opposite (A : LinkArray n) (x : Sites n)
    (hx : latticeMonopoleCharge A x ≠ 0) :
    ∃ y : Sites n, y ≠ x ∧ latticeMonopoleCharge A x * latticeMonopoleCharge A y < 0 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · obtain ⟨y, hy, hypos⟩ := antimonopole_forces_monopole A x hneg
    exact ⟨y, hy, mul_neg_of_neg_of_pos hneg hypos⟩
  · obtain ⟨y, hy, hyneg⟩ := monopole_forces_antimonopole A x hpos
    exact ⟨y, hy, mul_neg_of_pos_of_neg hpos hyneg⟩

end UniversalAntimonopole

/-! ### 2. Rzutnik Blocha i rzut abelowy ’t Hoofta dla pola cechowania Georgi–Glashowa `(U, u)` -/

/-- Kowariantny rzutnik ’t Hoofta z wektora Blocha Ziarna:
`blochProj u = (1/2) (I₂ + ‖u‖⁻² blochHiggs u) = ‖u‖⁻² u u†`. -/
def blochProj (u : SeedPair) : Mat2 :=
  (1 / 2 : ℂ) • ((1 : Mat2) + (normSq u : ℂ)⁻¹ • blochHiggs u)

theorem blochProj_hermitian (u : SeedPair) : (blochProj u)ᴴ = blochProj u := by
  unfold blochProj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, blochHiggs_hermitian]
  have h1 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  have h2 : star ((normSq u : ℂ)⁻¹) = (normSq u : ℂ)⁻¹ := by simp
  rw [h1, h2]

theorem blochProj_idempotent {u : SeedPair} (hu : normSq u ≠ 0) :
    blochProj u * blochProj u = blochProj u := by
  have hne : (normSq u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  unfold blochProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, blochHiggs_sq]
  have hc : (normSq u : ℂ)⁻¹ * ((normSq u : ℂ)⁻¹ * (normSq u : ℂ) ^ 2) = 1 := by
    field_simp
  rw [hc, one_smul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem blochProj_trace (u : SeedPair) : Matrix.trace (blochProj u) = 1 := by
  unfold blochProj
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul,
      blochHiggs_traceless, smul_zero, add_zero]
  norm_num

theorem blochProj_su2_covariant {U : Mat2} (hU : IsSU2Mat U) (u : SeedPair) :
    blochProj (spinorAct U u) = U * blochProj u * Uᴴ := by
  have hNorm : normSq (spinorAct U u) = normSq u := by
    have h0 := congrFun (seedVec_spinorAct U u) 0
    have hU00 : lorentz U 0 0 = 1 := by
      rw [lorentz_zero_zero_trace, hU.2.1, Matrix.trace_one]; norm_num
    have hU0k (b : Fin 3) : lorentz U 0 b.succ = 0 := by
      rw [lorentz, Matrix.of_apply, tau_zero, Matrix.one_mul, Matrix.trace_mul_comm,
          ← Matrix.mul_assoc, hU.1, Matrix.one_mul]
      fin_cases b <;> simp [tau, Matrix.trace_fin_two]
    rw [seedVec_zero] at h0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0
    have h1 := hU0k 0; have h2 := hU0k 1; have h3 := hU0k 2
    change lorentz U 0 1 = 0 at h1
    change lorentz U 0 2 = 0 at h2
    change lorentz U 0 3 = 0 at h3
    rw [hU00, h1, h2, h3, seedVec_zero] at h0
    linarith
  unfold blochProj
  rw [hNorm, blochHiggs_su2_adjoint_covariant hU u,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hU.2.1, Matrix.mul_smul, Matrix.smul_mul]

private lemma spinorAct_one_aux (u : SeedPair) : spinorAct (1 : Mat2) u = u := by
  apply Prod.ext <;> simp [spinorAct, linearStep]

private lemma spinorAct_mul_aux (A B : Mat2) (u : SeedPair) :
    spinorAct (A * B) u = spinorAct A (spinorAct B u) := by
  apply Prod.ext <;> simp [spinorAct, linearStep, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma spinorAct_smul_aux (A : Mat2) (c : ℂ) (u : SeedPair) :
    spinorAct A (c • u) = c • spinorAct A u := by
  apply Prod.ext <;> simp [spinorAct, linearStep] <;> ring

private lemma pairInner_self_eq_normSq (u : SeedPair) :
    pairInner u u = (normSq u : ℂ) := by
  exact pairInner_self u

private lemma pairInner_spinorAct_unitary {G : Mat2} (hG : IsUnitaryMat G) (u v : SeedPair) :
    pairInner (spinorAct G u) (spinorAct G v) = pairInner u v := by
  have h00 : star (G 0 0) * G 0 0 + star (G 1 0) * G 1 0 = 1 := by
    have := congrFun (congrFun hG.1 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using this
  have h01 : star (G 0 0) * G 0 1 + star (G 1 0) * G 1 1 = 0 := by
    have := congrFun (congrFun hG.1 0) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using this
  have h10 : star (G 0 1) * G 0 0 + star (G 1 1) * G 1 0 = 0 := by
    have := congrFun (congrFun hG.1 1) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using this
  have h11 : star (G 0 1) * G 0 1 + star (G 1 1) * G 1 1 = 1 := by
    have := congrFun (congrFun hG.1 1) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using this
  simp only [pairInner, spinorAct, linearStep, star_add, star_mul']
  linear_combination (star u.1 * v.1) * h00 + (star u.1 * v.2) * h01 +
                     (star u.2 * v.1) * h10 + (star u.2 * v.2) * h11

section THooftLattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Kowariantny iloczyn krawędziowy ’t Hoofta dla pary `(U, u)`:
`⟨u(x), U_a(x) u(x+a)⟩`. -/
def tHooftInner (U : NonAbelianLinks n 2) (u : Sites n → SeedPair) (a : Fin 3) (x : Sites n) : ℂ :=
  pairInner (u x) (spinorAct (U a x) (u (after a x)))

/-- Pole łączy abelowych rzutu ’t Hoofta dla teorii Georgi–Glashowa `(U, u)` na `Sites n`:
`θ_a(x) = arg ⟨u(x), U_a(x) u(x+a)⟩`. -/
def tHooftLinkPhase (U : NonAbelianLinks n 2) (u : Sites n → SeedPair) : LinkArray n :=
  fun a x => Complex.arg (tHooftInner U u a x)

/-- Ścisła punktowa niezmienniczość iloczynu ’t Hoofta przy lokalnym cechowaniu `U(2)`/`SU(2)`. -/
theorem tHooftInner_su2_gauge_invariant (G : GaugeField n 2) (hG : ∀ x, IsUnitaryMat (G x))
    (U : NonAbelianLinks n 2) (u : Sites n → SeedPair) (a : Fin 3) (x : Sites n) :
    tHooftInner (nonAbelianGaugeTransform G U) (fun y => spinorAct (G y) (u y)) a x =
      tHooftInner U u a x := by
  unfold tHooftInner nonAbelianGaugeTransform
  rw [← spinorAct_mul_aux]
  have hmat : G x * U a x * (G (after a x))ᴴ * G (after a x) = G x * U a x := by
    calc G x * U a x * (G (after a x))ᴴ * G (after a x)
        = G x * U a x * ((G (after a x))ᴴ * G (after a x)) := by simp only [Matrix.mul_assoc]
      _ = G x * U a x := by rw [(hG (after a x)).1, Matrix.mul_one]
  rw [hmat, spinorAct_mul_aux, pairInner_spinorAct_unitary (hG x)]

/-- **Ścisła niezmienniczość pola łączy rzutu abelowego ’t Hoofta pod lokalnym cechowaniem `U(2)`/`SU(2)`:**
dla dowolnych lokalnych `G x ∈ U(2)` (w szczególności `SU(2)`) zachodzi punktowo
`tHooftLinkPhase (G U Gᴴ) (G u) = tHooftLinkPhase U u`. -/
theorem tHooftLinkPhase_su2_gauge_invariant (G : GaugeField n 2) (hG : ∀ x, IsUnitaryMat (G x))
    (U : NonAbelianLinks n 2) (u : Sites n → SeedPair) :
    tHooftLinkPhase (nonAbelianGaugeTransform G U) (fun y => spinorAct (G y) (u y)) =
      tHooftLinkPhase U u := by
  funext a x
  unfold tHooftLinkPhase
  rw [tHooftInner_su2_gauge_invariant G hG U u a x]

/-- **Ścisła niezmienniczość `SU(2)` dyskretnego ładunku magnetycznego monopola Georgi–Glashowa.** -/
theorem tHooftMonopoleCharge_su2_gauge_invariant (G : GaugeField n 2) (hG : ∀ x, IsUnitaryMat (G x))
    (U : NonAbelianLinks n 2) (u : Sites n → SeedPair) (x : Sites n) :
    latticeMonopoleCharge
        (tHooftLinkPhase (nonAbelianGaugeTransform G U) (fun y => spinorAct (G y) (u y))) x =
      latticeMonopoleCharge (tHooftLinkPhase U u) x := by
  rw [tHooftLinkPhase_su2_gauge_invariant G hG U u]

theorem tHooftMonopoleCharge_isInt (U : NonAbelianLinks n 2) (u : Sites n → SeedPair) (x : Sites n) :
    ∃ m : ℤ, latticeMonopoleCharge (tHooftLinkPhase U u) x = m :=
  latticeMonopoleCharge_isInt (tHooftLinkPhase U u) x

theorem tHooftMonopoleCharge_no_half (U : NonAbelianLinks n 2) (u : Sites n → SeedPair) (x : Sites n) :
    latticeMonopoleCharge (tHooftLinkPhase U u) x ≠ 1 / 2 :=
  latticeMonopoleCharge_no_half (tHooftLinkPhase U u) x

theorem tHooftMonopoleCharge_forces_antimonopole (U : NonAbelianLinks n 2) (u : Sites n → SeedPair)
    (x : Sites n) (hx : 0 < latticeMonopoleCharge (tHooftLinkPhase U u) x) :
    ∃ y : Sites n, y ≠ x ∧ latticeMonopoleCharge (tHooftLinkPhase U u) y < 0 :=
  monopole_forces_antimonopole (tHooftLinkPhase U u) x hx

/-- Dla trywialnego pola cechowania `U ≡ 1` rzut ’t Hoofta redukuje się dokładnie do `seedLinkPhase u`. -/
theorem tHooftLinkPhase_trivial_gauge (u : Sites n → SeedPair) :
    tHooftLinkPhase (fun _ _ => (1 : Mat2)) u = seedLinkPhase u := by
  funext a x
  unfold tHooftLinkPhase tHooftInner seedLinkPhase
  rw [spinorAct_one_aux]

/-- Na jednorodnym tle `u₀` i ogniwach nieprzełamanego fotonu `U_a(x) = hopfRot (A a x) u₀`
iloczyn ’t Hoofta odzyskuje dokładnie czynnik fazowy fotonu `rot (A a x) * ‖u₀‖²`. -/
theorem tHooftInner_unbroken_photon {u₀ : SeedPair} (hu₀ : normSq u₀ ≠ 0)
    (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    tHooftInner (fun c y => hopfRot (A c y) u₀) (fun _ => u₀) a x =
      rot (A a x) * (normSq u₀ : ℂ) := by
  unfold tHooftInner
  rw [hopfRot_acts_as_phase (A a x) hu₀, pairInner_smul_right, pairInner_self_eq_normSq]

/-- Kowariancja pod lokalną fazą włókna Hopfa `u x ↦ rot (χ x) • u x` (transformacja cechowania `U(1)`). -/
theorem tHooftInner_hopf_phase_shift (U : NonAbelianLinks n 2) (u : Sites n → SeedPair)
    (χ : Sites n → ℝ) (a : Fin 3) (x : Sites n) :
    tHooftInner U (fun y => rot (χ y) • u y) a x =
      (star (rot (χ x)) * rot (χ (after a x))) * tHooftInner U u a x := by
  unfold tHooftInner
  rw [spinorAct_smul_aux, pairInner_smul_left, pairInner_smul_right]
  ring

end THooftLattice

/-! ### 3. Pełna charakteryzacja 1-wymiarowego jądra 2-składnikowego zespolonego operatora Diraca 1D -/

/-- Zespolony 2-składnikowy spinor modu zerowego Jackiwa–Rebbiego w 1D: `![0, jr1dZeroMode v κ x]`. -/
def jr1dSpinorMode (v κ : ℝ) (x : ℝ) : Fin 2 → ℂ :=
  ![0, (jr1dZeroMode v κ x : ℂ)]

theorem jr1dSpinorMode_ne_zero (v κ : ℝ) : jr1dSpinorMode v κ 0 ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp [jr1dSpinorMode, jr1d_zero_mode_at_zero] at h1

/-- Jawne równanie macierzowe 2-składnikowego operatora Diraca 1D na `ψ : ℝ → Fin 2 → ℂ`:
`((-i) • σ_x) *ᵥ ψ'(x) + (v tanh(κ x) • σ_y) *ᵥ ψ(x) = 0`. -/
def IsJR1DDiracZeroMode (v κ : ℝ) (ψ : ℝ → Fin 2 → ℂ) : Prop :=
  ∀ x : ℝ, ∃ dψ : Fin 2 → ℂ,
    (∀ i : Fin 2, HasDerivAt (fun s => ψ s i) (dψ i) x) ∧
    ((-Complex.I) • sigmaMat 0) *ᵥ dψ +
      (((v * Real.tanh (κ * x) : ℝ) : ℂ) • sigmaMat 1) *ᵥ (ψ x) = 0

/-- **Pełna charakteryzacja jądra operatora Diraca `(-i σ_x ∂_x + v tanh(κ x) σ_y)` na funkcjach zanikających w `+∞`:**
dla `v > 0, κ > 0` zespolony 2-spinor `ψ : ℝ → Fin 2 → ℂ` leży w jądrze i dąży do `0` przy `x → +∞`
WTEDY I TYLKO WTEDY, gdy `ψ x = c • jr1dSpinorMode v κ x` dla pewnego `c : ℂ` (wymiar zespolony jądra = dokładnie 1). -/
theorem jr1d_dirac_kernel_iff {v κ : ℝ} (hv : 0 < v) (hκ : 0 < κ) (ψ : ℝ → Fin 2 → ℂ) :
    (IsJR1DDiracZeroMode v κ ψ ∧
      Tendsto (fun x => ψ x 0) atTop (nhds 0) ∧
      Tendsto (fun x => ψ x 1) atTop (nhds 0)) ↔
    ∃ c : ℂ, ψ = fun x => c • jr1dSpinorMode v κ x := by
  constructor
  · rintro ⟨hMode, hT0, _⟩
    have hEqs (x : ℝ) :
        HasDerivAt (fun s => ψ s 0) (((v * Real.tanh (κ * x) : ℝ) : ℂ) * ψ x 0) x ∧
        HasDerivAt (fun s => ψ s 1) (-((v * Real.tanh (κ * x) : ℝ) : ℂ) * ψ x 1) x := by
      obtain ⟨dψ, hd, hmat⟩ := hMode x
      have hs0 : sigmaMat 0 = !![0, 1; 1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have hs1 : sigmaMat 1 = !![0, -Complex.I; Complex.I, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [hs0, hs1] at hmat
      generalize ((v * Real.tanh (κ * x) : ℝ) : ℂ) = T at hmat ⊢
      have hr0 := congrFun hmat 0
      have hr1 := congrFun hmat 1
      simp [dotProduct, Fin.sum_univ_two] at hr0 hr1
      have hd1 : dψ 1 = -T * ψ x 1 := by
        linear_combination Complex.I * hr0 + (dψ 1 + T * ψ x 1) * Complex.I_sq
      have hd0 : dψ 0 = T * ψ x 0 := by
        linear_combination Complex.I * hr1 + (dψ 0 - T * ψ x 0) * Complex.I_sq
      exact ⟨by rw [← hd0]; exact hd 0, by rw [← hd1]; exact hd 1⟩
    have h0re : ∀ x, HasDerivAt (fun s => (ψ s 0).re) (v * Real.tanh (κ * x) * (ψ x 0).re) x := by
      intro x
      have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hEqs x).1
      generalize v * Real.tanh (κ * x) = t at h ⊢
      simpa [Function.comp_def] using h
    have h0im : ∀ x, HasDerivAt (fun s => (ψ s 0).im) (v * Real.tanh (κ * x) * (ψ x 0).im) x := by
      intro x
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hEqs x).1
      generalize v * Real.tanh (κ * x) = t at h ⊢
      simpa [Function.comp_def] using h
    have h1re : ∀ x, HasDerivAt (fun s => (ψ s 1).re) (-(v * Real.tanh (κ * x)) * (ψ x 1).re) x := by
      intro x
      have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hEqs x).2
      generalize v * Real.tanh (κ * x) = t at h ⊢
      simpa [Function.comp_def] using h
    have h1im : ∀ x, HasDerivAt (fun s => (ψ s 1).im) (-(v * Real.tanh (κ * x)) * (ψ x 1).im) x := by
      intro x
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hEqs x).2
      generalize v * Real.tanh (κ * x) = t at h ⊢
      simpa [Function.comp_def] using h
    have h00_re : (ψ 0 0).re = 0 := by
      have hlim : Tendsto (fun x => |(ψ x 0).re|) atTop (nhds 0) := by
        have h1 : Tendsto (fun x => (ψ x 0).re) atTop (nhds 0) := by
          simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp hT0
        simpa [Function.comp_def] using (continuous_abs.tendsto 0).comp h1
      have hle : |(ψ 0 0).re| ≤ 0 :=
        ge_of_tendsto' hlim fun x => jr1d_opposite_chirality_no_decay hv hκ h0re x
      exact abs_nonpos_iff.mp hle
    have h00_im : (ψ 0 0).im = 0 := by
      have hlim : Tendsto (fun x => |(ψ x 0).im|) atTop (nhds 0) := by
        have h1 : Tendsto (fun x => (ψ x 0).im) atTop (nhds 0) := by
          simpa [Function.comp_def] using (Complex.continuous_im.tendsto 0).comp hT0
        simpa [Function.comp_def] using (continuous_abs.tendsto 0).comp h1
      have hle : |(ψ 0 0).im| ≤ 0 :=
        ge_of_tendsto' hlim fun x => jr1d_opposite_chirality_no_decay hv hκ h0im x
      exact abs_nonpos_iff.mp hle
    have h0_zero (x : ℝ) : ψ x 0 = 0 := by
      have hr : (ψ x 0).re = 0 := by
        have h := jr1d_zero_mode_unique (v := -v) hκ.ne'
          (fun s => by simpa [neg_mul, neg_neg] using h0re s) x
        rw [h00_re, zero_mul] at h; exact h
      have hi : (ψ x 0).im = 0 := by
        have h := jr1d_zero_mode_unique (v := -v) hκ.ne'
          (fun s => by simpa [neg_mul, neg_neg] using h0im s) x
        rw [h00_im, zero_mul] at h; exact h
      exact Complex.ext hr hi
    have h1_form (x : ℝ) : ψ x 1 = ψ 0 1 * (jr1dZeroMode v κ x : ℂ) := by
      apply Complex.ext
      · simp [Complex.mul_re, jr1d_zero_mode_unique hκ.ne' h1re x]
      · simp [Complex.mul_im, jr1d_zero_mode_unique hκ.ne' h1im x]
    refine ⟨ψ 0 1, ?_⟩
    funext x i
    fin_cases i
    · simp [jr1dSpinorMode, h0_zero x]
    · simp [jr1dSpinorMode, h1_form x]
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x
      let d1 : ℂ := c * ((-(v * Real.tanh (κ * x)) * jr1dZeroMode v κ x : ℝ) : ℂ)
      refine ⟨![0, d1], ?_, ?_⟩
      · intro i
        fin_cases i
        · simpa [jr1dSpinorMode] using hasDerivAt_const x (0 : ℂ)
        · have hre := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (jr1d_zero_mode_ode v κ hκ.ne' x)
          have hmul := hre.const_mul c
          simpa [jr1dSpinorMode, d1] using hmul
      · have hs0 : sigmaMat 0 = !![0, 1; 1, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        have hs1 : sigmaMat 1 = !![0, -Complex.I; Complex.I, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        rw [hs0, hs1]
        ext i
        fin_cases i
        · simp [jr1dSpinorMode, d1]
          ring
        · simp [jr1dSpinorMode, d1]
    · simp [jr1dSpinorMode]
    · have hExpZero : Tendsto (fun x : ℝ => (2 : ℝ) ^ (v / κ) * Real.exp (-v * x)) atTop (nhds 0) := by
        have hlin : Tendsto (fun x : ℝ => (-v) * x) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (by linarith)
        have hexp : Tendsto (fun x : ℝ => Real.exp (-v * x)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp hlin
        simpa using hexp.const_mul ((2 : ℝ) ^ (v / κ))
      have hgZero : Tendsto (fun x : ℝ => jr1dZeroMode v κ x) atTop (nhds 0) := by
        refine squeeze_zero'
          (Eventually.of_forall fun x => (jr1d_zero_mode_pos v κ x).le)
          (Filter.eventually_atTop.mpr ⟨0, fun x hx => by
            have := jr1d_zero_mode_exp_decay hv hκ x
            rwa [abs_of_nonneg hx] at this⟩)
          hExpZero
      have hC : Tendsto (fun x : ℝ => c * (jr1dZeroMode v κ x : ℂ)) atTop (nhds 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp hgZero).const_mul c
      simpa [jr1dSpinorMode] using hC

#print axioms monopole_forces_antimonopole
#print axioms antimonopole_forces_monopole
#print axioms nonzero_monopole_forces_opposite
#print axioms blochProj_hermitian
#print axioms blochProj_idempotent
#print axioms blochProj_trace
#print axioms blochProj_su2_covariant
#print axioms tHooftLinkPhase_su2_gauge_invariant
#print axioms tHooftMonopoleCharge_su2_gauge_invariant
#print axioms tHooftMonopoleCharge_isInt
#print axioms tHooftMonopoleCharge_no_half
#print axioms tHooftMonopoleCharge_forces_antimonopole
#print axioms tHooftLinkPhase_trivial_gauge
#print axioms tHooftInner_unbroken_photon
#print axioms tHooftInner_hopf_phase_shift
#print axioms jr1dSpinorMode_ne_zero
#print axioms jr1d_dirac_kernel_iff

end SeedCore.L5_THooftProjectionAndDirac1D
