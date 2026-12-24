import SeedCore.L0_SpinorLorentz
import SeedCore.L3_LatticeNonAbelian

/-!
# SeedCore.L3_SL2CGravity — Lokalna koneksja `SL(2,ℂ) → SO⁺(1,3)` na 3-torusie `Sites n`

Fala 11, Moduł 1 (Blok 2B planu ataku) — podnosi globalne odwzorowanie
`L0_SpinorLorentz.lorentz : Mat2 → Matrix (Fin 4) (Fin 4) ℝ` do lokalnej geometrii
koneksji spinorowej `SL(2,ℂ)` (typ Ashtekara) na dowolnym 3-torusie `Sites n`,
bez opierania się na `Matrix.inv` (wyłącznie jawna algebra `2×2` bez `sorry`):

1. **Grupa `SL(2,ℂ)` i jawna odwrotność `sl2cInv`:**
   - `IsSL2CMat M := M.det = 1`, `sl2cInv M := !![M 1 1, -M 0 1; -M 1 0, M 0 0]`.
   - `sl2cInv_mul`, `mul_sl2cInv`, `det_sl2cInv`, `lorentz_sl2cInv_mul`, `lorentz_mul_sl2cInv`.
   - `sl2cInv_eq_conjTranspose_of_su2`: dla unitarnego `U ∈ SU(2)` zachodzi dokładnie `sl2cInv U = Uᴴ`.
2. **Lokalne cechowanie i krzywizna plakietkowa w `SL(2,ℂ)` i `SO⁺(1,3)`:**
   - `sl2cGaugeTransform G M a x := G x * M a x * sl2cInv (G (after a x))`.
   - `sl2cPlaquette M a b x := M a x * M b (after a x) * sl2cInv (M a (after b x)) * sl2cInv (M b x)`.
   - `sl2cPlaquette_isSL2C` i **`lorentz_sl2cPlaquette_mem_SOplus13`**: krzywizna plakietkowa
     leży ściśle we właściwej ortochronicznej grupie Lorentza `SO⁺(1,3)` (`det = +1`, `Λ₀₀ ≥ 1`).
   - **`sl2cPlaquette_gauge_covariant`** oraz **`lorentz_sl2cPlaquette_gauge_covariant`**:
     `Λ(P'_{ab}(x)) = Λ(G(x)) Λ(P_{ab}(x)) Λ(G(x))⁻¹`.
   - **`sl2cPlaquetteTrace_gauge_invariant`**: ślad plakietki `SL(2,ℂ)` jest ściśle niezmienniczy
     przy lokalnych transformacjach Lorentza `G : Sites n → SL(2,ℂ)`.
   - **`minkowski_sl2cPlaquette_invariant`**: holonomia plakietkowa zachowuje formę Minkowskiego `η`.
   - **`sl2cPlaquette_eq_wilson_plaquette_of_su2`**: dla łączy w `SU(2) ⊂ SL(2,ℂ)` plakietka
     `sl2cPlaquette` redukuje się dokładnie do `L3_LatticeNonAbelian.plaquette`.

UWAGA: SZKIC do lokalnej kompilacji pod `leanprover/lean4:v4.37.0-rc1` z `-DwarningAsError=true`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L3_SL2CGravity

open SeedCore L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open Matrix

/-! ### 1. Algebra grupy `SL(2,ℂ)` i jawna odwrotność `sl2cInv` -/

/-- Warunek przynależności do grupy `SL(2,ℂ)`. -/
def IsSL2CMat (M : Mat2) : Prop := M.det = 1

/-- Jawna macierz dołączona / odwrotność dla `M ∈ SL(2,ℂ)`. -/
def sl2cInv (M : Mat2) : Mat2 :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

theorem sl2cInv_mul {M : Mat2} (hM : IsSL2CMat M) : sl2cInv M * M = 1 := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa [IsSL2CMat, Matrix.det_fin_two] using hM
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2cInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination hd

theorem mul_sl2cInv {M : Mat2} (hM : IsSL2CMat M) : M * sl2cInv M = 1 := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa [IsSL2CMat, Matrix.det_fin_two] using hM
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2cInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination hd

theorem det_sl2cInv {M : Mat2} (hM : IsSL2CMat M) : IsSL2CMat (sl2cInv M) := by
  unfold IsSL2CMat at hM ⊢
  rw [Matrix.det_fin_two] at hM ⊢
  simp only [sl2cInv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination hM

theorem isSL2CMat_mul {M N : Mat2} (hM : IsSL2CMat M) (hN : IsSL2CMat N) :
    IsSL2CMat (M * N) := by
  unfold IsSL2CMat at hM hN ⊢
  rw [Matrix.det_mul, hM, hN, mul_one]

theorem sl2cInv_mul_rev {M N : Mat2} (hM : IsSL2CMat M) (hN : IsSL2CMat N) :
    sl2cInv (M * N) = sl2cInv N * sl2cInv M := by
  calc sl2cInv (M * N)
      = sl2cInv (M * N) * 1 := (Matrix.mul_one _).symm
    _ = sl2cInv (M * N) * ((M * N) * (sl2cInv N * sl2cInv M)) := by
        congr 1
        calc (1 : Mat2) = M * sl2cInv M := (mul_sl2cInv hM).symm
          _ = M * (N * sl2cInv N) * sl2cInv M := by rw [mul_sl2cInv hN, Matrix.mul_one]
          _ = (M * N) * (sl2cInv N * sl2cInv M) := by simp only [Matrix.mul_assoc]
    _ = (sl2cInv (M * N) * (M * N)) * (sl2cInv N * sl2cInv M) := by simp only [Matrix.mul_assoc]
    _ = sl2cInv N * sl2cInv M := by rw [sl2cInv_mul (isSL2CMat_mul hM hN), Matrix.one_mul]

theorem sl2cInv_sl2cInv (M : Mat2) : sl2cInv (sl2cInv M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2cInv]

theorem lorentz_sl2cInv_mul {M : Mat2} (hM : IsSL2CMat M) :
    lorentz (sl2cInv M) * lorentz M = 1 := by
  rw [← lorentz_mul, sl2cInv_mul hM, lorentz_one]

theorem lorentz_mul_sl2cInv {M : Mat2} (hM : IsSL2CMat M) :
    lorentz M * lorentz (sl2cInv M) = 1 := by
  rw [← lorentz_mul, mul_sl2cInv hM, lorentz_one]

/-- Dla unitarnej macierzy `U ∈ SU(2)` odwrotność `sl2cInv U` równa się dokładnie `Uᴴ`. -/
theorem sl2cInv_eq_conjTranspose_of_su2 {U : Mat2} (hUnit : IsUnitaryMat U) (hDet : IsSL2CMat U) :
    sl2cInv U = Uᴴ := by
  calc sl2cInv U = sl2cInv U * (U * Uᴴ) := by rw [hUnit.2, Matrix.mul_one]
    _ = (sl2cInv U * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = Uᴴ := by rw [sl2cInv_mul hDet, Matrix.one_mul]

/-! ### 2. Lokalna koneksja `SL(2,ℂ)` i krzywizna plakietkowa w `SO⁺(1,3)` na `Sites n` -/

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

abbrev SL2CLinks (n : Fin 3 → ℕ) : Type := NonAbelianLinks n 2
abbrev SL2CGauge (n : Fin 3 → ℕ) : Type := Sites n → Mat2

/-- Lokalna transformacja cechowania `SL(2,ℂ)` na łączach 3-torusa `Sites n`:
`M'_a(x) = G(x) M_a(x) G(x+a)⁻¹`. -/
def sl2cGaugeTransform (G : SL2CGauge n) (M : SL2CLinks n) : SL2CLinks n :=
  fun a x => G x * M a x * sl2cInv (G (after a x))

theorem sl2cGaugeTransform_isSL2C (G : SL2CGauge n) (hG : ∀ x, IsSL2CMat (G x))
    (M : SL2CLinks n) (hM : ∀ a x, IsSL2CMat (M a x)) (a : Fin 3) (x : Sites n) :
    IsSL2CMat (sl2cGaugeTransform G M a x) :=
  isSL2CMat_mul (isSL2CMat_mul (hG x) (hM a x)) (det_sl2cInv (hG (after a x)))

/-- Plakietka krzywizny Lorentza w `SL(2,ℂ)`:
`P_{ab}(x) = M_a(x) M_b(x+a) M_a(x+b)⁻¹ M_b(x)⁻¹`. -/
def sl2cPlaquette (M : SL2CLinks n) (a b : Fin 3) (x : Sites n) : Mat2 :=
  M a x * M b (after a x) * sl2cInv (M a (after b x)) * sl2cInv (M b x)

theorem sl2cPlaquette_isSL2C {M : SL2CLinks n} (hM : ∀ a x, IsSL2CMat (M a x))
    (a b : Fin 3) (x : Sites n) :
    IsSL2CMat (sl2cPlaquette M a b x) :=
  isSL2CMat_mul
    (isSL2CMat_mul (isSL2CMat_mul (hM a x) (hM b (after a x))) (det_sl2cInv (hM a (after b x))))
    (det_sl2cInv (hM b x))

/-- **Krzywizna plakietkowa `SL(2,ℂ)` indukuje właściwy ortochroniczny obrót Lorentza `SO⁺(1,3)`:**
dla dowolnych lokalnych łączy `M_a(x) ∈ SL(2,ℂ)` macierz `Λ(P_{ab}(x))` spełnia
`Λᵀ η Λ = η`, `det Λ = +1` oraz `Λ₀₀ ≥ 1`. -/
theorem lorentz_sl2cPlaquette_mem_SOplus13 {M : SL2CLinks n} (hM : ∀ a x, IsSL2CMat (M a x))
    (a b : Fin 3) (x : Sites n) :
    IsSOPlus13 (lorentz (sl2cPlaquette M a b x)) :=
  lorentz_SL2C_mem_SOplus13 (sl2cPlaquette_isSL2C hM a b x)

/-- **Kowariancja krzywizny plakietkowej pod lokalnym cechowaniem `SL(2,ℂ)`:**
`P'_{ab}(x) = G(x) P_{ab}(x) G(x)⁻¹`. -/
theorem sl2cPlaquette_gauge_covariant (G : SL2CGauge n) (hG : ∀ x, IsSL2CMat (G x))
    (M : SL2CLinks n) (hM : ∀ a x, IsSL2CMat (M a x)) (a b : Fin 3) (x : Sites n) :
    sl2cPlaquette (sl2cGaugeTransform G M) a b x =
      G x * sl2cPlaquette M a b x * sl2cInv (G x) := by
  have hInv (c : Fin 3) (y : Sites n) :
      sl2cInv (sl2cGaugeTransform G M c y) =
        G (after c y) * sl2cInv (M c y) * sl2cInv (G y) := by
    unfold sl2cGaugeTransform
    rw [sl2cInv_mul_rev (isSL2CMat_mul (hG y) (hM c y)) (det_sl2cInv (hG (after c y))),
        sl2cInv_mul_rev (hG y) (hM c y), sl2cInv_sl2cInv, Matrix.mul_assoc]
  unfold sl2cPlaquette
  rw [hInv a (after b x), hInv b x]
  unfold sl2cGaugeTransform
  have hcomm : after a (after b x) = after b (after a x) := SeedCore.L3_LatticeHodge.after_comm a b x
  rw [hcomm]
  calc
    G x * M a x * sl2cInv (G (after a x)) *
      (G (after a x) * M b (after a x) * sl2cInv (G (after b (after a x)))) *
      (G (after b (after a x)) * sl2cInv (M a (after b x)) * sl2cInv (G (after b x))) *
      (G (after b x) * sl2cInv (M b x) * sl2cInv (G x))
      = G x * M a x * (sl2cInv (G (after a x)) * G (after a x)) * M b (after a x) *
          (sl2cInv (G (after b (after a x))) * G (after b (after a x))) *
          sl2cInv (M a (after b x)) * (sl2cInv (G (after b x)) * G (after b x)) *
          sl2cInv (M b x) * sl2cInv (G x) := by simp only [Matrix.mul_assoc]
    _ = G x * M a x * M b (after a x) * sl2cInv (M a (after b x)) * sl2cInv (M b x) * sl2cInv (G x) := by
        rw [sl2cInv_mul (hG _), sl2cInv_mul (hG _), sl2cInv_mul (hG _),
            Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
    _ = G x * (M a x * M b (after a x) * sl2cInv (M a (after b x)) * sl2cInv (M b x)) * sl2cInv (G x) := by
        simp only [Matrix.mul_assoc]

/-- **Kowariancja krzywizny Lorentza w `SO⁺(1,3)`:**
`Λ(P'_{ab}(x)) = Λ(G(x)) Λ(P_{ab}(x)) Λ(G(x))⁻¹`. -/
theorem lorentz_sl2cPlaquette_gauge_covariant (G : SL2CGauge n) (hG : ∀ x, IsSL2CMat (G x))
    (M : SL2CLinks n) (hM : ∀ a x, IsSL2CMat (M a x)) (a b : Fin 3) (x : Sites n) :
    lorentz (sl2cPlaquette (sl2cGaugeTransform G M) a b x) =
      lorentz (G x) * lorentz (sl2cPlaquette M a b x) * lorentz (sl2cInv (G x)) := by
  rw [sl2cPlaquette_gauge_covariant G hG M hM a b x, lorentz_mul, lorentz_mul]

/-- **Lokalna niezmienniczość cechowania `SL(2,ℂ)` śladu krzywizny plakietkowej:**
podstawa lokalnego, niezmienniczego działania grawitacyjnego (typu Ashtekara) na `Sites n`. -/
theorem sl2cPlaquetteTrace_gauge_invariant (G : SL2CGauge n) (hG : ∀ x, IsSL2CMat (G x))
    (M : SL2CLinks n) (hM : ∀ a x, IsSL2CMat (M a x)) (a b : Fin 3) (x : Sites n) :
    Matrix.trace (sl2cPlaquette (sl2cGaugeTransform G M) a b x) =
      Matrix.trace (sl2cPlaquette M a b x) := by
  rw [sl2cPlaquette_gauge_covariant G hG M hM a b x, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, sl2cInv_mul (hG x), Matrix.one_mul]

/-- **Holonomia plakietkowa zachowuje metrykę Minkowskiego `η` na całym `ℝ^{1,3}`.** -/
theorem minkowski_sl2cPlaquette_invariant {M : SL2CLinks n} (hM : ∀ a x, IsSL2CMat (M a x))
    (a b : Fin 3) (x : Sites n) (p q : Vec4) :
    minkowski (lorentz (sl2cPlaquette M a b x) *ᵥ p) (lorentz (sl2cPlaquette M a b x) *ᵥ q) =
      minkowski p q := by
  rw [minkowski_lorentz, sl2cPlaquette_isSL2C hM a b x, norm_one, one_pow, one_mul]

/-- **Zgodność z sektorem cechowania `SU(2)` z `L3_LatticeNonAbelian`:**
dla unitarnych łączy `U_a(x) ∈ SU(2)` krzywizna `sl2cPlaquette` jest DOSŁOWNIE równa
plakietce Wilsona `L3_LatticeNonAbelian.plaquette`. -/
theorem sl2cPlaquette_eq_wilson_plaquette_of_su2 {U : SL2CLinks n}
    (hUnit : ∀ a x, IsUnitaryMat (U a x)) (hDet : ∀ a x, IsSL2CMat (U a x))
    (a b : Fin 3) (x : Sites n) :
    sl2cPlaquette U a b x = plaquette U a b x := by
  unfold sl2cPlaquette plaquette
  rw [sl2cInv_eq_conjTranspose_of_su2 (hUnit a (after b x)) (hDet a (after b x)),
      sl2cInv_eq_conjTranspose_of_su2 (hUnit b x) (hDet b x)]

end Lattice

#print axioms sl2cInv_mul
#print axioms mul_sl2cInv
#print axioms det_sl2cInv
#print axioms lorentz_sl2cPlaquette_mem_SOplus13
#print axioms sl2cPlaquette_gauge_covariant
#print axioms lorentz_sl2cPlaquette_gauge_covariant
#print axioms sl2cPlaquetteTrace_gauge_invariant
#print axioms minkowski_sl2cPlaquette_invariant
#print axioms sl2cPlaquette_eq_wilson_plaquette_of_su2

end SeedCore.L3_SL2CGravity
