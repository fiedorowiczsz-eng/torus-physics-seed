import SeedCore.L5_THooftProjectionAndDirac1D

/-!
# SeedCore.L5_THooftProjectorAndResidualU1 — Niezmienniczość resztkowego `U(1)` ładunku ’t Hoofta i tożsamości rzutnika Blocha `blochProj`

Fala 15, Moduł 1 — zamyka wprost punkty audytowe §5.8(a) i §5.8(b) z `50_RAPORT_FALA14_THOOFT_DIRAC1D_WILSON4D.txt`:

1. **Niezmienniczość ładunku DeGranda–Toussainta pod gradientem i skokami `2π k` (§5.8a):**
   - `latticeMonopoleCharge_gradient_shift`: przesunięcie pola łączy
     `A a x ↦ A a x + (χ (after a x) - χ x) + (k a x : ℝ) * (2 * π)` dla dowolnych `χ : Sites n → ℝ`
     i `k : Fin 3 → Sites n → ℤ` pozostawia `latticeMonopoleCharge` ściśle niezmienniczym.
2. **Niezależność ładunku ’t Hoofta od lokalnej fazy spinora (resztkowe `U(1)`, §5.8a):**
   - **`tHooftMonopoleCharge_residual_U1`**: jeśli `tHooftInner U u a y ≠ 0` na wszystkich krawędziach,
     to przesunięcie fazowe wzdłuż włókna Hopfa `u y ↦ rot (χ y) • u y` NIE zmienia
     `latticeMonopoleCharge (tHooftLinkPhase U u) x` — ładunek jest funkcją samego pola Higgsa `Φ = blochHiggs u`.
   - **`tHooft_torusHedgehog_charge_one`**: konkretny niezerowy świadek ładunku ’t Hoofta `+1`
     w komórce `0` okresowego torusa `3×3×3`.
3. **Tożsamości wiążące rzutnik Blocha `blochProj` z fazą krawędziową i plakietką ’t Hoofta (§5.8b):**
   - **`blochProj_edge_trace`**: dla `normSq u ≠ 0`, `normSq v ≠ 0` i dowolnego `U : Mat2`:
     `Tr(blochProj u * U * blochProj v * Uᴴ) = (‖pairInner u (spinorAct U v)‖² : ℂ) / (normSq u * normSq v)`.
   - **`blochProj_plaquette_trace`**: 4-wierzchołkowy niezmiennik Bargmanna rzutników Blocha wokół plakietki:
     `Tr(blochProj u₀ * U₀₁ * blochProj u₁ * U₁₂ * blochProj u₂ * U₂₃ᴴ * blochProj u₃ * U₃₀ᴴ)`
     jest równy dokładnie iloczynowi 4 iloczynów krawędziowych ’t Hoofta podzielonemu przez
     iloczyn norm `‖u₀‖² ‖u₁‖² ‖u₂‖² ‖u₃‖²`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_THooftProjectorAndResidualU1

open Real Finset
open SeedCore L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_MonopoleChargeBianchi
open SeedCore.L5_MonopoleBianchiBridge
open SeedCore.L5_THooftProjectionAndDirac1D
open Matrix
open scoped BigOperators

/-! ### 1. Pomocnicze lematy dla redukcji `red` i argumentu `Complex.arg` -/

private lemma red_add_int_mul_two_pi (θ : ℝ) (z : ℤ) :
    red (θ + (z : ℝ) * (2 * Real.pi)) = red θ := by
  unfold red
  rw [← zsmul_eq_mul]
  exact toIocMod_add_zsmul two_pi_pos (-Real.pi) θ z

private lemma arg_mul_rot_mod_two_pi (α : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ∃ k : ℤ, Complex.arg (rot α * w) = Complex.arg w + α + (k : ℝ) * (2 * Real.pi) := by
  have hrot0 : rot α ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [rot, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
      Complex.zero_im] at h1 h2
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hargrot : (Complex.arg (rot α) : Real.Angle) = α := by
    have h := Complex.arg_cos_add_sin_mul_I_coe_angle (α : Real.Angle)
    rw [Real.Angle.cos_coe, Real.Angle.sin_coe] at h
    unfold rot
    rwa [mul_comm Complex.I]
  have hA := Complex.arg_mul_coe_angle hrot0 hw
  rw [hargrot, ← Real.Angle.coe_add] at hA
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hA
  exact ⟨k, by linarith⟩

/-! ### 2. Niezmienniczość pod gradientem + `2π k` i resztkowe `U(1)` ładunku ’t Hoofta -/

section ResidualU1
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- **Niezmienniczość ładunku monopola DeGranda–Toussainta pod cechowania `U(1)` + skokami `2π k`:**
dla dowolnego potencjału skalarnego `χ : Sites n → ℝ` i dowolnych liczb całkowitych `k : Fin 3 → Sites n → ℤ`
przesunięcie `A a x ↦ A a x + (χ (after a x) - χ x) + 2π k_a(x)` nie zmienia `latticeMonopoleCharge`. -/
theorem latticeMonopoleCharge_gradient_shift (A : LinkArray n) (χ : Sites n → ℝ)
    (k : Fin 3 → Sites n → ℤ) (x : Sites n) :
    let A' : LinkArray n := fun a y => A a y + (χ (after a y) - χ y) + (k a y : ℝ) * (2 * Real.pi)
    latticeMonopoleCharge A' x = latticeMonopoleCharge A x := by
  intro A'
  have hflux (a b : Fin 3) (y : Sites n) :
      red (flux A' a b y) = red (flux A a b y) := by
    have hfl : flux A' a b y =
        flux A a b y + ((k a y + k b (after a y) - k a (after b y) - k b y : ℤ) : ℝ) * (2 * Real.pi) := by
      unfold flux A'
      simp only [SeedCore.L3_LatticeHodge.after_comm a b y]
      push_cast
      ring
    rw [hfl, red_add_int_mul_two_pi]
  unfold latticeMonopoleCharge dtDivB
  rw [hflux 1 2 (after 0 x), hflux 1 2 x,
      hflux 2 0 (after 1 x), hflux 2 0 x,
      hflux 0 1 (after 2 x), hflux 0 1 x]

/-- **Niezmienniczość ładunku ’t Hoofta względem resztkowego `U(1)` (fazy spinora wzdłuż włókna Hopfa):**
jeśli żaden iloczyn krawędziowy `tHooftInner U u a y` nie znika, to zmiana fazy `u y ↦ rot (χ y) • u y`
(niezmieniająca pola Higgsa `Φ = blochHiggs u`) pozostawia ładunek monopola ściśle niezmienniczym. -/
theorem tHooftMonopoleCharge_residual_U1 (U : NonAbelianLinks n 2) (u : Sites n → SeedPair)
    (hNonzero : ∀ (a : Fin 3) (y : Sites n), tHooftInner U u a y ≠ 0)
    (χ : Sites n → ℝ) (x : Sites n) :
    latticeMonopoleCharge (tHooftLinkPhase U (fun y => rot (χ y) • u y)) x =
      latticeMonopoleCharge (tHooftLinkPhase U u) x := by
  have hedge : ∀ (a : Fin 3) (y : Sites n),
      ∃ k : ℤ,
        tHooftLinkPhase U (fun z => rot (χ z) • u z) a y =
          tHooftLinkPhase U u a y + (χ (after a y) - χ y) + (k : ℝ) * (2 * Real.pi) := by
    intro a y
    unfold tHooftLinkPhase
    rw [tHooftInner_hopf_phase_shift U u χ a y]
    have hprod : star (rot (χ y)) * rot (χ (after a y)) = rot (χ (after a y) - χ y) := by
      unfold rot
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Real.cos_sub, Real.sin_sub] <;> ring
    rw [hprod]
    exact arg_mul_rot_mod_two_pi (χ (after a y) - χ y) (hNonzero a y)
  choose k hk using hedge
  have hEq : tHooftLinkPhase U (fun z => rot (χ z) • u z) =
      fun a y => tHooftLinkPhase U u a y + (χ (after a y) - χ y) + (k a y : ℝ) * (2 * Real.pi) := by
    funext a y
    exact hk a y
  rw [hEq]
  exact latticeMonopoleCharge_gradient_shift (tHooftLinkPhase U u) χ k x

end ResidualU1

/-- **Konkretny świadek niezerowego ładunku ’t Hoofta `+1` na okresowym 3-torusie `3×3×3`:**
komórka `0` pola `torusHedgehog` przy `U ≡ 1` ma ładunek ’t Hoofta dokładnie równy `1`. -/
theorem tHooft_torusHedgehog_charge_one :
    latticeMonopoleCharge (tHooftLinkPhase (fun _ _ => (1 : Mat2)) torusHedgehog) (0 : Sites torus3) = 1 := by
  rw [tHooftLinkPhase_trivial_gauge]
  exact torusHedgehog_charge_zero_eq_one

/-! ### 3. Tożsamości wiążące rzutnik Blocha `blochProj` z iloczynem i plakietką ’t Hoofta -/

private lemma blochProj_outer {u : SeedPair} (hu : normSq u ≠ 0) :
    blochProj u =
      (normSq u : ℂ)⁻¹ • !![u.1 * star u.1, u.1 * star u.2; u.2 * star u.1, u.2 * star u.2] := by
  have hne : (normSq u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hn : (normSq u : ℂ) = u.1 * (starRingEnd ℂ) u.1 + u.2 * (starRingEnd ℂ) u.2 := by
    rw [← pairInner_self]
    unfold pairInner
    rw [Complex.star_def]
    ring
  unfold blochProj
  rw [blochHiggs_explicit, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp
  all_goals field_simp
  all_goals rw [hn]
  all_goals ring

/-- **Tożsamość krawędziowa rzutnika Blocha `blochProj`:**
`Tr(blochProj u * U * blochProj v * Uᴴ)` równa się dokładnie
`⟨u, U v⟩ · ⟨U v, u⟩ / (‖u‖² · ‖v‖²) = |⟨u, U v⟩|² / (‖u‖² · ‖v‖²)`. -/
theorem blochProj_edge_trace {u v : SeedPair} (hu : normSq u ≠ 0) (hv : normSq v ≠ 0) (U : Mat2) :
    Matrix.trace (blochProj u * U * blochProj v * Uᴴ) =
      (pairInner u (spinorAct U v) * star (pairInner u (spinorAct U v))) /
        ((normSq u : ℂ) * (normSq v : ℂ)) := by
  rw [blochProj_outer hu, blochProj_outer hv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, pairInner, spinorAct, linearStep,
    star_add, star_mul', star_star]
  ring

/-- **4-wierzchołkowa tożsamość plakietkowa (niezmiennik Bargmanna rzutników `blochProj`):**
ślad iloczynu czterech rzutników Blocha i czterech łączy wokół plakietki jest równy dokładnie
iloczynowi czterech iloczynów krawędziowych ’t Hoofta podzielonemu przez iloczyn czterech norm.
Jego faza jest więc jawnie funkcją samych rzutników `blochProj` (niezależną od faz spinorów!). -/
theorem blochProj_plaquette_trace {u₀ u₁ u₂ u₃ : SeedPair}
    (h0 : normSq u₀ ≠ 0) (h1 : normSq u₁ ≠ 0) (h2 : normSq u₂ ≠ 0) (h3 : normSq u₃ ≠ 0)
    (U₀₁ U₁₂ U₂₃ U₃₀ : Mat2) :
    Matrix.trace (blochProj u₀ * U₀₁ * blochProj u₁ * U₁₂ *
        blochProj u₂ * U₂₃ᴴ * blochProj u₃ * U₃₀ᴴ) =
      (pairInner u₀ (spinorAct U₀₁ u₁) *
       pairInner u₁ (spinorAct U₁₂ u₂) *
       star (pairInner u₃ (spinorAct U₂₃ u₂)) *
       star (pairInner u₀ (spinorAct U₃₀ u₃))) /
      ((normSq u₀ : ℂ) * (normSq u₁ : ℂ) * (normSq u₂ : ℂ) * (normSq u₃ : ℂ)) := by
  rw [blochProj_outer h0, blochProj_outer h1, blochProj_outer h2, blochProj_outer h3]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, pairInner, spinorAct, linearStep,
    star_add, star_mul', star_star]
  ring

#print axioms latticeMonopoleCharge_gradient_shift
#print axioms tHooftMonopoleCharge_residual_U1
#print axioms tHooft_torusHedgehog_charge_one
#print axioms blochProj_edge_trace
#print axioms blochProj_plaquette_trace

end SeedCore.L5_THooftProjectorAndResidualU1
