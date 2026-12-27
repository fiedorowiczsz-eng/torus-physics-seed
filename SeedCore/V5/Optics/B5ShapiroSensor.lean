import SeedCore.V5.Optics.B5ShapiroWindow
import SeedCore.V5.Optics.B5ShapiroThrough

/-!
Pomiar z dwóch sąsiednich miejsc w próżni za stosem. Używamy jednego
rozwiązania 3D z danymi wejściowymi (1, Y), bez znajomości amplitudy
transmitowanej lub odbitej. Z pomiaru odtwarzamy kolumnę macierzy
przenoszenia, a stąd amplitudy dla zadania bez fali padającej z prawej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real ComplexConjugate
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice

/-- Odwrócenie obrotu kwadratur. Korzysta z obu fizycznych składowych
potencjału i pola elektrycznego w tym samym czasie. -/
def demodulate (dt w ψ A E : ℝ) : ℂ :=
  let v := clockCos dt w / w * E
  ((cos ψ * A + sin ψ * v : ℝ) : ℂ) + ((sin ψ * A - cos ψ * v : ℝ) : ℂ) * Complex.I

theorem demodulate_eq {dt w : ℝ} (hw : w ≠ 0) (ht : |dt * w / 2| < 1)
    (ψ : ℝ) (z : ℂ) :
    demodulate dt w ψ (cos ψ * z.re + sin ψ * z.im)
      (w / clockCos dt w * (sin ψ * z.re - cos ψ * z.im)) = z := by
  have hc := (clockCos_pos ht).ne'
  have hv : clockCos dt w / w * (w / clockCos dt w * (sin ψ * z.re - cos ψ * z.im)) =
      sin ψ * z.re - cos ψ * z.im := by field_simp
  have hr : cos ψ * (cos ψ * z.re + sin ψ * z.im) +
      sin ψ * (sin ψ * z.re - cos ψ * z.im) = z.re := by
    linear_combination z.re * sin_sq_add_cos_sq ψ
  have hi : sin ψ * (cos ψ * z.re + sin ψ * z.im) -
      cos ψ * (sin ψ * z.re - cos ψ * z.im) = z.im := by
    linear_combination z.im * sin_sq_add_cos_sq ψ
  simp only [demodulate, hv, hr, hi, Complex.re_add_im]

/-- Położenie czujnika jest podane w komórkach od wyjścia.
`N` jest okresem torusa, `j` krokiem odczytu. -/
def readSite (N : ℕ) [NeZero N] (dt w : ℝ) (L : List (ℝ × ℝ)) (r j : ℕ) : ℂ :=
  let y : Sites (box N) := fun _ => ⟨(L.length + r) % N, Nat.mod_lt _ (NeZero.pos N)⟩
  let s := windowState N dt w L (realPair (1, unitFlux w)) (imagPair (1, unitFlux w)) j
  demodulate dt w (j * angle dt w) (s.1 1 y) (s.2 1 y)

variable {dt w : ℝ} {L : List (ℝ × ℝ)} {N : ℕ} [NeZero N]

theorem readSite_eq (hw : OpenBand w) (ht : |dt * w / 2| < 1)
    (hL : ∀ z ∈ L, 0 < z.1 ∧ 0 < z.2)
    (r j : ℕ) (hl : j ≤ L.length + r) (hr : L.length + r + j < N) :
    readSite N dt w L r j =
      (run w (L ++ List.replicate r (1, 1)) (1, unitFlux w)).1 := by
  let u := ((1 : ℂ), unitFlux w)
  let W := L ++ List.replicate r (1, 1)
  let s := windowState N dt w L (realPair u) (imagPair u) j
  let y : Sites (box N) := fun _ => ⟨L.length + r, show L.length + r < N by omega⟩
  have hy : (fun _ : Fin 3 => (⟨(L.length + r) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N)) = y := by
    funext a
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by omega)
  have he := window_sample hL ht (realPair u) (imagPair u) r j hl hr
  have hz : (s.1 1 y, s.2 1 y) =
      (cos (j * angle dt w) * (run w W u).1.re + sin (j * angle dt w) * (run w W u).1.im,
       w / clockCos dt w *
        (sin (j * angle dt w) * (run w W u).1.re - cos (j * angle dt w) * (run w W u).1.im)) := by
    rw [show (run w W u).1.re = (march w W (realPair u)).1 from congrArg Prod.fst (run_real w W u),
      show (run w W u).1.im = (march w W (imagPair u)).1 from congrArg Prod.fst (run_imag w W u)]
    exact he
  unfold readSite
  dsimp only
  rw [hy]
  change demodulate _ _ _ (s.1 1 y) (s.2 1 y) = (run w W u).1
  rw [(Prod.mk.inj hz).1, (Prod.mk.inj hz).2, demodulate_eq hw.active ht]

/-- Rekonstrukcja strumienia z dwóch sąsiednich odczytów amplitudy.
Różnica amplitud daje strumień prawy, do wejściowego wracamy bilansem
komórki próżniowej. -/
def measuredPair (N : ℕ) [NeZero N] (dt w : ℝ) (L : List (ℝ × ℝ)) (r j : ℕ) : ℂ × ℂ :=
  let a := readSite N dt w L r j
  let b := readSite N dt w L (r + 1) j
  (a, b - a + (w : ℂ) ^ 2 * a)

theorem measuredPair_eq (hw : OpenBand w) (ht : |dt * w / 2| < 1)
    (hL : ∀ z ∈ L, 0 < z.1 ∧ 0 < z.2)
    (r j : ℕ) (hl : j ≤ L.length + r) (hr : L.length + r + 1 + j < N) :
    measuredPair N dt w L r j = run w (L ++ List.replicate r (1, 1)) (1, unitFlux w) := by
  have hrep : List.replicate (r + 1) ((1, 1) : ℝ × ℝ) =
      List.replicate r (1, 1) ++ [(1, 1)] := by
    simpa only [List.replicate_one] using List.replicate_add r 1 ((1, 1) : ℝ × ℝ)
  simp only [measuredPair, readSite_eq hw ht hL r j hl (by omega : L.length + r + j < N),
    readSite_eq hw ht hL (r + 1) j (by omega) (by omega : L.length + (r + 1) + j < N),
    hrep, ← List.append_assoc]
  rw [run_append w _ [(1, 1)]]
  generalize run w (L ++ List.replicate r (1, 1)) (1, unitFlux w) = u
  apply Prod.ext
  · rfl
  · simp [run, march, cell]

/-- Usunięcie znanej fazy próżni między stosem a czujnikiem.
Obie składowe wynikają z tego samego pomiaru 3D. -/
def measuredScatter (N : ℕ) [NeZero N] (dt w : ℝ) (L : List (ℝ × ℝ)) (r j : ℕ) : ℂ × ℂ :=
  let a := amplitudes w (measuredPair N dt w L r j)
  (a.1 / freeFactor w ^ r, a.2 / conj (freeFactor w ^ r))

theorem measuredScatter_eq (hw : OpenBand w) (ht : |dt * w / 2| < 1)
    (hL : ∀ z ∈ L, 0 < z.1 ∧ 0 < z.2)
    (r j : ℕ) (hl : j ≤ L.length + r) (hr : L.length + r + 1 + j < N) :
    measuredScatter N dt w L r j = scatter w L := by
  unfold measuredScatter
  rw [measuredPair_eq hw ht hL r j hl hr]
  let W := L ++ List.replicate r (1, 1)
  change ((scatter w W).1 / freeFactor w ^ r, (scatter w W).2 / conj (freeFactor w ^ r)) = _
  unfold W
  rw [scatter_append hw, scatter_vacuum hw]
  have hn := pow_ne_zero r hw.free_ne
  have hn' : conj (freeFactor w ^ r) ≠ 0 := by simpa using hn
  simp only [map_zero, mul_zero, add_zero, zero_add, mul_div_cancel_right₀ _ hn,
    mul_div_cancel_right₀ _ hn', Prod.mk.eta]

/-- Zgodność rekonstrukcji z jednoznacznym zagadnieniem brzegowym. -/
theorem measured_scattering_iff (hw : OpenBand w) (ht : |dt * w / 2| < 1)
    (hL : ∀ z ∈ L, 0 < z.1 ∧ 0 < z.2)
    (r j : ℕ) (hl : j ≤ L.length + r) (hr : L.length + r + 1 + j < N)
    (R T : ℂ) :
    let z := measuredScatter N dt w L r j
    run w L (ports w 1 R) = ports w T 0 ↔ R = -z.2 / conj z.1 ∧ T = (conj z.1)⁻¹ := by
  dsimp only
  rw [measuredScatter_eq hw ht hL r j hl hr]
  exact scattering_iff hw L R T

end SeedCore.V5.B5Shapiro
