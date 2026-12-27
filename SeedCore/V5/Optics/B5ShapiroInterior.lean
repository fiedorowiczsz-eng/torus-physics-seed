import SeedCore.V5.Optics.B5ShapiroTransfer
import SeedCore.V5.Optics.B5ShapiroSymbol

/-!
Skończony odcinek ośrodka na torusie. Profil uzyskany z macierzy przenoszenia
daje dokładne rozwiązanie kroku w całym obszarze, do którego jeszcze nie
dociera informacja o sklejeniu końców. Bez warunku na monodromię.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice

variable {N : ℕ} [NeZero N] {e p : Row N}

/-- Dwie rzeczywiste amplitudy harmoniczne dla tej samej częstości. -/
def signal (dt w φ : ℝ) (f g : Row N) : Row N × Row N :=
  (fun i => cos φ * f i + sin φ * g i,
   fun i => w / clockCos dt w * (sin φ * f i - cos φ * g i))

def sample (s : Row N × Row N) (i : Fin N) : ℝ × ℝ := (s.1 i, s.2 i)

private theorem time_rotation {dt w : ℝ} (ht : |dt * w / 2| < 1) (A R : ℝ) :
    let θ := angle dt w
    let α := w / clockCos dt w
    let E := α * R
    let H := A - dt / 2 * E
    let E' := E + dt * (w ^ 2 * H)
    H - dt / 2 * E' = cos θ * A - sin θ * R ∧
    E' = α * (cos θ * R + sin θ * A) := by
  let c := clockCos dt w
  have hc : c ≠ 0 := (clockCos_pos ht).ne'
  have hs : sin (angle dt w) = dt * w * c := by
    have hu := sin_two_mul (angle dt w / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), angle_dispersion ht.le] at hu
    unfold c clockCos
    rw [hu]
    ring
  have hc2 : c ^ 2 = 1 - (dt * w / 2) ^ 2 := by
    unfold c clockCos
    rw [cos_sq', angle_dispersion ht.le, mul_comm w dt]
  have hθ : cos (angle dt w) = 1 - dt ^ 2 * w ^ 2 / 2 := by
    have hu := cos_two_mul (angle dt w / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hu
    change cos (angle dt w) = 2 * c ^ 2 - 1 at hu
    rw [hu, hc2]
    ring
  have hsin : sin (angle dt w) = dt * (w / c) * (1 - (dt * w / 2) ^ 2) := by
    rw [hs, ← hc2]
    field_simp
  have hsc : w / c * sin (angle dt w) = dt * w ^ 2 := by
    rw [hs]
    field_simp
  dsimp only
  constructor
  · rw [hθ, hsin]
    unfold c
    ring
  · rw [mul_add (w / clockCos dt w), ← mul_assoc (w / clockCos dt w) (sin (angle dt w)), hsc, hθ]
    ring

theorem rowForce_linear (e p f g : Row N) (a b : ℝ) (i : Fin N) :
    rowForce e p (fun r => a * f r + b * g r) i =
      a * rowForce e p f i + b * rowForce e p g i := by
  unfold rowForce rowCurl
  ring

theorem signal_local {dt w : ℝ} (ht : |dt * w / 2| < 1) (φ : ℝ)
    (f g : Row N) (i : Fin N) (hf : rowForce e p f i = w ^ 2 * f i)
    (hg : rowForce e p g i = w ^ 2 * g i) :
    sample (rowStep dt e p (signal dt w φ f g)) i =
      sample (signal dt w (φ + angle dt w) f g) i := by
  let α := w / clockCos dt w
  let h := fun r => (signal dt w φ f g).1 r - dt / 2 * (signal dt w φ f g).2 r
  have hf' : rowForce e p h i = w ^ 2 * h i := by
    have hh : h = fun r => (cos φ - dt / 2 * (α * sin φ)) * f r +
        (sin φ + dt / 2 * (α * cos φ)) * g r := by
      funext r
      dsimp only [h, signal, α]
      ring
    rw [hh, rowForce_linear, hf, hg]
    ring
  obtain ⟨hA, hE⟩ := time_rotation ht (cos φ * f i + sin φ * g i)
    (sin φ * f i - cos φ * g i)
  unfold sample rowStep
  dsimp only
  rw [hf']
  apply Prod.ext
  · dsimp only [h, signal]
    rw [hA, cos_add, sin_add]
    ring
  · dsimp only [h, signal]
    rw [hE, cos_add, sin_add]
    ring

private theorem local_step_eq (dt : ℝ) (e p : Row N) (s r : Row N × Row N) (i : Fin N)
    (hm : sample s (i - 1) = sample r (i - 1)) (h : sample s i = sample r i)
    (hp : sample s (i + 1) = sample r (i + 1)) :
    sample (rowStep dt e p s) i = sample (rowStep dt e p r) i := by
  simp only [sample, Prod.mk.injEq] at hm h hp
  simp only [sample, rowStep, rowForce, rowCurl, hm.1, hm.2, h.1, h.2, hp.1, hp.2]

private theorem pred_val {i : Fin N} (h : 0 < i.val) : (i - 1).val = i.val - 1 :=
  Fin.val_sub_one_of_ne_zero (by intro hi; simp [hi] at h)

private theorem succ_val {i : Fin N} (h : i.val + 1 < N) : (i + 1).val = i.val + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt h]

theorem signal_interior {dt w : ℝ} (ht : |dt * w / 2| < 1) (φ : ℝ) (f g : Row N)
    (hf : ∀ i : Fin N, 0 < i.val → i.val + 1 < N → rowForce e p f i = w ^ 2 * f i)
    (hg : ∀ i : Fin N, 0 < i.val → i.val + 1 < N → rowForce e p g i = w ^ 2 * g i)
    (j : ℕ) (i : Fin N) (hl : j ≤ i.val) (hr : i.val + j < N) :
    sample ((rowStep dt e p)^[j] (signal dt w φ f g)) i =
      sample (signal dt w (φ + j * angle dt w) f g) i := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hi : 0 < i.val := by omega
    have hj : i.val + 1 < N := by omega
    have hm := pred_val hi
    have hp := succ_val hj
    rw [local_step_eq dt e p _ _ i (ih _ (by omega) (by omega))
      (ih i (by omega) (by omega)) (ih _ (by omega) (by omega)),
      signal_local ht _ f g i (hf i hi hj) (hg i hi hj)]
    push_cast
    ring_nf

/-- Profil z danych na lewym końcu, bez warunku sklejenia na prawym. -/
def traceRow (w : ℝ) (e p : Row N) (u : ℝ × ℝ) : Row N :=
  fun i => (march w (prefixWeights e p i.val) u).1

open scoped Fin.CommRing

theorem traceRow_eigen (he : ∀ i, e i ≠ 0) (hp : ∀ i, p i ≠ 0)
    (w : ℝ) (u : ℝ × ℝ) (i : Fin N) (hl : 0 < i.val) (hr : i.val + 1 < N) :
    rowForce e p (traceRow w e p u) i = w ^ 2 * traceRow w e p u i := by
  let v := fun r : Fin N => march w (prefixWeights e p r.val) u
  have hcell (r : Fin N) (h : r.val + 1 < N) : cell w (e r) (p r) (v r) = v (r + 1) := by
    dsimp only [v]
    rw [succ_val h, march_succ, Fin.cast_val_eq_self]
  have hin (r : Fin N) (h : 0 < r.val) : incoming p (traceRow w e p u) r = v r := by
    have ht := hcell (r - 1) (by rw [pred_val h]; omega)
    rw [sub_add_cancel] at ht
    apply Prod.ext
    · rfl
    · change ((v r).1 - (v (r - 1)).1) / p (r - 1) = (v r).2
      rw [← ht]
      simp only [cell, add_sub_cancel_left, mul_div_cancel_left₀ _ (hp _)]
  rw [row_eigen_cell_iff (he i) (hp i), hin i hl, hin (i + 1) (by rw [succ_val hr]; omega),
    hcell i hr]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d b : Fin 3}

/-- Dane z dowolnej pary wejściowych kwadratur. Wskazane ograniczenie
`j` jest dokładnie odległością od bliższego końca, w komórkach. -/
theorem yee_trace_interior {e p : Row (n d)} {ne : LinkArray n} {np : PlaqWeight n}
    (h : d ≠ b) (hs : Stratified d b e p ne np) (he : ∀ i, e i ≠ 0) (hp : ∀ i, p i ≠ 0)
    {dt w : ℝ} (ht : |dt * w / 2| < 1) (φ : ℝ) (u v : ℝ × ℝ) (j : ℕ)
    (x : Sites n) (hl : j ≤ (x d).val) (hr : (x d).val + j < n d) :
    let s := fun ψ => signal dt w ψ (traceRow w e p u) (traceRow w e p v)
    let r := (opticalYeeStep dt ne np)^[j] (liftState d b (s φ))
    (r.1 b x, r.2 b x) = sample (s (φ + j * angle dt w)) (x d) := by
  dsimp only
  rw [layer_iter h hs]
  simp only [liftState, liftField, ite_true]
  exact signal_interior ht φ _ _ (traceRow_eigen he hp w u) (traceRow_eigen he hp w v)
    j (x d) hl hr

end SeedCore.V5.B5Shapiro
