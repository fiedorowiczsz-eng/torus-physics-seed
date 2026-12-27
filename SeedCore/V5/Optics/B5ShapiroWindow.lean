import SeedCore.V5.Optics.B5ShapiroInterior

/-!
Osadzenie skończonej listy wag w torusie. Kolejne węzły po prawej są
próżniowe. Rozmiar okna można dostosować do czasu obserwacji.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice

open scoped Fin.CommRing

variable {N : ℕ}

def padded (L : List (ℝ × ℝ)) (i : Fin N) : ℝ × ℝ :=
  if hi : i.val < L.length then L[i.val] else (1, 1)

def paddedE (N : ℕ) (L : List (ℝ × ℝ)) : Row N := fun i => (padded L i).1
def paddedP (N : ℕ) (L : List (ℝ × ℝ)) : Row N := fun i => (padded L i).2

theorem padded_positive {L : List (ℝ × ℝ)} (hL : ∀ z ∈ L, 0 < z.1 ∧ 0 < z.2)
    (i : Fin N) : 0 < paddedE N L i ∧ 0 < paddedP N L i := by
  unfold paddedE paddedP padded
  split
  · exact hL _ (List.getElem_mem _)
  · exact ⟨zero_lt_one, zero_lt_one⟩

variable [NeZero N]

theorem prefix_padded (L : List (ℝ × ℝ)) (r : ℕ) (hn : L.length + r ≤ N) :
    prefixWeights (paddedE N L) (paddedP N L) (L.length + r) =
      L ++ List.replicate r (1, 1) := by
  apply List.ext_getElem
  · simp [prefixWeights]
  intro i hi _
  have hi' : i < L.length + r := by simpa [prefixWeights] using hi
  have hval : (i : Fin N).val = i := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  simp only [prefixWeights, List.getElem_map, List.getElem_range, paddedE, paddedP, Prod.mk.eta]
  by_cases h : i < L.length
  · rw [List.getElem_append_left h]
    simp [padded, hval, h]
  · rw [List.getElem_append_right (le_of_not_gt h), List.getElem_replicate]
    simp [padded, hval, h]

/-- Dane początkowe z dwóch rzeczywistych składowych wejściowych.
Oś 0, polaryzacja 1. Rozmiar `N` jest stały dla całej obserwacji. -/
abbrev box (N : ℕ) : Fin 3 → ℕ := fun _ => N

def windowState (N : ℕ) [NeZero N] (dt w : ℝ) (L : List (ℝ × ℝ)) (u v : ℝ × ℝ) (j : ℕ) :
    LinkArray (box N) × LinkArray (box N) :=
  let e := paddedE N L
  let p := paddedP N L
  let s := signal dt w 0 (traceRow w e p u) (traceRow w e p v)
  (opticalYeeStep dt (layerE 0 e) (layerP 0 p))^[j] (liftState 0 1 s)

theorem window_gauss (N : ℕ) [NeZero N] (dt w : ℝ) (L : List (ℝ × ℝ)) (u v : ℝ × ℝ) (j : ℕ) :
    let r := windowState N dt w L u v j
    let ne := layerE (n := box N) 0 (paddedE N L)
    opticalGauss ne r.1 = 0 ∧ opticalGauss ne r.2 = 0 := by
  have hs := stratified_layers (n := box N) (d := 0) (b := 1) (by decide)
    (paddedE N L) (paddedP N L)
  exact layer_iter_gauss (by decide) hs dt
    (signal dt w 0 (traceRow w _ _ u) (traceRow w _ _ v)) j

/-- Odczyt w miejscu odległym o `r` komórek próżniowych od wyjścia.
Obie składowe odczytujemy z jednego stanu po `j` krokach. -/
theorem window_sample {dt w : ℝ} {L : List (ℝ × ℝ)}
    (hL : ∀ z ∈ L, 0 < z.1 ∧ 0 < z.2) (ht : |dt * w / 2| < 1)
    (u v : ℝ × ℝ) (r j : ℕ) (hl : j ≤ L.length + r) (hr : L.length + r + j < N) :
    let y : Sites (box N) := fun _ => ⟨L.length + r, show L.length + r < N by omega⟩
    let s := windowState N dt w L u v j
    let W := L ++ List.replicate r (1, 1)
    let f := (march w W u).1
    let g := (march w W v).1
    let ψ := (j : ℝ) * angle dt w
    (s.1 1 y, s.2 1 y) =
      (cos ψ * f + sin ψ * g, w / clockCos dt w * (sin ψ * f - cos ψ * g)) := by
  intro y s W f g ψ
  have hs := stratified_layers (n := box N) (d := 0) (b := 1) (by decide)
    (paddedE N L) (paddedP N L)
  have he (i : Fin N) := (padded_positive hL i).1.ne'
  have hp (i : Fin N) := (padded_positive hL i).2.ne'
  have hx := yee_trace_interior (by decide) hs he hp ht 0 u v j y hl hr
  have hsite : (y 0).val = L.length + r := rfl
  refine hx.trans ?_
  simp only [sample, signal, traceRow, hsite, zero_add, prefix_padded L r (N := N) (by omega)]
  rfl

end SeedCore.V5.B5Shapiro
