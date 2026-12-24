import SeedCore.L0_RayActionAndPhaseSymmetry
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Fala 31A · L0 · Permutacje pola i ograniczenia dla kanałów

W 07.b zamieniamy indeksy pola. W 10.a badamy trzy lokalne stany w jednej
przestrzeni amplitud `SeedPair`. Używamy iloczynu `hermitian` sprzężonego
w pierwszym argumencie i kierunku Blocha `(X, Im C, Re C)` z L0.
W 10.c przestrzeń z zespolonym iloczynem skalarnym jest dowolna.
Wyniki nie wyznaczają statystyki cząstek, profili przestrzennych ani kątów PMNS.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L0_HilbertExchangeAndFlavorBounds

open SeedCore.L0_Seed
open SeedCore.L0_RayActionAndPhaseSymmetry (direction hermitian chordSq chord_interval
  chord_hermitian)

/-- 07.b (K07). Transpozycja indeksów o tych samych niezerowych wartościach zachowuje
całe pole i wyklucza jego negację. Faza fizycznej wymiany pozostaje otwarta. -/
theorem equal_swap {ι : Type*} [DecidableEq ι] (z : ι → SeedPair) (a b : ι)
    (h : z a = z b) (nz : z a ≠ 0) :
    z ∘ Equiv.swap a b = z ∧ z ∘ Equiv.swap a b ≠ -z := by
  have fixed : z ∘ Equiv.swap a b = z := by
    funext i
    rw [Function.comp_apply]
    by_cases ha : i = a
    · rw [ha, Equiv.swap_apply_left, h]
    by_cases hb : i = b
    · rw [hb, Equiv.swap_apply_right, h]
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  refine ⟨fixed, fun hneg => nz (neg_eq_self.mp ?_)⟩
  exact congrFun (hneg.symm.trans fixed) a

/-- 07.b (K07). Ta sama transpozycja zmienia znak klina Ω dla dowolnych wartości.
Na równych argumentach Ω znika, nawet gdy samo pole jest niezerowe. -/
theorem swap_wedge {ι : Type*} [DecidableEq ι] (z : ι → SeedPair) (a b : ι) :
    canonicalWedge ((z ∘ Equiv.swap a b) a) ((z ∘ Equiv.swap a b) b) =
      -canonicalWedge (z a) (z b) ∧
    (z a = z b → canonicalWedge (z a) (z b) = 0) := by
  rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact ⟨wedge_antisymm _ _, fun h => by rw [h, wedge_self_zero]⟩

namespace Channels

/-- 10.a (K10). Kwadrat modułu iloczynu hermitowskiego dwóch par amplitud SEED. -/
def overlap (u v : SeedPair) : ℝ := ‖hermitian u v‖ ^ 2

/-- 10.a. Tożsamość Lagrange'a dla dowolnych amplitud wynika z dwóch wyrażeń
na tę samą cięciwę w L0. -/
theorem lagrange (u v : SeedPair) :
    overlap u v + Complex.normSq (canonicalWedge u v) = normSq u * normSq v := by
  have h := chord_interval u v
  rw [chord_hermitian, scalarInterval] at h
  rw [overlap, Complex.normSq_eq_norm_sq]
  linear_combination -h / 4

/-- 10.a. Iloczyn skalarny kierunków Blocha w kolejności X, Im C, Re C
wraz z normami stanów wyznacza kwadrat modułu ich iloczynu hermitowskiego. -/
theorem overlap_bloch (u v : SeedPair) :
    2 * overlap u v = normSq u * normSq v +
      (blochX u * blochX v + (blochC u).im * (blochC v).im +
        (blochC u).re * (blochC v).re) := by
  have h := chord_hermitian u v
  have hu := bloch_radius_identity u
  have hv := bloch_radius_identity v
  simp only [chordSq, overlap, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im] at h hu hv ⊢
  linear_combination (h - hu - hv) / 2

/-- 10.a. Dla trzech stanów jednostkowych suma kwadratów modułów iloczynów
hermitowskich to 3/4 plus ćwierć kwadratu długości sumy kierunków Blocha. -/
theorem three_identity (u v w : SeedPair)
    (hu : normSq u = 1) (hv : normSq v = 1) (hw : normSq w = 1) :
    let s := direction u + direction v + direction w
    4 * (overlap u v + overlap u w + overlap v w) =
      3 + (s.1 ^ 2 + s.2.1 ^ 2 + s.2.2 ^ 2) := by
  have radius (x : SeedPair) (hx : normSq x = 1) :
      blochX x ^ 2 + (blochC x).im ^ 2 + (blochC x).re ^ 2 = 1 := by
    have h := bloch_radius_identity x
    rw [hx, Complex.sq_norm, Complex.normSq_apply] at h
    linear_combination h
  have huv := overlap_bloch u v
  have huw := overlap_bloch u w
  have hvw := overlap_bloch v w
  simp only [hu, hv, hw] at huv huw hvw
  simp only [direction, Prod.fst_add, Prod.snd_add]
  linear_combination 2 * (huv + huw + hvw) - radius u hu - radius v hv - radius w hw

/-- 10.a (K10). Wśród trzech stanów jednostkowych w ℂ² co najmniej jedna para spełnia
`|⟨u,v⟩|² ≥ 1/4`. Ograniczenie dotyczy jednej lokalnej pary amplitud,
nie wyklucza rozróżnienia trzech profili przestrzennych. -/
theorem three (u v w : SeedPair)
    (hu : normSq u = 1) (hv : normSq v = 1) (hw : normSq w = 1) :
    1 / 4 ≤ overlap u v ∨ 1 / 4 ≤ overlap u w ∨ 1 / 4 ≤ overlap v w := by
  have bound : 3 ≤ 4 * (overlap u v + overlap u w + overlap v w) := by
    rw [three_identity u v w hu hv hw]
    exact le_add_of_nonneg_right (by positivity)
  by_contra! h
  linarith only [bound, h.1, h.2.1, h.2.2]

/-- 10.a (K10). Trzy lokalne stany jednostkowe nie mogą być parami ortogonalne. -/
theorem no_three_orthogonal (u v w : SeedPair)
    (hu : normSq u = 1) (hv : normSq v = 1) (hw : normSq w = 1) :
    ¬ (hermitian u v = 0 ∧ hermitian u w = 0 ∧ hermitian v w = 0) := by
  rintro ⟨huv, huw, hvw⟩
  have h := three u v w hu hv hw
  norm_num [overlap, huv, huw, hvw] at h

/-- 10.a (K10). Ostry świadek to trójka `(1,0), (1/2,√3/2), (1/2,-√3/2)`.
Każdy stan ma normę jeden i dla każdej pary zachodzi `|⟨u,v⟩|² = 1/4`. -/
theorem three_sharp :
    ∃ u v w : SeedPair, normSq u = 1 ∧ normSq v = 1 ∧ normSq w = 1 ∧
      overlap u v = 1 / 4 ∧ overlap u w = 1 / 4 ∧ overlap v w = 1 / 4 := by
  let s : ℂ := ↑(Real.sqrt 3)
  have hs : s ^ 2 = 3 := by
    unfold s
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn : ‖s‖ ^ 2 = 3 := by rw [← norm_pow, hs, Complex.norm_ofNat]
  have hstar : star s = s := by simp [s]
  have hp : hermitian (1 / 2, s / 2) (1 / 2, -(s / 2)) = -(1 / 2) := by
    simp [hermitian, hstar]
    linear_combination -hs / 4
  refine ⟨(1, 0), (1 / 2, s / 2), (1 / 2, -(s / 2)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [normSq]
  · norm_num [normSq, norm_div, div_pow, hn]
  · norm_num [normSq, norm_div, div_pow, hn]
  · norm_num [overlap, hermitian, norm_div]
  · norm_num [overlap, hermitian, norm_div]
  · norm_num [overlap, hp, norm_div]

end Channels

section Symmetry

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- 10.c (K10). Jeśli funkcjonał `⟨e,·⟩` skaluje się przez a, to błąd równania
`T u = b • u` wynosi co najmniej `|a-b| |⟨e,u⟩|`. Nie zakładamy liniowości T. -/
theorem mixing_gap (e u : E) (T : E → E) (a b : ℂ) (hn : ‖e‖ = 1)
    (eig : ∀ x, ⟪e, T x⟫_ℂ = a * ⟪e, x⟫_ℂ) :
    ‖a - b‖ * ‖⟪e, u⟫_ℂ‖ ≤ ‖T u - b • u‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) e (T u - b • u)
  rw [inner_sub_right, eig, inner_smul_right, ← sub_mul, norm_mul, hn, one_mul] at h
  exact h

/-- 10.c (K10). Przy zachowaniu funkcjonału jednostkowego odchylenie od
antysymetrii μ–τ jest co najmniej równe `2 |Uₑ₃|` dla `Uₑ₃ = ⟨e,u⟩`.
To warunkowa granica błędu, bez wyprowadzenia wartości kąta mieszania. -/
theorem broken_symmetry (e u : E) (P : E → E) (hn : ‖e‖ = 1)
    (inv : ∀ x, ⟪e, P x⟫_ℂ = ⟪e, x⟫_ℂ) :
    2 * ‖⟪e, u⟫_ℂ‖ ≤ ‖P u + u‖ := by
  have h := mixing_gap e u P 1 (-1) hn (fun x => by rw [inv, one_mul])
  simpa only [sub_neg_eq_add, one_add_one_eq_two, Complex.norm_two, neg_smul, one_smul] using h

/-- 10.c (K10). Dokładna antysymetria stanu przy zachowaniu tego samego
funkcjonału wymusza `Uₑ₃ = 0`. -/
theorem symmetry_zero (e u : E) (P : E → E) (hn : ‖e‖ = 1)
    (inv : ∀ x, ⟪e, P x⟫_ℂ = ⟪e, x⟫_ℂ) (odd : P u = -u) :
    ⟪e, u⟫_ℂ = 0 := by
  have h := broken_symmetry e u P hn inv
  rw [odd, neg_add_cancel, norm_zero] at h
  exact norm_eq_zero.mp (le_antisymm (by linarith only [h]) (norm_nonneg _))

end Symmetry

/-! ## Audyt aksjomatów -/

#print axioms equal_swap
#print axioms swap_wedge
#print axioms Channels.overlap
#print axioms Channels.lagrange
#print axioms Channels.overlap_bloch
#print axioms Channels.three_identity
#print axioms Channels.three
#print axioms Channels.no_three_orthogonal
#print axioms Channels.three_sharp
#print axioms mixing_gap
#print axioms broken_symmetry
#print axioms symmetry_zero

end SeedCore.L0_HilbertExchangeAndFlavorBounds
