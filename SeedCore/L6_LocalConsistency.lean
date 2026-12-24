import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import SeedCore.L6_FourierSymbols
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Reszty Taylora dla różnic symetrycznych w rzeczywistej przestrzeni unormowanej

Wystarczają pochodne na odcinku symetrycznym. Porównanie normy z wielomianem
na [0,h] stosujemy najpierw do drugiej różnicy, a następnie do reszty
nieparzystej, której pochodna jest drugą różnicą pierwszej pochodnej.
Zachowujemy współczynniki 1 oraz 1/6, bez założenia zupełności przestrzeni.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LocalConsistency.Local

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f d d₂ d₃ : ℝ → E} {h M : ℝ}

/-- Iloraz centralny w zerze, z promieniem h. -/
def centered (h : ℝ) (f : ℝ → E) : E :=
  (2 * h)⁻¹ • (f h - f (-h))

/-- Jedna oś dodatniego operatora Wilsona po przeskalowaniu czasu. -/
def wilsonAxis (h : ℝ) (f : ℝ → E) : E :=
  h⁻¹ • ((2 : ℝ) • f 0 - f h - f (-h))

/-- Porównanie normy z funkcją skalarną przez ograniczenie normy pochodnej. -/
theorem norm_le_majorant {B B' : ℝ → ℝ} (hh : 0 ≤ h)
    (hf : ∀ t ∈ Icc 0 h, HasDerivAt f (d t) t)
    (hB : ∀ t, HasDerivAt B (B' t) t)
    (hz : ‖f 0‖ ≤ B 0) (hd : ∀ t ∈ Ico 0 h, ‖d t‖ ≤ B' t) :
    ‖f h‖ ≤ B h :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    hz hB hd (right_mem_Icc.mpr hh)

/-- Pochodna odbitej krzywej. -/
theorem hasDerivAt_reflect {x : ℝ} {v : E} (hf : HasDerivAt f v (-x)) :
    HasDerivAt (fun t => f (-t)) (-v) x := by
  simpa only [Function.comp_def, Pi.neg_apply, neg_smul, one_smul] using
    hf.scomp x (hasDerivAt_id' x).neg

/-- Oszacowanie symetrycznej reszty rzędu drugiego przez normę drugiej pochodnej. -/
theorem even_taylor_bound (hh : 0 ≤ h)
    (hf : ∀ t, |t| ≤ h → HasDerivAt f (d t) t)
    (hd : ∀ t, |t| ≤ h → HasDerivAt d (d₂ t) t)
    (hb : ∀ t, |t| ≤ h → ‖d₂ t‖ ≤ M) :
    ‖(2 : ℝ) • f 0 - f h - f (-h)‖ ≤ M * h^2 := by
  refine norm_le_majorant (f := fun t => (2 : ℝ) • f 0 - f t - f (-t))
    (d := fun t => -d t - -d (-t)) (B := fun t => M * t^2) (B' := fun t => M * (2*t))
    hh ?_ ?_ ?_ ?_
  · intro t ht
    have ht' : |t| ≤ h := (abs_of_nonneg ht.1).trans_le ht.2
    exact ((hf t ht').const_sub _).sub
      (hasDerivAt_reflect (hf (-t) (by rwa [abs_neg])))
  · intro t
    simpa using (((hasDerivAt_id' t).pow 2).const_mul M)
  · simp [two_smul]
  · intro t ht
    have hi : ∀ u ∈ Icc (-t) t, |u| ≤ h := fun u hu =>
      (abs_le.mpr hu).trans ht.2.le
    have hl := norm_image_sub_le_of_norm_deriv_le_segment' (f := d) (f' := d₂)
      (a := -t) (b := t) (C := M) (fun u hu => (hd u (hi u hu)).hasDerivWithinAt)
      (fun u hu => hb u (hi u (Ico_subset_Icc_self hu))) t
      (right_mem_Icc.mpr (neg_le_self ht.1))
    rw [show -d t - -d (-t) = -(d t - d (-t)) by abel, norm_neg]
    rwa [show 2*t = t - -t by ring]

/-- Oszacowanie nieparzystej reszty po odjęciu części liniowej. -/
theorem odd_taylor_bound (hh : 0 ≤ h)
    (hf : ∀ t, |t| ≤ h → HasDerivAt f (d t) t)
    (hd : ∀ t, |t| ≤ h → HasDerivAt d (d₂ t) t)
    (hd₂ : ∀ t, |t| ≤ h → HasDerivAt d₂ (d₃ t) t)
    (hb : ∀ t, |t| ≤ h → ‖d₃ t‖ ≤ M) :
    ‖f h - f (-h) - (2*h) • d 0‖ ≤ M * h^3 / 3 := by
  refine norm_le_majorant (f := fun t => f t - f (-t) - (2*t) • d 0)
    (d := fun t => d t - -d (-t) - (2 : ℝ) • d 0)
    (B := fun t => M * t^3 / 3) (B' := fun t => M * t^2) hh ?_ ?_ ?_ ?_
  · intro t ht
    have ht' : |t| ≤ h := (abs_of_nonneg ht.1).trans_le ht.2
    have hm : HasDerivAt (fun u : ℝ => 2*u) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul 2
    exact ((hf t ht').sub (hasDerivAt_reflect (hf (-t) (by rwa [abs_neg])))).sub
      (hm.smul_const (d 0))
  · intro t
    exact ((((hasDerivAt_id' t).pow 3).const_mul M).div_const 3).congr_deriv
      (by norm_num; ring)
  · simp
  · intro t ht
    rw [show d t - -d (-t) - (2 : ℝ) • d 0 =
      -((2 : ℝ) • d 0 - d t - d (-t)) by abel, norm_neg]
    exact even_taylor_bound ht.1 (fun u hu => hd u (hu.trans ht.2.le))
      (fun u hu => hd₂ u (hu.trans ht.2.le)) (fun u hu => hb u (hu.trans ht.2.le))

/-- Iloraz centralny ma błąd najwyżej M h² / 6 przy ograniczeniu trzeciej pochodnej. -/
theorem centered_error (hh : 0 < h) (hf : ContDiff ℝ 3 f)
    (hb : ∀ t, |t| ≤ h → ‖iteratedDeriv 3 f t‖ ≤ M) :
    ‖centered h f - deriv f 0‖ ≤ M * h^2 / 6 := by
  have hd : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hd₂ : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp hd).2.2
  have hr := odd_taylor_bound (f := f) (d := deriv f) (d₂ := deriv (deriv f))
    (d₃ := deriv (deriv (deriv f))) hh.le
    (fun t _ => (hf.differentiable (by norm_num) t).hasDerivAt)
    (fun t _ => (hd.differentiable (by norm_num) t).hasDerivAt)
    (fun t _ => (hd₂.differentiable (by norm_num) t).hasDerivAt)
    (M := M) (by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hb)
  have hp : 0 < 2 * h := by positivity
  rw [centered, ← inv_smul_smul₀ hp.ne' (deriv f 0), ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
  exact hr.trans_eq (by ring)

/-- Człon Wilsona podzielony przez h jest ograniczony przez M h już dla C². -/
theorem wilsonAxis_bound (hh : 0 < h) (hf : ContDiff ℝ 2 f)
    (hb : ∀ t, |t| ≤ h → ‖iteratedDeriv 2 f t‖ ≤ M) :
    ‖wilsonAxis h f‖ ≤ M * h := by
  have hd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hr := even_taylor_bound (f := f) (d := deriv f) (d₂ := deriv (deriv f)) hh.le
    (fun t _ => (hf.differentiable (by norm_num) t).hasDerivAt)
    (fun t _ => (hd.differentiable (by norm_num) t).hasDerivAt)
    (M := M) (by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hb)
  rw [wilsonAxis, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), inv_mul_le_iff₀ hh]
  exact hr.trans_eq (by ring)

/-- Przy tylko dwóch pochodnych kontrolujemy przyrosty f' w obie strony.
Po scałkowaniu nierówności otrzymujemy błąd centralny co najwyżej M h / 2. -/
theorem centered_error_C2 (hh : 0 < h) (hf : ContDiff ℝ 2 f)
    (hb : ∀ t, |t| ≤ h → ‖iteratedDeriv 2 f t‖ ≤ M) :
    ‖centered h f - deriv f 0‖ ≤ M * h / 2 := by
  have hd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hL (t : ℝ) (ht : |t| ≤ h) : ‖deriv f t - deriv f 0‖ ≤ M * |t| := by
    have hu : ∀ s ∈ Icc (-h) h, ‖deriv (deriv f) s‖ ≤ M := by
      intro s hs
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hb s (abs_le.mpr hs)
    have hl := (convex_Icc (-h) h).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hd.differentiable one_ne_zero z) hu
      (show (0 : ℝ) ∈ Icc (-h) h from ⟨neg_nonpos.mpr hh.le,hh.le⟩) (abs_le.mp ht)
    simpa only [sub_zero, Real.norm_eq_abs] using hl
  have hr : ‖f h - f (-h) - (2*h) • deriv f 0‖ ≤ M * h^2 := by
    refine norm_le_majorant (f := fun t => f t - f (-t) - (2*t) • deriv f 0)
      (d := fun t => deriv f t - -deriv f (-t) - (2 : ℝ) • deriv f 0)
      (B := fun t => M * t^2) (B' := fun t => M * (2*t)) hh.le ?_ ?_ ?_ ?_
    · intro t _
      have hm : HasDerivAt (fun u : ℝ => 2*u) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul 2
      have hD := hf.differentiable two_ne_zero
      exact ((hD t).hasDerivAt.sub (hasDerivAt_reflect (hD (-t)).hasDerivAt)).sub
        (hm.smul_const (deriv f 0))
    · intro t
      simpa using (((hasDerivAt_id' t).pow 2).const_mul M)
    · simp
    · intro t ht
      have hp : |t| ≤ h := (abs_of_nonneg ht.1).trans_le ht.2.le
      rw [show deriv f t - -deriv f (-t) - (2 : ℝ) • deriv f 0 =
        (deriv f t - deriv f 0) + (deriv f (-t) - deriv f 0) by rw [two_smul]; abel]
      refine ((norm_add_le _ _).trans (add_le_add (hL t hp)
        (hL (-t) (by rwa [abs_neg])))).trans_eq ?_
      rw [abs_neg, abs_of_nonneg ht.1]
      ring
  have hp : 0 < 2 * h := by positivity
  rw [centered, ← inv_smul_smul₀ hp.ne' (deriv f 0), ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
  exact hr.trans_eq (by ring)

end SeedCore.L6_LocalConsistency.Local
end

/-! ## Przesunięcia, okresowość i wspólne ograniczenia pochodnych na torusie

Identyfikacja przesunięcia węzła z przesunięciem argumentu pola jest ważna
również na szwie torusa i dla N = 0. Dla gładkiej rodziny krzywych osiowych
jednostajne ograniczenie normy pochodnej wynika ze zwartości komórki podstawowej
razy przedział [-1,1]. Nie zakładamy żadnego rozwinięcia w szereg Fouriera.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LocalConsistency.Local

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier (mid)
open Set Filter Topology

/-- Przesunięcie we współrzędnych nakrywających torus, o dowolny rzeczywisty krok. -/
def shift (y : Y) (a : Fin 3) (t : ℝ) : Y := Function.update y a (y a + t)

/-- Okres jeden w każdej zmiennej, dokładnie w konwencji bramki L6. -/
def TorusPeriodic {E : Type*} (f : Y → E) : Prop := ∀ y a, f (shift y a 1) = f y

/-- Przesunięcie zerowe. -/
theorem shift_zero (y : Y) (a : Fin 3) : shift y a 0 = y := by
  simp [shift]

/-- Przesunięcia wzdłuż tej samej osi dodają się. -/
theorem shift_add (y : Y) (a : Fin 3) (s t : ℝ) :
    shift (shift y a s) a t = shift y a (s + t) := by
  simp [shift, add_assoc]

/-- Przesunięcia komutują także przy zbieżnych osiach. -/
theorem shift_comm (y : Y) (a b : Fin 3) (s t : ℝ) :
    shift (shift y a s) b t = shift (shift y b t) a s := by
  by_cases hab : a = b
  · subst b
    rw [shift_add, shift_add, add_comm s]
  · simp only [shift, Function.update_of_ne hab, Function.update_of_ne (Ne.symm hab)]
    exact Function.update_comm hab _ _ _

/-- Środek łącza z konwencji wspólnej. -/
theorem mid_eq_shift (N : ℕ) (a : Fin 3) (y : Y) :
    mid N a y = shift y a (meshH N / 2) := rfl

/-- W każdej siatce długość łącza jest co najwyżej jednostkowa. -/
theorem mesh_le_one (N : ℕ) : meshH N ≤ 1 := by
  unfold meshH
  rw [div_le_iff₀ (by positivity : 0 < (N : ℝ) + 1), one_mul]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

section Periodic
variable {E : Type*} {f : Y → E}

/-- Okresowość jest zachowana przez dowolną stałą translację osiową. -/
theorem TorusPeriodic.shifted (hf : TorusPeriodic f) (b : Fin 3) (t : ℝ) :
    TorusPeriodic (fun y => f (shift y b t)) := by
  intro y a
  change f (shift (shift y a 1) b t) = _
  rw [shift_comm]
  exact hf _ _

/-- Można zredukować jedną współrzędną do części ułamkowej. -/
theorem TorusPeriodic.fract_axis (hf : TorusPeriodic f) (y : Y) (a : Fin 3) :
    f (Function.update y a (Int.fract (y a))) = f y := by
  have hp : Function.Periodic (fun t => f (Function.update y a t)) 1 := by
    intro t
    simpa only [shift, Function.update_self, Function.update_idem] using hf (Function.update y a t) a
  simpa only [mul_one, Int.self_sub_floor, Function.update_eq_self] using
    hp.sub_int_mul_eq (x := y a) ⌊y a⌋

/-- Redukcja dowolnego punktu do komórki [0,1)³. -/
theorem TorusPeriodic.fract (hf : TorusPeriodic f) (y : Y) :
    f (fun a => Int.fract (y a)) = f y := by
  let y₀ := Function.update y 0 (Int.fract (y 0))
  let y₁ := Function.update y₀ 1 (Int.fract (y₀ 1))
  have he : (fun a => Int.fract (y a)) = Function.update y₁ 2 (Int.fract (y₁ 2)) := by
    funext a
    fin_cases a <;> simp [y₁, y₀, Function.update]
  rw [he, hf.fract_axis y₁ 2]
  exact (hf.fract_axis y₀ 1).trans (hf.fract_axis y 0)

/-- Zawinięcie kroku naprzód nie zmienia wartości okresowego pola. -/
theorem TorusPeriodic.after_eq (hf : TorusPeriodic f) (N : ℕ) (a : Fin 3) (x : X N) :
    f (physCoord N (after a x)) = f (shift (physCoord N x) a (meshH N)) := by
  let i : Fin (N+1) := x a
  have he : physCoord N (after a x) =
      Function.update (physCoord N x) a (((i + 1).val : ℝ) * meshH N) := by
    funext b
    by_cases h : b = a
    · subst b
      simp only [physCoord, after, Function.update_self]
      rfl
    · simp [physCoord, after, Function.update_of_ne h]
  rw [he, Fin.val_add_one]
  split_ifs with h
  · have hy : physCoord N x a + meshH N = 1 := by
      change (i.val : ℝ) * meshH N + meshH N = 1
      rw [h, Fin.val_last]
      unfold meshH
      field_simp
    let z := Function.update (physCoord N x) a (0 : ℝ)
    have hz : shift (physCoord N x) a (meshH N) = shift z a 1 := by
      simp [shift, hy, z]
    rw [hz, hf z a, Nat.cast_zero, zero_mul]
  · have hy : physCoord N x a = (i.val : ℝ) * meshH N := rfl
    simp [shift, hy, add_mul]

/-- Krok wstecz jako odwrotność kroku naprzód, także na szwie. -/
theorem TorusPeriodic.before_eq (hf : TorusPeriodic f) (N : ℕ) (a : Fin 3) (x : X N) :
    f (physCoord N (before a x)) = f (shift (physCoord N x) a (-meshH N)) := by
  have h := (hf.shifted a (-meshH N)).after_eq N a (before a x)
  simpa only [after_before, shift_add, add_neg_cancel, shift_zero] using h.symm

end Periodic

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Krzywa osiowa pola ze środkiem w punkcie y. -/
def line (f : Y → E) (a : Fin 3) (y : Y) (t : ℝ) := f (shift y a t)

/-- Pochodna cząstkowa zdefiniowana przez zwykłą pochodną rzeczywistą. -/
def partialD (f : Y → E) (a : Fin 3) (y : Y) : E := deriv (line f a y) 0

/-- Łączna gładkość przesunięcia osiowego. -/
theorem contDiff_shift (a : Fin 3) (k : ℕ) :
    ContDiff ℝ k (fun p : Y × ℝ => shift p.1 a p.2) := by
  apply contDiff_pi.mpr
  intro b
  by_cases h : b = a
  · subst b
    simp only [shift, Function.update_self]
    fun_prop
  · simp only [shift, Function.update_of_ne h]
    fun_prop

/-- Gładkość osiowej krzywej pola. -/
theorem contDiff_line {f : Y → E} {k : ℕ} (hf : ContDiff ℝ k f) (a : Fin 3) (y : Y) :
    ContDiff ℝ k (line f a y) :=
  hf.comp ((contDiff_shift a k).comp (contDiff_const.prodMk contDiff_id))

/-- Pochodna względem parametru rzeczywistego zachowuje łączną gładkość niższego rzędu. -/
theorem contDiff_slice_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ → E} {n : ℕ}
    (hF : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry F)) :
    ContDiff ℝ n (Function.uncurry (fun y => deriv (F y))) := by
  let g : (V × ℝ) → ℝ → E := fun p t => F p.1 t
  have hg : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry g) :=
    hF.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  exact (hg.fderiv contDiff_snd (by simp)).clm_apply contDiff_const

/-- Ciągłość najwyższej pochodnej po parametrze, łącznie z punktem bazowym. -/
theorem continuous_slice_iteratedDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ → E} (k : ℕ)
    (hF : ContDiff ℝ k (Function.uncurry F)) :
    Continuous (Function.uncurry (fun y => iteratedDeriv k (F y))) := by
  induction k generalizing F with
  | zero => simpa only [iteratedDeriv_zero] using hF.continuous
  | succ k ih =>
    simp only [iteratedDeriv_succ']
    exact ih (contDiff_slice_deriv hF)

/-- Wspólne ograniczenie k-tej pochodnej krzywych dla kroków z przedziału [-1,1]. -/
def FamilyBound {ι : Type*} (k : ℕ) (M : ℝ) (F : ι → Y → ℝ → E) : Prop :=
  ∀ i y t, |t| ≤ 1 → ‖iteratedDeriv k (F i y) t‖ ≤ M

/-- Wspólna stała dla skończenie wielu okresowych rodzin krzywych klasy Cᵏ.
Wniosek obowiązuje we wszystkich punktach nakrycia, niezależnie od N. -/
theorem exists_family_bound {ι : Type*} [Finite ι] (k : ℕ) (F : ι → Y → ℝ → E)
    (hf : ∀ i, ContDiff ℝ k (Function.uncurry (F i)))
    (hp : ∀ i, TorusPeriodic (F i)) :
    ∃ M : ℝ, 0 ≤ M ∧ FamilyBound k M F := by
  have hc : IsCompact (Icc (0 : Y) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  choose C hC using fun i => hc.exists_bound_of_continuousOn
    (continuous_slice_iteratedDeriv k (hf i)).continuousOn
  obtain ⟨B,hB⟩ := Finite.bddAbove_range C
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro i y t ht
  let z : Y := fun a => Int.fract (y a)
  have hz : z ∈ Icc (0 : Y) 1 :=
    ⟨fun a => Int.fract_nonneg _, fun a => (Int.fract_lt_one _).le⟩
  have ha := hC i (z,t) ⟨hz, abs_le.mp ht⟩
  change ‖iteratedDeriv k (F i z) t‖ ≤ C i at ha
  have hzy : F i z = F i y := (hp i).fract y
  rw [hzy] at ha
  exact ha.trans ((hB (mem_range_self i)).trans (le_max_right _ _))

omit [NormedSpace ℝ E] in
/-- Oszacowanie sumy z trzech kierunków w normie przestrzeni docelowej. -/
theorem norm_sum_three_le {g : Fin 3 → E} {M : ℝ} (hg : ∀ a, ‖g a‖ ≤ M) :
    ‖∑ a, g a‖ ≤ 3 * M := by
  simpa using norm_sum_le_of_le (f := g) (n := fun _ => M) Finset.univ (fun a _ => hg a)

end Smooth

/-- Ustalenie punktu bazowego w dowolnej rodzinie krzywych. -/
theorem contDiff_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Y → ℝ → E} {k : ℕ} (hF : ContDiff ℝ k (Function.uncurry F)) (y : Y) :
    ContDiff ℝ k (F y) :=
  hF.comp (show ContDiff ℝ k (fun s : ℝ => (y,s)) from contDiff_const.prodMk contDiff_id)

/-! ## Pochodne osiowe i przesunięcia w nakryciu -/

/-- Wektor jednostkowy w kierunku współrzędnej a. -/
def axis (a : Fin 3) : Y := fun b => if b = a then 1 else 0

/-- Prędkość przesunięcia w nakryciu jest stała. -/
theorem hasDerivAt_shift (y : Y) (a : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => shift y a s) (axis a) t := by
  apply hasDerivAt_pi.mpr
  intro b
  by_cases h : b = a
  · subst b
    simpa [shift, axis] using (hasDerivAt_id' t).const_add (y a)
  · simpa [shift, axis, h] using hasDerivAt_const t (y b)

section Partial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Y → E}

/-- Identyfikacja ∂ₐ z pochodną Frécheta na odpowiednim wektorze. -/
theorem partialD_eq_fderiv (hc : Differentiable ℝ f) (a : Fin 3) (y : Y) :
    partialD f a y = fderiv ℝ f y (axis a) := by
  have he := ((hc (shift y a 0)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_shift y a 0)).deriv
  rw [shift_zero] at he
  exact he

/-- Wzór na pochodną dowolnego ograniczenia do osi, także poza środkiem. -/
theorem hasDerivAt_line (hc : Differentiable ℝ f) (a : Fin 3) (y : Y) (t : ℝ) :
    HasDerivAt (line f a y) (partialD f a (shift y a t)) t := by
  rw [partialD_eq_fderiv hc]
  exact (hc _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_shift y a t)

/-- Każde różniczkowanie osiowe zmniejsza potrzebną klasę gładkości o jeden. -/
theorem contDiff_partialD {k : ℕ} (hc : ContDiff ℝ (k + 1 : ℕ) f) (a : Fin 3) :
    ContDiff ℝ k (partialD f a) := by
  have he : partialD f a = fun y => fderiv ℝ f y (axis a) :=
    funext (partialD_eq_fderiv (hc.differentiable (by simp)) a)
  rw [he]
  exact (hc.fderiv_right (m := k) (by simp)).clm_apply contDiff_const

/-- Pochodna cząstkowa odziedziczy okresowość przez równość całych krzywych. -/
theorem periodic_partialD (hp : TorusPeriodic f) (a : Fin 3) :
    TorusPeriodic (partialD f a) := by
  intro y b
  have he : line f a (shift y b 1) = line f a y :=
    funext fun t => hp.shifted a t y b
  rw [partialD, partialD, he]

end Partial

/-! ## Próbki i rzędy zbieżności -/

/-- Rzeczywista 1-forma w przestrzennych współrzędnych nakrycia. -/
abbrev OneForm := Fin 3 → Y → ℝ

/-- Próbki samych wartości w środkach łączy wychodzących. -/
def linkSamples (N : ℕ) (A : OneForm) : LinkArray (uniformDims N) :=
  fun a x => A a (mid N a (physCoord N x))

/-- Próbki ze współczynnikiem skali w, np. h dla A lub h² dla E. -/
def weightedLinks (N : ℕ) (w : ℝ) (A : OneForm) : LinkArray (uniformDims N) :=
  fun a x => w * linkSamples N A a x

open Asymptotics

/-- Jednoczesny zapis rzędu i granicy rzeczywistego ciągu błędów. -/
def MeshRate (k : ℕ) (u : ℕ → ℝ) : Prop :=
  (u =O[atTop] (fun N => meshH N ^ k)) ∧ Tendsto u atTop (𝓝 0)

/-- Każde oszacowanie globalne przez dodatnią potęgę h daje zbieżność ciągu. -/
theorem meshRate_of_bound {u : ℕ → ℝ} {C : ℝ} {k : ℕ} (hk : k ≠ 0)
    (hu : ∀ N, 0 ≤ u N) (hb : ∀ N, u N ≤ C * meshH N ^ k) : MeshRate k u := by
  have he : u =O[atTop] (fun N => meshH N ^ k) := by
    refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun N => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hu N),
      abs_of_nonneg (pow_nonneg (hpos N).le k)]
    exact hb N
  have hh : Tendsto meshH atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨he, he.trans_tendsto (by simpa only [zero_pow hk] using hh.pow k)⟩

end SeedCore.L6_LocalConsistency.Local
end

/-! ## Oszacowania dla faktycznych operatorów L4

Czas kratowy jest czasem fizycznym podzielonym przez h, masa kratowa wynosi hm.
Stosujemy standardową normę maksimum na produktach i funkcjach o skończonej
dziedzinie. Macierze Pauliego są w tej normie izometriami. Nie ograniczamy
znaku ani wartości m, r i q. Stałe M₂, M₃ dotyczą transportowanych krzywych.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LocalConsistency.Local

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier (mid)
open Set Filter Topology

/-! ## Symetryczny transport dla dowolnego ładunku

Kąt łącza to q h Aₐ(y+h eₐ/2). Do węzła y transportujemy sąsiada dodatniego
przez sprzężenie fazy i ujemnego przez fazę łącza wychodzącego z y−h eₐ.
Obie wartości pochodzą z jednej krzywej. Jej pochodna w zerze równa się
∂ₐψ − i q Aₐ ψ. Ten dobór kąta to kwadratura punktu środkowego.
-/

section Transport

/-- Wartości pary Weyla w węzłach, bez skali amplitudy. -/
def pairSamples (N : ℕ) (ψ : Y → SeedPair) (x : X N) : SeedPair := ψ (physCoord N x)

/-- Potencjał łącza w skali kratowej. -/
def gaugeSamples (N : ℕ) (A : OneForm) : LinkArray (uniformDims N) :=
  weightedLinks N (meshH N) A

/-- Próbka z przemieszczeniem s, sprowadzona do punktu bazowego. -/
def transported (q : ℝ) (A : OneForm) (ψ : Y → SeedPair) (a : Fin 3)
    (y : Y) (s : ℝ) : SeedPair :=
  fourierPhase (-(q * (s * A a (shift y a (s/2))))) • ψ (shift y a s)

/-- Pochodna kowariantna z orientacją narzuconą przez gridLink i covDiff. -/
def covD (q : ℝ) (A : OneForm) (ψ : Y → SeedPair) (a : Fin 3) (y : Y) : SeedPair :=
  partialD ψ a y - (((q * A a y : ℝ) : ℂ) * Complex.I) • ψ y

/-- Ograniczenie prawdziwej pochodnej po przemieszczeniu, przed dyskretyzacją. -/
def WeylBound (k : ℕ) (M q : ℝ) (A : OneForm) (ψ : Y → SeedPair) : Prop :=
  FamilyBound k M (transported q A ψ)

variable {A : OneForm} {ψ : Y → SeedPair} {M q : ℝ}

/-- Przy zerowym ładunku krzywa jest zwykłym obcięciem pola do osi. -/
theorem transported_free (A : OneForm) (ψ : Y → SeedPair) :
    transported 0 A ψ = line ψ := by
  funext a y s
  simp [transported, line, fourierPhase]

/-- W punkcie bazowym faza ma wartość jeden. -/
theorem transported_origin (q : ℝ) (A : OneForm) (ψ : Y → SeedPair)
    (a : Fin 3) (y : Y) : transported q A ψ a y 0 = ψ y := by
  simp [transported, fourierPhase, shift_zero]

/-- Łączna regularność krzywej transportowanej położenia i kroku. -/
theorem contDiff_transported {k : ℕ} (q : ℝ) (hA : ∀ a, ContDiff ℝ k (A a))
    (hψ : ContDiff ℝ k ψ) (a : Fin 3) :
    ContDiff ℝ k (Function.uncurry (transported q A ψ a)) := by
  have hm : ContDiff ℝ k (fun p : Y × ℝ => shift p.1 a (p.2/2)) :=
    (contDiff_shift a k).comp (contDiff_fst.prodMk (contDiff_snd.div_const 2))
  have hg : ContDiff ℝ k (fun p : Y × ℝ => -(q * (p.2 * A a (shift p.1 a (p.2/2))))) :=
    (contDiff_const.mul (contDiff_snd.mul ((hA a).comp hm))).neg
  have hs : ContDiff ℝ k (fun p : Y × ℝ =>
      ((-(q * (p.2 * A a (shift p.1 a (p.2/2)))) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hg
  exact (hs.mul (contDiff_const (c := Complex.I))).cexp.smul
    (hψ.comp (contDiff_shift a k))

/-- Okresowość dotyczy punktu bazowego, krok s jest niezależnym parametrem. -/
theorem periodic_transported (q : ℝ) (hA : ∀ a, TorusPeriodic (A a))
    (hψ : TorusPeriodic ψ) (a : Fin 3) :
    TorusPeriodic (transported q A ψ a) := by
  intro y b
  funext s
  unfold transported
  rw [shift_comm y b a, shift_comm y b a, hA a, hψ]

/-- Stałą pochodnej krzywej wynosimy przed wszystkie węzły i gęstości siatki. -/
theorem exists_weyl_bound {k : ℕ} (q : ℝ) (hAp : ∀ a, TorusPeriodic (A a))
    (hAc : ∀ a, ContDiff ℝ k (A a)) (hψp : TorusPeriodic ψ) (hψc : ContDiff ℝ k ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ WeylBound k B q A ψ :=
  exists_family_bound k (transported q A ψ) (contDiff_transported q hAc hψc)
    (periodic_transported q hAp hψp)

/-- Reguła iloczynu dla krzywej pomnożonej przez fazę zależną od kroku. -/
theorem hasDerivAt_phase_curve {f : ℝ → SeedPair} {g : ℝ → ℝ} {v : SeedPair} {u : ℝ}
    (q : ℝ) (hf : HasDerivAt f v 0) (hg : HasDerivAt g u 0) :
    HasDerivAt (fun s => fourierPhase (-(q * (s * g s))) • f s)
      (v - (((q * g 0 : ℝ) : ℂ) * Complex.I) • f 0) 0 := by
  have he := (((((hasDerivAt_id' (0 : ℝ)).mul hg).const_mul q).neg.ofReal_comp).mul_const
    Complex.I).cexp
  refine (he.smul hf).congr_deriv ?_
  simp [neg_mul, sub_eq_add_neg]

/-- Gładkość krzywej dla ustalonego punktu bazowego. -/
theorem contDiff_transport_at {k : ℕ} (q : ℝ) (hA : ∀ a, ContDiff ℝ k (A a))
    (hψ : ContDiff ℝ k ψ) (a : Fin 3) (y : Y) :
    ContDiff ℝ k (transported q A ψ a y) := by
  exact contDiff_slice (contDiff_transported q hA hψ a) y

/-- W zerze różniczkowanie fazy daje dokładnie składnik potencjału z czynnikiem −i q. -/
theorem hasDerivAt_transported (q : ℝ) (hA : ∀ a, ContDiff ℝ 1 (A a))
    (hψ : ContDiff ℝ 1 ψ) (a : Fin 3) (y : Y) :
    HasDerivAt (transported q A ψ a y) (covD q A ψ a y) 0 := by
  have hL : ContDiff ℝ 1 (line (A a) a y) := contDiff_line (k := 1) (hA a) a y
  have hv : ContDiff ℝ 1 (line ψ a y) := contDiff_line (k := 1) hψ a y
  have hg : ContDiff ℝ 1 (fun t : ℝ => line (A a) a y (t/2)) :=
    hL.comp (contDiff_id.div_const 2)
  have he := hasDerivAt_phase_curve q ((hv.differentiable one_ne_zero 0).hasDerivAt)
    ((hg.differentiable one_ne_zero 0).hasDerivAt)
  refine he.congr_deriv ?_
  simp only [covD, partialD, line, zero_div, shift_zero]

/-- Do dodatniego sąsiada stosujemy sprzężoną fazę łącza wychodzącego. -/
theorem forward_transport (q : ℝ) (A : OneForm) (hψ : TorusPeriodic ψ)
    (N : ℕ) (a : Fin 3) (x : X N) :
    star (gridLink q (gaugeSamples N A) a x) • pairSamples N ψ (after a x) =
      transported q A ψ a (physCoord N x) (meshH N) := by
  rw [pairSamples, hψ.after_eq, transported, phase_neg]
  rfl

/-- Powrót z ujemnego sąsiada bierze fazę z poprawnego środka łącza. -/
theorem backward_transport (q : ℝ) (hA : ∀ a, TorusPeriodic (A a)) (hψ : TorusPeriodic ψ)
    (N : ℕ) (a : Fin 3) (x : X N) :
    gridLink q (gaugeSamples N A) a (before a x) • pairSamples N ψ (before a x) =
      transported q A ψ a (physCoord N x) (-meshH N) := by
  have hm := ((hA a).shifted a (meshH N / 2)).before_eq N a x
  simp only [shift_add, show -meshH N + meshH N / 2 = -meshH N / 2 by ring] at hm
  simp only [gridLink, gaugeSamples, weightedLinks, linkSamples, mid_eq_shift, hm, pairSamples,
    hψ.before_eq, transported, neg_mul, mul_neg, neg_neg]

/-- Identyfikacja centralnej różnicy kowariantnej z dokładnymi współczynnikami L4. -/
theorem covDiff_scaled (q : ℝ) (hA : ∀ a, TorusPeriodic (A a)) (hψ : TorusPeriodic ψ)
    (N : ℕ) (a : Fin 3) (x : X N) :
    (meshH N)⁻¹ • covDiff q (gaugeSamples N A) a (pairSamples N ψ) x =
      centered (meshH N) (transported q A ψ a (physCoord N x)) := by
  rw [covDiff, forward_transport q A hψ, backward_transport q hA hψ, centered]
  have hc : ∀ v : SeedPair, (2 : ℂ)⁻¹ • v = (2 : ℝ)⁻¹ • v := by
    intro v
    simpa using Complex.coe_smul ((2 : ℝ)⁻¹) v
  rw [hc, smul_smul, mul_inv_rev]

/-- Dodatni laplasjan Wilsona jest sumą symetrycznych reszt, już po podzieleniu przez h. -/
theorem wilsonLap_scaled (q : ℝ) (hA : ∀ a, TorusPeriodic (A a)) (hψ : TorusPeriodic ψ)
    (N : ℕ) (x : X N) :
    (meshH N)⁻¹ • wilsonLap q (gaugeSamples N A) (pairSamples N ψ) x =
      ∑ a, wilsonAxis (meshH N) (transported q A ψ a (physCoord N x)) := by
  rw [wilsonLap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [forward_transport q A hψ, backward_transport q hA hψ, wilsonAxis, transported_origin]
  simp only [two_smul, pairSamples]

/-- Nierówność drugiego rzędu dla pojedynczej różnicy kowariantnej. -/
theorem covDiff_error (hAp : ∀ a, TorusPeriodic (A a)) (hAc : ∀ a, ContDiff ℝ 3 (A a))
    (hψp : TorusPeriodic ψ) (hψc : ContDiff ℝ 3 ψ) (hb : WeylBound 3 M q A ψ)
    (N : ℕ) (a : Fin 3) (x : X N) :
    ‖(meshH N)⁻¹ • covDiff q (gaugeSamples N A) a (pairSamples N ψ) x -
      covD q A ψ a (physCoord N x)‖ ≤ M * (meshH N)^2 / 6 := by
  have hd := hasDerivAt_transported q (A := A) (fun b => (hAc b).of_le (by norm_num))
    (hψc.of_le (by norm_num)) a (physCoord N x)
  rw [covDiff_scaled q hAp hψp, ← hd.deriv]
  refine centered_error (hpos N) ?_ (fun t ht => hb a _ t (ht.trans (mesh_le_one N)))
  exact contDiff_transport_at (k := 3) q hAc hψc a (physCoord N x)

/-- Sam laplasjan podzielony przez h zanika jednostajnie jak h dla pól C². -/
theorem wilsonLap_bound (hAp : ∀ a, TorusPeriodic (A a)) (hAc : ∀ a, ContDiff ℝ 2 (A a))
    (hψp : TorusPeriodic ψ) (hψc : ContDiff ℝ 2 ψ) (hb : WeylBound 2 M q A ψ)
    (N : ℕ) (x : X N) :
    ‖(meshH N)⁻¹ • wilsonLap q (gaugeSamples N A) (pairSamples N ψ) x‖ ≤
      3 * (M * meshH N) := by
  rw [wilsonLap_scaled q hAp hψp]
  refine norm_sum_three_le fun a => ?_
  refine wilsonAxis_bound (hpos N) ?_ (fun t ht => hb a _ t (ht.trans (mesh_le_one N)))
  exact contDiff_transport_at (k := 2) q hAc hψc a (physCoord N x)

end Transport

/-! ## Obie chiralności i bloki masowe -/

section Chiral

/-- Kinetyka ciągła pary Weyla o chiralności s. -/
def weylC (s q : ℝ) (A : OneForm) (ψ : Y → SeedPair) (y : Y) : SeedPair :=
  ∑ a, (-(s : ℂ) * Complex.I) • pauli a (covD q A ψ a y)

/-- Hamiltonian ciągły bez poprawek kratowych. -/
def diracC (m q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor) (y : Y) : DiracSpinor :=
  (weylC 1 q A (fun z => (Ψ z).1) y + (m : ℂ) • (Ψ y).2,
   weylC (-1) q A (fun z => (Ψ z).2) y + (m : ℂ) • (Ψ y).1)

/-- Próbki spinora w węzłach, bez skali amplitudy. -/
def spinSamples (N : ℕ) (Ψ : Y → DiracSpinor) : DiracField (uniformDims N) :=
  fun x => Ψ (physCoord N x)

/-- Wspólne ograniczenie dla obu par Weyla. -/
def SpinBound (k : ℕ) (M q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor) : Prop :=
  WeylBound k M q A (fun y => (Ψ y).1) ∧ WeylBound k M q A (fun y => (Ψ y).2)

/-- Prawa strona oszacowania dla całego hamiltonianu. -/
def diracBound (M₂ M₃ r h : ℝ) : ℝ := M₃ * h^2 / 2 + 3 * |r| * M₂ * h / 2

variable {A : OneForm} {ψ : Y → SeedPair} {Ψ : Y → DiracSpinor} {M M₂ M₃ q : ℝ}

/-- Jednostajna stała obu chiralności dla dowolnego okresowego pola Cᵏ. -/
theorem exists_spin_bound {k : ℕ} (q : ℝ) (hAp : ∀ a, TorusPeriodic (A a))
    (hAc : ∀ a, ContDiff ℝ k (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ k Ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ SpinBound k B q A Ψ := by
  obtain ⟨L, hL, h₁⟩ := exists_weyl_bound q hAp hAc
    (fun y a => congrArg Prod.fst (hΨp y a)) hΨc.fst
  obtain ⟨R, _, h₂⟩ := exists_weyl_bound q hAp hAc
    (fun y a => congrArg Prod.snd (hΨp y a)) hΨc.snd
  exact ⟨max L R, hL.trans (le_max_left _ _),
    fun a y t ht => (h₁ a y t ht).trans (le_max_left _ _),
    fun a y t ht => (h₂ a y t ht).trans (le_max_right _ _)⟩

/-- Macierz Pauliego jedynie permutuje składowe i mnoży je przez fazy. -/
theorem norm_pauli (a : Fin 3) (v : SeedPair) : ‖pauli a v‖ = ‖v‖ := by
  fin_cases a <;> simp [pauli, linearStep, Prod.norm_def, max_comm]

/-- Liniowość rzeczywista wynikająca z liniowości zespolonej. -/
theorem pauli_real_smul (a : Fin 3) (c : ℝ) (v : SeedPair) :
    pauli a (c • v) = c • pauli a v := by
  simpa only [Complex.coe_smul] using pauli_smul a (c : ℂ) v

/-- Oszacowanie normy po złożeniu trzech wkładów osiowych przez macierze Pauliego.
Dla różnych sposobów próbkowania potencjału rachunek norm jest ten sam. -/
theorem weylKin_sum_le (s : ℝ) (N : ℕ) (L : LinkArray (uniformDims N)) (x : X N)
    (hb : ∀ a, ‖(meshH N)⁻¹ • covDiff q L a (pairSamples N ψ) x -
      covD q A ψ a (physCoord N x)‖ ≤ M) :
    ‖(meshH N)⁻¹ • weylKin s q L (pairSamples N ψ) x -
      weylC s q A ψ (physCoord N x)‖ ≤ 3 * (|s| * M) := by
  rw [weylKin, weylC, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply norm_sum_three_le
  intro a
  rw [smul_comm, ← smul_sub, ← pauli_real_smul, ← pauli_sub, norm_smul, norm_pauli,
    norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb a) (abs_nonneg _)

/-- Z trzech błędów osiowych M h² / 6 otrzymujemy M h² / 2 przy |s|=1. -/
theorem weylKin_axis_sum (s : ℝ) (N : ℕ) (L : LinkArray (uniformDims N)) (x : X N)
    (hb : ∀ a, ‖(meshH N)⁻¹ • covDiff q L a (pairSamples N ψ) x -
      covD q A ψ a (physCoord N x)‖ ≤ M * (meshH N)^2 / 6) :
    ‖(meshH N)⁻¹ • weylKin s q L (pairSamples N ψ) x -
      weylC s q A ψ (physCoord N x)‖ ≤ |s| * (M * (meshH N)^2 / 2) := by
  exact (weylKin_sum_le s N L x hb).trans_eq (by ring)

/-- Błąd kinetyki jednej pary, przed dodaniem masy i poprawki Wilsona. -/
theorem weylKin_error (s : ℝ) (hAp : ∀ a, TorusPeriodic (A a))
    (hAc : ∀ a, ContDiff ℝ 3 (A a)) (hψp : TorusPeriodic ψ) (hψc : ContDiff ℝ 3 ψ)
    (hb : WeylBound 3 M q A ψ) (N : ℕ) (x : X N) :
    ‖(meshH N)⁻¹ • weylKin s q (gaugeSamples N A) (pairSamples N ψ) x -
      weylC s q A ψ (physCoord N x)‖ ≤ |s| * (M * (meshH N)^2 / 2) := by
  exact weylKin_axis_sum s N _ x (fun a => covDiff_error hAp hAc hψp hψc hb N a x)

/-- Przeliczenie oszacowania laplasjanu na błąd bloku masowego z dowolnymi łączami. -/
theorem massWilsonOp_lap_bound (m r : ℝ) (N : ℕ) (L : LinkArray (uniformDims N)) (x : X N)
    (hb : ‖(meshH N)⁻¹ • wilsonLap q L (pairSamples N ψ) x‖ ≤ 3 * (M * meshH N)) :
    ‖(meshH N)⁻¹ • massWilsonOp (meshH N * m) r q L (pairSamples N ψ) x -
      (m : ℂ) • ψ (physCoord N x)‖ ≤ 3 * |r| * M * meshH N / 2 := by
  have hh := (hpos N).ne'
  rw [massWilsonOp, smul_add, Complex.coe_smul, smul_smul, inv_mul_cancel_left₀ hh,
    Complex.coe_smul m, show pairSamples N ψ x = ψ (physCoord N x) by rfl, add_sub_cancel_left,
    smul_comm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ |r| / 2)).trans_eq (by ring)

/-- Po przeskalowaniu część masowa jest dokładna, pozostaje wyłącznie człon Wilsona. -/
theorem massWilsonOp_error (m r : ℝ) (hAp : ∀ a, TorusPeriodic (A a))
    (hAc : ∀ a, ContDiff ℝ 2 (A a)) (hψp : TorusPeriodic ψ) (hψc : ContDiff ℝ 2 ψ)
    (hb : WeylBound 2 M q A ψ) (N : ℕ) (x : X N) :
    ‖(meshH N)⁻¹ • massWilsonOp (meshH N * m) r q (gaugeSamples N A) (pairSamples N ψ) x -
      (m : ℂ) • ψ (physCoord N x)‖ ≤ 3 * |r| * M * meshH N / 2 := by
  exact massWilsonOp_lap_bound m r N _ x (wilsonLap_bound hAp hAc hψp hψc hb N x)

/-- Złożenie błędów jednej pary kinetycznej i przeciwnej pary masowej. -/
theorem chiral_error {φ : Y → SeedPair} (m r s : ℝ) (hs : |s| = 1)
    (hAp : ∀ a, TorusPeriodic (A a)) (hAc : ∀ a, ContDiff ℝ 3 (A a))
    (hψp : TorusPeriodic ψ) (hψc : ContDiff ℝ 3 ψ)
    (hφp : TorusPeriodic φ) (hφc : ContDiff ℝ 2 φ)
    (hb₂ : WeylBound 2 M₂ q A φ) (hb₃ : WeylBound 3 M₃ q A ψ)
    (N : ℕ) (x : X N) :
    ‖(meshH N)⁻¹ • (weylKin s q (gaugeSamples N A) (pairSamples N ψ) x +
      massWilsonOp (meshH N * m) r q (gaugeSamples N A) (pairSamples N φ) x) -
      (weylC s q A ψ (physCoord N x) + (m : ℂ) • φ (physCoord N x))‖ ≤
      diracBound M₂ M₃ r (meshH N) := by
  have hk := weylKin_error s hAp hAc hψp hψc hb₃ N x
  rw [hs, one_mul] at hk
  have hw := massWilsonOp_error m r hAp (fun a => (hAc a).of_le (by norm_num)) hφp hφc hb₂ N x
  rw [smul_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hk hw)

/-- Oszacowanie w każdym węźle dla dowolnych m, r, q i potencjału z próbek środkowych. -/
theorem diracWilsonH_error (m r : ℝ) (hAp : ∀ a, TorusPeriodic (A a))
    (hAc : ∀ a, ContDiff ℝ 3 (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ)
    (hb₂ : SpinBound 2 M₂ q A Ψ) (hb₃ : SpinBound 3 M₃ q A Ψ) (N : ℕ) (x : X N) :
    ‖(meshH N)⁻¹ • diracWilsonH (meshH N * m) r q (gaugeSamples N A) (spinSamples N Ψ) x -
      diracC m q A Ψ (physCoord N x)‖ ≤ diracBound M₂ M₃ r (meshH N) := by
  have hL : TorusPeriodic (fun y => (Ψ y).1) := fun y a => congrArg Prod.fst (hΨp y a)
  have hR : TorusPeriodic (fun y => (Ψ y).2) := fun y a => congrArg Prod.snd (hΨp y a)
  rw [Prod.norm_def]
  apply max_le
  · exact chiral_error m r 1 (by norm_num) hAp hAc hL hΨc.fst hR
      (hΨc.snd.of_le (by norm_num)) hb₂.2 hb₃.1 N x
  · exact chiral_error m r (-1) (by norm_num) hAp hAc hR hΨc.snd hL
      (hΨc.fst.of_le (by norm_num)) hb₂.1 hb₃.2 N x

/-- Przy q = 0 wartości łączy nie mają wpływu na faktyczny operator. -/
theorem diracWilsonH_free_links (m r : ℝ) (N : ℕ) (L : LinkArray (uniformDims N))
    (Φ : DiracField (uniformDims N)) (x : X N) :
    diracWilsonH m r 0 L Φ x = diracWilsonH m r 0 (gaugeSamples N 0) Φ x := by
  simp only [diracWilsonH, weylKin, massWilsonOp, covDiff, wilsonLap, gridLink, zero_mul]

/-- Wersja swobodna bez jakichkolwiek wymagań na tablicę łączy. -/
theorem diracWilsonH_free_error (m r : ℝ) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ)
    (hb₂ : SpinBound 2 M₂ 0 0 Ψ) (hb₃ : SpinBound 3 M₃ 0 0 Ψ)
    (N : ℕ) (L : LinkArray (uniformDims N)) (x : X N) :
    ‖(meshH N)⁻¹ • diracWilsonH (meshH N * m) r 0 L (spinSamples N Ψ) x -
      diracC m 0 0 Ψ (physCoord N x)‖ ≤ diracBound M₂ M₃ r (meshH N) := by
  rw [diracWilsonH_free_links]
  exact diracWilsonH_error m r (fun _ _ _ => rfl) (fun _ => contDiff_const)
    hΨp hΨc hb₂ hb₃ N x

end Chiral

/-! ## Zgodność z normalizacją spinora i operatorem ciągłym bramki L6

Hamiltonian L4 jest jednorodny względem stałej amplitudy zespolonej.
Pozwala to stosować skalę h√h z bramki bez zmiany błędów po rekonstrukcji.
W przypadku m=q=1 operator docelowy jest dokładnie równy contDiracH z L6.
-/

/-- Amplituda próbki spinora w skali h^(3/2), zgodna z sampledInitPsi. -/
def spinScale (N : ℕ) : ℂ := ((meshH N * Real.sqrt (meshH N) : ℝ) : ℂ)

/-- Spinor kratowy z czynnikiem objętościowym. -/
def weightedSpin (N : ℕ) (Ψ : Y → DiracSpinor) : DiracField (uniformDims N) :=
  fun x => spinScale N • spinSamples N Ψ x

/-- Przeskalowanie nigdy nie zeruje amplitudy. -/
theorem spinScale_ne_zero (N : ℕ) : spinScale N ≠ 0 := by
  have hh := hpos N
  exact Complex.ofReal_ne_zero.mpr (mul_pos hh (Real.sqrt_pos.mpr hh)).ne'

/-- Zgodność ze stanem początkowym w L6 jest definicyjna. -/
theorem weightedSpin_initial (N : ℕ) : weightedSpin N contInitPsi = sampledInitPsi N := rfl

section Homogeneity
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Stały mnożnik zespolony przechodzi przez różnicę kowariantną. -/
theorem covDiff_const_smul (q : ℝ) (L : LinkArray n) (c : ℂ)
    (ψ : Sites n → SeedPair) (a : Fin 3) (x : Sites n) :
    covDiff q L a (fun z => c • ψ z) x = c • covDiff q L a ψ x := by
  rw [covDiff, covDiff, smul_comm (star _) c, smul_comm (gridLink _ _ _ _) c,
    ← smul_sub, smul_comm]

/-- Jednorodność operatora Weyla dla dowolnych łączy. -/
theorem weylKin_const_smul (s q : ℝ) (L : LinkArray n) (c : ℂ)
    (ψ : Sites n → SeedPair) (x : Sites n) :
    weylKin s q L (fun z => c • ψ z) x = c • weylKin s q L ψ x := by
  rw [weylKin, weylKin, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [covDiff_const_smul, pauli_smul, smul_comm]

/-- Jednorodność poprawki masowej dla dowolnych łączy. -/
theorem massWilsonOp_const_smul (m r q : ℝ) (L : LinkArray n) (c : ℂ)
    (ψ : Sites n → SeedPair) (x : Sites n) :
    massWilsonOp m r q L (fun z => c • ψ z) x = c • massWilsonOp m r q L ψ x := by
  have he : wilsonLap q L (fun z => c • ψ z) x = c • wilsonLap q L ψ x := by
    rw [wilsonLap, wilsonLap, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_comm (2 : ℂ) c, smul_comm (star _) c, smul_comm (gridLink _ _ _ _) c,
      ← smul_sub, ← smul_sub]
  rw [massWilsonOp, massWilsonOp, he, smul_add, smul_comm (m : ℂ) c,
    smul_comm ((r/2 : ℝ) : ℂ) c]

/-- Dokładna jednorodność zespolona hamiltonianu Diraca–Wilsona. -/
theorem diracWilsonH_const_smul (m r q : ℝ) (L : LinkArray n) (c : ℂ)
    (Ψ : DiracField n) (x : Sites n) :
    diracWilsonH m r q L (fun z => c • Ψ z) x = c • diracWilsonH m r q L Ψ x := by
  simp only [diracWilsonH, Prod.smul_fst, Prod.smul_snd, weylKin_const_smul,
    massWilsonOp_const_smul, ← smul_add]
  rfl

end Homogeneity

/-- Rekonstrukcja działania H na próbkach z rzeczywistą amplitudą L6. -/
theorem recovered_dirac (m r q : ℝ) (N : ℕ) (L : LinkArray (uniformDims N))
    (Ψ : Y → DiracSpinor) (x : X N) :
    (meshH N)⁻¹ • ((spinScale N)⁻¹ •
      diracWilsonH (meshH N * m) r q L (weightedSpin N Ψ) x) =
    (meshH N)⁻¹ • diracWilsonH (meshH N * m) r q L (spinSamples N Ψ) x := by
  unfold weightedSpin
  rw [diracWilsonH_const_smul, inv_smul_smul₀ (spinScale_ne_zero N)]

/-- Wektor pochodnych spinora, uporządkowany zgodnie z konwencją L6. -/
def spinPartial (Ψ : Y → DiracSpinor) (y : Y) (a : Fin 3) : DiracSpinor :=
  (partialD (fun z => (Ψ z).1) a y, partialD (fun z => (Ψ z).2) a y)

/-- Równoważność dwóch konwencji parametryzacji pochodnej cząstkowej. -/
theorem partialD_eq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → E} {a : Fin 3} {y : Y} {d : E}
    (hd : HasDerivAt (fun s => f (Function.update y a s)) d (y a)) :
    partialD f a y = d := by
  have he := hd.scomp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_add (y a)) (add_zero _).symm
  change deriv (fun s => f (Function.update y a (y a + s))) 0 = d
  simpa only [Function.comp_def, one_smul] using he.deriv

/-- Cztery pochodne zadane w stylu spatial_dPsi wyznaczają spinPartial. -/
theorem spinPartial_eq {Ψ : Y → DiracSpinor} {y : Y} {D : Fin 3 → DiracSpinor}
    (hD : ∀ a, HasDerivAt (fun s => (Ψ (Function.update y a s)).1.1) (D a).1.1 (y a) ∧
      HasDerivAt (fun s => (Ψ (Function.update y a s)).1.2) (D a).1.2 (y a) ∧
      HasDerivAt (fun s => (Ψ (Function.update y a s)).2.1) (D a).2.1 (y a) ∧
      HasDerivAt (fun s => (Ψ (Function.update y a s)).2.2) (D a).2.2 (y a)) :
    spinPartial Ψ y = D := by
  funext a
  obtain ⟨hl,hl',hr,hr'⟩ := hD a
  exact Prod.ext (partialD_eq_of_hasDerivAt (f := fun z => (Ψ z).1) (hl.prodMk hl'))
    (partialD_eq_of_hasDerivAt (f := fun z => (Ψ z).2) (hr.prodMk hr'))

/-- Znak członu potencjału po mnożeniu przez −i jest ujemny. -/
theorem weylC_pos_one (A : OneForm) (ψ : Y → SeedPair) (y : Y) :
    weylC 1 1 A ψ y =
      ∑ a, pauli a ((-Complex.I) • partialD ψ a y - (A a y : ℂ) • ψ y) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.ofReal_one, neg_one_mul, ← pauli_smul, covD, one_mul, smul_sub, smul_smul]
  rw [show -Complex.I * ((A a y : ℂ) * Complex.I) = (A a y : ℂ) by
    linear_combination -(A a y : ℂ) * Complex.I_sq]

/-- Zmiana chiralności odwraca całe wyrażenie kinetyczne. -/
theorem weylC_neg_one (q : ℝ) (A : OneForm) (ψ : Y → SeedPair) (y : Y) :
    weylC (-1) q A ψ y = -weylC 1 q A ψ y := by
  rw [weylC, weylC, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

/-- Operator docelowy dla m=q=1 jest dokładnie operatorem L6. -/
theorem diracC_eq_contDiracH (A : OneForm) (Ψ : Y → DiracSpinor) (y : Y) :
    diracC 1 1 A Ψ y = contDiracH (fun a => A a y) (Ψ y) (spinPartial Ψ y) := by
  simp only [diracC, weylC_neg_one, weylC_pos_one, Complex.ofReal_one, one_smul,
    contDiracH, spinPartial]

/-! ## Normy maksimum i granice -/

section UniformDirac

/-- Błąd w zrekonstruowanym działaniu hamiltonianu dla tablicy potencjałów L. -/
def diracDefect (m r q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor)
    (N : ℕ) (L : LinkArray (uniformDims N)) : DiracField (uniformDims N) :=
  fun x => (meshH N)⁻¹ • ((spinScale N)⁻¹ •
    diracWilsonH (meshH N * m) r q L (weightedSpin N Ψ) x) -
    diracC m q A Ψ (physCoord N x)

variable {A : OneForm} {Ψ : Y → DiracSpinor} {q M₂ M₃ : ℝ}

/-- Norma maksimum pełnego błędu Diraca–Wilsona z próbkami w skali L6. -/
theorem diracDefect_bound (m r : ℝ) (hAp : ∀ a, TorusPeriodic (A a))
    (hAc : ∀ a, ContDiff ℝ 3 (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ)
    (hb₂ : SpinBound 2 M₂ q A Ψ) (hb₃ : SpinBound 3 M₃ q A Ψ) (N : ℕ) :
    ‖diracDefect m r q A Ψ N (gaugeSamples N A)‖ ≤ diracBound M₂ M₃ r (meshH N) := by
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro x
  rw [diracDefect, recovered_dirac]
  exact diracWilsonH_error m r hAp hAc hΨp hΨc hb₂ hb₃ N x

/-- Przy zerowym ładunku otrzymujemy dokładnie taki sam błąd dla dowolnych łączy. -/
theorem diracDefect_free_eq (m r : ℝ) (Ψ : Y → DiracSpinor)
    (N : ℕ) (L : LinkArray (uniformDims N)) :
    diracDefect m r 0 0 Ψ N L = diracDefect m r 0 0 Ψ N (gaugeSamples N 0) := by
  funext x
  rw [diracDefect, diracDefect, diracWilsonH_free_links]

/-- Jednostajna spójność dla dowolnych okresowych danych klasy C³.
Stałe są wspólne dla wszystkich m, r i wszystkich N, mogą zależeć od q, A i Ψ. -/
theorem diracWilsonH_uniform (q : ℝ) (hAp : ∀ a, TorusPeriodic (A a))
    (hAc : ∀ a, ContDiff ℝ 3 (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ) :
    ∃ B₂ B₃ : ℝ, 0 ≤ B₂ ∧ 0 ≤ B₃ ∧ SpinBound 2 B₂ q A Ψ ∧ SpinBound 3 B₃ q A Ψ ∧
      ∀ (m r : ℝ) (N : ℕ), ‖diracDefect m r q A Ψ N (gaugeSamples N A)‖ ≤
        B₃ * meshH N ^ 2 / 2 + 3 * |r| * B₂ * meshH N / 2 := by
  obtain ⟨B₂,h₂,b₂⟩ := exists_spin_bound (k := 2) q hAp (fun a => (hAc a).of_le (by norm_num))
    hΨp (hΨc.of_le (by norm_num))
  obtain ⟨B₃,h₃,b₃⟩ := exists_spin_bound (k := 3) q hAp hAc hΨp hΨc
  exact ⟨B₂, B₃, h₂, h₃, b₂, b₃, fun m r => diracDefect_bound m r hAp hAc hΨp hΨc b₂ b₃⟩

/-- Zerowy ładunek pozwala dowolnie zmieniać tablicę potencjałów z N. -/
theorem diracWilsonH_free_uniform (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ) :
    ∃ B₂ B₃ : ℝ, 0 ≤ B₂ ∧ 0 ≤ B₃ ∧ SpinBound 2 B₂ 0 0 Ψ ∧ SpinBound 3 B₃ 0 0 Ψ ∧
      ∀ (m r : ℝ) (N : ℕ) (L : LinkArray (uniformDims N)), ‖diracDefect m r 0 0 Ψ N L‖ ≤
        B₃ * meshH N ^ 2 / 2 + 3 * |r| * B₂ * meshH N / 2 := by
  obtain ⟨B₂, B₃, h₂, h₃, b₂, b₃, hb⟩ := diracWilsonH_uniform (A := 0) 0 (fun _ _ _ => rfl)
    (fun _ => contDiff_const) hΨp hΨc
  refine ⟨B₂, B₃, h₂, h₃, b₂, b₃, fun m r N L => ?_⟩
  rw [diracDefect_free_eq]
  exact hb m r N

/-- Z jednego oszacowania dostajemy rząd pierwszy dla pełnego H i drugi dla r=0. -/
theorem dirac_rates_of_bound {u : ℝ → ℕ → ℝ} (h₃ : 0 ≤ M₃) (hu : ∀ r N, 0 ≤ u r N)
    (hb : ∀ r N, u r N ≤ M₃ * meshH N ^ 2 / 2 + 3 * |r| * M₂ * meshH N / 2) (r : ℝ) :
    MeshRate 1 (u r) ∧ MeshRate 2 (u 0) := by
  constructor
  · refine meshRate_of_bound (C := (M₃ + 3 * |r| * M₂) / 2) one_ne_zero (hu r) fun N => ?_
    have h₁ : meshH N ^ 2 ≤ meshH N := pow_le_of_le_one (hpos N).le (mesh_le_one N) (by decide)
    exact (hb r N).trans (by rw [pow_one]; nlinarith [mul_le_mul_of_nonneg_left h₁ h₃])
  · refine meshRate_of_bound (C := M₃/2) (by decide) (hu 0) fun N => ?_
    exact (hb 0 N).trans_eq (by rw [abs_zero]; ring)

/-- Zbieżność całego hamiltonianu i jego części bez członu Wilsona w normie maksimum. -/
theorem diracWilsonH_rates (m r q : ℝ) (hAp : ∀ a, TorusPeriodic (A a))
    (hAc : ∀ a, ContDiff ℝ 3 (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ) :
    MeshRate 1 (fun N => ‖diracDefect m r q A Ψ N (gaugeSamples N A)‖) ∧
    MeshRate 2 (fun N => ‖diracDefect m 0 q A Ψ N (gaugeSamples N A)‖) := by
  obtain ⟨_, _, _, h₃, _, _, hb⟩ := diracWilsonH_uniform q hAp hAc hΨp hΨc
  exact dirac_rates_of_bound (u := fun s N => ‖diracDefect m s q A Ψ N (gaugeSamples N A)‖)
    h₃ (fun _ _ => norm_nonneg _) (hb m) r

/-- Wersja q=0 zależy wyłącznie od regularności i okresowości spinora. -/
theorem diracWilsonH_free_rates (m r : ℝ) (L : ∀ N, LinkArray (uniformDims N))
    (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ) :
    MeshRate 1 (fun N => ‖diracDefect m r 0 0 Ψ N (L N)‖) ∧
    MeshRate 2 (fun N => ‖diracDefect m 0 0 0 Ψ N (L N)‖) := by
  obtain ⟨_, _, _, h₃, _, _, hb⟩ := diracWilsonH_free_uniform hΨp hΨc
  exact dirac_rates_of_bound (u := fun s N => ‖diracDefect m s 0 0 Ψ N (L N)‖)
    h₃ (fun _ _ => norm_nonneg _) (fun s N => hb m s N (L N)) r

end UniformDirac

/-! ## Pierwszy rząd przy tylko dwóch ciągłych pochodnych

Dla okresowych pól C² pozostaje pełne oszacowanie pierwszego rzędu.
Wyższej regularności używamy do poprawy rzędu części kinetycznej.
-/

section SecondOrderData

variable {A : OneForm} {ψ : Y → SeedPair} {Ψ : Y → DiracSpinor} {q M : ℝ}

/-- Przy A, ψ klasy C² błąd jednej osi kinetycznej jest ograniczony przez M₂ h / 2. -/
theorem covDiff_error_C2 (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hψp : TorusPeriodic ψ) (hψc : ContDiff ℝ 2 ψ) (hb : WeylBound 2 M q A ψ)
    (N : ℕ) (a : Fin 3) (x : X N) :
    ‖(meshH N)⁻¹ • covDiff q (gaugeSamples N A) a (pairSamples N ψ) x -
      covD q A ψ a (physCoord N x)‖ ≤ M * meshH N / 2 := by
  have hd := hasDerivAt_transported q (A := A) (fun b => (hc b).of_le (by norm_num))
    (hψc.of_le (by norm_num)) a (physCoord N x)
  rw [covDiff_scaled q hp hψp, ← hd.deriv]
  exact centered_error_C2 (hpos N) (contDiff_transport_at (k := 2) q hc hψc a _)
    (fun t ht => hb a _ t (ht.trans (mesh_le_one N)))

/-- Wkład jednej chiralności w oszacowanie C². -/
theorem chiral_error_C2 {φ : Y → SeedPair} (m r s : ℝ) (hs : |s| = 1)
    (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hψp : TorusPeriodic ψ) (hψc : ContDiff ℝ 2 ψ) (hφp : TorusPeriodic φ) (hφc : ContDiff ℝ 2 φ)
    (hb : WeylBound 2 M q A ψ) (hb' : WeylBound 2 M q A φ) (N : ℕ) (x : X N) :
    ‖(meshH N)⁻¹ • (weylKin s q (gaugeSamples N A) (pairSamples N ψ) x +
      massWilsonOp (meshH N * m) r q (gaugeSamples N A) (pairSamples N φ) x) -
      (weylC s q A ψ (physCoord N x) + (m : ℂ) • φ (physCoord N x))‖ ≤
      3 * (1 + |r|) * M * meshH N / 2 := by
  have hk := weylKin_sum_le s N (gaugeSamples N A) x
    (fun a => covDiff_error_C2 hp hc hψp hψc hb N a x)
  rw [hs, one_mul] at hk
  have hw := massWilsonOp_error m r hp hc hφp hφc hb' N x
  rw [smul_add, add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add hk hw)).trans_eq (by ring)

/-- Pełna spójność pierwszego rzędu w normie maksimum już pod warunkiem C². -/
theorem diracWilsonH_C2_uniform (q : ℝ) (hp : ∀ a, TorusPeriodic (A a))
    (hc : ∀ a, ContDiff ℝ 2 (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 2 Ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ SpinBound 2 B q A Ψ ∧ ∀ (m r : ℝ) (N : ℕ),
      ‖diracDefect m r q A Ψ N (gaugeSamples N A)‖ ≤ 3 * (1 + |r|) * B * meshH N / 2 := by
  obtain ⟨B,hB,hb⟩ := exists_spin_bound (k := 2) q hp hc hΨp hΨc
  have hL : TorusPeriodic (fun y => (Ψ y).1) := fun y a => congrArg Prod.fst (hΨp y a)
  have hR : TorusPeriodic (fun y => (Ψ y).2) := fun y a => congrArg Prod.snd (hΨp y a)
  refine ⟨B,hB,hb,fun m r N => (pi_norm_le_iff_of_nonempty _).mpr fun x => ?_⟩
  rw [diracDefect, recovered_dirac, Prod.norm_def]
  apply max_le
  · exact chiral_error_C2 m r 1 (by norm_num) hp hc hL hΨc.fst hR hΨc.snd hb.1 hb.2 N x
  · exact chiral_error_C2 m r (-1) (by norm_num) hp hc hR hΨc.snd hL hΨc.fst hb.2 hb.1 N x

/-- Przypadek swobodny C² bez założeń na łącza. -/
theorem diracWilsonH_free_C2_rate (m r : ℝ) (L : ∀ N, LinkArray (uniformDims N))
    (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 2 Ψ) :
    MeshRate 1 (fun N => ‖diracDefect m r 0 0 Ψ N (L N)‖) := by
  obtain ⟨B,_,_,hb⟩ := diracWilsonH_C2_uniform (A := 0) 0 (fun _ _ _ => rfl)
    (fun _ => contDiff_const) hΨp hΨc
  refine meshRate_of_bound (C := 3 * (1 + |r|) * B / 2) one_ne_zero (fun _ => norm_nonneg _)
    fun N => ?_
  rw [diracDefect_free_eq]
  exact (hb m r N).trans_eq (by ring)

end SecondOrderData

end SeedCore.L6_LocalConsistency.Local
end

/-! ## Lokalna spójność dywergencji i rotacji na przemieszczonej siatce

Wartości składowych 1-formy leżą w środkach łączy wychodzących. Dywergencję
porównujemy w węźle, a zorientowany strumień w środku odpowiedniego kwadratu.
Wzory obejmują dowolne rzeczywiste okresowe 1-formy klasy C³.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LocalConsistency.Local

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier (mid)
open Set Filter Topology

/-- Środek plaquette (a,b) w nakryciu torusa. -/
def face (N : ℕ) (a b : Fin 3) (y : Y) : Y := mid N a (mid N b y)

/-- Ciągła dywergencja. -/
def divC (A : OneForm) (y : Y) : ℝ := ∑ a, partialD (A a) a y

/-- Składowa dA w orientacji wybranej w definicji flux. -/
def curlC (A : OneForm) (a b : Fin 3) (y : Y) : ℝ :=
  partialD (A b) a y - partialD (A a) b y

/-- Różnica symetryczna na odcinku długości h ze środkiem w y. -/
def staggerD (h : ℝ) (a : Fin 3) (f : Y → ℝ) (y : Y) : ℝ :=
  (f (shift y a (h/2)) - f (shift y a (-(h/2)))) / h

/-- Ograniczenie tylko czystych pochodnych osiowych składowych 1-formy. -/
def LinkBound (k : ℕ) (M : ℝ) (A : OneForm) : Prop :=
  ∀ a b y t, |t| ≤ 1 → ‖iteratedDeriv k (line (A b) a y) t‖ ≤ M

/-- Dla pól okresowych klasy Cᵏ ograniczenie pochodnych jest automatyczne. -/
theorem exists_link_bound {A : OneForm} {k : ℕ}
    (hp : ∀ b, TorusPeriodic (A b)) (hc : ∀ b, ContDiff ℝ k (A b)) :
    ∃ M : ℝ, 0 ≤ M ∧ LinkBound k M A := by
  let F : Fin 3 × Fin 3 → Y → ℝ → ℝ := fun i => line (A i.2) i.1
  have hF : ∀ i, ContDiff ℝ k (Function.uncurry (F i)) :=
    fun i => (hc i.2).comp (contDiff_shift i.1 k)
  have hP : ∀ i, TorusPeriodic (F i) := by
    intro i y a
    funext t
    exact (hp i.2).shifted i.1 t y a
  obtain ⟨M, hM, hb⟩ := exists_family_bound k F hF hP
  exact ⟨M, hM, fun a b => hb (a,b)⟩

/-- Symetria punktu porównania względem zamiany osi. -/
theorem face_comm (N : ℕ) (a b : Fin 3) (y : Y) :
    face N a b y = face N b a y := shift_comm _ _ _ _ _

/-- Błąd jednego przybliżenia pochodnej dla różnicy o promieniu h/2. -/
theorem staggerD_error {f : Y → ℝ} {M h : ℝ} (a : Fin 3) (y : Y) (hh : 0 < h)
    (hc : ContDiff ℝ 3 f)
    (hb : ∀ t, |t| ≤ h/2 → ‖iteratedDeriv 3 (line f a y) t‖ ≤ M) :
    ‖staggerD h a f y - partialD f a y‖ ≤ M * h^2 / 24 := by
  have he : staggerD h a f y = centered (h/2) (line f a y) := by
    rw [centered, smul_eq_mul, show 2 * (h/2) = h by ring, inv_mul_eq_div]
    rfl
  rw [he, partialD]
  exact (centered_error (half_pos hh) (contDiff_line hc a y) hb).trans_eq (by ring)

/-- Zapisy po obu stronach węzła dokładnie dają różnicę o promieniu h/2. -/
theorem diff_links_eq {A : OneForm} (hp : ∀ b, TorusPeriodic (A b))
    (N : ℕ) (a : Fin 3) (x : X N) :
    diff a (linkSamples N A a) x / meshH N =
      staggerD (meshH N) a (A a) (physCoord N x) := by
  have he := ((hp a).shifted a (meshH N / 2)).before_eq N a x
  simp only [shift_add, show -meshH N + meshH N/2 = -(meshH N/2) by ring] at he
  simp only [diff, linkSamples, mid_eq_shift, staggerD, he]

/-- Różnica równoległych boków kwadratu jest wycentrowana w jego środku. -/
theorem forward_links_eq {A : OneForm} (hp : ∀ b, TorusPeriodic (A b))
    (N : ℕ) (a b : Fin 3) (x : X N) :
    (linkSamples N A b (after a x) - linkSamples N A b x) / meshH N =
      staggerD (meshH N) a (A b) (face N a b (physCoord N x)) := by
  have he := ((hp b).shifted b (meshH N / 2)).after_eq N a x
  rw [shift_comm (physCoord N x) a b] at he
  simp only [linkSamples, mid_eq_shift, staggerD, face, shift_add, add_neg_cancel, shift_zero,
    show meshH N / 2 + meshH N / 2 = meshH N by ring, he]

/-- Tożsamość dla operatora z rdzenia, przed jakimkolwiek oszacowaniem. -/
theorem flux_links_eq {A : OneForm} (hp : ∀ b, TorusPeriodic (A b))
    (N : ℕ) (a b : Fin 3) (x : X N) :
    flux (linkSamples N A) a b x / meshH N =
      staggerD (meshH N) a (A b) (face N a b (physCoord N x)) -
      staggerD (meshH N) b (A a) (face N a b (physCoord N x)) := by
  have hba := forward_links_eq hp N b a x
  rw [face_comm N b a] at hba
  rw [← forward_links_eq hp N a b x, ← hba, flux]
  ring

/-- Przybliżenie jednej pochodnej ze stałą wspólną dla wszystkich siatek. -/
theorem staggerD_error_mesh {A : OneForm} {M : ℝ} (hc : ∀ b, ContDiff ℝ 3 (A b))
    (hb : LinkBound 3 M A) (N : ℕ) (a b : Fin 3) (y : Y) :
    ‖staggerD (meshH N) a (A b) y - partialD (A b) a y‖ ≤ M * (meshH N)^2 / 24 :=
  staggerD_error a y (hpos N) (hc b) fun t ht =>
    hb a b y t (ht.trans (by linarith [mesh_le_one N]))

/-- O(h²) dla rzeczywistej dywergencji w dowolnym węźle. -/
theorem divergence_error {A : OneForm} {M : ℝ}
    (hp : ∀ b, TorusPeriodic (A b)) (hc : ∀ b, ContDiff ℝ 3 (A b))
    (hb : LinkBound 3 M A) (N : ℕ) (x : X N) :
    ‖divergence (linkSamples N A) x / meshH N - divC A (physCoord N x)‖ ≤
      M * (meshH N)^2 / 8 := by
  rw [divergence, divC, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (norm_sum_three_le (M := M * (meshH N)^2 / 24) ?_).trans_eq (by ring)
  intro a
  rw [diff_links_eq hp]
  exact staggerD_error_mesh hc hb N a a _

/-- O(h²) dla zorientowanej rotacji w środku dowolnej plaquette. -/
theorem flux_error {A : OneForm} {M : ℝ}
    (hp : ∀ b, TorusPeriodic (A b)) (hc : ∀ b, ContDiff ℝ 3 (A b))
    (hb : LinkBound 3 M A) (N : ℕ) (a b : Fin 3) (x : X N) :
    ‖flux (linkSamples N A) a b x / meshH N -
      curlC A a b (face N a b (physCoord N x))‖ ≤ M * (meshH N)^2 / 12 := by
  rw [flux_links_eq hp, curlC, sub_sub_sub_comm]
  exact ((norm_sub_le _ _).trans (add_le_add
    (staggerD_error_mesh hc hb N a b _) (staggerD_error_mesh hc hb N b a _))).trans_eq (by ring)

/-- Przeliczenie dywergencji w skali E_krat = h² E. -/
theorem divergence_scaled (A : OneForm) (N : ℕ) (x : X N) :
    divergence (weightedLinks N (meshH N ^ 2) A) x / meshH N ^ 3 =
      divergence (linkSamples N A) x / meshH N := by
  have hh := (hpos N).ne'
  simp only [divergence, diff, weightedLinks, ← mul_sub, ← Finset.mul_sum]
  field_simp

/-- Przeliczenie strumienia w skali A_krat = h A. -/
theorem flux_scaled (A : OneForm) (N : ℕ) (a b : Fin 3) (x : X N) :
    flux (weightedLinks N (meshH N) A) a b x / meshH N ^ 2 =
      flux (linkSamples N A) a b x / meshH N := by
  have hh := (hpos N).ne'
  simp only [flux, weightedLinks, ← mul_add, ← mul_sub]
  field_simp

/-! ## Normy maksimum na zmiennych siatkach -/

section UniformMaxwell

/-- Błąd dywergencji pola w skali h², mierzony po podzieleniu przez h³. -/
def divDefect (A : OneForm) (N : ℕ) : X N → ℝ :=
  fun x => divergence (weightedLinks N (meshH N ^ 2) A) x / meshH N ^ 3 -
    divC A (physCoord N x)

/-- Błąd strumienia pola w skali h, mierzony po podzieleniu przez h². -/
def fluxDefect (A : OneForm) (N : ℕ) : Fin 3 → LinkArray (uniformDims N) :=
  fun a b x => flux (weightedLinks N (meshH N) A) a b x / meshH N ^ 2 -
    curlC A a b (face N a b (physCoord N x))

variable {A : OneForm} {M : ℝ}

/-- Norma maksimum po całym zbiorze węzłów. -/
theorem divDefect_bound (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 3 (A a))
    (hb : LinkBound 3 M A) (N : ℕ) : ‖divDefect A N‖ ≤ M * meshH N ^ 2 / 8 := by
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro x
  rw [divDefect, divergence_scaled]
  exact divergence_error hp hc hb N x

/-- Norma maksimum po wszystkich węzłach i wszystkich parach osi. -/
theorem fluxDefect_bound (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 3 (A a))
    (hb : LinkBound 3 M A) (N : ℕ) : ‖fluxDefect A N‖ ≤ M * meshH N ^ 2 / 12 := by
  refine (pi_norm_le_iff_of_nonempty _).mpr fun a =>
    (pi_norm_le_iff_of_nonempty _).mpr fun b =>
    (pi_norm_le_iff_of_nonempty _).mpr fun x => ?_
  rw [fluxDefect, flux_scaled]
  exact flux_error hp hc hb N a b x

/-- Obydwa operatory pierwszego rzędu Maxwella z jedną stałą dla wszystkich siatek. -/
theorem maxwell_uniform (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 3 (A a)) :
    ∃ B : ℝ, 0 ≤ B ∧ LinkBound 3 B A ∧ ∀ N,
      ‖divDefect A N‖ ≤ B * meshH N ^ 2 / 8 ∧
      ‖fluxDefect A N‖ ≤ B * meshH N ^ 2 / 12 := by
  obtain ⟨B,hB,hb⟩ := exists_link_bound (k := 3) hp hc
  exact ⟨B, hB, hb, fun N => ⟨divDefect_bound hp hc hb N, fluxDefect_bound hp hc hb N⟩⟩

/-- O(h²) oraz granice zerowe obu norm na zmiennych siatkach. -/
theorem maxwell_rates (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 3 (A a)) :
    MeshRate 2 (fun N => ‖divDefect A N‖) ∧ MeshRate 2 (fun N => ‖fluxDefect A N‖) := by
  obtain ⟨B, _, _, hb⟩ := maxwell_uniform hp hc
  constructor
  · refine meshRate_of_bound (C := B/8) (by decide) (fun _ => norm_nonneg _) fun N => ?_
    exact (hb N).1.trans_eq (by ring)
  · refine meshRate_of_bound (C := B/12) (by decide) (fun _ => norm_nonneg _) fun N => ?_
    exact (hb N).2.trans_eq (by ring)

end UniformMaxwell

/-! ## Złożenie różnic środkowych bez utraty rzędu

Dla pola klasy C⁴ od różnicy Dₐʰ odejmujemy pochodną ∂ₐ. Pochodna tej
reszty po współrzędnej b to dokładnie błąd Dₐʰ dla pola ∂ᵦf. Jest więc rzędu
drugiego, co przez twierdzenie o wartości średniej daje ten sam rząd dla
zewnętrznego ilorazu różnicowego Dᵦʰ. Twierdzenie Schwarza obsługuje przypadek
różnych osi. W przypadku równych osi ten sam rachunek daje drugą różnicę.
-/

section Partial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Y → E}

/-- Drugą pochodną cząstkową można odczytać z różniczki drugiego rzędu. -/
theorem partialD_twice (hc : ContDiff ℝ 2 f) (a b : Fin 3) (y : Y) :
    partialD (partialD f a) b y = fderiv ℝ (fderiv ℝ f) y (axis b) (axis a) := by
  have dh : Differentiable ℝ (fderiv ℝ f) :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have he := (hasDerivAt_line dh b y 0).clm_apply (hasDerivAt_const 0 (axis a))
  have heq : partialD f a = fun z => fderiv ℝ f z (axis a) :=
    funext (partialD_eq_fderiv (hc.differentiable two_ne_zero) a)
  rw [heq]
  simp only [shift_zero, partialD_eq_fderiv dh, map_zero, add_zero] at he
  exact he.deriv

/-- Symetria pochodnych mieszanych dla pól C². -/
theorem partialD_comm (hc : ContDiff ℝ 2 f) (a b : Fin 3) (y : Y) :
    partialD (partialD f a) b y = partialD (partialD f b) a y := by
  rw [partialD_twice hc, partialD_twice hc]
  exact (hc.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

end Partial

/-- Ograniczenie wybranych czwartych pochodnych ∂ₐ³∂ᵦ A_c. -/
def FourthBound (M : ℝ) (A : OneForm) : Prop :=
  ∀ b, LinkBound 3 M (fun c => partialD (A c) b)

/-- Stała potrzebna do kontroli złożenia pochodzi wyłącznie z okresowości i C⁴. -/
theorem exists_fourth_bound {A : OneForm} (hp : ∀ c, TorusPeriodic (A c))
    (hc : ∀ c, ContDiff ℝ 4 (A c)) : ∃ M : ℝ, 0 ≤ M ∧ FourthBound M A := by
  have he (b : Fin 3) : ∃ B, 0 ≤ B ∧ LinkBound 3 B (fun c => partialD (A c) b) :=
    exists_link_bound (k := 3) (fun c => periodic_partialD (hp c) b)
      (fun c => contDiff_partialD (k := 3) (hc c) b)
  choose C hC using he
  obtain ⟨M,hM⟩ := Finite.bddAbove_range C
  refine ⟨M, (hC 0).1.trans (hM (mem_range_self 0)), ?_⟩
  intro b a c y t ht
  exact ((hC b).2 a c y t ht).trans (hM (mem_range_self b))

/-- Pochodna różnicy po punkcie bazowym komutuje z przesuwaniem próbek. -/
theorem hasDerivAt_staggerD {f : Y → ℝ} (hc : Differentiable ℝ f) (h : ℝ)
    (a b : Fin 3) (y : Y) (t : ℝ) :
    HasDerivAt (line (staggerD h a f) b y)
      (staggerD h a (partialD f b) (shift y b t)) t := by
  have hd := ((hasDerivAt_line hc b (shift y a (h/2)) t).fun_sub
    (hasDerivAt_line hc b (shift y a (-(h/2))) t)).div_const h
  unfold line
  simp only [staggerD, shift_comm y b a]
  exact hd

/-- Ograniczenie normy ilorazu różnicowego przez normę pochodnej. -/
theorem staggerD_le_deriv {f : Y → ℝ} {d : ℝ → ℝ} {M h : ℝ} (hh : 0 < h)
    (b : Fin 3) (y : Y) (hd : ∀ t, HasDerivAt (line f b y) (d t) t)
    (hb : ∀ t, ‖d t‖ ≤ M) : ‖staggerD h b f y‖ ≤ M := by
  have hi := norm_image_sub_le_of_norm_deriv_le_segment' (a := -(h/2)) (b := h/2)
    (f := line f b y) (f' := d) (C := M) (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => hb t) (h/2) (right_mem_Icc.mpr (neg_le_self (half_pos hh).le))
  rw [staggerD, norm_div, Real.norm_eq_abs h, abs_of_pos hh, div_le_iff₀ hh]
  rw [show h/2 - -(h/2) = h by ring] at hi
  exact hi

/-- Błąd złożenia ilorazów na dowolnej parze osi, także gdy a=b. -/
theorem staggerD_twice_error {A : OneForm} {M : ℝ} (hc : ∀ c, ContDiff ℝ 4 (A c))
    (hb : FourthBound M A) (N : ℕ) (a b c : Fin 3) (y : Y) :
    ‖staggerD (meshH N) b (staggerD (meshH N) a (A c)) y - partialD (partialD (A c) a) b y‖ ≤
      M * meshH N ^ 2 / 12 := by
  let e (z : Y) := staggerD (meshH N) a (A c) z - partialD (A c) a z
  let d (t : ℝ) := staggerD (meshH N) a (partialD (A c) b) (shift y b t) -
    partialD (partialD (A c) b) a (shift y b t)
  have hc' (j i : Fin 3) : ContDiff ℝ 3 (partialD (A i) j) :=
    contDiff_partialD (k := 3) (hc i) j
  have he (t : ℝ) : HasDerivAt (line e b y) (d t) t := by
    have hg := (hasDerivAt_staggerD ((hc c).differentiable (by norm_num)) (meshH N) a b y t).fun_sub
      (hasDerivAt_line ((hc' a c).differentiable (by norm_num)) b y t)
    rw [partialD_comm ((hc c).of_le (by norm_num)) a b] at hg
    exact hg
  have hi := staggerD_le_deriv (f := e) (hpos N) b y he
    (fun t => staggerD_error_mesh (hc' b) (hb b) N a c (shift y b t))
  have ho := staggerD_error_mesh (hc' a) (hb a) N b c y
  have hr : staggerD (meshH N) b (staggerD (meshH N) a (A c)) y -
      partialD (partialD (A c) a) b y =
      staggerD (meshH N) b e y + (staggerD (meshH N) b (partialD (A c) a) y -
        partialD (partialD (A c) a) b y) := by
    unfold e staggerD
    ring
  rw [hr]
  exact ((norm_add_le _ _).trans (add_le_add hi ho)).trans_eq (by ring)

/-! ## Spójność operatora magnetycznego z równania Ampère'a

Dla próbek A w środkach łączy sprzężenie dwóch różnic ma środek na łączu
wyjściowym. W sumie po b składowa b=a znika dokładnie. Oszacowanie rzędu
drugiego dotyczy całego operatora magnetic, bez warunku poprzeczności pola.
-/

section Magnetic

/-- Różnicowa rotacja z dowolnym środkiem na nakryciu. -/
def curlH (h : ℝ) (A : OneForm) (a b : Fin 3) (y : Y) : ℝ :=
  staggerD h a (A b) y - staggerD h b (A a) y

/-- Operator ciągły o znaku ustalonym przez coDiv i flux w rdzeniu. -/
def magneticC (A : OneForm) (a : Fin 3) (y : Y) : ℝ :=
  ∑ b, partialD (curlC A a b) b y

/-- Błąd magnetyczny na wszystkich łączach po rekonstrukcji skali pola. -/
def magneticDefect (A : OneForm) (N : ℕ) : LinkArray (uniformDims N) :=
  fun a x => magnetic (weightedLinks N (meshH N) A) a x / (meshH N)^3 -
    magneticC A a (mid N a (physCoord N x))

variable {A : OneForm} {M : ℝ}

/-- Okresowość różnicowej rotacji przy każdym stałym h. -/
theorem periodic_curlH (hp : ∀ c, TorusPeriodic (A c)) (h : ℝ) (a b : Fin 3) :
    TorusPeriodic (curlH h A a b) := by
  intro y c
  have he (d : Fin 3) (z : Y) : A d (shift z c 1) = A d z := hp d z c
  simp only [curlH, staggerD, shift_comm y c a, shift_comm y c b, he]

/-- Wkład pojedynczego kierunku do operatora magnetycznego. -/
theorem diff_flux_eq (hp : ∀ c, TorusPeriodic (A c)) (N : ℕ) (a b : Fin 3) (x : X N) :
    diff b (flux (linkSamples N A) a b) x / (meshH N)^2 =
      staggerD (meshH N) b (curlH (meshH N) A a b) (mid N a (physCoord N x)) := by
  let h := meshH N
  let F := curlH h A a b
  have hpF : TorusPeriodic (fun z => F (face N a b z)) :=
    ((periodic_curlH hp h a b).shifted a (h/2)).shifted b (h/2)
  have he := hpF.before_eq N b x
  have hz : face N a b (shift (physCoord N x) b (-h)) =
      shift (mid N a (physCoord N x)) b (-(h/2)) := by
    rw [face_comm, face]
    simp only [mid_eq_shift, shift_comm (physCoord N x) b a, shift_add, h,
      show -meshH N + meshH N / 2 = -(meshH N / 2) by ring]
  rw [diff, sq, ← div_div, sub_div, flux_links_eq hp, flux_links_eq hp]
  change (F (face N a b (physCoord N x)) - F (face N a b (physCoord N (before b x)))) / h = _
  rw [he, hz, face_comm]
  rfl

/-- Rozpisanie zewnętrznej pochodnej rotacji w kolejności z bramki L6. -/
theorem partialD_curlC (hc : ∀ c, ContDiff ℝ 4 (A c)) (a b : Fin 3) (y : Y) :
    partialD (curlC A a b) b y =
      partialD (partialD (A b) a) b y - partialD (partialD (A a) b) b y := by
  have hd (c d : Fin 3) : Differentiable ℝ (partialD (A c) d) :=
    (contDiff_partialD (k := 3) (hc c) d).differentiable (by norm_num)
  have he := (hasDerivAt_line (hd b a) b y 0).fun_sub (hasDerivAt_line (hd a b) b y 0)
  rw [shift_zero] at he
  exact he.deriv

/-- Błąd jednej składowej pochodnej rotacji. -/
theorem staggerD_curlH_error (hc : ∀ c, ContDiff ℝ 4 (A c)) (hb : FourthBound M A)
    (N : ℕ) (a b : Fin 3) (y : Y) :
    ‖staggerD (meshH N) b (curlH (meshH N) A a b) y - partialD (curlC A a b) b y‖ ≤
      M * meshH N ^ 2 / 6 := by
  have he : staggerD (meshH N) b (curlH (meshH N) A a b) y =
      staggerD (meshH N) b (staggerD (meshH N) a (A b)) y -
      staggerD (meshH N) b (staggerD (meshH N) b (A a)) y := by
    unfold curlH staggerD
    ring
  rw [he, partialD_curlC hc, sub_sub_sub_comm]
  exact ((norm_sub_le _ _).trans (add_le_add (staggerD_twice_error hc hb N a b b y)
    (staggerD_twice_error hc hb N b b a y))).trans_eq (by ring)

/-- Suma po trzech osiach z jedną składową zerową. -/
theorem norm_sum_off_axis_le {g : Fin 3 → ℝ} (a : Fin 3) (hz : g a = 0)
    (hg : ∀ b, ‖g b‖ ≤ M) : ‖∑ b, g b‖ ≤ 2 * M := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hz, zero_add]
  refine (norm_sum_le_of_le (n := fun _ => M) _ (fun b _ => hg b)).trans_eq ?_
  simp [Finset.card_erase_of_mem]

/-- Oszacowanie w środku każdego łącza dla pełnej złożonej operacji coDiv ∘ flux. -/
theorem magnetic_error (hp : ∀ c, TorusPeriodic (A c)) (hc : ∀ c, ContDiff ℝ 4 (A c))
    (hb : FourthBound M A) (N : ℕ) (a : Fin 3) (x : X N) :
    ‖magnetic (linkSamples N A) a x / (meshH N)^2 -
      magneticC A a (mid N a (physCoord N x))‖ ≤ M * meshH N ^ 2 / 3 := by
  rw [magnetic, coDiv, magneticC, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (norm_sum_off_axis_le (M := M * meshH N ^ 2 / 6) a ?_ ?_).trans_eq (by ring)
  · rw [diff_flux_eq hp, partialD_curlC hc]
    simp [staggerD, curlH]
  · intro b
    rw [diff_flux_eq hp]
    exact staggerD_curlH_error hc hb N a b _

/-- Dokładne przeliczenie dla wejścia h A i wyjścia w skali h³. -/
theorem magnetic_scaled (A : OneForm) (N : ℕ) (a : Fin 3) (x : X N) :
    magnetic (weightedLinks N (meshH N) A) a x / (meshH N)^3 =
      magnetic (linkSamples N A) a x / (meshH N)^2 := by
  have hh := (hpos N).ne'
  simp only [magnetic, coDiv, diff, flux, weightedLinks, ← mul_add, ← mul_sub,
    ← Finset.mul_sum]
  field_simp

/-- Wspólna norma maksimum po wszystkich kierunkach i węzłach. -/
theorem magneticDefect_bound (hp : ∀ c, TorusPeriodic (A c)) (hc : ∀ c, ContDiff ℝ 4 (A c))
    (hb : FourthBound M A) (N : ℕ) :
    ‖magneticDefect A N‖ ≤ M * meshH N ^ 2 / 3 := by
  refine (pi_norm_le_iff_of_nonempty _).mpr fun a =>
    (pi_norm_le_iff_of_nonempty _).mpr fun x => ?_
  rw [magneticDefect, magnetic_scaled]
  exact magnetic_error hp hc hb N a x

/-- Dla każdego okresowego pola C⁴ istnieje stała niezależna od N. -/
theorem magnetic_uniform (hp : ∀ c, TorusPeriodic (A c)) (hc : ∀ c, ContDiff ℝ 4 (A c)) :
    ∃ B : ℝ, 0 ≤ B ∧ FourthBound B A ∧ ∀ N,
      ‖magneticDefect A N‖ ≤ B * meshH N ^ 2 / 3 := by
  obtain ⟨B,hB,hb⟩ := exists_fourth_bound hp hc
  exact ⟨B,hB,hb,magneticDefect_bound hp hc hb⟩

/-- Jednostajny rząd drugi i granica zerowa pełnego błędu magnetycznego. -/
theorem magnetic_rate (hp : ∀ c, TorusPeriodic (A c)) (hc : ∀ c, ContDiff ℝ 4 (A c)) :
    MeshRate 2 (fun N => ‖magneticDefect A N‖) := by
  obtain ⟨B,_,_,hb⟩ := magnetic_uniform hp hc
  refine meshRate_of_bound (C := B/3) (by decide) (fun _ => norm_nonneg _) fun N => ?_
  exact (hb N).trans_eq (by ring)

end Magnetic

end SeedCore.L6_LocalConsistency.Local
end

/-! ## Transport przez dokładną całkę potencjału po krawędzi

Oprócz kwadratury środkowej rozważamy dokładną holonomię U(1).
Przekształcenie potencjału o gradient daje dokładne gaugeLinks na siatce.
Dla rzeczywistego A nie ma wzrostu normy pod wpływem fazy. Każde
różniczkowanie krzywej transportu daje kolejną pochodną kowariantną.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LocalConsistency.Local

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier (mid)
open Set Filter Topology

section Integrals

/-- Całka ze znakiem wzdłuż osi a, od y do y+s eₐ. -/
def edgeInt (A : OneForm) (a : Fin 3) (y : Y) (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, line (A a) a y u

/-- Tablica dokładnych całek po zorientowanych łączach. -/
def integralLinks (N : ℕ) (A : OneForm) : LinkArray (uniformDims N) :=
  fun a x => edgeInt A a (physCoord N x) (meshH N)

/-- Dokładny transport z końca odcinka z powrotem do punktu bazowego. -/
def parallelCurve (q : ℝ) (A : OneForm) (ψ : Y → SeedPair) (a : Fin 3)
    (y : Y) (s : ℝ) : SeedPair :=
  fourierPhase (-(q * edgeInt A a y s)) • ψ (shift y a s)

/-- Dodanie gradientu do ciągłego potencjału. -/
def addGauge (χ : Y → ℝ) (A : OneForm) : OneForm :=
  fun a y => A a y + partialD χ a y

variable {A : OneForm} {ψ : Y → SeedPair}

/-- Całka po krawędzi dziedziczy okresowość względem jej początku. -/
theorem periodic_edgeInt (hp : ∀ a, TorusPeriodic (A a)) (a : Fin 3) :
    TorusPeriodic (edgeInt A a) := by
  intro y b
  have he : line (A a) a (shift y b 1) = line (A a) a y :=
    funext fun t => (hp a).shifted a t y b
  funext s
  rw [edgeInt, edgeInt, he]

/-- Zmiana orientacji krawędzi odwraca znak całki. -/
theorem edgeInt_reverse (A : OneForm) (a : Fin 3) (y : Y) (h : ℝ) :
    edgeInt A a (shift y a (-h)) h = -edgeInt A a y (-h) := by
  have he : line (A a) a (shift y a (-h)) = fun s => line (A a) a y (-h + s) := by
    funext t
    rw [line, shift_add, line]
  rw [edgeInt, edgeInt, he, intervalIntegral.integral_comp_add_left, add_zero, neg_add_cancel,
    intervalIntegral.integral_symm]

/-- Pochodna całki po zmiennym końcu. -/
theorem hasDerivAt_edgeInt (hc : ∀ a, Continuous (A a)) (a : Fin 3) (y : Y) (s : ℝ) :
    HasDerivAt (edgeInt A a y) (A a (shift y a s)) s := by
  have hg : Continuous (line (A a) a y) :=
    (hc a).comp ((contDiff_shift a 1).continuous.comp
      (show Continuous (fun t : ℝ => (y,t)) from continuous_const.prodMk continuous_id))
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

/-- Dodanie gradientu zmienia całkę o różnicę potencjału skalarnego na końcach. -/
theorem edgeInt_addGauge {χ : Y → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hc : ∀ a, Continuous (A a)) (a : Fin 3) (y : Y) (s : ℝ) :
    edgeInt (addGauge χ A) a y s =
      edgeInt A a y s + (χ (shift y a s) - χ y) := by
  have hf : Continuous (fun t => shift y a t) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_shift y a t).continuousAt
  have h₁ : Continuous (line (A a) a y) := (hc a).comp hf
  have h₂ : Continuous (line (partialD χ a) a y) :=
    (contDiff_partialD (k := 0) hχ a).continuous.comp hf
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (f := line χ a y) (f' := line (partialD χ a) a y)
    (fun t _ => hasDerivAt_line (hχ.differentiable one_ne_zero) a y t)
    (h₂.intervalIntegrable 0 s)
  change (∫ t in (0 : ℝ)..s, line (A a) a y t + line (partialD χ a) a y t) = _
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable 0 s) (h₂.intervalIntegrable 0 s),
    hI, edgeInt]
  simp only [line, shift_zero]

/-- Dokładna zgodność transformacji cechowania kontinuum z operatorem L4 na każdym łączu. -/
theorem integralLinks_gauge {χ : Y → ℝ} (hχp : TorusPeriodic χ) (hχc : ContDiff ℝ 1 χ)
    (hc : ∀ a, Continuous (A a)) (N : ℕ) :
    integralLinks N (addGauge χ A) = gaugeLinks (fun x => χ (physCoord N x)) (integralLinks N A) := by
  funext a x
  rw [integralLinks, edgeInt_addGauge hχc hc, gaugeLinks, hχp.after_eq, integralLinks]

/-- Dokładna kowariancja całego hamiltonianu dla próbkowanego cechowania. -/
theorem diracWilsonH_integral_gauge {χ : Y → ℝ} (hχp : TorusPeriodic χ) (hχc : ContDiff ℝ 1 χ)
    (hc : ∀ a, Continuous (A a)) (m r q : ℝ) (N : ℕ) (Φ : DiracField (uniformDims N)) (x : X N) :
    diracWilsonH (meshH N * m) r q (integralLinks N (addGauge χ A))
      (gaugeSpinor q (fun z => χ (physCoord N z)) Φ) x =
    gaugeSpinor q (fun z => χ (physCoord N z))
      (diracWilsonH (meshH N * m) r q (integralLinks N A) Φ) x := by
  rw [integralLinks_gauge hχp hχc hc, diracWilsonH_gauge_covariant]

/-- Początek krzywej jest równy wartości wyjściowej spinora. -/
theorem parallel_origin (q : ℝ) (A : OneForm) (ψ : Y → SeedPair) (a : Fin 3) (y : Y) :
    parallelCurve q A ψ a y 0 = ψ y := by
  simp [parallelCurve, edgeInt, shift_zero, fourierPhase]

/-- Faza dokładnego transportu zachowuje normę pary. -/
theorem norm_parallelCurve (q : ℝ) (A : OneForm) (ψ : Y → SeedPair)
    (a : Fin 3) (y : Y) (s : ℝ) :
    ‖parallelCurve q A ψ a y s‖ = ‖ψ (shift y a s)‖ := by
  simp [parallelCurve, fourierPhase, norm_smul, Complex.norm_exp]

/-- Różniczkowanie transportu w dowolnym s daje transport pochodnej kowariantnej. -/
theorem hasDerivAt_parallel (q : ℝ) (hc : ∀ a, Continuous (A a)) (hψ : Differentiable ℝ ψ)
    (a : Fin 3) (y : Y) (s : ℝ) :
    HasDerivAt (parallelCurve q A ψ a y) (parallelCurve q A (covD q A ψ a) a y s) s := by
  have he := ((((hasDerivAt_edgeInt hc a y s).const_mul q).neg.ofReal_comp).mul_const
    Complex.I).cexp
  have hv := hasDerivAt_line hψ a y s
  refine (he.smul hv).congr_deriv ?_
  simp only [parallelCurve, fourierPhase, covD, line, Pi.neg_apply, Complex.ofReal_neg,
    neg_mul, mul_neg, neg_smul, smul_add, smul_neg, smul_smul, sub_eq_add_neg]

/-- Dla A klasy C² całka po zmiennym odcinku jest klasy C³ względem jego długości. -/
theorem contDiff_edgeInt (hc : ∀ a, ContDiff ℝ 2 (A a)) (a : Fin 3) (y : Y) :
    ContDiff ℝ 3 (edgeInt A a y) := by
  have hd := hasDerivAt_edgeInt (A := A) (fun i => (hc i).continuous) a y
  have he : deriv (edgeInt A a y) = line (A a) a y := funext fun s => (hd s).deriv
  refine (contDiff_succ_iff_deriv (n := 2)).mpr
    ⟨fun s => (hd s).differentiableAt, ?_, ?_⟩
  · intro hn
    norm_num at hn
  · rw [he]
    exact contDiff_line (k := 2) (hc a) a y

/-- Klasa C³ transportu wymaga jedynie dwóch ciągłych pochodnych A. -/
theorem contDiff_parallel (q : ℝ) (hc : ∀ a, ContDiff ℝ 2 (A a)) (hψ : ContDiff ℝ 3 ψ)
    (a : Fin 3) (y : Y) : ContDiff ℝ 3 (parallelCurve q A ψ a y) := by
  have he : ContDiff ℝ 3 (fun s => -(q * edgeInt A a y s)) :=
    (contDiff_const.mul (contDiff_edgeInt hc a y)).neg
  have hu : ContDiff ℝ 3 (fun s => ((-(q * edgeInt A a y s) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp he
  exact (hu.mul (contDiff_const (c := Complex.I))).cexp.smul (contDiff_line (k := 3) hψ a y)

end Integrals

/-! ## Stałe z czystych pochodnych kowariantnych

Dla dokładnej całki łącza k-ta pochodna po kroku jest transportem
Dₐᵏψ z końca odcinka. Pozwala to odczytać stałe Taylora bez zależności
od długości krawędzi i bez potrzeby trzeciej pochodnej potencjału.
-/

section Covariant

/-- Iterujemy pochodną kowariantną w ustalonej osi a. -/
def covPower (q : ℝ) (A : OneForm) (ψ : Y → SeedPair) (a : Fin 3) : ℕ → Y → SeedPair
  | 0 => ψ
  | k+1 => covD q A (covPower q A ψ a k) a

/-- Jednostajna norma k-tej pochodnej kowariantnej dla pary Weyla. -/
def CovBound (k : ℕ) (M q : ℝ) (A : OneForm) (ψ : Y → SeedPair) : Prop :=
  ∀ a y, ‖covPower q A ψ a k y‖ ≤ M

/-- Jednostajna norma k-tej pochodnej kowariantnej dla obu chiralności. -/
def CovSpinBound (k : ℕ) (M q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor) : Prop :=
  CovBound k M q A (fun y => (Ψ y).1) ∧ CovBound k M q A (fun y => (Ψ y).2)

variable {A : OneForm} {ψ : Y → SeedPair} {Ψ : Y → DiracSpinor} {q M : ℝ}

/-- Ciągłe okresowe rodziny pól z indeksem skończonym mają wspólne ograniczenie normy. -/
theorem exists_field_bound {E ι : Type*} [NormedAddCommGroup E] [Finite ι] (F : ι → Y → E)
    (hp : ∀ i, TorusPeriodic (F i)) (hc : ∀ i, Continuous (F i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i y, ‖F i y‖ ≤ B := by
  have hs : IsCompact (Icc (0 : Y) 1) := isCompact_Icc
  choose B hB using fun i => hs.exists_bound_of_continuousOn (hc i).continuousOn
  obtain ⟨C,hC⟩ := Finite.bddAbove_range B
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro i y
  rw [← (hp i).fract y]
  exact (hB i _ ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩).trans
    ((hC (mem_range_self i)).trans (le_max_right _ _))

/-- Jednorazowe różniczkowanie kowariantne traci jedną pochodną spinora. -/
theorem contDiff_covD {k : ℕ} (q : ℝ) (hc : ∀ a, ContDiff ℝ k (A a))
    (hψ : ContDiff ℝ (k + 1 : ℕ) ψ) (a : Fin 3) : ContDiff ℝ k (covD q A ψ a) := by
  have hz : ContDiff ℝ k (fun y => ((q * A a y : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hc a))
  have hs : ContDiff ℝ k ψ := hψ.of_le (by simp)
  exact (contDiff_partialD hψ a).sub ((hz.mul (contDiff_const (c := Complex.I))).smul hs)

/-- Okresowość krotnej pochodnej wynika z okresowości obu pól. -/
theorem periodic_covPower (q : ℝ) (hp : ∀ a, TorusPeriodic (A a)) (hψ : TorusPeriodic ψ)
    (a : Fin 3) (k : ℕ) : TorusPeriodic (covPower q A ψ a k) := by
  induction k with
  | zero => exact hψ
  | succ k ih =>
    intro y b
    rw [covPower, covD, covD, periodic_partialD ih a y b, hp a y b, ih y b]

/-- Dla A klasy C² i ψ klasy C³ wszystkie używane pochodne kowariantne są ciągłe. -/
theorem contDiff_covPower (q : ℝ) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hψ : ContDiff ℝ 3 ψ) (a : Fin 3) (k : ℕ) (hk : k ≤ 3) :
    ContDiff ℝ (3-k : ℕ) (covPower q A ψ a k) := by
  induction k with
  | zero => exact hψ
  | succ k ih =>
    have h₁ := ih (by omega)
    rw [show 3-k = 3-(k+1)+1 by omega] at h₁
    rw [covPower]
    exact contDiff_covD (k := 3-(k+1)) q (fun b => (hc b).of_le (by norm_cast; omega)) h₁ a

/-- Dokładny wzór na pochodne krzywej do rzędu trzeciego włącznie. -/
theorem iteratedDeriv_parallel (q : ℝ) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hψ : ContDiff ℝ 3 ψ) (a : Fin 3) (y : Y) (k : ℕ) (hk : k ≤ 3) :
    iteratedDeriv k (parallelCurve q A ψ a y) =
      parallelCurve q A (covPower q A ψ a k) a y := by
  induction k with
  | zero => rw [iteratedDeriv_zero, covPower]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih (by omega), covPower]
    have hD := (contDiff_covPower q hc hψ a k (by omega)).differentiable (by norm_cast; omega)
    funext s
    exact (hasDerivAt_parallel q (fun b => (hc b).continuous) hD a y s).deriv

/-- Ograniczenia pochodnych Dₐᵏψ wystarczają na całej rzeczywistej osi s. -/
theorem parallel_derivative_bound {k : ℕ} (hk : k ≤ 3) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hψ : ContDiff ℝ 3 ψ) (hb : CovBound k M q A ψ) (a : Fin 3) (y : Y) (s : ℝ) :
    ‖iteratedDeriv k (parallelCurve q A ψ a y) s‖ ≤ M := by
  rw [iteratedDeriv_parallel q hc hψ a y k hk, norm_parallelCurve]
  exact hb a _

/-- Stała dla jednej pary pochodzi ze zwartości komórki podstawowej. -/
theorem exists_cov_bound (k : ℕ) (hk : k ≤ 3) (q : ℝ) (hp : ∀ a, TorusPeriodic (A a))
    (hc : ∀ a, ContDiff ℝ 2 (A a)) (hψp : TorusPeriodic ψ) (hψc : ContDiff ℝ 3 ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ CovBound k B q A ψ :=
  exists_field_bound (fun a => covPower q A ψ a k) (fun a => periodic_covPower q hp hψp a k)
    (fun a => (contDiff_covPower q hc hψc a k hk).continuous)

/-- Wspólna stała obu chiralności dla dokładnej całki łącza. -/
theorem exists_cov_spin_bound (k : ℕ) (hk : k ≤ 3) (q : ℝ) (hp : ∀ a, TorusPeriodic (A a))
    (hc : ∀ a, ContDiff ℝ 2 (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ CovSpinBound k B q A Ψ := by
  obtain ⟨L,hL,h₁⟩ := exists_cov_bound k hk q hp hc
    (fun y a => congrArg Prod.fst (hΨp y a)) hΨc.fst
  obtain ⟨R,_,h₂⟩ := exists_cov_bound k hk q hp hc
    (fun y a => congrArg Prod.snd (hΨp y a)) hΨc.snd
  exact ⟨max L R, hL.trans (le_max_left _ _),
    fun a y => (h₁ a y).trans (le_max_left _ _),
    fun a y => (h₂ a y).trans (le_max_right _ _)⟩

end Covariant

/-! ## Spójność Diraca–Wilsona z całkami po łączach

Dla dokładnej holonomii nie ma błędu kwadratury i wystarcza potencjał C².
Stałe w nierównościach zależą tylko od norm drugiej i trzeciej osiowej
pochodnej kowariantnej spinora. Wyniki są lokalne w czasie i jednostajne
na całej siatce. Nie wymagają rozwiązania sprzężonego układu ewolucji.
-/

section Operators

variable {A : OneForm} {ψ : Y → SeedPair} {Ψ : Y → DiracSpinor} {q M M₂ M₃ : ℝ}

/-- Dodatni koniec krzywej to dokładny transport sąsiada naprzód. -/
theorem integral_forward (q : ℝ) (A : OneForm) (hψ : TorusPeriodic ψ)
    (N : ℕ) (a : Fin 3) (x : X N) :
    star (gridLink q (integralLinks N A) a x) • pairSamples N ψ (after a x) =
      parallelCurve q A ψ a (physCoord N x) (meshH N) := by
  rw [pairSamples, hψ.after_eq, parallelCurve, phase_neg]
  rfl

/-- Ujemny koniec bierze całkę po łączu sąsiada wstecz z odwróconą orientacją. -/
theorem integral_backward (q : ℝ) (hp : ∀ a, TorusPeriodic (A a)) (hψ : TorusPeriodic ψ)
    (N : ℕ) (a : Fin 3) (x : X N) :
    gridLink q (integralLinks N A) a (before a x) • pairSamples N ψ (before a x) =
      parallelCurve q A ψ a (physCoord N x) (-meshH N) := by
  rw [gridLink, integralLinks, (periodic_edgeInt hp a).before_eq, edgeInt_reverse, mul_neg,
    pairSamples, hψ.before_eq, parallelCurve]

/-- Nierówność Taylora dla pojedynczej różnicy z dokładnym transportem. -/
theorem covDiff_integral_error (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hψp : TorusPeriodic ψ) (hψc : ContDiff ℝ 3 ψ) (hb : CovBound 3 M q A ψ)
    (N : ℕ) (a : Fin 3) (x : X N) :
    ‖(meshH N)⁻¹ • covDiff q (integralLinks N A) a (pairSamples N ψ) x -
      covD q A ψ a (physCoord N x)‖ ≤ M * meshH N ^ 2 / 6 := by
  let y := physCoord N x
  have he : (meshH N)⁻¹ • covDiff q (integralLinks N A) a (pairSamples N ψ) x =
      centered (meshH N) (parallelCurve q A ψ a y) := by
    rw [covDiff, integral_forward q A hψp, integral_backward q hp hψp, centered]
    have htwo : ∀ v : SeedPair, (2 : ℂ)⁻¹ • v = (2 : ℝ)⁻¹ • v := by
      intro v
      simpa using Complex.coe_smul ((2 : ℝ)⁻¹) v
    rw [htwo, smul_smul, mul_inv_rev]
  have hd := (hasDerivAt_parallel q (A := A) (fun b => (hc b).continuous)
    (hψc.differentiable (by norm_num)) a y 0).deriv
  rw [parallel_origin] at hd
  rw [he, ← hd]
  exact centered_error (hpos N) (contDiff_parallel q hc hψc a y)
    (fun s _ => parallel_derivative_bound (by decide) hc hψc hb a y s)

/-- Oszacowanie laplasjanu Wilsona przez drugą pochodną kowariantną. -/
theorem wilsonLap_integral_bound (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hψp : TorusPeriodic ψ) (hψc : ContDiff ℝ 3 ψ) (hb : CovBound 2 M q A ψ)
    (N : ℕ) (x : X N) :
    ‖(meshH N)⁻¹ • wilsonLap q (integralLinks N A) (pairSamples N ψ) x‖ ≤
      3 * (M * meshH N) := by
  rw [wilsonLap, Finset.smul_sum]
  refine norm_sum_three_le fun a => ?_
  have hi := wilsonAxis_bound (hpos N)
    ((contDiff_parallel q hc hψc a (physCoord N x)).of_le (by norm_num))
    (fun s _ => parallel_derivative_bound (by decide) hc hψc hb a (physCoord N x) s)
  rw [integral_forward q A hψp, integral_backward q hp hψp]
  rw [wilsonAxis, parallel_origin] at hi
  simpa only [two_smul, pairSamples] using hi

/-- Oba bloki jednego sektora chiralnego z dokładnym transportem. -/
theorem chiral_integral_error {φ : Y → SeedPair} (m r s : ℝ) (hs : |s| = 1)
    (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hψp : TorusPeriodic ψ) (hψc : ContDiff ℝ 3 ψ) (hφp : TorusPeriodic φ) (hφc : ContDiff ℝ 3 φ)
    (hb₂ : CovBound 2 M₂ q A φ) (hb₃ : CovBound 3 M₃ q A ψ) (N : ℕ) (x : X N) :
    ‖(meshH N)⁻¹ • (weylKin s q (integralLinks N A) (pairSamples N ψ) x +
      massWilsonOp (meshH N * m) r q (integralLinks N A) (pairSamples N φ) x) -
      (weylC s q A ψ (physCoord N x) + (m : ℂ) • φ (physCoord N x))‖ ≤
      diracBound M₂ M₃ r (meshH N) := by
  have hk := weylKin_axis_sum s N (integralLinks N A) x
    (fun a => covDiff_integral_error hp hc hψp hψc hb₃ N a x)
  rw [hs, one_mul] at hk
  have hw := massWilsonOp_lap_bound m r N (integralLinks N A) x
    (wilsonLap_integral_bound hp hc hφp hφc hb₂ N x)
  rw [smul_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hk hw)

/-- Oszacowanie w każdym węźle dla dokładnej całki potencjału po łączu. -/
theorem diracWilsonH_integral_error (m r : ℝ) (hp : ∀ a, TorusPeriodic (A a))
    (hc : ∀ a, ContDiff ℝ 2 (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ)
    (hb₂ : CovSpinBound 2 M₂ q A Ψ) (hb₃ : CovSpinBound 3 M₃ q A Ψ)
    (N : ℕ) (x : X N) :
    ‖(meshH N)⁻¹ • diracWilsonH (meshH N * m) r q (integralLinks N A) (spinSamples N Ψ) x -
      diracC m q A Ψ (physCoord N x)‖ ≤ diracBound M₂ M₃ r (meshH N) := by
  have hL : TorusPeriodic (fun y => (Ψ y).1) := fun y a => congrArg Prod.fst (hΨp y a)
  have hR : TorusPeriodic (fun y => (Ψ y).2) := fun y a => congrArg Prod.snd (hΨp y a)
  rw [Prod.norm_def]
  apply max_le
  · exact chiral_integral_error m r 1 (by norm_num) hp hc hL hΨc.fst hR hΨc.snd hb₂.2 hb₃.1 N x
  · exact chiral_integral_error m r (-1) (by norm_num) hp hc hR hΨc.snd hL hΨc.fst hb₂.1 hb₃.2 N x

/-- Wspólne stałe B₂, B₃ na wszystkich węzłach dla A klasy C² i Ψ klasy C³. -/
theorem diracWilsonH_integral_uniform (q : ℝ) (hp : ∀ a, TorusPeriodic (A a))
    (hc : ∀ a, ContDiff ℝ 2 (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ) :
    ∃ B₂ B₃ : ℝ, 0 ≤ B₂ ∧ 0 ≤ B₃ ∧ CovSpinBound 2 B₂ q A Ψ ∧ CovSpinBound 3 B₃ q A Ψ ∧
      ∀ (m r : ℝ) (N : ℕ), ‖diracDefect m r q A Ψ N (integralLinks N A)‖ ≤
        B₃ * meshH N ^ 2 / 2 + 3 * |r| * B₂ * meshH N / 2 := by
  obtain ⟨B₂,h₂,b₂⟩ := exists_cov_spin_bound 2 (by decide) q hp hc hΨp hΨc
  obtain ⟨B₃,h₃,b₃⟩ := exists_cov_spin_bound 3 (by decide) q hp hc hΨp hΨc
  refine ⟨B₂,B₃,h₂,h₃,b₂,b₃,fun m r N => (pi_norm_le_iff_of_nonempty _).mpr fun x => ?_⟩
  rw [diracDefect, recovered_dirac]
  exact diracWilsonH_integral_error m r hp hc hΨp hΨc b₂ b₃ N x

/-- Rząd pierwszy dla pełnego H i drugi dla r=0, z dokładnym cechowaniem na siatce. -/
theorem diracWilsonH_integral_rates (m r q : ℝ) (hp : ∀ a, TorusPeriodic (A a))
    (hc : ∀ a, ContDiff ℝ 2 (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ) :
    MeshRate 1 (fun N => ‖diracDefect m r q A Ψ N (integralLinks N A)‖) ∧
    MeshRate 2 (fun N => ‖diracDefect m 0 q A Ψ N (integralLinks N A)‖) := by
  obtain ⟨_, _, _, h₃, _, _, hb⟩ := diracWilsonH_integral_uniform q hp hc hΨp hΨc
  exact dirac_rates_of_bound (u := fun s N => ‖diracDefect m s q A Ψ N (integralLinks N A)‖)
    h₃ (fun _ _ => norm_nonneg _) (hb m) r

end Operators

end SeedCore.L6_LocalConsistency.Local
end

/-! ## Wyraz wiodący błędu Wilsona i ostrość pierwszego rzędu

Dla dokładnej całki potencjału z dowolnym q, a więc także dla dowolnych
łączy przy q=0, błąd po odjęciu h razy jawny operator ciągły ma rząd drugi.
Wyraz wiodący zależy od sumy drugich pochodnych kowariantnych przeciwnej
chiralności. Jeżeli jest niezerowy w początku, pierwszy rząd jest optymalny.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LocalConsistency.Local

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open Set Filter Topology Asymptotics

/-- Jawny wyraz wiodący −h f''(0) oraz oszacowanie reszty przy trzech pochodnych. -/
theorem wilsonAxis_leading {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {h M : ℝ} (hh : 0 < h) (hf : ContDiff ℝ 3 f)
    (hb : ∀ s, |s| ≤ h → ‖iteratedDeriv 3 f s‖ ≤ M) :
    ‖wilsonAxis h f - h • (-iteratedDeriv 2 f 0)‖ ≤ M * h^2 / 3 := by
  have hd : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hD (t : ℝ) (ht : t ∈ Ico 0 h) :
      ‖deriv f t - deriv f (-t) - (2*t) • deriv (deriv f) 0‖ ≤ M * t^2 := by
    rcases ht.1.eq_or_lt with he | hp
    · subst t
      simp
    have hu := centered_error_C2 (f := deriv f) (M := M) hp hd
      (fun s hs => by simpa only [iteratedDeriv_succ'] using hb s (hs.trans ht.2.le))
    have ht' : 0 < 2*t := by positivity
    rw [centered, ← inv_smul_smul₀ ht'.ne' (deriv (deriv f) 0), ← smul_sub,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht'), inv_mul_le_iff₀ ht'] at hu
    exact hu.trans_eq (by ring)
  have he : ‖(2 : ℝ) • f 0 - f h - f (-h) + h^2 • deriv (deriv f) 0‖ ≤ M * h^3 / 3 := by
    refine norm_le_majorant (f := fun t => (2 : ℝ) • f 0 - f t - f (-t) + t^2 • deriv (deriv f) 0)
      (d := fun t => -deriv f t - -deriv f (-t) + (2*t) • deriv (deriv f) 0)
      (B := fun t => M * t^3 / 3) (B' := fun t => M * t^2) hh.le ?_ ?_ ?_ ?_
    · intro t _
      have hF := hf.differentiable (by norm_num)
      have hs : HasDerivAt (fun v : ℝ => v^2) (2*t) t := by
        exact ((hasDerivAt_id' t).pow 2).congr_deriv (by norm_num)
      exact (((hF t).hasDerivAt.const_sub _).sub
        (hasDerivAt_reflect (hF (-t)).hasDerivAt)).add (hs.smul_const _)
    · intro t
      exact ((((hasDerivAt_id' t).pow 3).const_mul M).div_const 3).congr_deriv
        (by norm_num; ring)
    · simp [two_smul]
    · intro t ht
      rw [show -deriv f t - -deriv f (-t) + (2*t) • deriv (deriv f) 0 =
        -(deriv f t - deriv f (-t) - (2*t) • deriv (deriv f) 0) by abel, norm_neg]
      exact hD t ht
  have hd₂ : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [wilsonAxis, hd₂, smul_neg, sub_neg_eq_add, ← inv_smul_smul₀ hh.ne' (h • deriv (deriv f) 0),
    ← smul_add, smul_smul h h, ← sq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hh), inv_mul_le_iff₀ hh]
  exact he.trans_eq (by ring)

/-- Dodatni laplasjan kowariantny jednej pary, z minusem przed sumą Dₐ². -/
def positiveCovLap (q : ℝ) (A : OneForm) (ψ : Y → SeedPair) (y : Y) : SeedPair :=
  ∑ a, -covPower q A ψ a 2 y

/-- Współczynnik h w błędzie całego hamiltonianu. Bloki masowe zamieniają chiralności. -/
def wilsonLead (r q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor) (y : Y) : DiracSpinor :=
  ((r/2) • positiveCovLap q A (fun z => (Ψ z).2) y,
   (r/2) • positiveCovLap q A (fun z => (Ψ z).1) y)

variable {A : OneForm} {ψ : Y → SeedPair} {Ψ : Y → DiracSpinor} {q M : ℝ}

/-- Zsumowanie reszt trzech osi dla laplasjanu faktycznego operatora L4. -/
theorem wilsonLap_leading (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hψp : TorusPeriodic ψ) (hψc : ContDiff ℝ 3 ψ) (hb : CovBound 3 M q A ψ)
    (N : ℕ) (x : X N) :
    ‖(meshH N)⁻¹ • wilsonLap q (integralLinks N A) (pairSamples N ψ) x -
      meshH N • positiveCovLap q A ψ (physCoord N x)‖ ≤ M * meshH N ^ 2 := by
  rw [wilsonLap, positiveCovLap, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_three_le (M := M * meshH N ^ 2 / 3) fun a => ?_).trans_eq (by ring)
  have hi := wilsonAxis_leading (hpos N) (contDiff_parallel q hc hψc a (physCoord N x))
    (fun s _ => parallel_derivative_bound (by decide) hc hψc hb a (physCoord N x) s)
  rw [integral_forward q A hψp, integral_backward q hp hψp]
  rw [wilsonAxis, iteratedDeriv_parallel q hc hψc _ _ 2 (by decide),
    parallel_origin, parallel_origin] at hi
  simpa only [two_smul, pairSamples] using hi

/-- Wyraz liniowy w h w bloku masowym i reszta rzędu drugiego. -/
theorem massWilsonOp_leading (m r : ℝ) (hp : ∀ a, TorusPeriodic (A a))
    (hc : ∀ a, ContDiff ℝ 2 (A a)) (hψp : TorusPeriodic ψ) (hψc : ContDiff ℝ 3 ψ)
    (hb : CovBound 3 M q A ψ) (N : ℕ) (x : X N) :
    ‖(meshH N)⁻¹ • massWilsonOp (meshH N * m) r q (integralLinks N A) (pairSamples N ψ) x -
      (m : ℂ) • ψ (physCoord N x) - meshH N • ((r/2) • positiveCovLap q A ψ (physCoord N x))‖ ≤
      |r| * M * meshH N ^ 2 / 2 := by
  rw [massWilsonOp, smul_add, Complex.coe_smul, smul_smul, inv_mul_cancel_left₀ (hpos N).ne',
    Complex.coe_smul m, show pairSamples N ψ x = ψ (physCoord N x) by rfl, add_sub_cancel_left,
    Complex.coe_smul (r/2), smul_comm (meshH N)⁻¹ (r/2), smul_comm (meshH N) (r/2), ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (wilsonLap_leading hp hc hψp hψc hb N x)
    (by positivity : 0 ≤ |r| / 2)).trans_eq (by ring)

/-- Dodanie błędu kinetyki jednej pary do reszty przeciwległego bloku Wilsona. -/
theorem chiral_leading {φ : Y → SeedPair} (m r s : ℝ) (hs : |s| = 1)
    (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hψp : TorusPeriodic ψ) (hψc : ContDiff ℝ 3 ψ) (hφp : TorusPeriodic φ) (hφc : ContDiff ℝ 3 φ)
    (hb : CovBound 3 M q A ψ) (hb' : CovBound 3 M q A φ) (N : ℕ) (x : X N) :
    ‖(meshH N)⁻¹ • (weylKin s q (integralLinks N A) (pairSamples N ψ) x +
      massWilsonOp (meshH N * m) r q (integralLinks N A) (pairSamples N φ) x) -
      (weylC s q A ψ (physCoord N x) + (m : ℂ) • φ (physCoord N x)) -
      meshH N • ((r/2) • positiveCovLap q A φ (physCoord N x))‖ ≤
      (1 + |r|) * M * meshH N ^ 2 / 2 := by
  have hk := weylKin_axis_sum s N (integralLinks N A) x
    (fun a => covDiff_integral_error hp hc hψp hψc hb N a x)
  rw [hs, one_mul] at hk
  have hw := massWilsonOp_leading m r hp hc hφp hφc hb' N x
  rw [smul_add, add_sub_add_comm, add_sub_assoc]
  exact ((norm_add_le _ _).trans (add_le_add hk hw)).trans_eq (by ring)

/-- Rozwinięcie na całej siatce, z jawną stałą zależną od trzecich pochodnych
kowariantnych. Po odjęciu h razy wyraz Wilsona błąd jest rzędu drugiego. -/
theorem diracWilsonH_leading (m r : ℝ) (hp : ∀ a, TorusPeriodic (A a))
    (hc : ∀ a, ContDiff ℝ 2 (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ)
    (hb : CovSpinBound 3 M q A Ψ) (N : ℕ) :
    ‖diracDefect m r q A Ψ N (integralLinks N A) - meshH N • spinSamples N (wilsonLead r q A Ψ)‖ ≤
      (1 + |r|) * M * meshH N ^ 2 / 2 := by
  have hL : TorusPeriodic (fun y => (Ψ y).1) := fun y a => congrArg Prod.fst (hΨp y a)
  have hR : TorusPeriodic (fun y => (Ψ y).2) := fun y a => congrArg Prod.snd (hΨp y a)
  refine (pi_norm_le_iff_of_nonempty _).mpr fun x => ?_
  rw [Pi.sub_apply, Pi.smul_apply, diracDefect, recovered_dirac, Prod.norm_def]
  exact max_le
    (chiral_leading m r 1 (by norm_num) hp hc hL hΨc.fst hR hΨc.snd hb.1 hb.2 N x)
    (chiral_leading m r (-1) (by norm_num) hp hc hR hΨc.snd hL hΨc.fst hb.2 hb.1 N x)

/-- Wersja swobodna bez jakiegokolwiek ograniczenia na tablicę potencjałów. -/
theorem diracWilsonH_free_leading (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ CovSpinBound 3 B 0 0 Ψ ∧
      ∀ (m r : ℝ) (N : ℕ) (L : LinkArray (uniformDims N)),
        ‖diracDefect m r 0 0 Ψ N L - meshH N • spinSamples N (wilsonLead r 0 0 Ψ)‖ ≤
          (1 + |r|) * B * meshH N ^ 2 / 2 := by
  have hp : ∀ a, TorusPeriodic ((0 : OneForm) a) := fun _ _ _ => rfl
  have hc : ∀ a, ContDiff ℝ 2 ((0 : OneForm) a) := fun _ => contDiff_const
  obtain ⟨B,hB,hb⟩ := exists_cov_spin_bound 3 (by decide) 0 hp hc hΨp hΨc
  refine ⟨B,hB,hb, fun m r N L => ?_⟩
  have he := diracWilsonH_leading m r hp hc hΨp hΨc hb N
  rw [diracDefect_free_eq] at he ⊢
  exact he

/-! ## Gęstość węzłów i granica normy maksimum -/

/-- Węzeł uzyskany przez zaokrąglenie części ułamkowej współrzędnej w dół. -/
def lowerSite (N : ℕ) (y : Y) : X N := fun a =>
  (⟨⌊Int.fract (y a) * ((N : ℝ) + 1)⌋₊, by
    have hh : 0 < (N : ℝ) + 1 := by positivity
    apply (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hh.le)).mpr
    simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one (y a)) hh⟩ : Fin (N+1))

/-- Przybliżenie z dołu ma na każdej współrzędnej błąd mniejszy od h. -/
theorem lowerSite_sandwich (N : ℕ) (y : Y) (a : Fin 3) :
    Int.fract (y a) - meshH N < physCoord N (lowerSite N y) a ∧
    physCoord N (lowerSite N y) a ≤ Int.fract (y a) := by
  let z := Int.fract (y a)
  let d := (N : ℝ) + 1
  have hd : 0 < d := by unfold d; positivity
  have hz : 0 ≤ z := Int.fract_nonneg _
  change z - 1/d < (⌊z*d⌋₊ : ℝ) * (1/d) ∧ (⌊z*d⌋₊ : ℝ) * (1/d) ≤ z
  rw [← mul_div_assoc, mul_one, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hd, div_le_iff₀ hd]
  exact ⟨Nat.lt_floor_add_one _, Nat.floor_le (mul_nonneg hz hd.le)⟩

/-- Węzły wybranej sekwencji siatek przybliżają każdy punkt torusa. -/
theorem lowerSite_tendsto (y : Y) :
    Tendsto (fun N => physCoord N (lowerSite N y)) atTop (𝓝 (fun a => Int.fract (y a))) := by
  have hh : Tendsto meshH atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_pi_nhds.mpr
  intro a
  have hl : Tendsto (fun N => Int.fract (y a) - meshH N) atTop (𝓝 (Int.fract (y a))) := by
    simpa using hh.const_sub (Int.fract (y a))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun N => (lowerSite_sandwich N y a).1.le) (fun N => (lowerSite_sandwich N y a).2)

/-- Norma maksimum pola ciągłego, zdefiniowana na całym nakryciu. -/
def spinSup (F : Y → DiracSpinor) : ℝ := ⨆ y, ‖F y‖

/-- Okresowe pole ciągłe przyjmuje swój kres górny na komórce podstawowej. -/
theorem spinSup_attained (hΨp : TorusPeriodic Ψ) (hΨc : Continuous Ψ) :
    ∃ z : Y, ‖Ψ z‖ = spinSup Ψ ∧ ∀ y, ‖Ψ y‖ ≤ spinSup Ψ := by
  have hK : IsCompact (Icc (0 : Y) 1) := isCompact_Icc
  obtain ⟨z,_,hz⟩ := hK.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hΨc.norm.continuousOn
  have hu (y : Y) : ‖Ψ y‖ ≤ ‖Ψ z‖ := by
    rw [← hΨp.fract y]
    exact hz (a := fun a => Int.fract (y a))
      ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  have hb : BddAbove (range (fun y => ‖Ψ y‖)) := ⟨‖Ψ z‖, forall_mem_range.mpr hu⟩
  exact ⟨z, le_antisymm (le_ciSup hb z) (ciSup_le hu), fun y => le_ciSup hb y⟩

/-- Zbieżność norm na zmiennych siatkach do normy ciągłej, także dla N bez relacji
podzielności między kolejnymi rozdzielczościami. -/
theorem spinSamples_norm_tendsto (hΨp : TorusPeriodic Ψ) (hΨc : Continuous Ψ) :
    Tendsto (fun N => ‖spinSamples N Ψ‖) atTop (𝓝 (spinSup Ψ)) := by
  obtain ⟨z,hz,hu⟩ := spinSup_attained hΨp hΨc
  have hl := (hΨc.continuousAt.tendsto.comp (lowerSite_tendsto z)).norm
  rw [hΨp.fract, hz] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun N => norm_le_pi_norm (spinSamples N Ψ) (lowerSite N z))
    (fun N => (pi_norm_le_iff_of_nonempty _).mpr fun _ => hu _)

/-- Po podzieleniu przez h norma błędu o znanym wyrazie wiodącym dąży
do normy maksimum jego współczynnika. -/
theorem scaled_defect_limit {R : ∀ N, DiracField (uniformDims N)} {C : ℝ}
    (hΨp : TorusPeriodic Ψ) (hΨc : Continuous Ψ)
    (hb : ∀ N, ‖R N - meshH N • spinSamples N Ψ‖ ≤ C * meshH N ^ 2) :
    Tendsto (fun N => ‖R N‖ / meshH N) atTop (𝓝 (spinSup Ψ)) := by
  have hh : Tendsto meshH atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := spinSamples_norm_tendsto hΨp hΨc
  have he (N : ℕ) : |‖R N‖ / meshH N - ‖spinSamples N Ψ‖| ≤ C * meshH N := by
    have hu := (abs_norm_sub_norm_le _ _).trans (hb N)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos N)] at hu
    rw [div_sub' (hpos N).ne', abs_div, abs_of_pos (hpos N), div_le_iff₀ (hpos N)]
    exact hu.trans_eq (by ring)
  have hc : Tendsto (fun N => C * meshH N) atTop (𝓝 0) := by simpa using hh.const_mul C
  have h₁ := hl.sub hc
  have h₂ := hl.add hc
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
    (fun N => by dsimp; linarith [(abs_le.mp (he N)).1])
    (fun N => by dsimp; linarith [(abs_le.mp (he N)).2])

/-- Drugi rząd w normie maksimum jest możliwy dokładnie wtedy, gdy współczynnik h
znika na całym torusie. Wystarcza sama hipoteza dużego O dla kierunku koniecznego. -/
theorem defect_order_two_iff {R : ∀ N, DiracField (uniformDims N)} {C : ℝ}
    (hΨp : TorusPeriodic Ψ) (hΨc : Continuous Ψ)
    (hb : ∀ N, ‖R N - meshH N • spinSamples N Ψ‖ ≤ C * meshH N ^ 2) :
    ((fun N => ‖R N‖) =O[atTop] (fun N => meshH N ^ 2)) ↔ Ψ = 0 := by
  constructor
  · intro h
    obtain ⟨K,hK⟩ := isBigO_iff.mp h
    have hh : Tendsto meshH atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hu : Tendsto (fun N => K * meshH N) atTop (𝓝 0) := by simpa using hh.const_mul K
    have hz : spinSup Ψ ≤ 0 := by
      refine le_of_tendsto_of_tendsto (scaled_defect_limit hΨp hΨc hb) hu ?_
      filter_upwards [hK] with N hN
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)] at hN
      exact (div_le_iff₀ (hpos N)).mpr (hN.trans_eq (by ring))
    obtain ⟨_,_,ha⟩ := spinSup_attained hΨp hΨc
    exact funext fun y => norm_le_zero_iff.mp ((ha y).trans hz)
  · rintro rfl
    have he (N : ℕ) : spinSamples N 0 = 0 := rfl
    simp only [he, smul_zero, sub_zero] at hb
    exact (meshRate_of_bound (by decide : 2 ≠ 0) (fun _ => norm_nonneg _) hb).1

/-- Pochodne kowariantne zapewniają okresowość funkcji występującej w granicy. -/
theorem periodic_wilsonLead (r q : ℝ) (hp : ∀ a, TorusPeriodic (A a)) (hΨp : TorusPeriodic Ψ) :
    TorusPeriodic (wilsonLead r q A Ψ) := by
  have he {φ : Y → SeedPair} (hφ : TorusPeriodic φ) : TorusPeriodic (positiveCovLap q A φ) := by
    intro y b
    exact Finset.sum_congr rfl fun a _ => congrArg Neg.neg (periodic_covPower q hp hφ a 2 y b)
  intro y b
  rw [wilsonLead, wilsonLead, he (φ := fun z => (Ψ z).2) (fun z i => congrArg Prod.snd (hΨp z i)) y b,
    he (φ := fun z => (Ψ z).1) (fun z i => congrArg Prod.fst (hΨp z i)) y b]

/-- Współczynnik h jest ciągły przy regularności użytej w rozwinięciu. -/
theorem continuous_wilsonLead (r q : ℝ) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hΨc : ContDiff ℝ 3 Ψ) : Continuous (wilsonLead r q A Ψ) := by
  have he {φ : Y → SeedPair} (hφ : ContDiff ℝ 3 φ) : Continuous (positiveCovLap q A φ) :=
    continuous_finsetSum _ fun a _ => (contDiff_covPower q hc hφ a 2 (by decide)).continuous.neg
  have hs : Continuous (fun _ : Y => r/2) := continuous_const
  exact (hs.smul (he hΨc.snd)).prodMk (hs.smul (he hΨc.fst))

/-- Dokładna granica błędu podzielonego przez h i kryterium rzędu drugiego
dla każdego ładunku i transportu całkowego. -/
theorem diracWilsonH_integral_asymptotic (m r q : ℝ)
    (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ) :
    Tendsto (fun N => ‖diracDefect m r q A Ψ N (integralLinks N A)‖ / meshH N)
      atTop (𝓝 (spinSup (wilsonLead r q A Ψ))) ∧
    (((fun N => ‖diracDefect m r q A Ψ N (integralLinks N A)‖) =O[atTop]
      (fun N => meshH N ^ 2)) ↔ wilsonLead r q A Ψ = 0) := by
  obtain ⟨B,_,hb⟩ := exists_cov_spin_bound 3 (by decide) q hp hc hΨp hΨc
  have he (N : ℕ) :
      ‖diracDefect m r q A Ψ N (integralLinks N A) - meshH N • spinSamples N (wilsonLead r q A Ψ)‖ ≤
        ((1 + |r|) * B / 2) * meshH N ^ 2 :=
    (diracWilsonH_leading m r hp hc hΨp hΨc hb N).trans_eq (by ring)
  have hP := periodic_wilsonLead r q hp hΨp
  have hC := continuous_wilsonLead r q hc hΨc
  exact ⟨scaled_defect_limit hP hC he, defect_order_two_iff hP hC he⟩

/-- Przy q=0 kryterium i granica obowiązują dla dowolnych łączy, niezależnie od m. -/
theorem diracWilsonH_free_asymptotic (m r : ℝ) (L : ∀ N, LinkArray (uniformDims N))
    (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ) :
    Tendsto (fun N => ‖diracDefect m r 0 0 Ψ N (L N)‖ / meshH N)
      atTop (𝓝 (spinSup (wilsonLead r 0 0 Ψ))) ∧
    (((fun N => ‖diracDefect m r 0 0 Ψ N (L N)‖) =O[atTop]
      (fun N => meshH N ^ 2)) ↔ wilsonLead r 0 0 Ψ = 0) := by
  have he (N : ℕ) : diracDefect m r 0 0 Ψ N (L N) =
      diracDefect m r 0 0 Ψ N (integralLinks N 0) :=
    (diracDefect_free_eq m r Ψ N (L N)).trans (diracDefect_free_eq m r Ψ N _).symm
  simp_rw [he]
  exact diracWilsonH_integral_asymptotic m r 0 (fun _ _ _ => rfl) (fun _ => contDiff_const) hΨp hΨc

end SeedCore.L6_LocalConsistency.Local
end

/-! ## Kwadratura środkowa dla potencjału klasy C²

Porównujemy rzeczywiste tablice całek z regułą środka. Dla dowolnych
dwóch tablic pokazujemy jawną stałą Lipschitza hamiltonianu względem łączy.
Pozwala to przenieść wyraz wiodący i kryterium rzędu drugiego z dokładnej
holonomii na kwadraturę bez żądania trzeciej pochodnej potencjału.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LocalConsistency.Local

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier (mid)
open Set Filter Topology Asymptotics

section Quadrature
variable {A : OneForm} {M : ℝ}

/-- Dwie całki z tego samego środka odtwarzają całkę po zorientowanym łączu. -/
theorem midpoint_integral (hc : ∀ a, ContDiff ℝ 2 (A a)) (a : Fin 3) (y : Y) (h : ℝ) :
    edgeInt A a (shift y a (h/2)) (h/2) - edgeInt A a (shift y a (h/2)) (-(h/2)) =
      edgeInt A a y h := by
  have he : line (A a) a (shift y a (h/2)) = fun s => line (A a) a y (h/2+s) := by
    funext s
    rw [line, shift_add, line]
  have hg := (contDiff_line (k := 2) (hc a) a (shift y a (h/2))).continuous
  rw [edgeInt, edgeInt, intervalIntegral.integral_interval_sub_left
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _), he,
    intervalIntegral.integral_comp_add_left, add_neg_cancel, show h/2+h/2 = h by ring, edgeInt]

/-- Błąd całki po łączu jest co najwyżej M h³ / 24 w normie maksimum. -/
theorem midpoint_quadrature (hc : ∀ a, ContDiff ℝ 2 (A a)) (hb : LinkBound 2 M A) (N : ℕ) :
    ‖integralLinks N A - gaugeSamples N A‖ ≤ M * meshH N ^ 3 / 24 := by
  refine (pi_norm_le_iff_of_nonempty _).mpr fun a =>
    (pi_norm_le_iff_of_nonempty _).mpr fun x => ?_
  let y := physCoord N x
  let z := shift y a (meshH N / 2)
  have hg := contDiff_line (k := 2) (hc a) a z
  have hd : ContDiff ℝ 1 (deriv (line (A a) a z)) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hu := odd_taylor_bound (f := edgeInt A a z) (d := line (A a) a z)
    (d₂ := deriv (line (A a) a z)) (d₃ := deriv (deriv (line (A a) a z))) (M := M)
    (half_pos (hpos N)).le
    (fun s _ => hasDerivAt_edgeInt (A := A) (fun b => (hc b).continuous) a z s)
    (fun s _ => (hg.differentiable (by norm_num) s).hasDerivAt)
    (fun s _ => (hd.differentiable one_ne_zero s).hasDerivAt)
    (fun s hs => by
      have hh : |s| ≤ 1 := hs.trans (by linarith [mesh_le_one N])
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hb a a z s hh)
  unfold z at hu
  rw [midpoint_integral hc, show 2 * (meshH N / 2) = meshH N by ring,
    smul_eq_mul, line, shift_zero] at hu
  exact hu.trans_eq (by ring)

end Quadrature

/-- Funkcja fazowa na osi rzeczywistej ma stałą Lipschitza równą jeden. -/
theorem phase_lipschitz (s t : ℝ) :
    ‖fourierPhase s - fourierPhase t‖ ≤ ‖s - t‖ := by
  have hd (u : ℝ) : HasDerivAt fourierPhase (fourierPhase u * Complex.I) u := by
    exact (((hasDerivAt_id' u).ofReal_comp.mul_const Complex.I).cexp).congr_deriv
      (by simp [fourierPhase])
  have hb (u : ℝ) : ‖deriv fourierPhase u‖ ≤ 1 := by
    rw [(hd u).deriv]
    simp [fourierPhase, Complex.norm_exp]
  simpa only [one_mul] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (hd u).differentiableAt) (fun u _ => hb u) (mem_univ t) (mem_univ s)

section Lipschitz
variable {n : Fin 3 → ℕ} {B : ℝ}

/-- Zmiana fazy łącza jest ograniczona przez |q| razy zmianę potencjału. -/
theorem gridLink_lipschitz (q : ℝ) (L K : LinkArray n) (a : Fin 3) (x : Sites n) :
    ‖gridLink q L a x - gridLink q K a x‖ ≤ |q| * ‖L-K‖ := by
  have he : ‖L a x - K a x‖ ≤ ‖L-K‖ :=
    (norm_le_pi_norm ((L-K) a) x).trans (norm_le_pi_norm (L-K) a)
  refine (phase_lipschitz (q * L a x) (q * K a x)).trans ?_
  rw [← mul_sub, norm_mul, Real.norm_eq_abs q]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

variable [∀ a, NeZero (n a)]

/-- Dwa kierunki transportu spełniają tę samą nierówność.
Stała B ogranicza normę próbki pary w każdym węźle. -/
theorem link_transport_lipschitz (q : ℝ) (L K : LinkArray n) {ψ : Sites n → SeedPair}
    (hψ : ∀ z, ‖ψ z‖ ≤ B) (a : Fin 3) (x : Sites n) :
    ‖star (gridLink q L a x) • ψ (after a x) - star (gridLink q K a x) • ψ (after a x)‖ ≤
      |q| * ‖L-K‖ * B ∧
    ‖gridLink q L a (before a x) • ψ (before a x) -
      gridLink q K a (before a x) • ψ (before a x)‖ ≤ |q| * ‖L-K‖ * B := by
  rw [← sub_smul, ← star_sub, norm_smul, norm_star, ← sub_smul, norm_smul]
  exact ⟨mul_le_mul (gridLink_lipschitz q L K a x) (hψ _) (norm_nonneg _) (by positivity),
    mul_le_mul (gridLink_lipschitz q L K a (before a x)) (hψ _) (norm_nonneg _) (by positivity)⟩

/-- Dla centralnej różnicy dzielenie przez dwa kompensuje dwie zmiany fazy. -/
theorem covDiff_link_lipschitz (q : ℝ) (L K : LinkArray n) {ψ : Sites n → SeedPair}
    (hψ : ∀ z, ‖ψ z‖ ≤ B) (a : Fin 3) (x : Sites n) :
    ‖covDiff q L a ψ x - covDiff q K a ψ x‖ ≤ |q| * ‖L-K‖ * B := by
  obtain ⟨hl,hr⟩ := link_transport_lipschitz q L K hψ a x
  rw [covDiff, covDiff, ← smul_sub, sub_sub_sub_comm, norm_smul, norm_inv, Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hl hr))
    (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans_eq (by ring)

/-- Dla laplasjanu sumujemy zmiany faz obu sąsiadów po trzech osiach. -/
theorem wilsonLap_link_lipschitz (q : ℝ) (L K : LinkArray n) {ψ : Sites n → SeedPair}
    (hψ : ∀ z, ‖ψ z‖ ≤ B) (x : Sites n) :
    ‖wilsonLap q L ψ x - wilsonLap q K ψ x‖ ≤ 3 * (2 * (|q| * ‖L-K‖ * B)) := by
  rw [wilsonLap, wilsonLap, ← Finset.sum_sub_distrib]
  refine norm_sum_three_le fun a => ?_
  obtain ⟨hl,hr⟩ := link_transport_lipschitz q L K hψ a x
  rw [sub_sub_sub_comm, sub_sub_sub_cancel_left, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_rev _ _).trans_le hl) hr)

/-- Wspólne oszacowanie dla jednego bloku chiralnego z dowolnymi rzeczywistymi łączami. -/
theorem chiral_link_lipschitz (m r s q : ℝ) (hs : |s| = 1) (L K : LinkArray n)
    {ψ φ : Sites n → SeedPair} (hψ : ∀ z, ‖ψ z‖ ≤ B) (hφ : ∀ z, ‖φ z‖ ≤ B) (x : Sites n) :
    ‖(weylKin s q L ψ x + massWilsonOp m r q L φ x) -
      (weylKin s q K ψ x + massWilsonOp m r q K φ x)‖ ≤
      3 * (1 + |r|) * |q| * ‖L-K‖ * B := by
  have hk : ‖weylKin s q L ψ x - weylKin s q K ψ x‖ ≤ 3 * (|q| * ‖L-K‖ * B) := by
    rw [weylKin, weylKin, ← Finset.sum_sub_distrib]
    refine norm_sum_three_le fun a => ?_
    rw [← smul_sub, ← pauli_sub, norm_smul, norm_pauli, norm_mul, norm_neg, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, hs, one_mul, one_mul]
    exact covDiff_link_lipschitz q L K hψ a x
  have hw : ‖massWilsonOp m r q L φ x - massWilsonOp m r q K φ x‖ ≤
      |r| / 2 * (3 * (2 * (|q| * ‖L-K‖ * B))) := by
    rw [massWilsonOp, massWilsonOp, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (wilsonLap_link_lipschitz q L K hφ x) (by positivity)
  rw [add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add hk hw)).trans_eq (by ring)

/-- Stabilność działania L4 względem zmiany samych łączy, bez gładkości,
na każdej prostokątnej siatce. Stała nie zależy od m ani liczby węzłów. -/
theorem diracWilsonH_link_lipschitz (m r q : ℝ) (L K : LinkArray n) (Φ : DiracField n)
    (x : Sites n) :
    ‖diracWilsonH m r q L Φ x - diracWilsonH m r q K Φ x‖ ≤
      3 * (1 + |r|) * |q| * ‖L-K‖ * ‖Φ‖ := by
  have hL (z : Sites n) : ‖(Φ z).1‖ ≤ ‖Φ‖ :=
    (le_max_left _ ‖(Φ z).2‖).trans (norm_le_pi_norm Φ z)
  have hR (z : Sites n) : ‖(Φ z).2‖ ≤ ‖Φ‖ :=
    (le_max_right ‖(Φ z).1‖ _).trans (norm_le_pi_norm Φ z)
  rw [Prod.norm_def]
  exact max_le
    (chiral_link_lipschitz m r 1 q (by norm_num) L K hL hR x)
    (chiral_link_lipschitz m r (-1) q (by norm_num) L K hR hL x)

end Lipschitz

variable {A : OneForm} {Ψ : Y → DiracSpinor} {M : ℝ}

/-- Różnica błędów po zastąpieniu dokładnej całki próbką środkową.
Po podzieleniu przez h koszt kwadratury pozostaje rzędu drugiego. -/
theorem dirac_quadrature (m r q : ℝ) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hΨp : TorusPeriodic Ψ) (hΨc : Continuous Ψ) (hb : LinkBound 2 M A) (N : ℕ) :
    ‖diracDefect m r q A Ψ N (integralLinks N A) - diracDefect m r q A Ψ N (gaugeSamples N A)‖ ≤
      (1 + |r|) * |q| * M * spinSup Ψ * meshH N ^ 2 / 8 := by
  obtain ⟨_,_,hu⟩ := spinSup_attained hΨp hΨc
  have hs : ‖spinSamples N Ψ‖ ≤ spinSup Ψ :=
    (pi_norm_le_iff_of_nonempty _).mpr fun _ => hu _
  have hq := midpoint_quadrature hc hb N
  have he := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 3 * (1 + |r|) * |q|)
  refine (pi_norm_le_iff_of_nonempty _).mpr fun x => ?_
  rw [Pi.sub_apply, diracDefect, diracDefect, recovered_dirac, recovered_dirac,
    sub_sub_sub_cancel_right, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (hpos N)), inv_mul_le_iff₀ (hpos N)]
  refine (diracWilsonH_link_lipschitz _ _ _ _ _ _ x).trans ?_
  exact (mul_le_mul he hs (norm_nonneg _) ((by positivity : 0 ≤ 3 * (1 + |r|) * |q| *
    ‖integralLinks N A - gaugeSamples N A‖).trans he)).trans_eq (by ring)

/-- Jawne oszacowanie wyrazu wiodącego i reszty także dla kwadratury środkowej.
Stałe zależą od trzecich pochodnych kowariantnych Ψ i drugich pochodnych A. -/
theorem diracWilsonH_midpoint_leading (q : ℝ)
    (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ) :
    ∃ B M : ℝ, 0 ≤ B ∧ 0 ≤ M ∧ CovSpinBound 3 B q A Ψ ∧ LinkBound 2 M A ∧
      ∀ (m r : ℝ) (N : ℕ),
      ‖diracDefect m r q A Ψ N (gaugeSamples N A) - meshH N • spinSamples N (wilsonLead r q A Ψ)‖ ≤
        (1+|r|) * (B/2 + |q| * M * spinSup Ψ / 8) * meshH N ^ 2 := by
  obtain ⟨B,hB,hb⟩ := exists_cov_spin_bound 3 (by decide) q hp hc hΨp hΨc
  obtain ⟨K,hK,hk⟩ := exists_link_bound (k := 2) hp hc
  refine ⟨B,K,hB,hK,hb,hk,fun m r N => ?_⟩
  have hi := diracWilsonH_leading m r hp hc hΨp hΨc hb N
  have hu := dirac_quadrature m r q hc hΨp hΨc.continuous hk N
  rw [norm_sub_rev] at hu
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hu hi)).trans_eq (by ring)

/-- Identyczne granice dla całki i reguły środka, włącznie z warunkiem ostrości. -/
theorem diracWilsonH_midpoint_asymptotic (m r q : ℝ)
    (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ) :
    Tendsto (fun N => ‖diracDefect m r q A Ψ N (gaugeSamples N A)‖ / meshH N)
      atTop (𝓝 (spinSup (wilsonLead r q A Ψ))) ∧
    (((fun N => ‖diracDefect m r q A Ψ N (gaugeSamples N A)‖) =O[atTop]
      (fun N => meshH N ^ 2)) ↔ wilsonLead r q A Ψ = 0) := by
  obtain ⟨_,_,_,_,_,_,he⟩ := diracWilsonH_midpoint_leading q hp hc hΨp hΨc
  have hP := periodic_wilsonLead r q hp hΨp
  have hC := continuous_wilsonLead r q hc hΨc
  exact ⟨scaled_defect_limit hP hC (he m r), defect_order_two_iff hP hC (he m r)⟩

/-- Przy A klasy C² i Ψ klasy C³ oba rzędy nadal obowiązują dla próbek środkowych.
Stała przed h² zawiera dodatkowy jawny koszt kwadratury. -/
theorem diracWilsonH_midpoint_uniform (q : ℝ)
    (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ) :
    ∃ B₂ B₃ M : ℝ, 0 ≤ B₂ ∧ 0 ≤ B₃ ∧ 0 ≤ M ∧ CovSpinBound 2 B₂ q A Ψ ∧
      CovSpinBound 3 B₃ q A Ψ ∧ LinkBound 2 M A ∧ ∀ (m r : ℝ) (N : ℕ),
      ‖diracDefect m r q A Ψ N (gaugeSamples N A)‖ ≤
        (B₃/2 + (1+|r|) * |q| * M * spinSup Ψ / 8) * meshH N ^ 2 +
          3 * |r| * B₂ * meshH N / 2 := by
  obtain ⟨B₂,B₃,h₂,h₃,b₂,b₃,he⟩ := diracWilsonH_integral_uniform q hp hc hΨp hΨc
  obtain ⟨K,hK,hk⟩ := exists_link_bound (k := 2) hp hc
  refine ⟨B₂,B₃,K,h₂,h₃,hK,b₂,b₃,hk,fun m r N => ?_⟩
  have hu := dirac_quadrature m r q hc hΨp hΨc.continuous hk N
  rw [norm_sub_rev] at hu
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add hu (he m r N))).trans_eq (by ring)

/-- Wzmocnienie wersji środkowej z A klasy C³ do A klasy C². -/
theorem diracWilsonH_midpoint_rates (m r q : ℝ)
    (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ) :
    MeshRate 1 (fun N => ‖diracDefect m r q A Ψ N (gaugeSamples N A)‖) ∧
    MeshRate 2 (fun N => ‖diracDefect m 0 q A Ψ N (gaugeSamples N A)‖) := by
  obtain ⟨B₂,B₃,K,_,h₃,hK,_,_,_,he⟩ := diracWilsonH_midpoint_uniform q hp hc hΨp hΨc
  have hS : 0 ≤ spinSup Ψ := by
    obtain ⟨z,hz,_⟩ := spinSup_attained hΨp hΨc.continuous
    exact (norm_nonneg _).trans_eq hz
  constructor
  · let D := B₃/2 + (1+|r|) * |q| * K * spinSup Ψ / 8
    refine meshRate_of_bound (C := D + 3 * |r| * B₂ / 2) one_ne_zero (fun _ => norm_nonneg _)
      fun N => ?_
    have h₁ : meshH N ^ 2 ≤ meshH N := pow_le_of_le_one (hpos N).le (mesh_le_one N) (by decide)
    have hD : 0 ≤ D := by unfold D; positivity
    have hu := mul_le_mul_of_nonneg_left h₁ hD
    refine (he m r N).trans ?_
    rw [pow_one]
    change D * meshH N ^ 2 + _ ≤ _
    linarith
  · refine meshRate_of_bound (C := B₃/2 + |q| * K * spinSup Ψ / 8) (by decide : 2 ≠ 0)
      (fun _ => norm_nonneg _) fun N => ?_
    exact (he m 0 N).trans_eq (by rw [abs_zero]; ring)

end SeedCore.L6_LocalConsistency.Local
end

/-! ## Źródła i więzy w skali fizycznej

Przy próbkowaniu środkowym magnetyczna część równania Ampère'a i prąd
Diraca mają wspólny punkt porównania. Część Wilsona wnosi błąd rzędu h.
Gęstość spinora i tło skalują się dokładnie jak h³, zatem w prawie Gaussa
pozostaje wyłącznie błąd różnicowej dywergencji.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LocalConsistency.Local

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier (mid)
open Set Filter Topology

/-! ## Prąd na łączu jako funkcja jego długości przy ustalonym środku

Hermitowskość macierzy Pauliego sprawia, że prąd Diraca jest funkcją
parzystą długości łącza ze znakiem. Prąd Wilsona jest funkcją nieparzystą.
W zerze otrzymujemy więc odpowiednio prąd ciągły oraz zero.
-/

section Curves

/-- Wyrażenie zespolone dla części Diraca bez fazy transportu. -/
def bondD (a : Fin 3) (u v : DiracSpinor) : ℂ :=
  pairInner u.1 (pauli a v.1) - pairInner u.2 (pauli a v.2)

/-- Wyrażenie zespolone dla części Wilsona bez fazy transportu i współczynnika r. -/
def bondW (u v : DiracSpinor) : ℂ := pairInner u.1 v.2 + pairInner u.2 v.1

/-- Faza transportu dla łącza o środku y oraz zorientowanej długości s. -/
def bondPhase (q : ℝ) (A : OneForm) (a : Fin 3) (y : Y) (s : ℝ) : ℂ :=
  fourierPhase (-(q * (s * A a y)))

/-- Wkład Diraca w prąd łącza o ustalonym środku. -/
def currentD (q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor) (a : Fin 3) (y : Y) (s : ℝ) : ℝ :=
  (bondPhase q A a y s * bondD a (Ψ (shift y a (-(s/2)))) (Ψ (shift y a (s/2)))).re

/-- Współczynnik przy r we wkładzie Wilsona. -/
def currentW (q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor) (a : Fin 3) (y : Y) (s : ℝ) : ℝ :=
  (bondPhase q A a y s * bondW (Ψ (shift y a (-(s/2)))) (Ψ (shift y a (s/2)))).im

/-- Zamiana końców sprzęga wyrażenie Diraca. -/
theorem bondD_reverse (a : Fin 3) (u v : DiracSpinor) :
    bondD a v u = star (bondD a u v) := by
  simp only [bondD, star_sub, pairInner_conj, pauli_hermitian]

/-- Zamiana końców sprzęga wyrażenie Wilsona. -/
theorem bondW_reverse (u v : DiracSpinor) :
    bondW v u = star (bondW u v) := by
  simp only [bondW, star_add, pairInner_conj, add_comm]

/-- Odwrócenie łącza sprzęga fazę środkową. -/
theorem bondPhase_reverse (q : ℝ) (A : OneForm) (a : Fin 3) (y : Y) (s : ℝ) :
    bondPhase q A a y (-s) = star (bondPhase q A a y s) := by
  rw [bondPhase, bondPhase, ← phase_neg, neg_mul, mul_neg]

/-- Parzystość wkładu Diraca. -/
theorem currentD_even (q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor)
    (a : Fin 3) (y : Y) (s : ℝ) :
    currentD q A Ψ a y (-s) = currentD q A Ψ a y s := by
  rw [currentD, currentD, bondPhase_reverse, neg_div, neg_neg, bondD_reverse]
  rw [mul_comm (star _), ← star_mul, Complex.star_def, Complex.conj_re]

/-- Nieparzystość współczynnika Wilsona. -/
theorem currentW_odd (q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor)
    (a : Fin 3) (y : Y) (s : ℝ) :
    currentW q A Ψ a y (-s) = -currentW q A Ψ a y s := by
  rw [currentW, currentW, bondPhase_reverse, neg_div, neg_neg, bondW_reverse]
  rw [mul_comm (star _), ← star_mul, Complex.star_def, Complex.conj_im]

/-- W zerze zostaje dokładnie lokalny prąd z L6. -/
theorem currentD_zero (q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor) (a : Fin 3) (y : Y) :
    currentD q A Ψ a y 0 = contCurrent (Ψ y) a := by
  simp [currentD, bondPhase, fourierPhase, bondD, shift_zero, contCurrent]

/-- Poprawka Wilsona w zerze znika. -/
theorem currentW_zero (q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor) (a : Fin 3) (y : Y) :
    currentW q A Ψ a y 0 = 0 := by
  have he := currentW_odd q A Ψ a y 0
  rw [neg_zero] at he
  exact CharZero.eq_neg_self_iff.mp he

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gładkość hermitowskiego iloczynu par. -/
theorem contDiff_pairInner {u v : E → SeedPair} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 2 (fun p => pairInner (u p) (v p)) := by
  have h₁ : ContDiff ℝ 2 (fun p => star (u p).1) := Complex.conjCLE.contDiff.comp hu.fst
  have h₂ : ContDiff ℝ 2 (fun p => star (u p).2) := Complex.conjCLE.contDiff.comp hu.snd
  exact (h₁.mul hv.fst).add (h₂.mul hv.snd)

/-- Gładkość wraz z zastosowaniem stałej macierzy Pauliego. -/
theorem contDiff_pauli {u : E → SeedPair} (hu : ContDiff ℝ 2 u) (a : Fin 3) :
    ContDiff ℝ 2 (fun p => pauli a (u p)) := by
  fin_cases a <;> simp only [pauli, linearStep] <;> fun_prop

end Smooth

variable {A : OneForm} {Ψ : Y → DiracSpinor}

/-- Jednoczesna regularność obu części prądu względem środka i długości. -/
theorem contDiff_currents (q : ℝ) (hc : ∀ a, ContDiff ℝ 2 (A a)) (hΨ : ContDiff ℝ 2 Ψ)
    (a : Fin 3) :
    ContDiff ℝ 2 (Function.uncurry (currentD q A Ψ a)) ∧
    ContDiff ℝ 2 (Function.uncurry (currentW q A Ψ a)) := by
  have hm : ContDiff ℝ 2 (fun p : Y × ℝ => Ψ (shift p.1 a (-(p.2/2)))) :=
    hΨ.comp ((contDiff_shift a 2).comp (contDiff_fst.prodMk (contDiff_snd.div_const 2).neg))
  have hp : ContDiff ℝ 2 (fun p : Y × ℝ => Ψ (shift p.1 a (p.2/2))) :=
    hΨ.comp ((contDiff_shift a 2).comp (contDiff_fst.prodMk (contDiff_snd.div_const 2)))
  have ht : ContDiff ℝ 2 (fun p : Y × ℝ => -(q * (p.2 * A a p.1))) :=
    (contDiff_const.mul (contDiff_snd.mul ((hc a).comp contDiff_fst))).neg
  have hu : ContDiff ℝ 2 (fun p : Y × ℝ => ((-(q * (p.2 * A a p.1)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ht
  have hz : ContDiff ℝ 2 (Function.uncurry (bondPhase q A a)) :=
    (hu.mul (contDiff_const (c := Complex.I))).cexp
  have hd := (contDiff_pairInner hm.fst (contDiff_pauli hp.fst a)).sub
    (contDiff_pairInner hm.snd (contDiff_pauli hp.snd a))
  have hw := (contDiff_pairInner hm.fst hp.snd).add (contDiff_pairInner hm.snd hp.fst)
  exact ⟨Complex.reCLM.contDiff.comp (hz.mul hd), Complex.imCLM.contDiff.comp (hz.mul hw)⟩

/-- Okresowość obu części prądu przy stałej długości odcinka. -/
theorem periodic_currents (q : ℝ) (hp : ∀ a, TorusPeriodic (A a)) (hΨ : TorusPeriodic Ψ)
    (a : Fin 3) : TorusPeriodic (currentD q A Ψ a) ∧ TorusPeriodic (currentW q A Ψ a) := by
  constructor <;> intro y b <;> funext s
  · unfold currentD bondPhase
    rw [hp a y b, shift_comm y b a, shift_comm y b a, hΨ, hΨ]
  · unfold currentW bondPhase
    rw [hp a y b, shift_comm y b a, shift_comm y b a, hΨ, hΨ]

/-- Istnienie wspólnych stałych drugiej pochodnej części Diraca i pierwszej części Wilsona. -/
theorem exists_current_bounds (q : ℝ) (hp : ∀ a, TorusPeriodic (A a))
    (hc : ∀ a, ContDiff ℝ 2 (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 2 Ψ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ FamilyBound 2 B (currentD q A Ψ) ∧
      FamilyBound 1 C (currentW q A Ψ) := by
  obtain ⟨B,hB,b⟩ := exists_family_bound 2 (currentD q A Ψ)
    (fun a => (contDiff_currents q hc hΨc a).1) (fun a => (periodic_currents q hp hΨp a).1)
  obtain ⟨C,hC,c⟩ := exists_family_bound 1 (currentW q A Ψ)
    (fun a => (contDiff_currents q hc hΨc a).2.of_le (by norm_num))
    (fun a => (periodic_currents q hp hΨp a).2)
  exact ⟨B,C,hB,hC,b,c⟩

end Curves

/-! ## Lokalna spójność prądu w źródle równania Ampère'a

Dla próbki h√h Ψ prąd jest podzielony przez h³. Właściwym punktem
porównania z prądem ciągłym jest środek łącza. Obie stałe błędu
pochodzą z ograniczeń pochodnych gładkich funkcji rzeczywistych.
-/

section Current

/-- Środek łącza przesunięty o ujemny półkrok wraca na początek. -/
theorem mid_left (N : ℕ) (a : Fin 3) (y : Y) :
    shift (mid N a y) a (-(meshH N/2)) = y := by
  rw [mid_eq_shift, shift_add, add_neg_cancel, shift_zero]

/-- Drugi półkrok w tę samą stronę prowadzi do sąsiedniego węzła w nakryciu. -/
theorem mid_right (N : ℕ) (a : Fin 3) (y : Y) :
    shift (mid N a y) a (meshH N/2) = shift y a (meshH N) := by
  rw [mid_eq_shift, shift_add, add_halves]

/-- Kwadrat normy skali spinora jest objętością komórki. -/
theorem spinScale_sq (N : ℕ) : star (spinScale N) * spinScale N = ((meshH N ^ 3 : ℝ) : ℂ) := by
  have he : (meshH N * Real.sqrt (meshH N)) * (meshH N * Real.sqrt (meshH N)) = meshH N ^ 3 := by
    rw [mul_mul_mul_comm, ← sq (Real.sqrt _), Real.sq_sqrt (hpos N).le]
    ring
  simpa only [spinScale, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul] using
    congrArg Complex.ofReal he

/-- Skalowanie biliniowej składowej Diraca. -/
theorem bondD_scale (N : ℕ) (a : Fin 3) (u v : DiracSpinor) :
    bondD a (spinScale N • u) (spinScale N • v) = ((meshH N ^ 3 : ℝ) : ℂ) * bondD a u v := by
  simp only [bondD, Prod.smul_fst, Prod.smul_snd, pauli_smul, pairInner_smul_left,
    pairInner_smul_right, ← mul_assoc, mul_sub]
  rw [mul_comm (spinScale N) (star _), spinScale_sq]

/-- Skalowanie biliniowej składowej Wilsona. -/
theorem bondW_scale (N : ℕ) (u v : DiracSpinor) :
    bondW (spinScale N • u) (spinScale N • v) = ((meshH N ^ 3 : ℝ) : ℂ) * bondW u v := by
  simp only [bondW, Prod.smul_fst, Prod.smul_snd, pairInner_smul_left,
    pairInner_smul_right, ← mul_assoc, mul_add]
  rw [mul_comm (spinScale N) (star _), spinScale_sq]

/-- Rozpisanie dokładnego prądu L4 na dwie składowe z fazą przed iloczynem. -/
theorem diracWilsonCurrent_bonds {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (r q : ℝ) (L : LinkArray n)
    (Φ : DiracField n) (a : Fin 3) (x : Sites n) :
    diracWilsonCurrent r q L Φ a x =
      (star (gridLink q L a x) * bondD a (Φ x) (Φ (after a x))).re +
      r * (star (gridLink q L a x) * bondW (Φ x) (Φ (after a x))).im := by
  simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent, bondD,
    bondW, pauli_smul, pairInner_smul_right, mul_add, mul_sub, Complex.sub_re, one_mul,
    neg_one_mul]
  rw [sub_eq_add_neg]

/-- Dokładne przeliczenie próbki prądu na dwie krzywe o środku w połowie łącza. -/
theorem diracWilsonCurrent_scaled {Ψ : Y → DiracSpinor} (hΨp : TorusPeriodic Ψ)
    (r q : ℝ) (A : OneForm) (N : ℕ) (a : Fin 3) (x : X N) :
    diracWilsonCurrent r q (gaugeSamples N A) (weightedSpin N Ψ) a x / meshH N ^ 3 =
      currentD q A Ψ a (mid N a (physCoord N x)) (meshH N) +
      r * currentW q A Ψ a (mid N a (physCoord N x)) (meshH N) := by
  have hh := (hpos N).ne'
  have he : star (gridLink q (gaugeSamples N A) a x) =
      bondPhase q A a (mid N a (physCoord N x)) (meshH N) := by
    rw [bondPhase, phase_neg]
    rfl
  rw [diracWilsonCurrent_bonds, he, currentD, currentW, mid_left, mid_right]
  simp only [weightedSpin, spinSamples, hΨp.after_eq, bondD_scale, bondW_scale]
  rw [mul_left_comm _ (((meshH N)^3 : ℝ) : ℂ), mul_left_comm _ (((meshH N)^3 : ℝ) : ℂ)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero]
  field_simp

/-- Dla funkcji parzystej oszacowanie drugiej różnicy kontroluje przyrost od zera. -/
theorem even_increment {f : ℝ → ℝ} {M h : ℝ} (hh : 0 < h) (hf : ContDiff ℝ 2 f)
    (hev : f (-h) = f h) (hb : ∀ t, |t| ≤ h → ‖iteratedDeriv 2 f t‖ ≤ M) :
    ‖f h - f 0‖ ≤ M * h^2 / 2 := by
  have he := wilsonAxis_bound hh hf hb
  have heq : wilsonAxis h f = h⁻¹ * (2 * (f 0 - f h)) := by
    rw [wilsonAxis, hev, smul_eq_mul, smul_eq_mul]
    ring
  rw [heq, norm_mul, norm_mul, Real.norm_eq_abs h⁻¹, abs_of_pos (inv_pos.mpr hh),
    Real.norm_eq_abs 2, abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_sub_rev,
    inv_mul_le_iff₀ hh] at he
  nlinarith

/-- Przyrost od zera dla funkcji o ograniczonej pierwszej pochodnej. -/
theorem first_increment {f : ℝ → ℝ} {M h : ℝ} (hh : 0 < h) (hf : ContDiff ℝ 1 f)
    (hb : ∀ t, |t| ≤ h → ‖iteratedDeriv 1 f t‖ ≤ M) :
    ‖f h - f 0‖ ≤ M * h := by
  rw [iteratedDeriv_one] at hb
  have hi := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := h)
    (f := f) (f' := deriv f) (C := M)
    (fun t _ => (hf.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt)
    (fun t ht => hb t ((abs_of_nonneg ht.1).trans_le ht.2.le)) h (right_mem_Icc.mpr hh.le)
  rwa [sub_zero] at hi

/-- Błąd prądu po rekonstrukcji skali h³. -/
def currentDefect (r q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor) (N : ℕ) :
    LinkArray (uniformDims N) :=
  fun a x => diracWilsonCurrent r q (gaugeSamples N A) (weightedSpin N Ψ) a x / meshH N ^ 3 -
    contCurrent (Ψ (mid N a (physCoord N x))) a

variable {A : OneForm} {Ψ : Y → DiracSpinor} {q B C : ℝ}

/-- Oszacowanie w środku pojedynczego łącza dla zadanych stałych pochodnych. -/
theorem currentDefect_point (r : ℝ) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 2 Ψ)
    (hb : FamilyBound 2 B (currentD q A Ψ)) (hd : FamilyBound 1 C (currentW q A Ψ))
    (N : ℕ) (a : Fin 3) (x : X N) :
    ‖currentDefect r q A Ψ N a x‖ ≤ B * meshH N ^ 2 / 2 + |r| * C * meshH N := by
  let y := mid N a (physCoord N x)
  have he := contDiff_currents q hc hΨc a
  have hD := even_increment (hpos N) (contDiff_slice (k := 2) he.1 y)
    (currentD_even q A Ψ a y _) (fun t ht => hb a y t (ht.trans (mesh_le_one N)))
  have hW := first_increment (hpos N) ((contDiff_slice (k := 2) he.2 y).of_le (by norm_num))
    (fun t ht => hd a y t (ht.trans (mesh_le_one N)))
  rw [currentD_zero] at hD
  rw [currentW_zero, sub_zero] at hW
  rw [currentDefect, diracWilsonCurrent_scaled hΨp, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add hD ?_)
  rw [norm_mul, Real.norm_eq_abs r, mul_assoc]
  exact mul_le_mul_of_nonneg_left hW (abs_nonneg _)

/-- Dla wszystkich N i r, z tymi samymi stałymi, także przy q różnym od zera. -/
theorem current_uniform (q : ℝ) (hp : ∀ a, TorusPeriodic (A a))
    (hc : ∀ a, ContDiff ℝ 2 (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 2 Ψ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ FamilyBound 2 B (currentD q A Ψ) ∧ FamilyBound 1 C (currentW q A Ψ) ∧
      ∀ r N, ‖currentDefect r q A Ψ N‖ ≤ B * meshH N ^ 2 / 2 + |r| * C * meshH N := by
  obtain ⟨b,c,hb,hc',hD,hW⟩ := exists_current_bounds q hp hc hΨp hΨc
  refine ⟨b,c,hb,hc',hD,hW,fun r N => (pi_norm_le_iff_of_nonempty _).mpr fun a =>
    (pi_norm_le_iff_of_nonempty _).mpr fun x => ?_⟩
  exact currentDefect_point r hc hΨp hΨc hD hW N a x

/-- Rząd drugi prądu Diraca i pierwszy całego prądu Diraca–Wilsona. -/
theorem current_rates (r q : ℝ) (hp : ∀ a, TorusPeriodic (A a))
    (hc : ∀ a, ContDiff ℝ 2 (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 2 Ψ) :
    MeshRate 1 (fun N => ‖currentDefect r q A Ψ N‖) ∧
    MeshRate 2 (fun N => ‖currentDefect 0 q A Ψ N‖) := by
  obtain ⟨b,c,hb,_,_,_,he⟩ := current_uniform q hp hc hΨp hΨc
  refine dirac_rates_of_bound (u := fun s N => ‖currentDefect s q A Ψ N‖)
    (M₂ := 2*c/3) hb (fun _ _ => norm_nonneg _) ?_ r
  exact fun s N => (he s N).trans_eq (by ring)

end Current

/-! ## Prawo Gaussa i równanie Ampère'a -/

section Sources

/-- Prawa strona ciągłego równania Ampère'a. -/
def ampereC (q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor) (a : Fin 3) (y : Y) : ℝ :=
  magneticC A a y - q * contCurrent (Ψ y) a

/-- Różnica pełnych prawych stron na wszystkich łączach. -/
def ampereDefect (r q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor) (N : ℕ) :
    LinkArray (uniformDims N) :=
  fun a x =>
    (magnetic (gaugeSamples N A) a x -
       q * diracWilsonCurrent r q (gaugeSamples N A) (weightedSpin N Ψ) a x) / meshH N ^ 3 -
    ampereC q A Ψ a (mid N a (physCoord N x))

/-- Próbkowanie tła w jednostkach ładunku komórki. -/
def backgroundSamples (N : ℕ) (bg : Y → ℝ) : X N → ℝ :=
  fun x => meshH N ^ 3 * bg (physCoord N x)

/-- Błąd zrekonstruowanej lewej strony prawa Gaussa, z dowolnym tłem. -/
def gaussDefect (q : ℝ) (bg : Y → ℝ) (Ψ : Y → DiracSpinor) (E : OneForm) (N : ℕ) :
    X N → ℝ :=
  fun x => gaussDW q (backgroundSamples N bg) (weightedSpin N Ψ)
    (weightedLinks N (meshH N ^ 2) E) x / meshH N ^ 3 -
      (divC E (physCoord N x) - q * (diracDensity (Ψ (physCoord N x)) - bg (physCoord N x)))

/-- Kwadrat normy skali jest objętością komórki również w rachunku rzeczywistym. -/
theorem norm_spinScale_sq (N : ℕ) : ‖spinScale N‖ ^ 2 = meshH N ^ 3 := by
  rw [spinScale, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hpos N).le]
  ring

/-- Dokładne skalowanie gęstości spinu, bez założeń o gładkości i okresowości. -/
theorem density_scaled (Ψ : Y → DiracSpinor) (N : ℕ) (x : X N) :
    diracDensity (weightedSpin N Ψ x) = meshH N ^ 3 * diracDensity (Ψ (physCoord N x)) := by
  simp only [diracDensity, normSq, weightedSpin, spinSamples, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, norm_mul, mul_pow, norm_spinScale_sq, mul_add]

/-- Po przeskalowaniu gęstość i tło nie wprowadzają błędu do prawa Gaussa. -/
theorem gaussDefect_eq (q : ℝ) (bg : Y → ℝ) (Ψ : Y → DiracSpinor) (E : OneForm) (N : ℕ) :
    gaussDefect q bg Ψ E N = divDefect E N := by
  funext x
  have hh := (hpos N).ne'
  rw [gaussDefect, divDefect, gaussDW, backgroundSamples, density_scaled]
  field_simp
  ring

/-- Dla ciągłego prawa Gaussa sam zrekonstruowany więz jest równy błędowi dywergencji. -/
theorem gaussDW_residual {q : ℝ} {bg : Y → ℝ} {Ψ : Y → DiracSpinor} {E : OneForm}
    (hG : ∀ y, divC E y = q * (diracDensity (Ψ y) - bg y)) (N : ℕ) :
    (fun x => gaussDW q (backgroundSamples N bg) (weightedSpin N Ψ)
      (weightedLinks N (meshH N ^ 2) E) x / meshH N ^ 3) = divDefect E N := by
  rw [← gaussDefect_eq q bg Ψ E N]
  funext x
  rw [gaussDefect, hG, sub_self, sub_zero]

/-- Wersja prawa Gaussa z pochodnymi w stylu struktury Gauss dla ładunku jeden. -/
theorem divC_of_gauss {bg : Y → ℝ} {Ψ : Y → DiracSpinor} {E : OneForm} (hg : Gauss Ψ E bg)
    (y : Y) : divC E y = diracDensity (Ψ y) - bg y := by
  obtain ⟨d,hd,hs⟩ := hg y
  rw [divC, ← hs]
  exact Finset.sum_congr rfl fun a _ => partialD_eq_of_hasDerivAt (f := E a) (hd a)

/-- Błąd prawa Gaussa zanika jednostajnie w drugim rzędzie dla dowolnych tła i spinora. -/
theorem gauss_rate {E : OneForm} (q : ℝ) (bg : Y → ℝ) (Ψ : Y → DiracSpinor)
    (hp : ∀ a, TorusPeriodic (E a)) (hc : ∀ a, ContDiff ℝ 3 (E a)) :
    MeshRate 2 (fun N => ‖gaussDefect q bg Ψ E N‖) := by
  simp only [gaussDefect_eq]
  exact (maxwell_rates hp hc).1

/-- Dokładny rozkład błędu równania Ampère'a na błąd magnetyczny i prądowy. -/
theorem ampereDefect_eq (r q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor) (N : ℕ) :
    ampereDefect r q A Ψ N = magneticDefect A N - q • currentDefect r q A Ψ N := by
  funext a x
  simp only [ampereDefect, magneticDefect, currentDefect, gaugeSamples, ampereC, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

variable {A : OneForm} {Ψ : Y → DiracSpinor}

/-- Oszacowanie źródła z jawnym rozdzieleniem wkładu magnetycznego i obu części prądu. -/
theorem ampere_uniform (q : ℝ) (hp : ∀ a, TorusPeriodic (A a))
    (hc : ∀ a, ContDiff ℝ 4 (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 2 Ψ) :
    ∃ B C D : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ FourthBound D A ∧
      FamilyBound 2 B (currentD q A Ψ) ∧ FamilyBound 1 C (currentW q A Ψ) ∧
      ∀ r N, ‖ampereDefect r q A Ψ N‖ ≤ D * meshH N ^ 2 / 3 +
        |q| * (B * meshH N ^ 2 / 2 + |r| * C * meshH N) := by
  obtain ⟨d,hd,h₄,hm⟩ := magnetic_uniform hp hc
  obtain ⟨b,c,hb,hc',h₂,h₁,hj⟩ := current_uniform q hp (fun a => (hc a).of_le (by norm_num)) hΨp hΨc
  refine ⟨b,c,d,hb,hc',hd,h₄,h₂,h₁,fun r N => ?_⟩
  rw [ampereDefect_eq]
  refine (norm_sub_le _ _).trans (add_le_add (hm N) ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hj r N) (abs_nonneg _)

/-- Dla r=0 pełna prawa strona zachowuje rząd drugi również przy niezerowym q. -/
theorem ampere_rates (r q : ℝ) (hp : ∀ a, TorusPeriodic (A a))
    (hc : ∀ a, ContDiff ℝ 4 (A a)) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 2 Ψ) :
    MeshRate 1 (fun N => ‖ampereDefect r q A Ψ N‖) ∧
    MeshRate 2 (fun N => ‖ampereDefect 0 q A Ψ N‖) := by
  obtain ⟨b,c,d,hb,_,hd,_,_,_,he⟩ := ampere_uniform q hp hc hΨp hΨc
  refine dirac_rates_of_bound (u := fun s N => ‖ampereDefect s q A Ψ N‖)
    (M₂ := 2 * |q| * c / 3) (M₃ := 2 * d / 3 + |q| * b) (by positivity) (fun _ _ => norm_nonneg _) ?_ r
  exact fun s N => (he s N).trans_eq (by ring)

end Sources

end SeedCore.L6_LocalConsistency.Local
end

/-! ## Reszty równań ewolucji na próbkach rozwiązania ciągłego

Czas kratowy oznaczamy przez τ, czas fizyczny przez t = h τ. Podstawiamy
dokładne próbki pól ciągłych do równań L4, różniczkujemy względem τ
i przeliczamy resztę na jednostki fizyczne. Nie korzystamy z własności
trajektorii kratowej ani z tezy o jej zbieżności.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LocalConsistency.Local

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier (mid)
open Set Filter Topology

section Time

/-- Wyłącznie równania ciągłe w ustalonej chwili, bez warunku o siatkach lub zbieżności. -/
structure LocalPDEAt (m q : ℝ) (Ψ : ℝ → Y → DiracSpinor) (A E : ℝ → OneForm) (t : ℝ) : Prop where
  dirac : ∀ y, HasDerivAt (fun s => Ψ s y) ((-Complex.I) • diracC m q (A t) (Ψ t) y) t
  faraday : ∀ a y, HasDerivAt (fun s => A s a y) (-E t a y) t
  ampere : ∀ a y, HasDerivAt (fun s => E s a y) (ampereC q (A t) (Ψ t) a y) t

/-- Próbki spinora jako funkcja czasu kratowego. -/
def spinPath (N : ℕ) (Ψ : ℝ → Y → DiracSpinor) (τ : ℝ) :=
  weightedSpin N (Ψ (meshH N * τ))

/-- Próbki pól na łączach jako funkcja czasu kratowego. -/
def linkPath (N : ℕ) (w : ℝ) (F : ℝ → OneForm) (τ : ℝ) :=
  weightedLinks N w (F (meshH N * τ))

/-- Różnica stron równania Diraca w skali fizycznej. -/
def spinResidual (m r q : ℝ) (Ψ : ℝ → Y → DiracSpinor) (A : ℝ → OneForm)
    (t : ℝ) (N : ℕ) : DiracField (uniformDims N) :=
  fun x => (meshH N)⁻¹ • ((spinScale N)⁻¹ •
    (deriv (fun τ => spinPath N Ψ τ x) (t / meshH N) -
      (-Complex.I) • diracWilsonH (meshH N * m) r q (gaugeSamples N (A t)) (weightedSpin N (Ψ t)) x))

/-- Różnica stron równania Faradaya w skali fizycznej. -/
def faradayResidual (A E : ℝ → OneForm) (t : ℝ) (N : ℕ) : LinkArray (uniformDims N) :=
  fun a x => (deriv (fun τ => linkPath N (meshH N) A τ a x) (t / meshH N) -
    (-weightedLinks N (meshH N ^ 2) (E t) a x)) / meshH N ^ 2

/-- Różnica stron równania Ampère'a w skali fizycznej. -/
def ampereResidual (r q : ℝ) (Ψ : ℝ → Y → DiracSpinor) (A E : ℝ → OneForm)
    (t : ℝ) (N : ℕ) : LinkArray (uniformDims N) :=
  fun a x => (deriv (fun τ => linkPath N (meshH N ^ 2) E τ a x) (t / meshH N) -
    (magnetic (gaugeSamples N (A t)) a x -
      q * diracWilsonCurrent r q (gaugeSamples N (A t)) (weightedSpin N (Ψ t)) a x)) / meshH N ^ 3

/-- Reguła łańcuchowa przy przejściu od czasu fizycznego do kratowego. -/
theorem hasDerivAt_grid_time {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {v : V} {t : ℝ} (hf : HasDerivAt f v t) (N : ℕ) :
    HasDerivAt (fun τ => f (meshH N * τ)) (meshH N • v) (t / meshH N) := by
  have he : t = meshH N * (t / meshH N) := (mul_div_cancel₀ _ (hpos N).ne').symm
  have hd := hf.scomp_of_eq (t / meshH N)
    ((hasDerivAt_id' (t / meshH N)).const_mul (meshH N)) he
  rw [mul_one] at hd
  exact hd

/-- Pochodna próbek spinora z pełnym czynnikiem zmiany czasu i amplitudy. -/
theorem spinPath_deriv {Ψ : ℝ → Y → DiracSpinor} {t : ℝ} {v : Y → DiracSpinor}
    (hd : ∀ y, HasDerivAt (fun s => Ψ s y) (v y) t) (N : ℕ) (x : X N) :
    deriv (fun τ => spinPath N Ψ τ x) (t / meshH N) =
      spinScale N • (meshH N • v (physCoord N x)) :=
  ((hasDerivAt_grid_time (hd (physCoord N x)) N).const_smul (spinScale N)).deriv

/-- Pochodna próbek pola na łączach, z dowolnym czynnikiem skali w. -/
theorem linkPath_deriv {F : ℝ → OneForm} {t : ℝ} {v : OneForm}
    (hd : ∀ a y, HasDerivAt (fun s => F s a y) (v a y) t) (N : ℕ) (w : ℝ) (a : Fin 3) (x : X N) :
    deriv (fun τ => linkPath N w F τ a x) (t / meshH N) =
      w * (meshH N * v a (mid N a (physCoord N x))) :=
  ((hasDerivAt_grid_time (hd a (mid N a (physCoord N x))) N).const_mul w).deriv

variable {m q t : ℝ} {Ψ : ℝ → Y → DiracSpinor} {A E : ℝ → OneForm}

/-- Reszta równania Diraca to błąd przestrzenny razy faza i. -/
theorem spinResidual_eq (hd : LocalPDEAt m q Ψ A E t) (r : ℝ) (N : ℕ) :
    spinResidual m r q Ψ A t N = Complex.I •
      diracDefect m r q (A t) (Ψ t) N (gaugeSamples N (A t)) := by
  funext x
  rw [spinResidual, spinPath_deriv (v := fun y => (-Complex.I) • diracC m q (A t) (Ψ t) y) hd.dirac,
    smul_sub, inv_smul_smul₀ (spinScale_ne_zero N), smul_sub, inv_smul_smul₀ (hpos N).ne',
    smul_comm (spinScale N)⁻¹ (-Complex.I), smul_comm (meshH N)⁻¹ (-Complex.I),
    Pi.smul_apply, diracDefect, smul_sub, neg_smul, neg_smul]
  abel

/-- W równaniu A' = −E próbki obu pól leżą w dokładnie tym samym punkcie. -/
theorem faradayResidual_zero (hd : LocalPDEAt m q Ψ A E t) (N : ℕ) :
    faradayResidual A E t N = 0 := by
  funext a x
  rw [faradayResidual, linkPath_deriv (v := fun b y => -E t b y) hd.faraday]
  simp only [weightedLinks, linkSamples, Pi.zero_apply]
  ring

/-- W równaniu E' = magnetic − q J zmiana czasu usuwa dokładnie jeden czynnik h. -/
theorem ampereResidual_eq (hd : LocalPDEAt m q Ψ A E t) (r : ℝ) (N : ℕ) :
    ampereResidual r q Ψ A E t N = -ampereDefect r q (A t) (Ψ t) N := by
  funext a x
  have hh := (hpos N).ne'
  rw [ampereResidual, linkPath_deriv hd.ampere, Pi.neg_apply, Pi.neg_apply, ampereDefect]
  field_simp
  ring

/-- Lokalne reszty w czasie kratowym mają ten sam rząd co operatory przestrzenne. -/
theorem residual_rates (hd : LocalPDEAt m q Ψ A E t) (r : ℝ)
    (hp : ∀ a, TorusPeriodic (A t a)) (hc : ∀ a, ContDiff ℝ 4 (A t a))
    (hΨp : TorusPeriodic (Ψ t)) (hΨc : ContDiff ℝ 3 (Ψ t)) :
    MeshRate 1 (fun N => ‖spinResidual m r q Ψ A t N‖) ∧
    MeshRate 2 (fun N => ‖spinResidual m 0 q Ψ A t N‖) ∧
    (∀ N, faradayResidual A E t N = 0) ∧
    MeshRate 1 (fun N => ‖ampereResidual r q Ψ A E t N‖) ∧
    MeshRate 2 (fun N => ‖ampereResidual 0 q Ψ A E t N‖) := by
  have hs := diracWilsonH_rates m r q hp (fun a => (hc a).of_le (by norm_num)) hΨp hΨc
  have ha := ampere_rates r q hp hc hΨp (hΨc.of_le (by norm_num))
  simp only [spinResidual_eq hd, ampereResidual_eq hd, norm_smul, Complex.norm_I, one_mul, norm_neg]
  exact ⟨hs.1, hs.2, faradayResidual_zero hd, ha⟩

/-- Zmienna dB w L6 jest pochodną rotacji występującą w magneticC. -/
theorem base_magneticC (g : Base) (t : ℝ) (a : Fin 3) (y : Y) :
    magneticC (g.contA t) a y = ∑ b, g.dB t a b y := by
  refine Finset.sum_congr rfl fun b _ => ?_
  have he : curlC (g.contA t) a b = fun z => g.dA t a b z - g.dA t b a z := by
    funext z
    rw [curlC, partialD_eq_of_hasDerivAt (f := g.contA t b) (g.spatial_dA t a b z),
      partialD_eq_of_hasDerivAt (f := g.contA t a) (g.spatial_dA t b a z)]
  rw [he]
  exact partialD_eq_of_hasDerivAt (f := fun z => g.dA t a b z - g.dA t b a z)
    (g.spatial_dB t a b y)

/-- Równania dziedziczone z Base bez korzystania z jakiegokolwiek warunku zbieżności. -/
theorem base_localPDE (g : Base) (t : ℝ) :
    LocalPDEAt 1 1 g.contPsi g.contA g.contE t := by
  constructor
  · intro y
    rw [diracC_eq_contDiracH, spinPartial_eq (D := fun a => g.dPsi t a y)
      (fun a => g.spatial_dPsi t a y)]
    obtain ⟨hl,hl',hr,hr'⟩ := g.pde_dirac t y
    exact (hl.prodMk hl').prodMk (hr.prodMk hr')
  · exact g.pde_faraday t
  · intro a y
    rw [ampereC, base_magneticC, one_mul]
    exact g.pde_ampere t a y

/-- Dla danych z Base dodatkowa hipoteza dotyczy tylko regularności przestrzennej w chwili t. -/
theorem base_residual_rates (g : Base) (t : ℝ) (hc : ∀ a, ContDiff ℝ 4 (g.contA t a))
    (hΨc : ContDiff ℝ 3 (g.contPsi t)) :
    MeshRate 1 (fun N => ‖spinResidual 1 1 1 g.contPsi g.contA t N‖) ∧
    (∀ N, faradayResidual g.contA g.contE t N = 0) ∧
    MeshRate 1 (fun N => ‖ampereResidual 1 1 g.contPsi g.contA g.contE t N‖) := by
  obtain ⟨hs, _, hf, ha, _⟩ := residual_rates (base_localPDE g t) 1
    (g.periodic_A t) hc (g.periodic_psi t) hΨc
  exact ⟨hs,hf,ha⟩

end Time

/-! ## Stałe lokalnej spójności na przedziale |t| ≤ T

Wystarczającym warunkiem jest łączna gładkość w czasie i przestrzeni.
Dla gładkich rodzin krzywych stosujemy zwartość zbioru
[-T,T] × [0,1]³ × [-1,1]. Wynik dotyczy błędów operatorów na próbkach,
bez estymaty narastania błędu rozwiązań siatkowych w czasie.
-/

section Compact

/-- Argumenty rodziny krzywych to czas, punkt przestrzeni oraz przesunięcie osiowe. -/
abbrev CurvePoint := (ℝ × Y) × ℝ

/-- Łączna regularność składowych 1-formy w czasie i przestrzeni. -/
def JointForm (k : ℕ) (A : ℝ → OneForm) : Prop :=
  ∀ a, ContDiff ℝ k (fun p : ℝ × Y => A p.1 a p.2)

/-- Okresowość wszystkich składowych w każdej chwili. -/
def PeriodicForm (A : ℝ → OneForm) : Prop := ∀ t a, TorusPeriodic (A t a)

section Family
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Przekrój czasowy pola łącznie gładkiego jest gładki. -/
theorem contDiff_time_slice {k : ℕ} {f : ℝ → Y → V}
    (hc : ContDiff ℝ k (Function.uncurry f)) (t : ℝ) : ContDiff ℝ k (f t) :=
  hc.comp (show ContDiff ℝ k (fun y : Y => (t,y)) from contDiff_const.prodMk contDiff_id)

/-- Złożenie z przesunięciem zależnym gładko od kroku. -/
theorem contDiff_time_shift {k : ℕ} {f : ℝ → Y → V}
    (hc : ContDiff ℝ k (Function.uncurry f)) (a : Fin 3)
    {d : CurvePoint → ℝ} (hd : ContDiff ℝ k d) :
    ContDiff ℝ k (fun p : CurvePoint => f p.1.1 (shift p.1.2 a (d p))) := by
  have he : ContDiff ℝ k (fun p : CurvePoint => (p.1.1, shift p.1.2 a (d p))) :=
    (contDiff_fst.fst).prodMk ((contDiff_shift a k).comp ((contDiff_fst.snd).prodMk hd))
  exact hc.comp he

/-- Pochodna przestrzenna pola zachowuje o jeden niższą łączną gładkość. -/
theorem contDiff_time_partial {k : ℕ} {f : ℝ → Y → V}
    (hc : ContDiff ℝ (k + 1 : ℕ) (Function.uncurry f)) (a : Fin 3) :
    ContDiff ℝ k (fun p : ℝ × Y => partialD (f p.1) a p.2) := by
  let F : (ℝ × Y) → ℝ → V := fun p => line (f p.1) a p.2
  have he : ContDiff ℝ (k + 1 : ℕ) (Function.uncurry F) :=
    contDiff_time_shift hc a contDiff_snd
  have h₀ : ContDiff ℝ k (fun p : ℝ × Y => (p, (0 : ℝ))) := contDiff_id.prodMk contDiff_const
  exact (contDiff_slice_deriv he).comp h₀

/-- Wspólna stała na dowolnym ograniczonym przedziale czasu. -/
theorem exists_time_bound {ι : Type*} [Finite ι] (k : ℕ) (T : ℝ)
    (F : ℝ → ι → Y → ℝ → V)
    (hc : ∀ i, ContDiff ℝ k (fun p : CurvePoint => F p.1.1 i p.1.2 p.2))
    (hp : ∀ t i, TorusPeriodic (F t i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |t| ≤ T → FamilyBound k B (F t) := by
  let G (i : ι) (p : ℝ × Y) := F p.1 i p.2
  have hs : IsCompact ((Icc (-T) T ×ˢ Icc (0 : Y) 1) ×ˢ Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  choose C hC using fun i => hs.exists_bound_of_continuousOn
    (continuous_slice_iteratedDeriv (F := G i) k (hc i)).continuousOn
  obtain ⟨B,hB⟩ := Finite.bddAbove_range C
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro t ht i y s hs'
  let z : Y := fun j => Int.fract (y j)
  have hz : z ∈ Icc (0 : Y) 1 :=
    ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  have hi := hC i ((t,z),s) ⟨⟨abs_le.mp ht,hz⟩,abs_le.mp hs'⟩
  change ‖iteratedDeriv k (F t i z) s‖ ≤ C i at hi
  have hzy : F t i z = F t i y := (hp t i).fract y
  rw [hzy] at hi
  exact hi.trans ((hB (mem_range_self i)).trans (le_max_right _ _))

end Family

variable {A : ℝ → OneForm} {ψ : ℝ → Y → SeedPair} {Ψ : ℝ → Y → DiracSpinor}

/-- Gładkość 1-formy w każdym ustalonym czasie. -/
theorem JointForm.slice {k : ℕ} (hc : JointForm k A) (t : ℝ) (a : Fin 3) :
    ContDiff ℝ k (A t a) :=
  contDiff_time_slice (f := fun s => A s a) (hc a) t

/-- Ograniczenia zwykłych pochodnych w tych samych jednostkach co w oszacowaniu Maxwella. -/
theorem time_link_bound {k : ℕ} (T : ℝ) (hp : PeriodicForm A) (hc : JointForm k A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |t| ≤ T → LinkBound k B (A t) := by
  let F (t : ℝ) (i : Fin 3 × Fin 3) := line (A t i.2) i.1
  have hF (i : Fin 3 × Fin 3) :
      ContDiff ℝ k (fun p : CurvePoint => F p.1.1 i p.1.2 p.2) :=
    contDiff_time_shift (f := fun t => A t i.2) (hc i.2) i.1 contDiff_snd
  have hP (t : ℝ) (i : Fin 3 × Fin 3) : TorusPeriodic (F t i) :=
    fun y a => funext fun s => (hp t i.2).shifted i.1 s y a
  obtain ⟨B,hB,h⟩ := exists_time_bound k T F hF hP
  exact ⟨B,hB,fun t ht a b => h t ht (a,b)⟩

/-- Ograniczenie wybranych czwartych pochodnych w całym przedziale. -/
theorem time_fourth_bound (T : ℝ) (hp : PeriodicForm A) (hc : JointForm 4 A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |t| ≤ T → FourthBound B (A t) := by
  let F (a : Fin 3) (t : ℝ) : OneForm := fun b => partialD (A t b) a
  have hP (a : Fin 3) : PeriodicForm (F a) :=
    fun t b => periodic_partialD (hp t b) a
  have hC (a : Fin 3) : JointForm 3 (F a) :=
    fun b => contDiff_time_partial (f := fun t => A t b) (k := 3) (hc b) a
  choose C h using fun a => time_link_bound T (hP a) (hC a)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range C
  refine ⟨B,(h 0).1.trans (hB (mem_range_self 0)),?_⟩
  intro t ht a b c y s hs
  exact ((h a).2 t ht b c y s hs).trans (hB (mem_range_self a))

/-- Jednostajne ograniczenie krzywych transportu środkowego dla pojedynczej pary. -/
theorem time_weyl_bound {k : ℕ} (q T : ℝ) (hp : PeriodicForm A) (hc : JointForm k A)
    (hψp : ∀ t, TorusPeriodic (ψ t)) (hψc : ContDiff ℝ k (Function.uncurry ψ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |t| ≤ T → WeylBound k B q (A t) (ψ t) := by
  refine exists_time_bound k T (fun t => transported q (A t) (ψ t)) ?_
    (fun t a => periodic_transported q (hp t) (hψp t) a)
  intro a
  have hm := contDiff_time_shift (f := fun t => A t a) (hc a) a (contDiff_snd.div_const 2)
  have hg : ContDiff ℝ k
      (fun p : CurvePoint => -(q * (p.2 * A p.1.1 a (shift p.1.2 a (p.2/2))))) :=
    (contDiff_const.mul (contDiff_snd.mul hm)).neg
  have hs : ContDiff ℝ k
      (fun p : CurvePoint => ((-(q * (p.2 * A p.1.1 a (shift p.1.2 a (p.2/2)))) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hg
  exact (hs.mul (contDiff_const (c := Complex.I))).cexp.smul
    (contDiff_time_shift hψc a contDiff_snd)

/-- Obie chiralności mają wspólną stałą na całym przedziale. -/
theorem time_spin_bound {k : ℕ} (q T : ℝ) (hp : PeriodicForm A) (hc : JointForm k A)
    (hΨp : ∀ t, TorusPeriodic (Ψ t)) (hΨc : ContDiff ℝ k (Function.uncurry Ψ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |t| ≤ T → SpinBound k B q (A t) (Ψ t) := by
  obtain ⟨L,hL,h₁⟩ := time_weyl_bound (ψ := fun t y => (Ψ t y).1) q T hp hc
    (fun t y a => congrArg Prod.fst (hΨp t y a)) hΨc.fst
  obtain ⟨R,_,h₂⟩ := time_weyl_bound (ψ := fun t y => (Ψ t y).2) q T hp hc
    (fun t y a => congrArg Prod.snd (hΨp t y a)) hΨc.snd
  exact ⟨max L R, hL.trans (le_max_left _ _),fun t ht =>
    ⟨fun a y s hs => (h₁ t ht a y s hs).trans (le_max_left _ _),
     fun a y s hs => (h₂ t ht a y s hs).trans (le_max_right _ _)⟩⟩

/-- Łączna regularność niezbędna dla oszacowania prądu na przedziale czasu. -/
theorem contDiff_time_currents (q : ℝ) (hc : JointForm 2 A)
    (hΨc : ContDiff ℝ 2 (Function.uncurry Ψ)) (a : Fin 3) :
    ContDiff ℝ 2 (fun p : CurvePoint => currentD q (A p.1.1) (Ψ p.1.1) a p.1.2 p.2) ∧
    ContDiff ℝ 2 (fun p : CurvePoint => currentW q (A p.1.1) (Ψ p.1.1) a p.1.2 p.2) := by
  have hm := contDiff_time_shift (k := 2) hΨc a (contDiff_snd.div_const 2).neg
  have hp := contDiff_time_shift (k := 2) hΨc a (contDiff_snd.div_const 2)
  have ht : ContDiff ℝ 2 (fun p : CurvePoint => -(q * (p.2 * A p.1.1 a p.1.2))) :=
    (contDiff_const.mul (contDiff_snd.mul ((hc a).comp contDiff_fst))).neg
  have hu : ContDiff ℝ 2 (fun p : CurvePoint => ((-(q * (p.2 * A p.1.1 a p.1.2)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ht
  have hz : ContDiff ℝ 2 (fun p : CurvePoint => bondPhase q (A p.1.1) a p.1.2 p.2) :=
    (hu.mul (contDiff_const (c := Complex.I))).cexp
  have hd := (contDiff_pairInner hm.fst (contDiff_pauli hp.fst a)).sub
    (contDiff_pairInner hm.snd (contDiff_pauli hp.snd a))
  have hw := (contDiff_pairInner hm.fst hp.snd).add (contDiff_pairInner hm.snd hp.fst)
  exact ⟨Complex.reCLM.contDiff.comp (hz.mul hd), Complex.imCLM.contDiff.comp (hz.mul hw)⟩

/-- Obie stałe dla prądu można również wybrać niezależnie od t w zadanym przedziale. -/
theorem time_current_bounds (q T : ℝ) (hp : PeriodicForm A) (hc : JointForm 2 A)
    (hΨp : ∀ t, TorusPeriodic (Ψ t)) (hΨc : ContDiff ℝ 2 (Function.uncurry Ψ)) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ t, |t| ≤ T →
      FamilyBound 2 B (currentD q (A t) (Ψ t)) ∧ FamilyBound 1 C (currentW q (A t) (Ψ t)) := by
  obtain ⟨B,hB,b⟩ := exists_time_bound 2 T (fun t => currentD q (A t) (Ψ t))
    (fun a => (contDiff_time_currents q hc hΨc a).1)
    (fun t a => (periodic_currents q (hp t) (hΨp t) a).1)
  obtain ⟨C,hC,c⟩ := exists_time_bound 1 T (fun t => currentW q (A t) (Ψ t))
    (fun a => (contDiff_time_currents q hc hΨc a).2.of_le (by norm_num))
    (fun t a => (periodic_currents q (hp t) (hΨp t) a).2)
  exact ⟨B,C,hB,hC,fun t ht => ⟨b t ht,c t ht⟩⟩

/-- Rząd drugi obu różnic Maxwella z jedną stałą na wszystkich siatkach i w czasie. -/
theorem time_maxwell_uniform (T : ℝ) (hp : PeriodicForm A) (hc : JointForm 3 A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |t| ≤ T → ∀ N,
      ‖divDefect (A t) N‖ ≤ B * meshH N ^ 2 / 8 ∧
      ‖fluxDefect (A t) N‖ ≤ B * meshH N ^ 2 / 12 := by
  obtain ⟨B,hB,hb⟩ := time_link_bound T hp hc
  exact ⟨B,hB,fun t ht N =>
    ⟨divDefect_bound (hp t) (hc.slice t) (hb t ht) N,
      fluxDefect_bound (hp t) (hc.slice t) (hb t ht) N⟩⟩

/-- Oszacowanie przestrzennego hamiltonianu na całym przedziale przy założeniu łącznej klasy C³. -/
theorem time_dirac_uniform (q T : ℝ) (hp : PeriodicForm A) (hc : JointForm 3 A)
    (hΨp : ∀ t, TorusPeriodic (Ψ t)) (hΨc : ContDiff ℝ 3 (Function.uncurry Ψ)) :
    ∃ B₂ B₃ : ℝ, 0 ≤ B₂ ∧ 0 ≤ B₃ ∧ ∀ t, |t| ≤ T → ∀ (m r : ℝ) (N : ℕ),
      ‖diracDefect m r q (A t) (Ψ t) N (gaugeSamples N (A t))‖ ≤
        B₃ * meshH N ^ 2 / 2 + 3 * |r| * B₂ * meshH N / 2 := by
  obtain ⟨B₂,h₂,b₂⟩ := time_spin_bound (k := 2) q T hp (fun a => (hc a).of_le (by norm_num))
    hΨp (hΨc.of_le (by norm_num))
  obtain ⟨B₃,h₃,b₃⟩ := time_spin_bound (k := 3) q T hp hc hΨp hΨc
  exact ⟨B₂,B₃,h₂,h₃,fun t ht m r N => diracDefect_bound m r (hp t) (hc.slice t) (hΨp t)
    (contDiff_time_slice (k := 3) hΨc t) (b₂ t ht) (b₃ t ht) N⟩

/-- Wspólne oszacowanie prawej strony Ampère'a przy sprzężeniu q. -/
theorem time_ampere_uniform (q T : ℝ) (hp : PeriodicForm A) (hc : JointForm 4 A)
    (hΨp : ∀ t, TorusPeriodic (Ψ t)) (hΨc : ContDiff ℝ 2 (Function.uncurry Ψ)) :
    ∃ B C D : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ ∀ t, |t| ≤ T → ∀ r N,
      ‖ampereDefect r q (A t) (Ψ t) N‖ ≤ D * meshH N ^ 2 / 3 +
        |q| * (B * meshH N ^ 2 / 2 + |r| * C * meshH N) := by
  obtain ⟨D,hD,hd⟩ := time_fourth_bound T hp hc
  obtain ⟨B,C,hB,hC,hj⟩ := time_current_bounds q T hp (fun a => (hc a).of_le (by norm_num)) hΨp hΨc
  refine ⟨B,C,D,hB,hC,hD,fun t ht r N => ?_⟩
  rw [ampereDefect_eq]
  refine (norm_sub_le _ _).trans (add_le_add (magneticDefect_bound (hp t) (hc.slice t) (hd t ht) N) ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (pi_norm_le_iff_of_nonempty _).mpr fun a =>
    (pi_norm_le_iff_of_nonempty _).mpr fun x => ?_
  exact currentDefect_point r (fun i => (hc.slice t i).of_le (by norm_num)) (hΨp t)
    (contDiff_time_slice (k := 2) hΨc t) (hj t ht).1 (hj t ht).2 N a x

end Compact

end SeedCore.L6_LocalConsistency.Local
end

/-! ## Lokalna spójność na torusie jednostkowym

Pierwsze dwa twierdzenia zbierają przypadek swobodny i dwie dyskretyzacje
potencjału dla dowolnego ładunku. Wymagania dotyczą gładkości i okresowości
pól, bez hipotez o dokładności dyskretyzacji. Oszacowania z jawnymi stałymi
podają diracWilsonH_free_uniform, diracWilsonH_uniform, diracWilsonH_integral_uniform,
maxwell_uniform, magnetic_uniform i ampere_uniform. Dokładną granicę błędu
podzielonego przez h i kryterium rzędu drugiego podają
diracWilsonH_free_asymptotic, diracWilsonH_integral_asymptotic
oraz diracWilsonH_midpoint_asymptotic.

Dalsze twierdzenia dotyczą lokalnych reszt równań ewolucji po podstawieniu
próbek dokładnego rozwiązania. Nie zakładają zbieżności rozwiązań siatkowych.
Oszacowanie reszty nie dowodzi stabilności ani istnienia świadka GateV2.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LocalConsistency.Local

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier (mid)
open Set Filter Topology

/-- Przypadek swobodny dla dowolnych okresowych danych C³. Norma obejmuje całą siatkę.
Drugie oszacowanie wyłącza poprawkę Wilsona. Masa jest dokładna po rekonstrukcji. -/
theorem local_consistency_free {Ψ : Y → DiracSpinor} {F : OneForm}
    (m r : ℝ) (L : ∀ N, LinkArray (uniformDims N))
    (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ)
    (hp : ∀ a, TorusPeriodic (F a)) (hc : ∀ a, ContDiff ℝ 3 (F a)) :
    MeshRate 1 (fun N => ‖diracDefect m r 0 0 Ψ N (L N)‖) ∧
    MeshRate 2 (fun N => ‖diracDefect m 0 0 0 Ψ N (L N)‖) ∧
    MeshRate 2 (fun N => ‖divDefect F N‖) ∧
    MeshRate 2 (fun N => ‖fluxDefect F N‖) := by
  obtain ⟨hw,hk⟩ := diracWilsonH_free_rates m r L hΨp hΨc
  exact ⟨hw,hk,maxwell_rates hp hc⟩

/-- Dla każdego q te same rzędy dają próbki środkowe i dokładne całki łącza.
W obu wariantach wystarczy A klasy C². -/
theorem local_consistency_charged {Ψ : Y → DiracSpinor} {A : OneForm}
    (m r q : ℝ) (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ)
    (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 2 (A a)) :
    MeshRate 1 (fun N => ‖diracDefect m r q A Ψ N (gaugeSamples N A)‖) ∧
    MeshRate 2 (fun N => ‖diracDefect m 0 q A Ψ N (gaugeSamples N A)‖) ∧
    MeshRate 1 (fun N => ‖diracDefect m r q A Ψ N (integralLinks N A)‖) ∧
    MeshRate 2 (fun N => ‖diracDefect m 0 q A Ψ N (integralLinks N A)‖) := by
  obtain ⟨hw,hk⟩ := diracWilsonH_midpoint_rates m r q hp hc hΨp hΨc
  exact ⟨hw,hk,diracWilsonH_integral_rates m r q hp hc hΨp hΨc⟩

/-- Przy zerowym q stałe B₂, B₃ to ograniczenia zwykłych pochodnych wzdłuż osi. -/
theorem spinBound_free_iff (k : ℕ) (B : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor) :
    SpinBound k B 0 A Ψ ↔
      FamilyBound k B (line (fun y => (Ψ y).1)) ∧ FamilyBound k B (line (fun y => (Ψ y).2)) := by
  simp only [SpinBound, WeylBound, transported_free]

/-- Dla q=0 pochodna kowariantna jest dokładnie zwykłą pochodną kierunkową. -/
theorem covD_free (A : OneForm) (ψ : Y → SeedPair) (a : Fin 3) (y : Y) :
    covD 0 A ψ a y = partialD ψ a y := by
  simp [covD]

/-- Dokładne skrócenie masy kratowej po wyłączeniu członu Wilsona. -/
theorem mass_without_wilson (m q : ℝ) (N : ℕ) (L : LinkArray (uniformDims N))
    (ψ : Y → SeedPair) (x : X N) :
    (meshH N)⁻¹ • massWilsonOp (meshH N * m) 0 q L (pairSamples N ψ) x =
      (m : ℂ) • ψ (physCoord N x) := by
  simp only [massWilsonOp, zero_div, Complex.ofReal_zero, zero_smul, add_zero, Complex.coe_smul,
    smul_smul, inv_mul_cancel_left₀ (hpos N).ne', pairSamples]

/-- Po wyłączeniu Wilsona błąd jest dokładnie błędem samej kinetyki, niezależnie od m. -/
theorem kinetic_defect_eq (m q : ℝ) (A : OneForm) (Ψ : Y → DiracSpinor)
    (N : ℕ) (L : LinkArray (uniformDims N)) :
    diracDefect m 0 q A Ψ N L = diracDefect 0 0 q A Ψ N L := by
  funext x
  have he (v : ℝ) : diracDefect v 0 q A Ψ N L x =
      ((meshH N)⁻¹ • weylKin 1 q L (pairSamples N (fun z => (Ψ z).1)) x -
         weylC 1 q A (fun z => (Ψ z).1) (physCoord N x),
       (meshH N)⁻¹ • weylKin (-1) q L (pairSamples N (fun z => (Ψ z).2)) x -
         weylC (-1) q A (fun z => (Ψ z).2) (physCoord N x)) := by
    rw [diracDefect, recovered_dirac, diracWilsonH, diracC, Prod.smul_mk, smul_add, smul_add]
    have h₁ : (fun y => (spinSamples N Ψ y).1) = pairSamples N (fun z => (Ψ z).1) := rfl
    have h₂ : (fun y => (spinSamples N Ψ y).2) = pairSamples N (fun z => (Ψ z).2) := rfl
    rw [h₁, h₂, mass_without_wilson v q N L (fun z => (Ψ z).2) x,
      mass_without_wilson v q N L (fun z => (Ψ z).1) x]
    apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, add_sub_add_right_eq_sub]
  exact (he m).trans (he 0).symm

/-- Norma samej poprawki Wilsona, obliczonej jako różnica dwóch działań L4. -/
theorem wilson_correction_bound {A : OneForm} {Ψ : Y → DiracSpinor} {q M : ℝ}
    (m r : ℝ) (hp : ∀ a, TorusPeriodic (A a)) (hc : ∀ a, ContDiff ℝ 2 (A a))
    (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 2 Ψ)
    (hb : SpinBound 2 M q A Ψ) (N : ℕ) :
    ‖diracDefect m r q A Ψ N (gaugeSamples N A) - diracDefect m 0 q A Ψ N (gaugeSamples N A)‖ ≤
      3 * |r| * M * meshH N / 2 := by
  refine (pi_norm_le_iff_of_nonempty _).mpr fun x => ?_
  rw [Pi.sub_apply, diracDefect, diracDefect, recovered_dirac, recovered_dirac,
    sub_sub_sub_cancel_right, diracWilsonH, diracWilsonH, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_add,
    add_sub_add_left_eq_sub]
  have h₁ : (fun y => (spinSamples N Ψ y).1) = pairSamples N (fun z => (Ψ z).1) := rfl
  have h₂ : (fun y => (spinSamples N Ψ y).2) = pairSamples N (fun z => (Ψ z).2) := rfl
  rw [h₁, h₂, mass_without_wilson m q N _ (fun z => (Ψ z).2) x,
    mass_without_wilson m q N _ (fun z => (Ψ z).1) x]
  exact max_le
    (massWilsonOp_error m r hp hc (fun y a => congrArg Prod.snd (hΨp y a)) hΨc.snd hb.2 N x)
    (massWilsonOp_error m r hp hc (fun y a => congrArg Prod.fst (hΨp y a)) hΨc.fst hb.1 N x)

/-- Oddzielne normy obu składników przy q=0. Te same stałe działają dla każdego
m, r, każdej rozdzielczości i każdej tablicy potencjałów. -/
theorem free_split_uniform {Ψ : Y → DiracSpinor} (hΨp : TorusPeriodic Ψ) (hΨc : ContDiff ℝ 3 Ψ) :
    ∃ B₂ B₃ : ℝ, 0 ≤ B₂ ∧ 0 ≤ B₃ ∧ SpinBound 2 B₂ 0 0 Ψ ∧ SpinBound 3 B₃ 0 0 Ψ ∧
      ∀ (m r : ℝ) (N : ℕ) (L : LinkArray (uniformDims N)),
        ‖diracDefect m 0 0 0 Ψ N L‖ ≤ B₃ * meshH N ^ 2 / 2 ∧
        ‖diracDefect m r 0 0 Ψ N L - diracDefect m 0 0 0 Ψ N L‖ ≤
          3 * |r| * B₂ * meshH N / 2 := by
  obtain ⟨B₂,B₃,h₂,h₃,b₂,b₃,he⟩ := diracWilsonH_free_uniform hΨp hΨc
  refine ⟨B₂,B₃,h₂,h₃,b₂,b₃,fun m r N L => ⟨?_,?_⟩⟩
  · simpa only [abs_zero, mul_zero, zero_mul, zero_div, add_zero] using he m 0 N L
  · rw [diracDefect_free_eq m r, diracDefect_free_eq m 0]
    exact wilson_correction_bound m r (fun _ _ _ => rfl) (fun _ => contDiff_const) hΨp
      (hΨc.of_le (by norm_num)) b₂ N

/-- Maksimum reszt trzech równań w skali fizycznej po wszystkich węzłach i łączach. -/
def systemResidual (m r q : ℝ) (Ψ : ℝ → Y → DiracSpinor) (A E : ℝ → OneForm)
    (t : ℝ) (N : ℕ) : ℝ :=
  max ‖spinResidual m r q Ψ A t N‖
    (max ‖faradayResidual A E t N‖ ‖ampereResidual r q Ψ A E t N‖)

variable {m q T : ℝ} {Ψ : ℝ → Y → DiracSpinor} {A E : ℝ → OneForm}

/-- Lokalne oszacowanie całego układu na każdym przedziale. Stałe niezależne od r,
N i t. Pole E występuje jedynie poprzez równania ciągłe w danej chwili. -/
theorem local_residual_uniform (hd : ∀ t, |t| ≤ T → LocalPDEAt m q Ψ A E t)
    (hp : PeriodicForm A) (hc : JointForm 4 A)
    (hΨp : ∀ t, TorusPeriodic (Ψ t)) (hΨc : ContDiff ℝ 3 (Function.uncurry Ψ)) :
    ∃ C₂ C₁ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₁ ∧ ∀ t, |t| ≤ T → ∀ (r : ℝ) (N : ℕ),
      systemResidual m r q Ψ A E t N ≤ C₂ * meshH N ^ 2 + |r| * C₁ * meshH N := by
  obtain ⟨B₂,B₃,h₂,h₃,hs⟩ := time_dirac_uniform q T hp
    (fun a => (hc a).of_le (by norm_num)) hΨp hΨc
  obtain ⟨B,C,D,hB,hC,hD,ha⟩ := time_ampere_uniform q T hp hc hΨp (hΨc.of_le (by norm_num))
  refine ⟨B₃/2 + D/3 + |q| * B/2, 3*B₂/2 + |q| * C, by positivity, by positivity, ?_⟩
  intro t ht r N
  have hh := hpos N
  let X₁ := B₃ * meshH N ^ 2 / 2 + 3 * |r| * B₂ * meshH N / 2
  let X₂ := D * meshH N ^ 2 / 3 + |q| * (B * meshH N ^ 2 / 2 + |r| * C * meshH N)
  have h₁' : 0 ≤ X₁ := by unfold X₁; positivity
  have h₂' : 0 ≤ X₂ := by unfold X₂; positivity
  rw [systemResidual, spinResidual_eq (hd t ht), faradayResidual_zero (hd t ht),
    ampereResidual_eq (hd t ht), norm_neg, norm_zero, norm_smul, Complex.norm_I, one_mul]
  refine le_trans (b := X₁ + X₂) ?_ (by unfold X₁ X₂; exact le_of_eq (by ring))
  exact max_le ((hs t ht m r N).trans (le_add_of_nonneg_right h₂'))
    (max_le (add_nonneg h₁' h₂') ((ha t ht r N).trans (le_add_of_nonneg_left h₁')))

/-- Jeden próg N₀ wystarcza do uzyskania błędu mniejszego niż ε w każdej chwili
przedziału i na każdej współrzędnej wszystkich węzłów i łączy. -/
theorem local_residual_limit (hd : ∀ t, |t| ≤ T → LocalPDEAt m q Ψ A E t)
    (hp : PeriodicForm A) (hc : JointForm 4 A)
    (hΨp : ∀ t, TorusPeriodic (Ψ t)) (hΨc : ContDiff ℝ 3 (Function.uncurry Ψ))
    (r ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t, |t| ≤ T → systemResidual m r q Ψ A E t N < ε := by
  obtain ⟨B,C,_,_,hb⟩ := local_residual_uniform hd hp hc hΨp hΨc
  have hh : Tendsto meshH atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto (fun N => B * meshH N ^ 2 + |r| * C * meshH N) atTop (𝓝 0) := by
    simpa using ((hh.pow 2).const_mul B).add (hh.const_mul (|r| * C))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hε))
  exact ⟨N₀,fun N hN t ht => (hb t ht r N).trans_lt (hN₀ N hN)⟩

/-- Przypadek m=r=q=1 z Base. Twierdzenie korzysta z jej równań ciągłych
i dwóch dodatkowych warunków gładkości. -/
theorem base_local_residual_limit (g : Base) (T : ℝ)
    (hc : JointForm 4 g.contA) (hΨc : ContDiff ℝ 3 (Function.uncurry g.contPsi))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t, |t| ≤ T →
      systemResidual 1 1 1 g.contPsi g.contA g.contE t N < ε :=
  local_residual_limit (fun t _ => base_localPDE g t) g.periodic_A hc g.periodic_psi hΨc 1 ε hε

end SeedCore.L6_LocalConsistency.Local
end

namespace SeedCore.L6_LocalConsistency

/-! ## Audyt zależności -/

#print axioms Local.centered
#print axioms Local.wilsonAxis
#print axioms Local.norm_le_majorant
#print axioms Local.hasDerivAt_reflect
#print axioms Local.even_taylor_bound
#print axioms Local.odd_taylor_bound
#print axioms Local.centered_error
#print axioms Local.wilsonAxis_bound
#print axioms Local.centered_error_C2
#print axioms Local.shift
#print axioms Local.TorusPeriodic
#print axioms Local.shift_zero
#print axioms Local.shift_add
#print axioms Local.shift_comm
#print axioms Local.mid_eq_shift
#print axioms Local.mesh_le_one
#print axioms Local.TorusPeriodic.shifted
#print axioms Local.TorusPeriodic.fract_axis
#print axioms Local.TorusPeriodic.fract
#print axioms Local.TorusPeriodic.after_eq
#print axioms Local.TorusPeriodic.before_eq
#print axioms Local.line
#print axioms Local.partialD
#print axioms Local.contDiff_shift
#print axioms Local.contDiff_line
#print axioms Local.contDiff_slice_deriv
#print axioms Local.continuous_slice_iteratedDeriv
#print axioms Local.FamilyBound
#print axioms Local.exists_family_bound
#print axioms Local.norm_sum_three_le
#print axioms Local.contDiff_slice
#print axioms Local.axis
#print axioms Local.hasDerivAt_shift
#print axioms Local.partialD_eq_fderiv
#print axioms Local.hasDerivAt_line
#print axioms Local.contDiff_partialD
#print axioms Local.periodic_partialD
#print axioms Local.OneForm
#print axioms Local.linkSamples
#print axioms Local.weightedLinks
#print axioms Local.MeshRate
#print axioms Local.meshRate_of_bound
#print axioms Local.pairSamples
#print axioms Local.gaugeSamples
#print axioms Local.transported
#print axioms Local.covD
#print axioms Local.WeylBound
#print axioms Local.transported_free
#print axioms Local.transported_origin
#print axioms Local.contDiff_transported
#print axioms Local.periodic_transported
#print axioms Local.exists_weyl_bound
#print axioms Local.hasDerivAt_phase_curve
#print axioms Local.contDiff_transport_at
#print axioms Local.hasDerivAt_transported
#print axioms Local.forward_transport
#print axioms Local.backward_transport
#print axioms Local.covDiff_scaled
#print axioms Local.wilsonLap_scaled
#print axioms Local.covDiff_error
#print axioms Local.wilsonLap_bound
#print axioms Local.weylC
#print axioms Local.diracC
#print axioms Local.spinSamples
#print axioms Local.SpinBound
#print axioms Local.diracBound
#print axioms Local.exists_spin_bound
#print axioms Local.norm_pauli
#print axioms Local.pauli_real_smul
#print axioms Local.weylKin_sum_le
#print axioms Local.weylKin_axis_sum
#print axioms Local.weylKin_error
#print axioms Local.massWilsonOp_lap_bound
#print axioms Local.massWilsonOp_error
#print axioms Local.chiral_error
#print axioms Local.diracWilsonH_error
#print axioms Local.diracWilsonH_free_links
#print axioms Local.diracWilsonH_free_error
#print axioms Local.spinScale
#print axioms Local.weightedSpin
#print axioms Local.spinScale_ne_zero
#print axioms Local.weightedSpin_initial
#print axioms Local.covDiff_const_smul
#print axioms Local.weylKin_const_smul
#print axioms Local.massWilsonOp_const_smul
#print axioms Local.diracWilsonH_const_smul
#print axioms Local.recovered_dirac
#print axioms Local.spinPartial
#print axioms Local.partialD_eq_of_hasDerivAt
#print axioms Local.spinPartial_eq
#print axioms Local.weylC_pos_one
#print axioms Local.weylC_neg_one
#print axioms Local.diracC_eq_contDiracH
#print axioms Local.diracDefect
#print axioms Local.diracDefect_bound
#print axioms Local.diracDefect_free_eq
#print axioms Local.diracWilsonH_uniform
#print axioms Local.diracWilsonH_free_uniform
#print axioms Local.dirac_rates_of_bound
#print axioms Local.diracWilsonH_rates
#print axioms Local.diracWilsonH_free_rates
#print axioms Local.covDiff_error_C2
#print axioms Local.chiral_error_C2
#print axioms Local.diracWilsonH_C2_uniform
#print axioms Local.diracWilsonH_free_C2_rate
#print axioms Local.face
#print axioms Local.divC
#print axioms Local.curlC
#print axioms Local.staggerD
#print axioms Local.LinkBound
#print axioms Local.exists_link_bound
#print axioms Local.face_comm
#print axioms Local.staggerD_error
#print axioms Local.diff_links_eq
#print axioms Local.forward_links_eq
#print axioms Local.flux_links_eq
#print axioms Local.staggerD_error_mesh
#print axioms Local.divergence_error
#print axioms Local.flux_error
#print axioms Local.divergence_scaled
#print axioms Local.flux_scaled
#print axioms Local.divDefect
#print axioms Local.fluxDefect
#print axioms Local.divDefect_bound
#print axioms Local.fluxDefect_bound
#print axioms Local.maxwell_uniform
#print axioms Local.maxwell_rates
#print axioms Local.partialD_twice
#print axioms Local.partialD_comm
#print axioms Local.FourthBound
#print axioms Local.exists_fourth_bound
#print axioms Local.hasDerivAt_staggerD
#print axioms Local.staggerD_le_deriv
#print axioms Local.staggerD_twice_error
#print axioms Local.curlH
#print axioms Local.magneticC
#print axioms Local.magneticDefect
#print axioms Local.periodic_curlH
#print axioms Local.diff_flux_eq
#print axioms Local.partialD_curlC
#print axioms Local.staggerD_curlH_error
#print axioms Local.norm_sum_off_axis_le
#print axioms Local.magnetic_error
#print axioms Local.magnetic_scaled
#print axioms Local.magneticDefect_bound
#print axioms Local.magnetic_uniform
#print axioms Local.magnetic_rate
#print axioms Local.edgeInt
#print axioms Local.integralLinks
#print axioms Local.parallelCurve
#print axioms Local.addGauge
#print axioms Local.periodic_edgeInt
#print axioms Local.edgeInt_reverse
#print axioms Local.hasDerivAt_edgeInt
#print axioms Local.edgeInt_addGauge
#print axioms Local.integralLinks_gauge
#print axioms Local.diracWilsonH_integral_gauge
#print axioms Local.parallel_origin
#print axioms Local.norm_parallelCurve
#print axioms Local.hasDerivAt_parallel
#print axioms Local.contDiff_edgeInt
#print axioms Local.contDiff_parallel
#print axioms Local.covPower
#print axioms Local.CovBound
#print axioms Local.CovSpinBound
#print axioms Local.exists_field_bound
#print axioms Local.contDiff_covD
#print axioms Local.periodic_covPower
#print axioms Local.contDiff_covPower
#print axioms Local.iteratedDeriv_parallel
#print axioms Local.parallel_derivative_bound
#print axioms Local.exists_cov_bound
#print axioms Local.exists_cov_spin_bound
#print axioms Local.integral_forward
#print axioms Local.integral_backward
#print axioms Local.covDiff_integral_error
#print axioms Local.wilsonLap_integral_bound
#print axioms Local.chiral_integral_error
#print axioms Local.diracWilsonH_integral_error
#print axioms Local.diracWilsonH_integral_uniform
#print axioms Local.diracWilsonH_integral_rates
#print axioms Local.wilsonAxis_leading
#print axioms Local.positiveCovLap
#print axioms Local.wilsonLead
#print axioms Local.wilsonLap_leading
#print axioms Local.massWilsonOp_leading
#print axioms Local.chiral_leading
#print axioms Local.diracWilsonH_leading
#print axioms Local.diracWilsonH_free_leading
#print axioms Local.lowerSite
#print axioms Local.lowerSite_sandwich
#print axioms Local.lowerSite_tendsto
#print axioms Local.spinSup
#print axioms Local.spinSup_attained
#print axioms Local.spinSamples_norm_tendsto
#print axioms Local.scaled_defect_limit
#print axioms Local.defect_order_two_iff
#print axioms Local.periodic_wilsonLead
#print axioms Local.continuous_wilsonLead
#print axioms Local.diracWilsonH_integral_asymptotic
#print axioms Local.diracWilsonH_free_asymptotic
#print axioms Local.midpoint_integral
#print axioms Local.midpoint_quadrature
#print axioms Local.phase_lipschitz
#print axioms Local.gridLink_lipschitz
#print axioms Local.link_transport_lipschitz
#print axioms Local.covDiff_link_lipschitz
#print axioms Local.wilsonLap_link_lipschitz
#print axioms Local.chiral_link_lipschitz
#print axioms Local.diracWilsonH_link_lipschitz
#print axioms Local.dirac_quadrature
#print axioms Local.diracWilsonH_midpoint_leading
#print axioms Local.diracWilsonH_midpoint_asymptotic
#print axioms Local.diracWilsonH_midpoint_uniform
#print axioms Local.diracWilsonH_midpoint_rates
#print axioms Local.bondD
#print axioms Local.bondW
#print axioms Local.bondPhase
#print axioms Local.currentD
#print axioms Local.currentW
#print axioms Local.bondD_reverse
#print axioms Local.bondW_reverse
#print axioms Local.bondPhase_reverse
#print axioms Local.currentD_even
#print axioms Local.currentW_odd
#print axioms Local.currentD_zero
#print axioms Local.currentW_zero
#print axioms Local.contDiff_pairInner
#print axioms Local.contDiff_pauli
#print axioms Local.contDiff_currents
#print axioms Local.periodic_currents
#print axioms Local.exists_current_bounds
#print axioms Local.mid_left
#print axioms Local.mid_right
#print axioms Local.spinScale_sq
#print axioms Local.bondD_scale
#print axioms Local.bondW_scale
#print axioms Local.diracWilsonCurrent_bonds
#print axioms Local.diracWilsonCurrent_scaled
#print axioms Local.even_increment
#print axioms Local.first_increment
#print axioms Local.currentDefect
#print axioms Local.currentDefect_point
#print axioms Local.current_uniform
#print axioms Local.current_rates
#print axioms Local.ampereC
#print axioms Local.ampereDefect
#print axioms Local.backgroundSamples
#print axioms Local.gaussDefect
#print axioms Local.norm_spinScale_sq
#print axioms Local.density_scaled
#print axioms Local.gaussDefect_eq
#print axioms Local.gaussDW_residual
#print axioms Local.divC_of_gauss
#print axioms Local.gauss_rate
#print axioms Local.ampereDefect_eq
#print axioms Local.ampere_uniform
#print axioms Local.ampere_rates
#print axioms Local.LocalPDEAt
#print axioms Local.spinPath
#print axioms Local.linkPath
#print axioms Local.spinResidual
#print axioms Local.faradayResidual
#print axioms Local.ampereResidual
#print axioms Local.hasDerivAt_grid_time
#print axioms Local.spinPath_deriv
#print axioms Local.linkPath_deriv
#print axioms Local.spinResidual_eq
#print axioms Local.faradayResidual_zero
#print axioms Local.ampereResidual_eq
#print axioms Local.residual_rates
#print axioms Local.base_magneticC
#print axioms Local.base_localPDE
#print axioms Local.base_residual_rates
#print axioms Local.CurvePoint
#print axioms Local.JointForm
#print axioms Local.PeriodicForm
#print axioms Local.contDiff_time_slice
#print axioms Local.contDiff_time_shift
#print axioms Local.contDiff_time_partial
#print axioms Local.exists_time_bound
#print axioms Local.JointForm.slice
#print axioms Local.time_link_bound
#print axioms Local.time_fourth_bound
#print axioms Local.time_weyl_bound
#print axioms Local.time_spin_bound
#print axioms Local.contDiff_time_currents
#print axioms Local.time_current_bounds
#print axioms Local.time_maxwell_uniform
#print axioms Local.time_dirac_uniform
#print axioms Local.time_ampere_uniform
#print axioms Local.local_consistency_free
#print axioms Local.local_consistency_charged
#print axioms Local.spinBound_free_iff
#print axioms Local.covD_free
#print axioms Local.mass_without_wilson
#print axioms Local.kinetic_defect_eq
#print axioms Local.wilson_correction_bound
#print axioms Local.free_split_uniform
#print axioms Local.systemResidual
#print axioms Local.local_residual_uniform
#print axioms Local.local_residual_limit
#print axioms Local.base_local_residual_limit

end SeedCore.L6_LocalConsistency
