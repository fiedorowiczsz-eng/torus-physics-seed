import SeedCore.V5.Sector.JetFiniteData
import SeedCore.V5.Sector.JetFiniteAdjoin
import SeedCore.V5.Sector.JetFiniteIdeal
import SeedCore.V5.Sector.JetFiniteODE
import SeedCore.V5.Sector.JetFiniteSpan
import SeedCore.V5.Sector.JetFinite
import SeedCore.V5.Sector.JetFiniteBound
import SeedCore.V5.Sector.JetFiniteZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-!
# Granice testu skończonego

Łańcuch całkowników ma dokładny próg zależny od wymiaru. Na prostej
wystarczy zmieniać stopień obserwabli, by progi rosły bez ograniczenia.
Funkcja gładka płaska w zerze obrazuje ryzyko pominięcia założenia o algebrze.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.JetFinite
namespace Tests

/-- Znormalizowany jednomian, którego pochodna obniża indeks o jeden. -/
def mon (n : ℕ) (x : ℝ) : ℝ := x ^ n / (n.factorial : ℝ)

theorem mon_zero : mon 0 = fun _ => 1 := by
  funext x
  simp [mon]

theorem mon_at_zero {n : ℕ} (hn : 0 < n) : mon n 0 = 0 := by
  simp [mon, zero_pow hn.ne']

theorem mon_at_one (n : ℕ) : mon n 1 ≠ 0 := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  unfold mon
  rw [one_pow]
  exact div_ne_zero one_ne_zero hn

theorem mon_deriv (n : ℕ) (x : ℝ) : HasDerivAt (mon (n + 1)) (mon n x) x := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h := (hasDerivAt_pow (n + 1) x).div_const ((n + 1).factorial : ℝ)
  have he : (((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1)) / ((n + 1).factorial : ℝ) =
      mon n x := by
    unfold mon
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ hn]
  rw [he] at h
  exact h

namespace Chain

abbrev State (n : ℕ) := Fin (n + 1) → ℝ

/-- Pole ma zerową składową początkową, każda następna kopiuje poprzednią. -/
def field (n : ℕ) (x : State n) : State n
  | ⟨0, _⟩ => 0
  | ⟨j + 1, hj⟩ => x ⟨j, Nat.lt_of_succ_lt hj⟩

def coord {n : ℕ} (i : Fin (n + 1)) (x : State n) : ℝ := x i

def obs (n : ℕ) : State n → ℝ := coord (Fin.last n)

def alg (n : ℕ) : Subalgebra ℝ (State n → ℝ) :=
  Algebra.adjoin ℝ (Set.range (coord (n := n)))

theorem fg (n : ℕ) : (alg n).FG :=
  Subalgebra.fg_def.mpr ⟨_, Set.finite_range (coord (n := n)), rfl⟩

theorem coord_mem {n : ℕ} (i : Fin (n + 1)) : coord i ∈ alg n :=
  Algebra.subset_adjoin (Set.mem_range_self i)

theorem along_coord {n : ℕ} (i : Fin (n + 1)) :
    along (field n) (coord i) = fun x => field n x i := by
  funext x
  let L : State n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change fderiv ℝ L x (field n x) = _
  exact congrArg (fun T : State n →L[ℝ] ℝ => T (field n x)) L.hasFDerivAt.fderiv

theorem differential (n : ℕ) : Differential (field n) (alg n) := by
  apply differential_adjoin
  rintro _ ⟨i, rfl⟩
  refine ⟨contDiff_apply ℝ (fun _ => ℝ) i, ?_⟩
  rw [along_coord]
  obtain ⟨_ | j, hj⟩ := i
  · exact (alg n).zero_mem
  · exact coord_mem (n := n) ⟨j, Nat.lt_of_succ_lt hj⟩

/-- k pochodnych współrzędnej j+k odczytuje dokładnie współrzędną j. -/
theorem iterate_coord (n j k : ℕ) (h : j + k ≤ n) :
    (along (field n))^[k] (coord ⟨j + k, Nat.lt_succ_of_le h⟩) =
      coord (n := n) ⟨j, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, along_coord]
    exact ih (by omega)

theorem iterate_obs (n k : ℕ) (hk : k ≤ n) :
    (along (field n))^[k] (obs n) = coord (n := n) ⟨n - k, by omega⟩ := by
  have h := iterate_coord n (n - k) k (Nat.sub_add_cancel hk).le
  have e : (⟨n - k + k, by omega⟩ : Fin (n + 1)) = Fin.last n :=
    Fin.ext (Nat.sub_add_cancel hk)
  rw [e] at h
  exact h

/-- Rozwiązanie z pierwszą składową równą 1 i wszystkimi pozostałymi
początkowo zerowymi. Ostatnia współrzędna ma postać tⁿ/n!. -/
def path (n : ℕ) (t : ℝ) : State n := fun i => mon i.val t

theorem solution (n : ℕ) (t : ℝ) :
    HasDerivAt (path n) (field n (path n t)) t := by
  apply hasDerivAt_pi.mpr
  rintro ⟨_ | j, hj⟩
  · change HasDerivAt (mon 0) 0 t
    rw [mon_zero]
    exact hasDerivAt_const _ _
  · exact mon_deriv j t

theorem delay (n : ℕ) :
    (∀ k < n, (along (field n))^[k] (obs n) (path n 0) = 0) ∧
    (along (field n))^[n] (obs n) (path n 0) = 1 ∧ obs n (path n 1) ≠ 0 := by
  refine ⟨?_, ?_, mon_at_one n⟩
  · intro k hk
    rw [iterate_obs n k hk.le]
    exact mon_at_zero (Nat.sub_pos_of_lt hk)
  · rw [iterate_obs n n le_rfl]
    change mon (n - n) 0 = 1
    rw [Nat.sub_self, mon_zero]

/-- W sześciu wymiarach pierwsze pięć danych od rzędu 0 do 4 jest zerowych.
W chwili 1 ostatnia współrzędna wynosi dokładnie 1/120. -/
theorem six_coordinates :
    (∀ k ≤ 4, (along (field 5))^[k] (obs 5) (path 5 0) = 0) ∧
    (along (field 5))^[5] (obs 5) (path 5 0) = 1 ∧ obs 5 (path 5 1) = 1 / 120 := by
  refine ⟨fun k hk => (delay 5).1 k (by omega), (delay 5).2.1, ?_⟩
  change mon 5 1 = 1 / 120
  norm_num [mon, Nat.factorial]

theorem above_order (n k : ℕ) (h : n < k) : (along (field n))^[k] (obs n) = 0 := by
  have htop : (along (field n))^[n + 1] (obs n) = 0 := by
    have e : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (Nat.sub_self n)
    simp only [Function.iterate_succ_apply' (along (field n)) n, iterate_obs n n le_rfl,
      e, along_coord]
    rfl
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  rw [hl, Nat.add_comm (n + 1) l, Function.iterate_add_apply, htop]
  exact Function.iterate_fixed (show along (field n) 0 = 0 from along_const _ 0) l

/-- Bezpośredni certyfikat domknięcia w rzędzie n ma zerowy ostatni wiersz. -/
theorem certificate (n : ℕ) : ClosesAt (field n) (fun _ : Unit => obs n) n := by
  have hm : obs n ∈ alg n := coord_mem (Fin.last n)
  refine ⟨fun _ k _ => (differential n _ ((differential n).iterate_mem hm k)).1, ?_⟩
  intro _
  refine ⟨fun _ _ => 0, fun _ => continuous_const, ?_⟩
  intro x
  simp [above_order n (n + 1) (Nat.lt_succ_self n)]

/-- W wymiarze n + 1 test dla ostatniej współrzędnej działa dla wszystkich
rozwiązań i chwil wtedy i tylko wtedy, gdy obejmuje co najmniej rząd n. -/
theorem sharp_threshold (n N : ℕ) :
    (∀ z : ℝ → State n, (∀ t, HasDerivAt z (field n (z t)) t) → ∀ u : ℝ,
      (∀ t, obs n (z t) = 0) ↔ ∀ k ≤ N, (along (field n))^[k] (obs n) (z u) = 0) ↔
      n ≤ N := by
  constructor
  · intro h
    refine le_of_not_gt fun hN => (delay n).2.2 ?_
    exact ((h (path n) (solution n) 0).mpr fun k hk =>
      (delay n).1 k (hk.trans_lt hN)) 1
  · intro hN z hz u
    have hm : obs n ∈ alg n := coord_mem (Fin.last n)
    constructor
    · intro h k _
      exact (differential n).iterate_zero hm hz h k u
    · intro h
      obtain ⟨K, hK⟩ := finite_test (field n) (alg n) (fg n) (differential n)
        (fun _ : Unit => obs n) (fun _ => hm)
      suffices H : ∀ t, ∀ _ : Unit, obs n (z t) = 0 from fun t => H t ()
      apply (hK z hz u).mpr
      intro _ k _
      rcases le_or_gt k n with hk | hk
      · exact h k (hk.trans hN)
      · exact congrFun (above_order n k hk) (z u)

end Chain

namespace Line

def drift (_ : ℝ) : ℝ := 1

theorem solution (t : ℝ) : HasDerivAt (fun x : ℝ => x) (drift t) t := hasDerivAt_id' t

theorem along_drift (f : ℝ → ℝ) : along drift f = deriv f := rfl

def poly : Subalgebra ℝ (ℝ → ℝ) := Algebra.adjoin ℝ {id}

theorem poly_fg : poly.FG := Subalgebra.fg_def.mpr ⟨_, Set.finite_singleton (id : ℝ → ℝ), rfl⟩

theorem poly_differential : Differential drift poly := by
  apply differential_adjoin
  intro f hf
  obtain rfl : f = id := Set.mem_singleton_iff.mp hf
  have he : along drift id = 1 := funext fun x => (hasDerivAt_id x).deriv
  rw [he]
  exact ⟨contDiff_id, one_mem _⟩

theorem poly_mon (n : ℕ) : mon n ∈ poly := by
  have h : (id : ℝ → ℝ) ∈ poly := Algebra.subset_adjoin (Set.mem_singleton id)
  have he : mon n = (id : ℝ → ℝ) ^ n * algebraMap ℝ (ℝ → ℝ) (n.factorial : ℝ)⁻¹ := by
    funext x
    exact div_eq_mul_inv _ _
  rw [he]
  exact mul_mem (pow_mem h n) (poly.algebraMap_mem _)

theorem mon_iterate (n k : ℕ) : (along drift)^[k] (mon (n + k)) = mon n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, along_drift, Nat.add_succ, deriv_eq (mon_deriv (n + k))]
    exact ih

/-- Nawet przy ustalonych X = ℝ, polu F = 1 i algebrze wielomianów
nie można pominąć zależności rzędu od samej obserwabli. -/
theorem unbounded_scalar_order (N : ℕ) :
    poly.FG ∧ Differential drift poly ∧ mon (N + 1) ∈ poly ∧
      (∀ k ≤ N, (along drift)^[k] (mon (N + 1)) 0 = 0) ∧ mon (N + 1) 1 ≠ 0 := by
  refine ⟨poly_fg, poly_differential, poly_mon _, ?_, mon_at_one _⟩
  intro k hk
  have he := mon_iterate (N + 1 - k) k
  rw [Nat.sub_add_cancel (by omega : k ≤ N + 1)] at he
  rw [he]
  exact mon_at_zero (by omega)

def trig : Subalgebra ℝ (ℝ → ℝ) := Algebra.adjoin ℝ {Real.sin, Real.cos}

theorem trig_fg : trig.FG :=
  Subalgebra.fg_def.mpr ⟨_, (Set.finite_singleton Real.cos).insert Real.sin, rfl⟩

theorem trig_differential : Differential drift trig := by
  apply differential_adjoin
  intro f hf
  rcases Set.mem_insert_iff.mp hf with h | h
  · subst f
    rw [along_drift, Real.deriv_sin]
    exact ⟨Real.contDiff_sin, Algebra.subset_adjoin (by simp)⟩
  · obtain rfl : f = Real.cos := Set.mem_singleton_iff.mp h
    rw [along_drift, Real.deriv_cos']
    have hs : Real.sin ∈ trig := Algebra.subset_adjoin (by simp)
    exact ⟨Real.contDiff_cos, neg_mem hs⟩

/-- Skończoność czasów zerowych na zbiorach zwartych nie daje skończoności
na całej osi. Dla dryfu i sinusa występują wszystkie wielokrotności π. -/
theorem trig_zeros :
    {t : ℝ | Real.sin t = 0}.Infinite ∧
    ∀ K : Set ℝ, IsCompact K → {t ∈ K | Real.sin t = 0}.Finite := by
  constructor
  · have hinj : Function.Injective (fun n : ℕ => (n : ℝ) * Real.pi) := by
      intro n m h
      exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ Real.pi_ne_zero h)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    exact Real.sin_nat_mul_pi n
  · intro K hK
    let _ : IsNoetherianRing trig := isNoetherianRing_of_fg trig_fg
    have hm : Real.sin ∈ trig := Algebra.subset_adjoin (by simp)
    have hne : ¬∀ t, ∀ _ : Unit, Real.sin t = 0 := by
      intro h
      exact one_ne_zero (Real.sin_pi_div_two.symm.trans (h _ ()))
    have hv := trig_differential.finite_zero_times (f := fun _ : Unit => Real.sin)
      (fun _ => hm) solution hne hK
    exact hv.subset fun _ ht => ⟨ht.1, fun _ => ht.2⟩

open Filter
open scoped ContDiff Topology

/-- Funkcja 0 po lewej i exp(-1/x) po prawej jest gładka wraz z każdą
pochodną w kierunku dryfu. -/
theorem flat_smooth (k : ℕ) : ContDiff ℝ ∞ ((along drift)^[k] expNegInvGlue) := by
  induction k with
  | zero => exact expNegInvGlue.contDiff
  | succ k ih =>
    rw [Function.iterate_succ_apply', along_drift]
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem flat_jet (k : ℕ) : (along drift)^[k] expNegInvGlue 0 = 0 := by
  have he : Set.EqOn ((along drift)^[k] expNegInvGlue) (fun _ => 0) (Set.Iio 0) := by
    induction k with
    | zero => exact fun _ hx => expNegInvGlue.zero_of_nonpos (Set.mem_Iio.mp hx).le
    | succ k ih =>
      intro x hx
      have hh : (along drift)^[k] expNegInvGlue =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hx) fun _ hy => ih hy
      rw [Function.iterate_succ_apply', along_drift, hh.deriv_eq, deriv_const]
  have hm : (0 : ℝ) ∈ closure (Set.Iio 0) := by simp [closure_Iio]
  exact he.closure (flat_smooth k).continuous continuous_const hm

def smoothAlg : Subalgebra ℝ (ℝ → ℝ) :=
  Algebra.adjoin ℝ (Set.range fun k : ℕ => (along drift)^[k] expNegInvGlue)

theorem smooth_differential : Differential drift smoothAlg := by
  apply differential_adjoin
  rintro _ ⟨k, rfl⟩
  exact ⟨by simpa using contDiff_infty.mp (flat_smooth k) 1,
    Algebra.subset_adjoin ⟨k + 1, Function.iterate_succ_apply' _ _ _⟩⟩

/-- Żadna noetherowska algebra różniczkowa dla przesunięć nie mieści tej
obserwabli. W szczególności nie pomoże zmiana zbioru generatorów. -/
theorem flat_not_noetherian {A : Subalgebra ℝ (ℝ → ℝ)}
    (hd : Differential drift A) (hm : expNegInvGlue ∈ A) : ¬IsNoetherianRing A := by
  intro hA
  obtain ⟨m, p, hp⟩ := finite_subtest drift A hd (fun _ : Unit => expNegInvGlue) (fun _ => hm)
  have he := (hp (fun x => x) solution 0).mpr fun j => flat_jet (p j).2
  exact (expNegInvGlue.pos_of_pos zero_lt_one).ne' (he 1 ())

/-- Bez założenia skończonego generowania nawet *wszystkie* pochodne w zerze
mogą znikać na starcie rozwiązania z(t) = t, mimo dodatniej wartości w chwili 1. -/
theorem flat_counterexample :
    Differential drift smoothAlg ∧ expNegInvGlue ∈ smoothAlg ∧
    (∀ k, (along drift)^[k] expNegInvGlue 0 = 0) ∧ 0 < expNegInvGlue 1 ∧ ¬smoothAlg.FG := by
  have hm : expNegInvGlue ∈ smoothAlg := Algebra.subset_adjoin ⟨0, rfl⟩
  have hp := expNegInvGlue.pos_of_pos (zero_lt_one : (0 : ℝ) < 1)
  refine ⟨smooth_differential, hm, flat_jet, hp, ?_⟩
  exact fun hfg => flat_not_noetherian smooth_differential hm (isNoetherianRing_of_fg hfg)

end Line

namespace Plane

/-- Nieliniowe pole (yx, 1) ma ruchomy sektor x = 0. -/
def field (x : ℝ × ℝ) : ℝ × ℝ := (x.2 * x.1, 1)

theorem certificate : ClosesAt field (fun _ : Unit => Prod.fst) 0 := by
  constructor
  · intro _ k hk
    have e : k = 0 := Nat.eq_zero_of_le_zero hk
    rw [e]
    exact contDiff_fst
  · intro _
    refine ⟨fun _ => Prod.snd, fun _ => continuous_snd, ?_⟩
    intro x
    have hq (q : Unit × Fin (0 + 1)) : q = ((), 0) := by
      obtain ⟨⟨⟩, j⟩ := q
      have hj : j = 0 := Fin.ext (show j.val = 0 by omega)
      rw [hj]
    rw [Finset.sum_eq_single_of_mem ((), (0 : Fin (0 + 1))) (Finset.mem_univ _)
      (fun q _ h => (h (hq q)).elim)]
    change fderiv ℝ Prod.fst x (field x) = x.2 * x.1
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (field x)) (fderiv_fst (𝕜 := ℝ) (p := x))

theorem invariant {z : ℝ → ℝ × ℝ} (hz : ∀ t, HasDerivAt z (field (z t)) t) (u : ℝ) :
    (∀ t, (z t).1 = 0) ↔ (z u).1 = 0 := by
  refine ⟨fun h => h u, fun hu t => (certificate.test hz u).mpr ?_ t ()⟩
  intro _ k hk
  rw [Nat.eq_zero_of_le_zero hk]
  exact hu

/-- Na tej trajektorii współczynnik w równaniu x' = t x jest nieograniczony. -/
theorem moving_solution (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) (field (0, t)) t := by
  change HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) (t * 0, (1 : ℝ)) t
  rw [mul_zero]
  exact (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id' t)

end Plane

end Tests
end SeedCore.V5.JetFinite
