import SeedCore.L6_UnifiedGates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Wariant B. Jednorodne tło, korekta Gaussa i bramka na całej siatce

`bgN` oznacza próbkowaną gęstość spinora. Tłem jest stała `2` w kontinuum
i `2 h³` w każdym węźle dla boku co najmniej trzy. Pole `sampledInitEB`
definiujemy przez operator Greena na źródle o sumie zero dla każdego N.
Wzoru trygonometrycznego używamy wyłącznie dla `2 ≤ N`, gdy `0 < δ < π`.

W chwili zerowej dowody nie wymagają świadka `GateV2`. Dla dowolnego czasu
`GateV2` pozostaje pytaniem o istnienie rozwiązania PDE z granicą jednostajną.
Rekonstrukcja dotyczy wartości pól. Nie wynika z niej zbieżność pochodnych.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.L6_UnifiedGatesV2

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed SeedCore.L3_LatticeHodge
open SeedCore.L5_CoulombAndGreen (lapGreen sum_lapGreen lap_lapGreen)
open SeedCore.L6_UnifiedGates
open Filter Topology

/-! ### Gęstość, stary start poprzeczny i prawo Gaussa w kontinuum -/

abbrev Y := Fin 3 → ℝ
abbrev X (N : ℕ) := Sites (uniformDims N)
def bgB : Y → ℝ := fun _ => 2

def rho0 (y : Y) := diracDensity (contInitPsi y)
/-- Ładunek spinora w węźle, przed odjęciem jednorodnego tła. -/
def bgN (N : ℕ) (x : X N) := diracDensity (sampledInitPsi N x)
def Gauss (ψ : Y → DiracSpinor) (e : Fin 3 → Y → ℝ) (b : Y → ℝ) : Prop :=
  ∀ y, ∃ d : Fin 3 → ℝ,
    (∀ a, HasDerivAt (fun s => e a (Function.update y a s)) (d a) (y a)) ∧
    ∑ a, d a = diracDensity (ψ y) - b y

theorem transverse (y : Y) (a : Fin 3) :
    HasDerivAt (fun s => contInitE a (Function.update y a s)) 0 (y a) := by
  by_cases ha : a = 2
  · subst a
    simpa [contInitE, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide)] using
      (hasDerivAt_const (y 2) (Real.sin (2 * Real.pi * y 0)))
  · simpa [contInitE, ha] using (hasDerivAt_const (y a) (0 : ℝ))

theorem gauss_iff_rho0 (b : Y → ℝ) :
    Gauss contInitPsi contInitE b ↔ b = rho0 := by
  constructor
  · intro h
    funext y
    obtain ⟨d,hd,hs⟩ := h y
    have hz : d = 0 := funext fun a => (hd a).unique (transverse y a)
    rw [hz] at hs
    simp only [Pi.zero_apply,Finset.sum_const_zero] at hs
    exact (sub_eq_zero.mp hs.symm).symm
  · rintro rfl y
    exact ⟨0, transverse y, by simp [rho0]⟩

theorem rho0_formula (y : Y) :
    rho0 y = 2 * Real.cos (2 * Real.pi * y 0)^2 +
      Real.sin (2 * Real.pi * y 1)^2 + Real.sin (2 * Real.pi * y 2)^2 := by
  simp only [rho0,diracDensity,normSq,contInitPsi,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

theorem no_constant (b : ℝ) : ¬ Gauss contInitPsi contInitE (fun _ => b) := by
  intro h
  have hb := (gauss_iff_rho0 _).mp h
  have h0 := congrFun hb 0
  have h1 := congrFun hb ![(1/4:ℝ),0,0]
  simp [rho0_formula] at h0
  have ht : 2 * Real.pi * (4:ℝ)⁻¹ = Real.pi / 2 := by ring
  simp [rho0_formula,ht] at h1
  linarith

theorem bgN_scale (N : ℕ) (x : X N) :
    bgN N x = meshH N ^ 3 * rho0 (physCoord N x) := by
  have hh : 0 ≤ meshH N := by unfold meshH; positivity
  have hs : ‖((meshH N * Real.sqrt (meshH N) : ℝ) : ℂ)‖ ^ 2 = meshH N ^ 3 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hh]
    ring
  simp only [bgN,rho0,sampledInitPsi,diracDensity,normSq,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,norm_mul,mul_pow,hs]
  ring

/-- Tożsamość pomocnicza dla niekorygowanego pola o zerowej dywergencji. -/
theorem initial_lattice (N : ℕ) :
    gaussDW 1 (bgN N) (sampledInitPsi N) (sampledInitE N) = 0 := by
  funext x
  have hd : divergence (sampledInitE N) x = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a = 2
    · subst a
      simp [diff,sampledInitE,contInitE,physCoord,before]
    · simp [diff,sampledInitE,contInitE,ha]
  simp [gaussDW,bgN,hd]

def weights : Fin 3 → ℝ := ![1, -(1/2), -(1/2)]
def contInitEB (a : Fin 3) (y : Y) : ℝ :=
  contInitE a y + weights a * Real.sin (4 * Real.pi * y a) / (4 * Real.pi)

theorem rho0_trig (y : Y) :
    (∑ a : Fin 3, weights a * Real.cos (4 * Real.pi * y a)) = rho0 y - 2 := by
  rw [rho0_formula, Fin.sum_univ_three]
  change 1 * Real.cos (4 * Real.pi * y 0) + -(1/2) * Real.cos (4 * Real.pi * y 1) +
    -(1/2) * Real.cos (4 * Real.pi * y 2) = _
  have hc (z : ℝ) : Real.cos (4 * Real.pi * z) =
      2 * Real.cos (2 * Real.pi * z)^2 - 1 := by
    rw [show 4 * Real.pi * z = 2 * (2 * Real.pi * z) by ring, Real.cos_two_mul]
  rw [hc, hc, hc]
  linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * y 1),
    Real.sin_sq_add_cos_sq (2 * Real.pi * y 2)]

theorem corrected_gauss : Gauss contInitPsi contInitEB (fun _ => 2) := by
  intro y
  refine ⟨fun a => weights a * Real.cos (4 * Real.pi * y a), ?_, ?_⟩
  · intro a
    have hs := ((((hasDerivAt_id' (y a)).const_mul (4 * Real.pi)).sin).const_mul
      (weights a)).div_const (4 * Real.pi)
    simp only [contInitEB, Function.update_self]
    refine ((transverse y a).add hs).congr_deriv ?_
    have hp := Real.pi_ne_zero
    field_simp
    ring
  · exact rho0_trig y

/-! ### Neutralizacja i jednoznaczne rozwiązanie na torusie dyskretnym -/

def meanN (N : ℕ) : ℝ := (∑ x : X N, bgN N x) / Fintype.card (X N)
def rhsN (N : ℕ) (x : X N) := bgN N x - meanN N

theorem solveN (N : ℕ) :
    ∃! p : ScalarField (uniformDims N), (∑ x : X N, p x) = 0 ∧ lap p = rhsN N := by
  apply (poisson_iff (rhsN N)).mpr
  have hc : (Fintype.card (X N) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [rhsN, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, meanN]
  field_simp
  ring

theorem corrected_initial_lattice (N : ℕ) (p : ScalarField (uniformDims N))
    (hp : lap p = rhsN N) :
    gaussDW 1 (fun _ => meanN N) (sampledInitPsi N) (sampledInitE N + electro p) = 0 := by
  funext x
  have hd : divergence (sampledInitE N + electro p) x =
      divergence (sampledInitE N) x + lap p x := by
    unfold lap divergence diff
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.add_apply]
    ring
  have h0 := congrFun (initial_lattice N) x
  simp only [gaussDW,hd,hp,rhsN,bgN,Pi.zero_apply] at h0 ⊢
  linarith

/-- Operator Greena z L5 stosujemy tylko do źródła o sumie zero. -/
def potentialB (N : ℕ) := lapGreen (rhsN N)

theorem poissonB (N : ℕ) :
    (∑ x : X N, potentialB N x) = 0 ∧ lap (potentialB N) = rhsN N :=
  ⟨sum_lapGreen _, lap_lapGreen ((poisson_iff _).mp (solveN N))⟩

theorem poissonB_unique (N : ℕ) (p : ScalarField (uniformDims N))
    (hzero : ∑ x : X N, p x = 0) (hlap : lap p = rhsN N) : p = potentialB N :=
  (solveN N).unique ⟨hzero, hlap⟩ (poissonB N)

def sampledInitEB (N : ℕ) : LinkArray (uniformDims N) :=
  sampledInitE N + electro (potentialB N)

theorem sampled_gauss_mean (N : ℕ) :
    gaussDW 1 (fun _ => meanN N) (sampledInitPsi N) (sampledInitEB N) = 0 :=
  corrected_initial_lattice N _ (poissonB N).2

/-- W rozkładzie Hodge'a odzyskujemy dokładnie pierwotne pole poprzeczne.
Zachowane są również pole magnetyczne i ortogonalność obu składowych. -/
theorem transverse_preserved (N : ℕ) :
    sampledInitEB N - electro (potentialB N) = sampledInitE N ∧
    divergence (sampledInitE N) = 0 ∧
    magnetic (sampledInitE N) = magnetic (sampledInitEB N) ∧
    dotLinks (electro (potentialB N)) (sampledInitE N) = 0 ∧
    linkEnergy (sampledInitEB N) =
      linkEnergy (electro (potentialB N)) + linkEnergy (sampledInitE N) := by
  obtain ⟨p,hz,hl,hd,hm,ho,he⟩ := hodge_decompose (sampledInitEB N)
  have heq : p = potentialB N := by
    apply poissonB_unique N p hz
    rw [hl]
    funext x
    have hg := congrFun (sampled_gauss_mean N) x
    simpa [gaussDW, rhsN, bgN, sub_eq_zero] using hg
  subst p
  have ht : sampledInitEB N - electro (potentialB N) = sampledInitE N := add_sub_cancel_right _ _
  rw [ht] at hd hm ho he
  exact ⟨ht,hd,hm,ho,he⟩

/-! ### Jawny wzór na łączach przy `N + 1 ≥ 3` -/

def δ (N : ℕ) := 2 * Real.pi * meshH N

theorem hpos (N : ℕ) : 0 < meshH N := by unfold meshH; positivity

theorem δpos (N : ℕ) : 0 < δ N := mul_pos (by positivity) (hpos _)

theorem δsmall {N : ℕ} (hN : 2 ≤ N) : δ N < Real.pi := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  unfold δ meshH
  field_simp
  linarith

theorem edge_periodic (N : ℕ) (x : X N) (a : Fin 3) :
    Real.sin (4*Real.pi*physCoord N (before a x) a + δ N) =
      Real.sin (4*Real.pi*physCoord N x a - δ N) := by
  let i : Fin (N+1) := before a x a
  have he : x a = (i + 1 : Fin (N+1)) := by
    change x a = before a x a + 1
    simp [before]
  change Real.sin (4*Real.pi*((i.val:ℝ)*meshH N) + δ N) =
      Real.sin (4*Real.pi*(((x a).val:ℝ)*meshH N) - δ N)
  rw [he,Fin.val_add_one]
  split_ifs with h
  · have hh : (N:ℝ)*meshH N = 1 - meshH N := by unfold meshH; field_simp; ring
    rw [h,Fin.val_last,hh,Nat.cast_zero,zero_mul,mul_zero,zero_sub]
    rw [show 4*Real.pi*(1-meshH N)+δ N = -δ N + (2:ℕ)*(2*Real.pi) by unfold δ;push_cast;ring]
    exact Real.sin_add_nat_mul_two_pi _ _
  · push_cast
    congr 1
    unfold δ
    ring

def shiftE (N : ℕ) (a : Fin 3) (y : Y) :=
  weights a * Real.sin (4*Real.pi*y a + δ N) / (4*Real.pi * Real.sinc (δ N))

/-- Pomocnicza postać sinusowa do obliczenia dywergencji i średniej. -/
def harmonicE (N : ℕ) : LinkArray (uniformDims N) := fun a x =>
  sampledInitE N a x + meshH N ^ 2 * shiftE N a (physCoord N x)

theorem correction_diff {N : ℕ} (hN : 2 ≤ N) (a : Fin 3) (x : X N) :
    diff a (harmonicE N a) x = diff a (sampledInitE N a) x +
      meshH N ^ 3 * (weights a * Real.cos (4*Real.pi*physCoord N x a)) := by
  have hd := δpos N
  have hs := Real.sin_pos_of_pos_of_lt_pi hd (δsmall hN)
  simp only [diff,harmonicE,shiftE]
  rw [edge_periodic]
  simp only [Real.sin_add,Real.sin_sub,Real.sinc_of_ne_zero hd.ne']
  field_simp
  unfold δ
  ring

theorem harmonic_gauss {N : ℕ} (hN : 2 ≤ N) :
    gaussDW 1 (fun _ => 2 * meshH N ^ 3) (sampledInitPsi N) (harmonicE N) = 0 := by
  funext x
  have h0 := congrFun (initial_lattice N) x
  simp only [gaussDW,bgN,Pi.zero_apply,sub_self,mul_zero,sub_zero] at h0
  have hd : divergence (harmonicE N) x = meshH N ^ 3 * (rho0 (physCoord N x) - 2) := by
    unfold divergence
    simp only [correction_diff hN, Finset.sum_add_distrib,← Finset.mul_sum,rho0_trig]
    change divergence (sampledInitE N) x + _ = _
    rw [h0,zero_add]
  change divergence (harmonicE N) x - 1 * (bgN N x - 2 * meshH N ^ 3) = 0
  rw [hd,bgN_scale]
  ring

theorem mean_exact {N : ℕ} (hN : 2 ≤ N) : meanN N = 2 * meshH N ^ 3 := by
  have h (x : X N) : divergence (harmonicE N) x = bgN N x - 2*meshH N^3 := by
    have hh := congrFun (harmonic_gauss hN) x
    simpa [gaussDW,bgN,sub_eq_zero] using hh
  have he := divergence_sum (harmonicE N)
  rw [Finset.sum_congr rfl fun x _ => h x,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  have hc : (Fintype.card (X N) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold meanN
  rw [div_eq_iff hc]
  exact (sub_eq_zero.mp he).trans (mul_comm _ _)

/-- Wzór dla źródła harmonicznego, stosowany przy dodatnim sinusie δ. -/
def explicitP (N : ℕ) (x : X N) :=
  rhsN N x / (4 * Real.sin (δ N) ^ 2)

theorem cos_periodic (N : ℕ) (x : X N) (a : Fin 3) :
    Real.cos (4*Real.pi*physCoord N (after a x) a) =
      Real.cos (4*Real.pi*physCoord N x a + 2*δ N) := by
  change Real.cos (4*Real.pi*(((after a x a).val:ℝ)*meshH N)) =
    Real.cos (4*Real.pi*(((x a).val:ℝ)*meshH N) + 2*δ N)
  simp only [after,Function.update_self]
  let i : Fin (N+1) := x a
  change Real.cos (4*Real.pi*(((i+1 : Fin (N+1)).val:ℝ)*meshH N)) =
    Real.cos (4*Real.pi*((i.val:ℝ)*meshH N) + 2*δ N)
  rw [Fin.val_add_one]
  split_ifs with h
  · have hh : (N:ℝ)*meshH N = 1 - meshH N := by unfold meshH; field_simp; ring
    rw [h,Fin.val_last,hh,Nat.cast_zero,zero_mul,mul_zero]
    rw [show 4*Real.pi*(1-meshH N)+2*δ N = 0 + (2:ℕ)*(2*Real.pi) by unfold δ;push_cast;ring]
    exact (Real.cos_add_nat_mul_two_pi _ _).symm
  · push_cast
    congr 1
    unfold δ
    ring

theorem rhs_harmonic {N : ℕ} (hN : 2 ≤ N) (x : X N) :
    rhsN N x = meshH N ^ 3 * ∑ a : Fin 3, weights a * Real.cos (4*Real.pi*physCoord N x a) := by
  rw [rhsN,mean_exact hN,bgN_scale,rho0_trig]
  ring

theorem harmonic_diff {N : ℕ} (hN : 2 ≤ N) (x : X N) (a : Fin 3) :
    rhsN N x - rhsN N (after a x) =
    meshH N ^ 3 * (weights a * (2 * Real.sin (4*Real.pi*physCoord N x a + δ N) * Real.sin (δ N))) := by
  rw [rhs_harmonic hN, rhs_harmonic hN, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single a]
  · rw [cos_periodic]
    have trig (u v : ℝ) : Real.cos u - Real.cos (u + 2*v) =
        2*Real.sin (u+v)*Real.sin v := by
      rw [show u + 2*v = (u+v) + v by ring]
      conv_lhs => lhs; rw [show u = (u+v)-v by ring,Real.cos_sub]
      rw [Real.cos_add (u+v) v]
      ring
    rw [← mul_sub,trig]
  · intro j _ hj
    have hu : physCoord N (after a x) j = physCoord N x j := by
      simp only [physCoord,after,Function.update_of_ne hj]
    rw [hu,sub_self]
  · intro ha
    exact (ha (Finset.mem_univ _)).elim

theorem explicitE {N : ℕ} (hN : 2 ≤ N) :
    harmonicE N = sampledInitE N + electro (explicitP N) := by
  funext a x
  have hd := δpos N
  have hs := Real.sin_pos_of_pos_of_lt_pi hd (δsmall hN)
  simp only [harmonicE,Pi.add_apply,electro,explicitP,shiftE,Real.sinc_of_ne_zero hd.ne']
  rw [neg_sub,← sub_div,harmonic_diff hN]
  field_simp
  unfold δ
  ring

theorem explicitPoisson {N : ℕ} (hN : 2 ≤ N) :
    (∑ x : X N, explicitP N x) = 0 ∧ lap (explicitP N) = rhsN N := by
  constructor
  · obtain ⟨p,⟨_,hp⟩,_⟩ := solveN N
    simp only [explicitP,← Finset.sum_div,← hp,lap,divergence_sum,zero_div]
  · have hi := harmonic_gauss hN
    rw [explicitE hN] at hi
    funext x
    have hd : divergence (sampledInitE N + electro (explicitP N)) x =
        divergence (sampledInitE N) x + lap (explicitP N) x := by
      unfold lap divergence diff
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Pi.add_apply]
      ring
    have h := congrFun hi x
    have h0 := congrFun (initial_lattice N) x
    simp only [gaussDW,hd,rhsN,mean_exact hN,bgN,Pi.zero_apply] at h h0 ⊢
    linarith

theorem potentialB_eq_explicit {N : ℕ} (hN : 2 ≤ N) : potentialB N = explicitP N :=
  (poissonB_unique N _ (explicitPoisson hN).1 (explicitPoisson hN).2).symm

theorem potentialB_formula {N : ℕ} (hN : N + 1 ≥ 3) (x : X N) :
    potentialB N x = (bgN N x - 2 * meshH N ^ 3) / (4 * Real.sin (δ N) ^ 2) := by
  have h : 2 ≤ N := by omega
  rw [potentialB_eq_explicit h, explicitP, rhsN, mean_exact h]

theorem sampledInitEB_eq {N : ℕ} (hN : 2 ≤ N) : sampledInitEB N = harmonicE N := by
  rw [sampledInitEB, potentialB_eq_explicit hN, explicitE hN]

theorem link_formula {N : ℕ} (hN : N + 1 ≥ 3) (a : Fin 3) (x : X N) :
    sampledInitEB N a x = sampledInitE N a x +
      meshH N ^ 2 * (weights a * Real.sin (4 * Real.pi * physCoord N x a + δ N) /
        (4 * Real.pi * Real.sinc (δ N))) := by
  rw [sampledInitEB_eq (by omega : 2 ≤ N)]
  rfl

theorem exact_start {N : ℕ} (hN : N + 1 ≥ 3) :
    gaussDW 1 (fun _ => 2 * meshH N ^ 3) (sampledInitPsi N) (sampledInitEB N) = 0 := by
  rw [← mean_exact (by omega : 2 ≤ N)]
  exact sampled_gauss_mean N

/-- Spośród pól spełniających więzy minimalizujemy energię samej korekty.
Równość jest możliwa wyłącznie dla `sampledInitEB N`. -/
theorem closest {N : ℕ} (hN : N + 1 ≥ 3) (E : LinkArray (uniformDims N))
    (hE : gaussDW 1 (fun _ => 2 * meshH N ^ 3) (sampledInitPsi N) E = 0) :
    linkEnergy (sampledInitEB N - sampledInitE N) ≤ linkEnergy (E - sampledInitE N) ∧
    (linkEnergy (sampledInitEB N - sampledInitE N) = linkEnergy (E - sampledInitE N) ↔ E = sampledInitEB N) := by
  rw [← mean_exact (by omega : 2 ≤ N)] at hE
  have hd : divergence (E - sampledInitE N) = lap (potentialB N) := by
    rw [(poissonB N).2]
    funext x
    have hs : divergence (E - sampledInitE N) x =
        divergence E x - divergence (sampledInitE N) x := by
      unfold divergence diff
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Pi.sub_apply]
      ring
    have h := congrFun hE x
    have h0 := congrFun (initial_lattice N) x
    simp only [gaussDW,hs,rhsN,bgN,Pi.zero_apply] at h h0 ⊢
    linarith
  have hp := energy_orthogonal_split _ _ hd
  rw [sampledInitEB,add_sub_cancel_left]
  let r := E - sampledInitE N - electro (potentialB N)
  have hn : 0 ≤ linkEnergy r := div_nonneg (linkPower_nonneg _) (by norm_num)
  constructor
  · exact hp.symm ▸ le_add_of_nonneg_right hn
  · constructor
    · intro he
      have hz : linkEnergy r = 0 := by unfold r; linarith only [hp,he]
      have hpow : linkPower r = 0 := by simpa [linkEnergy] using hz
      have hr := (linkPower_eq_zero_iff r).mp hpow
      unfold r at hr
      rw [add_comm]
      exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp hr)
    · intro he
      rw [he,add_sub_cancel_left]

/-! ### Zbieżność początkowa, jednostajnie po kierunkach i węzłach -/

def factor (t : ℝ) : ℝ := 1 / (4 * Real.pi * Real.sinc t)
def bound (t : ℝ) := |factor t - factor 0| + |factor 0| * |t|

theorem vanishes : Tendsto (fun N => bound (δ N)) atTop (𝓝 0) := by
  have hh : Tendsto meshH atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : Tendsto δ atTop (𝓝 0) := by
    change Tendsto (fun n => 2 * Real.pi * meshH n) _ _
    simpa using hh.const_mul (2*Real.pi)
  have hc : ContinuousAt factor 0 := by
    unfold factor
    exact continuousAt_const.div (continuousAt_const.mul Real.continuous_sinc.continuousAt)
      (by change 4 * Real.pi * Real.sinc 0 ≠ 0; rw [Real.sinc_zero]; positivity)
  have he := ((hc.tendsto.comp hd).sub_const (factor 0)).abs.add (hd.abs.const_mul |factor 0|)
  simpa [Function.comp_def,bound] using he

theorem sin_estimate (x t : ℝ) :
    |factor t * Real.sin (x+t) - factor 0 * Real.sin x| ≤ bound t := by
  rw [show factor t * Real.sin (x+t) - factor 0 * Real.sin x =
    (factor t - factor 0) * Real.sin (x+t) + factor 0 * (Real.sin (x+t) - Real.sin x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    (mul_le_mul_of_nonneg_left (by simpa using Real.abs_sin_sub_sin_le (x+t) x) (abs_nonneg _))

theorem estimate {N : ℕ} (hN : 2 ≤ N) (a : Fin 3) (x : X N) :
    |(meshH N ^ 2)⁻¹ * sampledInitEB N a x - contInitEB a (physCoord N x)| ≤ bound (δ N) := by
  have hw : |weights a| ≤ 1 := by fin_cases a <;> norm_num [weights]
  have hp := hpos N
  have h : (meshH N ^ 2)⁻¹ * sampledInitEB N a x - contInitEB a (physCoord N x) =
      weights a * (factor (δ N)*Real.sin (4*Real.pi*physCoord N x a + δ N)
        - factor 0*Real.sin (4*Real.pi*physCoord N x a)) := by
    rw [sampledInitEB_eq hN]
    unfold harmonicE sampledInitE shiftE contInitEB factor
    rw [Real.sinc_zero, mul_one,← mul_add,inv_mul_cancel_left₀ (by positivity)]
    ring
  rw [h,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (sin_estimate _ _)

theorem initial_uniform (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ∀ N ≥ k, ∀ a : Fin 3, ∀ x : X N,
      |(meshH N ^ 2)⁻¹ * sampledInitEB N a x - contInitEB a (physCoord N x)| < ε := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (vanishes.eventually (gt_mem_nhds he))
  refine ⟨max 2 k, fun N hN a x => ?_⟩
  obtain ⟨h₂,hk'⟩ := max_le_iff.mp hN
  exact (estimate h₂ a x).trans_lt (hk N hk')

/-! ### Równania i bramka na wszystkich węzłach -/

/-- Te same równania i skale co w L6, z obydwoma polami początkowymi Wariantu B. -/
structure Base : Type where
  contPsi : ℝ → (Fin 3 → ℝ) → DiracSpinor
  contA : ℝ → Fin 3 → (Fin 3 → ℝ) → ℝ
  contE : ℝ → Fin 3 → (Fin 3 → ℝ) → ℝ
  dPsi : ℝ → Fin 3 → (Fin 3 → ℝ) → DiracSpinor
  dA : ℝ → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ
  dB : ℝ → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ
  periodic_psi : ∀ t y (a : Fin 3), contPsi t (Function.update y a (y a + 1)) = contPsi t y
  periodic_A : ∀ t b y (a : Fin 3), contA t b (Function.update y a (y a + 1)) = contA t b y
  periodic_E : ∀ t b y (a : Fin 3), contE t b (Function.update y a (y a + 1)) = contE t b y
  init_psi : ∀ y, contPsi 0 y = contInitPsi y
  init_A : ∀ a y, contA 0 a y = contInitA a y
  init_E : ∀ a y, contE 0 a y = contInitEB a y
  spatial_dPsi : ∀ t a y,
    HasDerivAt (fun s => (contPsi t (Function.update y a s)).1.1) (dPsi t a y).1.1 (y a) ∧
    HasDerivAt (fun s => (contPsi t (Function.update y a s)).1.2) (dPsi t a y).1.2 (y a) ∧
    HasDerivAt (fun s => (contPsi t (Function.update y a s)).2.1) (dPsi t a y).2.1 (y a) ∧
    HasDerivAt (fun s => (contPsi t (Function.update y a s)).2.2) (dPsi t a y).2.2 (y a)
  spatial_dA : ∀ t a b y,
    HasDerivAt (fun s => contA t b (Function.update y a s)) (dA t a b y) (y a)
  spatial_dB : ∀ t a b y,
    HasDerivAt (fun s => dA t a b (Function.update y b s) - dA t b a (Function.update y b s))
      (dB t a b y) (y b)
  pde_dirac : ∀ t y,
    let H := contDiracH (fun a => contA t a y) (contPsi t y) (fun a => dPsi t a y)
    HasDerivAt (fun s => (contPsi s y).1.1) (-Complex.I * H.1.1) t ∧
    HasDerivAt (fun s => (contPsi s y).1.2) (-Complex.I * H.1.2) t ∧
    HasDerivAt (fun s => (contPsi s y).2.1) (-Complex.I * H.2.1) t ∧
    HasDerivAt (fun s => (contPsi s y).2.2) (-Complex.I * H.2.2) t
  pde_faraday : ∀ t a y, HasDerivAt (fun s => contA s a y) (-contE t a y) t
  pde_ampere : ∀ t a y,
    HasDerivAt (fun s => contE s a y)
      ((∑ b : Fin 3, dB t a b y) - contCurrent (contPsi t y) a) t
  latticeSeq : (N : ℕ) → ℝ → State (uniformDims N)
  lattice_init : ∀ N : ℕ,
    latticeSeq N 0 = (sampledInitPsi N, sampledInitA N, sampledInitEB N)
  lattice_solves : ∀ N : ℕ,
    DiracMaxwellDynamics (n := uniformDims N) (meshH N) 1 1
      (fun t => (latticeSeq N t).1) (fun t => (latticeSeq N t).2.1) (fun t => (latticeSeq N t).2.2)

abbrev Sample := DiracSpinor × Y × Y

def readState (N : ℕ) (s : State (uniformDims N)) (x : X N) : Sample :=
  let h := meshH N
  let c : ℂ := ((h * Real.sqrt h)⁻¹ : ℝ)
  ((c • (s.1 x).1, c • (s.1 x).2), fun a => h⁻¹ * s.2.1 a x,
    fun a => (h^2)⁻¹ * s.2.2 a x)

def readN (g : Base) (N : ℕ) (t : ℝ) (x : X N) : Sample :=
  readState N (g.latticeSeq N (t / meshH N)) x

def target (g : Base) (t : ℝ) (y : Y) : Sample :=
  (g.contPsi t y, fun a => g.contA t a y, fun a => g.contE t a y)

/-- Pełny odczyt startowy na siatce. Skale spinora i potencjału znoszą się dokładnie. -/
theorem readState_initial (N : ℕ) (x : X N) :
    readState N (sampledInitPsi N, sampledInitA N, sampledInitEB N) x =
      (contInitPsi (physCoord N x), fun a => contInitA a (physCoord N x),
        fun a => (meshH N ^ 2)⁻¹ * sampledInitEB N a x) := by
  have hh := hpos N
  have hc : ((meshH N * Real.sqrt (meshH N) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [readState, sampledInitPsi, sampledInitA, Complex.ofReal_inv, smul_smul,
    inv_mul_cancel₀ hc, one_smul, inv_mul_cancel_left₀ hh.ne']

/-- Jednostajna granica całej trójki w chwili zerowej, bez założenia `Base` lub `GateV2`. -/
theorem initial_uniform_fields (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ∀ N ≥ k, ∀ x : X N,
      dist (readState N (sampledInitPsi N, sampledInitA N, sampledInitEB N) x)
        (contInitPsi (physCoord N x), fun a => contInitA a (physCoord N x),
          fun a => contInitEB a (physCoord N x)) < ε := by
  obtain ⟨k,hk⟩ := initial_uniform ε he
  refine ⟨k,fun N hN x => ?_⟩
  rw [readState_initial,Prod.dist_eq,dist_self,Prod.dist_eq,dist_self]
  refine max_lt he (max_lt he ((dist_pi_lt_iff he).mpr fun a => ?_))
  rw [Real.dist_eq]
  exact hk N hN a x

/-- Metryka produktu i skończonych funkcji to maksimum. Ten sam próg działa
na wszystkich węzłach, dla każdej składowej i całego przedziału czasu. -/
def AllSites (g : Base) : Prop :=
  ∀ T ε : ℝ, 0 < T → 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t : ℝ, |t| ≤ T →
    ∀ x : X N, dist (readN g N t x) (target g t (physCoord N x)) < ε

/-- Istnienie świadka pozostaje otwartą tezą o granicy. -/
structure GateV2 extends Base where
  continuum_gauss : ∀ t, Gauss (contPsi t) (contE t) (fun _ => 2)
  joint : Continuous (fun z : ℝ × Y => target toBase z.1 z.2)
  uniform : AllSites toBase

theorem lattice_gauss (g : Base) (N : ℕ) (hN : N + 1 ≥ 3) (t : ℝ) :
    gaussDW 1 (fun _ => 2 * meshH N ^ 3) (g.latticeSeq N t).1 (g.latticeSeq N t).2.2 = 0 := by
  have eq := gaussDW_conserved (meshH N) 1 1 (fun _ => 2 * meshH N ^ 3)
    _ _ _ (g.lattice_solves N) t 0
  rw [eq,g.lattice_init]
  exact exact_start hN

theorem refined_coord (k : ℕ) (q : X 3) :
    physCoord (refinedN k) (refinedSite k q) = quarterCoord q := by
  funext a
  change (((q a).val * (k+1) : ℕ) : ℝ) * (1 / ((refinedN k : ℝ) + 1)) = ((q a).val:ℝ)/4
  have hn : (refinedN k : ℝ) + 1 = 4 * ((k:ℝ)+1) := by
    exact_mod_cast (show refinedN k + 1 = 4 * (k + 1) by unfold refinedN; omega)
  rw [hn]
  push_cast
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem old_probes (g : Base) (hg : AllSites g) (t : ℝ) (q : X 3) :
    Tendsto (fun k : ℕ => readN g (refinedN k) t (refinedSite k q)) atTop
      (𝓝 (target g t (quarterCoord q))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀,hN⟩ := hg (|t|+1) ε (by positivity) hε
  refine ⟨N₀, fun k hk => ?_⟩
  have h := hN (refinedN k) (by unfold refinedN; omega) t (by linarith) (refinedSite k q)
  rwa [refined_coord] at h

/-- Zbieżność na 64 punktach dawnej podsiatki dla tych samych danych B.
`L6_UnifiedGates.ContinuumScalingGate` wymaga innych wartości obu pól początkowych.
Ten lemat przenosi zakres próbkowania i nie konstruuje świadka tamtego typu. -/
theorem GateV2.toRefinedSubgrid (g : GateV2) (t : ℝ) (q : X 3) :
    Tendsto (fun k : ℕ => readN g.toBase (refinedN k) t (refinedSite k q)) atTop
      (𝓝 (target g.toBase t (quarterCoord q))) :=
  old_probes g.toBase g.uniform t q

/-! ### Rekonstrukcja stała w komórkach na [0,1)³ -/

def Cell (y : Y) : Prop := ∀ a, 0 ≤ y a ∧ y a < 1

theorem node_bounds (N : ℕ) (x : X N) :
    physCoord N x ∈ Set.Icc (0:Y) (1:Y) := by
  constructor
  · intro a
    change 0 ≤ ((x a).val : ℝ) * (1 / ((N:ℝ)+1))
    positivity
  · intro a
    have hh : ((x a).val : ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast (x a).isLt.le
    change ((x a).val : ℝ) * (1 / ((N:ℝ)+1)) ≤ 1
    rw [← mul_div_assoc, mul_one,div_le_iff₀ (by positivity),one_mul]
    exact hh

/-- Lewy dolny węzeł wyznaczony jednoznacznie przez części całkowite. -/
def cellNode (N : ℕ) (y : Y) (hy : Cell y) : X N := fun a =>
  ⟨⌊y a * ((N : ℝ) + 1)⌋₊, by
    have hp : 0 < (N : ℝ) + 1 := by positivity
    change ⌊y a * ((N : ℝ) + 1)⌋₊ < N + 1
    rw [Nat.floor_lt (mul_nonneg (hy a).1 hp.le), Nat.cast_add, Nat.cast_one]
    exact mul_lt_of_lt_one_left hp (hy a).2⟩

theorem cellNode_dist (N : ℕ) (y : Y) (hy : Cell y) :
    dist (physCoord N (cellNode N y hy)) y ≤ meshH N := by
  let L : ℝ := (N:ℝ)+1
  have hp : 0 < L := by unfold L; positivity
  have hz (a : Fin 3) : 0 ≤ y a * L := mul_nonneg (hy a).1 hp.le
  refine (dist_pi_le_iff (by unfold meshH; positivity)).mpr fun a => ?_
  rw [Real.dist_eq]
  change |(⌊y a * L⌋₊ : ℝ) * (1 / L) - y a| ≤ 1/L
  have ha := Nat.floor_le (hz a)
  have hb := Nat.lt_floor_add_one (y a * L)
  rw [abs_le]
  generalize ⌊y a * L⌋₊ = j at ha hb ⊢
  constructor <;> field_simp <;> linarith

theorem cover (N : ℕ) (y : Y) (hy : Cell y) :
    ∃ x : X N, dist (physCoord N x) y ≤ meshH N :=
  ⟨cellNode N y hy, cellNode_dist N y hy⟩

theorem uniform_cells (g : GateV2) (T ε : ℝ) (hT : 0 < T) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t : ℝ, |t| ≤ T → ∀ y : Y, Cell y →
      ∀ x : X N, dist (physCoord N x) y ≤ meshH N →
        dist (readN g.toBase N t x) (target g.toBase t y) < ε := by
  have hc : IsCompact (Set.Icc (-T) T ×ˢ Set.Icc (0:Y) (1:Y)) :=
    isCompact_Icc.prod isCompact_Icc
  have hu := hc.uniformContinuousOn_of_continuous g.joint.continuousOn
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos he)
  have hh : Tendsto meshH atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hh.eventually (gt_mem_nhds hd))
  obtain ⟨l,hl⟩ := g.uniform T (ε/2) hT (half_pos he)
  refine ⟨max k l,?_⟩
  intro N hN t ht y hy x hx
  obtain ⟨hNk,hNl⟩ := max_le_iff.mp hN
  have he1 := hl N hNl t ht x
  have he2 := hδ (t,physCoord N x) ⟨abs_le.mp ht, node_bounds N x⟩ (t,y)
    ⟨abs_le.mp ht, fun a => (hy a).1,fun a => (hy a).2.le⟩
    (by rw [Prod.dist_eq, dist_self];exact max_lt hd (hx.trans_lt (hk N hNk)))
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add he1 he2).trans_eq (add_halves ε))

def reconstruct (g : Base) (N : ℕ) (t : ℝ) (y : Y) (hy : Cell y) : Sample :=
  readN g N t (cellNode N y hy)

theorem reconstruct_constant (g : Base) (N : ℕ) (t : ℝ) {y z : Y}
    (hy : Cell y) (hz : Cell z) (h : cellNode N y hy = cellNode N z hz) :
    reconstruct g N t y hy = reconstruct g N t z hz :=
  congrArg (readN g N t) h

theorem GateV2.uniform_reconstruction (g : GateV2) (T ε : ℝ) (hT : 0 < T) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t : ℝ, |t| ≤ T → ∀ y : Y, ∀ hy : Cell y,
      dist (reconstruct g.toBase N t y hy) (target g.toBase t y) < ε := by
  obtain ⟨N₀,h⟩ := uniform_cells g T ε hT he
  exact ⟨N₀,fun N hn t ht y hy => h N hn t ht y hy _ (cellNode_dist N y hy)⟩

#print axioms transverse
#print axioms gauss_iff_rho0
#print axioms rho0_formula
#print axioms no_constant
#print axioms bgN_scale
#print axioms initial_lattice
#print axioms rho0_trig
#print axioms corrected_gauss
#print axioms solveN
#print axioms corrected_initial_lattice
#print axioms poissonB
#print axioms poissonB_unique
#print axioms sampled_gauss_mean
#print axioms transverse_preserved
#print axioms hpos
#print axioms δpos
#print axioms δsmall
#print axioms edge_periodic
#print axioms correction_diff
#print axioms harmonic_gauss
#print axioms mean_exact
#print axioms cos_periodic
#print axioms rhs_harmonic
#print axioms harmonic_diff
#print axioms explicitE
#print axioms explicitPoisson
#print axioms potentialB_eq_explicit
#print axioms potentialB_formula
#print axioms sampledInitEB_eq
#print axioms link_formula
#print axioms exact_start
#print axioms closest
#print axioms vanishes
#print axioms sin_estimate
#print axioms estimate
#print axioms initial_uniform
#print axioms readState_initial
#print axioms initial_uniform_fields
#print axioms lattice_gauss
#print axioms refined_coord
#print axioms old_probes
#print axioms GateV2.toRefinedSubgrid
#print axioms node_bounds
#print axioms cellNode_dist
#print axioms cover
#print axioms uniform_cells
#print axioms reconstruct_constant
#print axioms GateV2.uniform_reconstruction

end SeedCore.L6_UnifiedGatesV2
