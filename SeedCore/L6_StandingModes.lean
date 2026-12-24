import SeedCore.L6_UnifiedGatesV2
import Mathlib.Analysis.Real.Pi.Bounds
import SeedCore.L5_DiscreteIntegrator

/-! # Próba bramki lokalizacji na wysokich pędach Wilsona
L = N+1, θ = π/L. Pole A ma w każdej osi wartość π−θ.
Antyokresowość obwiedni znosi się ze zmianą znaku fazy. Oba ładunki
widzą ten sam transport obwiedni ze znakiem minus. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)


def side (N : ℕ) : ℝ := (N:ℝ)+1
def width (N : ℕ) : ℕ := (N+2)/2
def center (N : ℕ) : ℝ := ((width N : ℝ)-1)/2
def angle (N : ℕ) := pi / side N
def arg (N i : ℕ) := angle N * ((i:ℝ) - center N)
def chart (N : ℕ) (x : X N) : Y := fun a => arg N (x a).val
def slide (p : Y) (a : Fin 3) (t : ℝ) : Y := Function.update p a (p a+t)
def Aflat (N : ℕ) : LinkArray (uniformDims N) := fun _ _ => pi - angle N

theorem side_pos (N : ℕ) : 0 < side N := by unfold side; positivity
theorem angle_side (N : ℕ) : angle N * side N = pi :=
  div_mul_cancel₀ _ (side_pos N).ne'
theorem angle_pos (N : ℕ) : 0 < angle N := div_pos Real.pi_pos (side_pos _)
theorem angle_le {N : ℕ} (hn : 3 ≤ N) : angle N ≤ pi/4 := by
  apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
  unfold side; have : (3:ℝ) ≤ N := by exact_mod_cast hn
  linarith
theorem sine_pos {N : ℕ} (hn : 3 ≤ N) : 0 < sin (angle N) :=
  Real.sin_pos_of_pos_of_lt_pi (angle_pos _) ((angle_le hn).trans_lt (by linarith [Real.pi_pos]))
theorem cosine_nonneg {N : ℕ} (hn : 3 ≤ N) : 0 ≤ cos (angle N) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, angle_pos N],
    (angle_le hn).trans (by linarith [Real.pi_pos])⟩

theorem slide_add (p : Y) (a : Fin 3) (r s : ℝ) :
    slide (slide p a r) a s = slide p a (r+s) := by simp [slide,add_assoc]

theorem slide_zero (p : Y) (a : Fin 3) : slide p a 0 = p := by simp [slide]

theorem slide_sum (p : Y) (a : Fin 3) (r : ℝ) :
    ∑ i, slide p a r i = (∑ i, p i) + r := by
  fin_cases a <;> simp [Fin.sum_univ_three, slide] <;> ring

def Anti {V : Type} [Neg V] (f : Y → V) : Prop :=
  ∀ p a, f (slide p a pi) = -f p

theorem chart_next (N : ℕ) (x : X N) (a : Fin 3) :
    slide (chart N x) a (angle N) = chart N (after a x) ∨
    slide (chart N x) a (angle N) = slide (chart N (after a x)) a pi := by
  let i : Fin (N+1) := x a
  by_cases h : i = Fin.last N
  · right
    funext b
    by_cases hb : b = a
    · subst b
      simp only [slide,chart,after,Function.update_self]
      change arg N i.val + angle N = arg N (i+1).val + pi
      rw [Fin.val_add_one, ite_eq_left h, h, Fin.val_last]
      have ht := angle_side N
      unfold side at ht
      unfold arg
      rw [Nat.cast_zero]
      linear_combination ht
    · simp [slide,chart,after,Function.update_of_ne hb]
  · left
    funext b
    by_cases hb : b = a
    · subst b
      simp only [slide,chart,after,Function.update_self]
      change arg N i.val + angle N = arg N (i+1).val
      rw [Fin.val_add_one, ite_eq_right h]
      simp only [arg, Nat.cast_add,Nat.cast_one]
      ring
    · simp [slide,chart,after,Function.update_of_ne hb]

def factor (q : ℝ) (p : Y) := rot (-q * ∑ a, p a)
def UnitSign (q : ℝ) : Prop := q = 1 ∨ q = -1

theorem factor_norm (q : ℝ) (p : Y) : ‖factor q p‖ = 1 := by
  rw [factor, ← fourierPhase_eq, fourierPhase]
  exact Complex.norm_exp_ofReal_mul_I _

theorem factor_slide (q : ℝ) (p : Y) (a : Fin 3) (r : ℝ) :
    factor q (slide p a r) = factor q p * rot (-q*r) := by
  rw [factor,factor,slide_sum,mul_add,rot_add]

theorem rot_sign_pi {q : ℝ} (hq : UnitSign q) : rot (-q*pi) = -1 := by
  rcases hq with rfl|rfl <;> simp [rot]

theorem factor_pi {q : ℝ} (hq : UnitSign q) : Anti (factor q) := by
  intro p a
  rw [factor_slide, rot_sign_pi hq,mul_neg_one]

section Wrap
variable {V : Type} [AddCommGroup V] [Module ℂ V] {f : Y → V} {q : ℝ}

def wave (N : ℕ) (q : ℝ) (f : Y → V) (x : X N) : V :=
  factor q (chart N x) • f (chart N x)

theorem Anti.slide_pair (hf : Anti f) (hq : UnitSign q) (p : Y) (a : Fin 3) :
    factor q (slide p a pi) • f (slide p a pi) = factor q p • f p := by
  rw [factor_pi hq, hf, neg_smul, smul_neg, neg_neg]

theorem Anti.next (hf : Anti f) (hq : UnitSign q) (N : ℕ) (x : X N) (a : Fin 3) :
    wave N q f (after a x) =
      factor q (slide (chart N x) a (angle N)) • f (slide (chart N x) a (angle N)) := by
  rcases chart_next N x a with h|h
  · rw [h]; rfl
  · rw [h,hf.slide_pair hq]; rfl

theorem Anti.prev (hf : Anti f) (hq : UnitSign q) (N : ℕ) (x : X N) (a : Fin 3) :
    wave N q f (before a x) =
      factor q (slide (chart N x) a (-angle N)) • f (slide (chart N x) a (-angle N)) := by
  have he := chart_next N (before a x) a
  rw [show after a (before a x) = x from (translation a).right_inv x] at he
  rcases he with h|h <;> have hh := congrArg (fun y => slide y a (-angle N)) h
  · simp only [slide_add,add_neg_cancel,slide_zero] at hh
    rw [← hh]; rfl
  · simp only [slide_add,add_neg_cancel,slide_zero] at hh
    rw [add_comm pi (-angle N), ← slide_add] at hh
    rw [wave,hh,hf.slide_pair hq]

theorem Anti.forward (hf : Anti f) (hq : UnitSign q) (N : ℕ) (x : X N) (a : Fin 3) :
    star (gridLink q (Aflat N) a x) • wave N q f (after a x) =
      factor q (chart N x) • (-f (slide (chart N x) a (angle N))) := by
  rw [hf.next hq, gridLink, Aflat, ← phase_neg, fourierPhase_eq, factor_slide,
    smul_smul, mul_left_comm, ← rot_add, show -(q*(pi-angle N)) + -q*angle N = -q*pi by ring,
    rot_sign_pi hq, mul_neg_one,neg_smul,smul_neg]

theorem Anti.backward (hf : Anti f) (hq : UnitSign q) (N : ℕ) (x : X N) (a : Fin 3) :
    gridLink q (Aflat N) a (before a x) • wave N q f (before a x) =
      factor q (chart N x) • (-f (slide (chart N x) a (-angle N))) := by
  have hs : UnitSign (-q) := by rcases hq with rfl | rfl <;> simp [UnitSign]
  rw [hf.prev hq, gridLink, Aflat, fourierPhase_eq,factor_slide,
    smul_smul,mul_left_comm,← rot_add, show q*(pi-angle N) + -q*(-angle N) = - -q*pi by ring,
    rot_sign_pi hs, mul_neg_one,neg_smul,smul_neg]

end Wrap

end SeedCore.L6_StandingModes.Standing
end

/-! ## Obwiednia iloczynowa oraz dwie gałęzie Wilsona
K działa na obwiedniach na ℝ³. f i gₐ są rzeczywiste. Ich okresowość
po pomnożeniu przez czynnik zespolony sprawdzamy także w węzłach brzegowych. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)


def f (p : Y) := cos (p 0) * cos (p 1) * cos (p 2)
def g (a : Fin 3) (p : Y) :=
  ∏ i : Fin 3, if i = a then sin (p i) else cos (p i)

theorem g0 (p : Y) : g 0 p = sin (p 0) * cos (p 1) * cos (p 2) := by
  simp [g,Fin.prod_univ_three]
theorem g1 (p : Y) : g 1 p = cos (p 0) * sin (p 1) * cos (p 2) := by
  simp [g,Fin.prod_univ_three]
theorem g2 (p : Y) : g 2 p = cos (p 0) * cos (p 1) * sin (p 2) := by
  simp [g,Fin.prod_univ_three]

def baseP (p : Y) : SeedPair := (↑(f p),0)
def kinP (t : ℝ) (p : Y) : SeedPair :=
  (-(sin t:ℂ)*Complex.I*(g 2 p:ℂ),
   (sin t:ℂ) * ((g 1 p:ℂ) - Complex.I*(g 0 p:ℂ)))

def EvenMode (t : ℝ) (v : Y → SeedPair) : Prop :=
  ∀ p a, v (slide p a (-t)) + v (slide p a t) = ((2:ℂ) * (cos t:ℂ)) • v p

def kin (t : ℝ) (v : Y → SeedPair) (p : Y) :=
  ∑ a : Fin 3, (-Complex.I) • pauli a
    (((2:ℂ)⁻¹) • (v (slide p a (-t)) - v (slide p a t)))

theorem base_anti : Anti baseP := by
  intro p a
  fin_cases a <;> apply Prod.ext <;> simp [baseP,f,slide]

theorem kin_anti (t : ℝ) : Anti (kinP t) := by
  intro p a
  fin_cases a <;> apply Prod.ext <;> simp [kinP,g0,g1,g2,slide] <;> ring

theorem base_even (t : ℝ) : EvenMode t baseP := by
  intro p a
  fin_cases a <;> apply Prod.ext <;>
    simp [baseP,f,slide,Real.cos_add] <;> ring

set_option maxHeartbeats 1300000 in
theorem kin_even (t : ℝ) : EvenMode t (kinP t) := by
  intro p a
  fin_cases a <;> apply Prod.ext <;>
    simp [kinP,g0,g1,g2,slide,Real.cos_add,Real.sin_add] <;> ring

set_option maxHeartbeats 1500000 in
theorem base_kin (t : ℝ) (p : Y) : kin t baseP p = kinP t p := by
  apply Prod.ext <;> apply Complex.ext <;>
    norm_num [kin,Fin.sum_univ_three,pauli,linearStep,baseP,f,slide,kinP,g0,g1,g2,
      -Complex.ofReal_cos,-Complex.ofReal_sin,Real.cos_add, Real.cos_sub,
      Complex.mul_re,Complex.mul_im, Complex.inv_re,Complex.inv_im] <;> ring

set_option maxHeartbeats 1600000 in
theorem kin_kin (t : ℝ) (p : Y) :
    kin t (kinP t) p = ((3:ℂ) * (sin t:ℂ)^2) • baseP p := by
  apply Prod.ext <;> apply Complex.ext <;>
    norm_num [kin,Fin.sum_univ_three,pauli,linearStep,baseP,f,slide,kinP,g0,g1,g2,
      -Complex.ofReal_cos,-Complex.ofReal_sin,Real.cos_add, Real.cos_sub,Real.sin_add,
      Real.sin_sub,Complex.mul_re,Complex.mul_im,sq,Complex.inv_re,Complex.inv_im] <;> ring

variable {v w : Y → SeedPair} {t : ℝ}
theorem Anti.lin (hv : Anti v) (hw : Anti w) (c d : ℂ) :
    Anti (fun p => c • v p + d • w p) := by
  intro p a
  simp only [hv p a,hw p a,smul_neg,neg_add]

theorem EvenMode.lin (hv : EvenMode t v) (hw : EvenMode t w) (c d : ℂ) :
    EvenMode t (fun p => c • v p + d • w p) := by
  intro p a
  rw [add_add_add_comm,← smul_add,← smul_add,hv,hw,smul_add,smul_comm c,smul_comm d]

theorem kin_lin (c d : ℂ) (v w : Y → SeedPair) (p : Y) (t : ℝ) :
    kin t (fun z => c • v z + d • w z) p = c • kin t v p + d • kin t w p := by
  rw [kin,kin,kin,Finset.smul_sum,Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [add_sub_add_comm,← smul_sub,← smul_sub,smul_add,smul_comm (2:ℂ)⁻¹ c,
    smul_comm (2:ℂ)⁻¹ d,pauli_add,pauli_smul a c, pauli_smul a d,smul_add,smul_comm (-Complex.I) c,
    smul_comm (-Complex.I) d]

end SeedCore.L6_StandingModes.Standing
end

/-! ## Dokładne sumy jednowymiarowe dla obu parzystości
W rdzeniu leży K = ⌈L/2⌉ kolejnych współrzędnych. Środek to (K−1)/2.
To położenie zeruje sumę iloczynów sinusa i kosinusa także w rdzeniu. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)


def C (N i : ℕ) := cos (arg N i)
def S (N i : ℕ) := sin (arg N i)
def squareC (N k : ℕ) := ∑ i ∈ Finset.range k, C N i ^ 2
def crossCS (N k : ℕ) := ∑ i ∈ Finset.range k, C N i * S N i
def cut (N i : ℕ) : ℝ := (2*i - (width N:ℝ)) * angle N

theorem cut_left (N i : ℕ) : cut N i = 2*arg N i - angle N := by
  unfold cut arg center
  ring

theorem cut_right (N i : ℕ) : cut N (i+1) = 2*arg N i + angle N := by
  unfold cut arg center
  push_cast
  ring

theorem squareC_sum (N k : ℕ) :
    4*sin (angle N) * squareC N k =
      2*sin (angle N) * k + sin (cut N k) - sin (cut N 0) := by
  have he (i : ℕ) : 4*sin (angle N) * C N i^2 =
      2*sin (angle N) + (sin (cut N (i+1)) - sin (cut N i)) := by
    rw [cut_right,cut_left,Real.sin_add,Real.sin_sub,Real.cos_two_mul,C]
    ring
  simp only [squareC, Finset.mul_sum, he, Finset.sum_add_distrib]
  rw [Finset.sum_range_sub (fun i => sin (cut N i)),Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

theorem crossCS_sum (N k : ℕ) :
    4*sin (angle N) * crossCS N k = cos (cut N 0) - cos (cut N k) := by
  have he (i : ℕ) : 4*sin (angle N) * (C N i*S N i) =
      -(cos (cut N (i+1)) - cos (cut N i)) := by
    rw [cut_right,cut_left,Real.cos_add,Real.cos_sub,Real.sin_two_mul,C,S]
    ring
  simp only [crossCS, Finset.mul_sum, he, Finset.sum_neg_distrib]
  rw [Finset.sum_range_sub (fun i => cos (cut N i)),neg_sub]

theorem cut_all (N : ℕ) : cut N (N+1) = cut N 0 + 2*pi := by
  have h := angle_side N
  unfold side at h
  unfold cut
  push_cast
  linear_combination 2 * h

theorem cut_core (N : ℕ) :
    cut N (width N) = (width N:ℝ) * angle N ∧
    cut N 0 = -((width N:ℝ) * angle N) := by
  unfold cut; push_cast; constructor <;> ring

theorem total_C {N : ℕ} (hn : 3 ≤ N) : squareC N (N+1) = side N / 2 := by
  apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<4) (sine_pos hn)).ne'
  rw [squareC_sum,cut_all,Real.sin_add_two_pi,side]
  push_cast
  ring

theorem total_cross {N : ℕ} (hn : 3 ≤ N) : crossCS N (N+1) = 0 := by
  apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<4) (sine_pos hn)).ne'
  rw [crossCS_sum,cut_all,Real.cos_add_two_pi,sub_self,mul_zero]

theorem core_cross {N : ℕ} (hn : 3 ≤ N) : crossCS N (width N) = 0 := by
  apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<4) (sine_pos hn)).ne'
  rw [crossCS_sum,(cut_core N).1,(cut_core N).2,Real.cos_neg,sub_self,mul_zero]

theorem core_square {N : ℕ} (hn : 3 ≤ N) : squareC N (width N) =
    (width N:ℝ)/2 + sin ((width N:ℝ)*angle N)/(2*sin (angle N)) := by
  have hs := (sine_pos hn).ne'
  apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<4) (sine_pos hn)).ne'
  rw [squareC_sum,(cut_core N).1,(cut_core N).2,Real.sin_neg]
  field_simp
  ring

theorem width_cases (N : ℕ) :
    2*(width N:ℝ) = side N ∨ 2*(width N:ℝ) = side N + 1 := by
  have h : 2*width N = N+1 ∨ 2*width N = N+1+1 := by unfold width; omega
  unfold side
  exact_mod_cast h

set_option maxHeartbeats 600000 in
theorem core_sine_bound {N : ℕ} (hn : 3 ≤ N) :
    7/22 * side N ≤ sin ((width N:ℝ)*angle N) / sin (angle N) := by
  have hp := Real.pi_pos
  have hh := angle_pos N
  have hm := angle_side N
  have hd : (7/22:ℝ) * pi ≤ 1 := by linarith [Real.pi_lt_d4]
  rcases width_cases N with he|ho
  · have hw : (width N:ℝ)*angle N = pi/2 := by
      rw [← he] at hm
      linarith
    rw [hw,Real.sin_pi_div_two,le_div_iff₀ (sine_pos hn)]
    have hi := mul_le_mul_of_nonneg_left (Real.sin_le hh.le)
      (by have := side_pos N; positivity : 0 ≤ 7/22 * side N)
    exact hi.trans (by rw [mul_assoc, mul_comm (side N), hm]; exact hd)
  · have hw : (width N:ℝ)*angle N = pi/2 + angle N/2 := by
      have hh₁ := congrArg (fun x : ℝ => x * angle N) ho
      linarith only [hh₁, hm]
    have hc : 0 < cos (angle N/2) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith, by linarith [angle_le hn]⟩
    have hs : sin (angle N) = 2 * sin (angle N/2) * cos (angle N/2) := by
      have htwo := Real.sin_two_mul (angle N/2)
      rw [show 2 * (angle N / 2) = angle N by ring] at htwo
      exact htwo
    rw [hw,Real.sin_add,Real.sin_pi_div_two,Real.cos_pi_div_two,one_mul,zero_mul,add_zero,
      le_div_iff₀ (sine_pos hn),hs,← mul_assoc]
    refine mul_le_of_le_one_left hc.le ?_
    have hi := mul_le_mul_of_nonneg_left (Real.sin_le (half_pos hh).le)
      (by have := side_pos N; positivity : 0 ≤ 7/22 * side N * 2)
    linarith only [hi,hd,hm]

theorem core_fraction {N : ℕ} (hn : 3 ≤ N) :
    9/11 * (side N / 2) ≤ squareC N (width N) := by
  rw [core_square hn,show ∀ x y : ℝ, x / (2*y) = (x/y)/2 from fun x y => by ring]
  rcases width_cases N with h|h <;> linarith [core_sine_bound hn]

end SeedCore.L6_StandingModes.Standing
end

/-! ## Sumy na całym torusie oraz w fizycznej kostce 31B
Iloczyn kartezjański sum skończonych. Bez warunków na parzystość siatki. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)


def axisBox (N k : ℕ) := (Finset.univ : Finset (Fin (N+1))).filter fun i => i.val < k
def box (N k : ℕ) : Finset (X N) :=
  Fintype.piFinset (fun _ : Fin 3 => axisBox N k)

theorem box_full (N : ℕ) : box N (N+1) = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  unfold X Sites uniformDims at x
  change x ∈ Fintype.piFinset (fun _ : Fin 3 => axisBox N (N+1))
  rw [Fintype.mem_piFinset]
  simp only [axisBox,Finset.mem_filter,Finset.mem_univ,true_and]
  exact fun a => (x a).isLt

theorem box_core (N : ℕ) : box N (width N) = physCoreBox N := by
  ext x
  simp only [physCoreBox,Finset.mem_filter,Finset.mem_univ,true_and]
  unfold X Sites uniformDims at x
  change (x ∈ Fintype.piFinset (fun _ : Fin 3 => axisBox N (width N))) ↔ _
  rw [Fintype.mem_piFinset]
  simp only [axisBox,Finset.mem_filter,Finset.mem_univ,true_and]
  apply forall_congr'
  intro a
  unfold width
  omega

theorem width_le (N : ℕ) : width N ≤ N+1 := by unfold width; omega

variable {N k : ℕ}

theorem axis_sum (hk : k ≤ N+1) (u : ℕ → ℝ) :
    ∑ i ∈ axisBox N k, u i.val = ∑ i ∈ Finset.range k, u i := by
  apply Finset.sum_bij (fun i _ => i.val)
  · exact fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  · exact fun _ _ _ _ h => Fin.ext h
  · intro j hj
    have h := Finset.mem_range.mp hj
    exact ⟨⟨j,h.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  · exact fun _ _ => rfl

theorem box_sum (hk : k ≤ N+1) (u : Fin 3 → ℕ → ℝ) :
    ∑ x ∈ box N k, ∏ a, u a (x a).val = ∏ a, ∑ i ∈ Finset.range k, u a i := by
  refine (Finset.prod_univ_sum (fun _ : Fin 3 => axisBox N k)
    (fun a i => u a i.val)).symm.trans ?_
  exact Finset.prod_congr rfl fun _ _ => axis_sum hk _

def squareS (N k : ℕ) := ∑ i ∈ Finset.range k, S N i ^ 2

theorem square_sc (N k : ℕ) : squareS N k + squareC N k = k := by
  rw [squareS,squareC,← Finset.sum_add_distrib]
  simp [S,C,Real.sin_sq_add_cos_sq]

theorem total_S (hn : 3 ≤ N) : squareS N (N+1) = side N / 2 := by
  have hh := square_sc N (N+1)
  rw [total_C hn,Nat.cast_add,Nat.cast_one,← side] at hh
  linarith

theorem box_f (hk : k ≤ N+1) :
    ∑ x ∈ box N k, f (chart N x) ^ 2 = squareC N k ^ 3 := by
  have h := box_sum hk (fun _ i => C N i ^ 2)
  rw [show (∏ _a : Fin 3, ∑ i ∈ Finset.range k, C N i ^ 2) = squareC N k ^ 3 by
    simp [squareC]] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.prod_univ_three,f,chart,C,mul_pow]

theorem box_g (hk : k ≤ N+1) (a : Fin 3) :
    ∑ x ∈ box N k, g a (chart N x) ^ 2 = squareC N k ^ 2 * squareS N k := by
  let u := fun (b : Fin 3) i => (if b = a then S N i else C N i) ^ 2
  have hh (b : Fin 3) : (∑ i ∈ Finset.range k, u b i) =
      if b = a then squareS N k else squareC N k := by
    by_cases h : b = a <;> simp [h,u,squareS,squareC]
  refine Eq.trans ?_ ((box_sum hk u).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [g,Finset.prod_pow]
    rfl
  · simp only [hh,Fin.prod_univ_three]
    fin_cases a <;> simp [sq] <;> ring

theorem box_fg (hk : k ≤ N+1) :
    ∑ x ∈ box N k, f (chart N x) * g 2 (chart N x) = squareC N k ^ 2 * crossCS N k := by
  have h := box_sum hk (fun b i => if b = 2 then C N i * S N i else C N i ^ 2)
  simp [Fin.prod_univ_three] at h
  rw [sq,squareC,crossCS,← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [f,g2,chart,C,S]
  ring

end SeedCore.L6_StandingModes.Standing
end

/-! ## Dokładne wektory własne dla obu znaków ładunku
Trzy czynniki antyokresowe mają tę samą odległość od brzegu strefy.
Wykorzystujemy obie energie ±ω, bez wnioskowania o ich granicy fizycznej. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)


def mass (N : ℕ) := meshH N + 3 * (1 + cos (angle N))
def tau (N : ℕ) := 3 * sin (angle N) ^ 2
def omega (N : ℕ) := Real.sqrt (mass N ^ 2 + tau N)
def coeff (N : ℕ) := mass N + omega N

theorem tau_nonneg (N : ℕ) : 0 ≤ tau N := by unfold tau; positivity
theorem tau_le (N : ℕ) : tau N ≤ 3 := by
  unfold tau
  nlinarith [Real.sin_sq_add_cos_sq (angle N), sq_nonneg (cos (angle N))]
theorem omega_sq (N : ℕ) : omega N ^ 2 = mass N ^ 2 + tau N :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (tau_nonneg N))
theorem omega_ge (N : ℕ) : mass N ≤ omega N :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (tau_nonneg _))
theorem mass_large {N : ℕ} (hn : 3 ≤ N) : 3 < mass N := by
  unfold mass
  linarith [cosine_nonneg hn, hpos N]
theorem omega_large {N : ℕ} (hn : 3 ≤ N) : 3 < omega N :=
  (mass_large hn).trans_le (omega_ge N)
theorem coeff_large {N : ℕ} (hn : 3 ≤ N) : 6 < coeff N :=
  by unfold coeff; linarith [mass_large hn,omega_large hn]

theorem dispersion (N : ℕ) :
    (tau N:ℂ) + mass N * (coeff N:ℂ) = omega N * (coeff N:ℂ) := by
  have he := congrArg Complex.ofReal (omega_sq N)
  simp only [Complex.ofReal_pow, Complex.ofReal_add] at he
  rw [coeff,Complex.ofReal_add]
  linear_combination -he

variable {q : ℝ} {N : ℕ}

theorem wave_kin {v : Y → SeedPair} (hv : Anti v) (hq : UnitSign q)
    (s : ℝ) (N : ℕ) (x : X N) :
    weylKin s q (Aflat N) (wave N q v) x =
      factor q (chart N x) • ((s:ℂ) • kin (angle N) v (chart N x)) := by
  rw [weylKin,kin, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [covDiff,hv.forward hq,hv.backward hq, ← smul_sub, neg_sub_neg,
    smul_comm (2:ℂ)⁻¹ (factor _ _),pauli_smul, smul_comm (-(s:ℂ)*Complex.I),
    neg_mul,← mul_neg, mul_smul]

theorem wave_mass {v : Y → SeedPair} (hv : Anti v) (he : EvenMode (angle N) v)
    (hq : UnitSign q) (x : X N) :
    massWilsonOp (meshH N) 1 q (Aflat N) (wave N q v) x =
      factor q (chart N x) • ((mass N:ℂ) • v (chart N x)) := by
  have hs : wilsonLap q (Aflat N) (wave N q v) x =
      (3:ℂ) • (((2:ℂ) + 2 * cos (angle N)) • wave N q v x) := by
    have hl (a : Fin 3) : (2:ℂ) • wave N q v x -
        star (gridLink q (Aflat N) a x) • wave N q v (after a x) -
        gridLink q (Aflat N) a (before a x) • wave N q v (before a x) =
        ((2:ℂ) + 2 * cos (angle N)) • wave N q v x := by
      rw [hv.forward hq,hv.backward hq,smul_neg,smul_neg,sub_neg_eq_add,sub_neg_eq_add,
        add_assoc,← smul_add,add_comm (v _),he,add_smul,smul_comm (factor _ _)]
      rfl
    simp only [wilsonLap,hl,Fin.sum_univ_three]
    module
  rw [massWilsonOp,hs,wave]
  simp only [mass,Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,Complex.ofReal_div,
    Complex.ofReal_one]
  module

def lane (N : ℕ) (c d : ℂ) (p : Y) := c • baseP p + d • kinP (angle N) p
def packet (N : ℕ) (c d e b : ℂ) (p : Y) : DiracSpinor :=
  (lane N c d p,lane N e b p)

theorem lane_anti (N : ℕ) (c d : ℂ) : Anti (lane N c d) :=
  base_anti.lin (kin_anti _) _ _

theorem packet_anti (N : ℕ) (c d e b : ℂ) : Anti (packet N c d e b) :=
  fun p a => Prod.ext (lane_anti _ _ _ p a) (lane_anti _ _ _ p a)

theorem lane_even (N : ℕ) (c d : ℂ) : EvenMode (angle N) (lane N c d) :=
  (base_even _).lin (kin_even _) _ _

theorem lane_kin (N : ℕ) (c d : ℂ) (p : Y) :
    kin (angle N) (lane N c d) p =
      (d * tau N) • baseP p + c • kinP (angle N) p := by
  unfold lane
  rw [kin_lin,base_kin,kin_kin,tau,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,
    add_comm,smul_smul]

theorem packet_eigen (hq : UnitSign q) (c d e b w : ℂ)
    (h₁ : d*tau N + mass N*e = w*c) (h₂ : c + mass N*b = w*d)
    (h₃ : -(b*tau N) + mass N*c = w*e) (h₄ : -e + mass N*d = w*b) :
    diracWilsonH (meshH N) 1 q (Aflat N) (wave N q (packet N c d e b)) =
      w • wave N q (packet N c d e b) := by
  funext x
  have hh (i j k l : ℂ) :
      weylKin 1 q (Aflat N) (wave N q (lane N i j)) x +
        massWilsonOp (meshH N) 1 q (Aflat N) (wave N q (lane N k l)) x =
      factor q (chart N x) • ((j*tau N + mass N*k) • baseP (chart N x) +
        (i + mass N*l) • kinP (angle N) (chart N x)) := by
    rw [wave_kin (lane_anti _ _ _) hq,wave_mass (lane_anti _ _ _) (lane_even _ _ _) hq,
      lane_kin, Complex.ofReal_one,one_smul,lane]
    module
  have hm (i j k l : ℂ) :
      weylKin (-1) q (Aflat N) (wave N q (lane N i j)) x +
        massWilsonOp (meshH N) 1 q (Aflat N) (wave N q (lane N k l)) x =
      factor q (chart N x) • ((-(j*tau N) + mass N*k) • baseP (chart N x) +
        (-i + mass N*l) • kinP (angle N) (chart N x)) := by
    rw [wave_kin (lane_anti _ _ _) hq,wave_mass (lane_anti _ _ _) (lane_even _ _ _) hq,
      lane_kin,Complex.ofReal_neg, Complex.ofReal_one,lane]
    module
  apply Prod.ext
  · change weylKin 1 q (Aflat N) (wave N q (lane N c d)) x +
      massWilsonOp (meshH N) 1 q (Aflat N) (wave N q (lane N e b)) x =
        w • (factor q (chart N x) • lane N c d (chart N x))
    rw [hh,h₁,h₂,lane]
    module
  · change weylKin (-1) q (Aflat N) (wave N q (lane N e b)) x +
      massWilsonOp (meshH N) 1 q (Aflat N) (wave N q (lane N c d)) x =
        w • (factor q (chart N x) • lane N e b (chart N x))
    rw [hm,h₃,h₄,lane]
    module

def high (N : ℕ) := packet N (coeff N) 1 (coeff N) (-1)
def low (N : ℕ) := packet N (-(coeff N:ℂ)) 1 (coeff N) 1

theorem high_eigen (hq : UnitSign q) (N : ℕ) :
    diracWilsonH (meshH N) 1 q (Aflat N) (wave N q (high N)) =
      (omega N:ℂ) • wave N q (high N) := by
  apply packet_eigen hq
  · simpa only [one_mul] using dispersion N
  · simp [coeff]
  · simpa only [neg_one_mul,neg_neg] using dispersion N
  · simp [coeff]

theorem low_eigen (hq : UnitSign q) (N : ℕ) :
    diracWilsonH (meshH N) 1 q (Aflat N) (wave N q (low N)) =
      (-(omega N:ℂ)) • wave N q (low N) := by
  apply packet_eigen hq
  · simpa only [one_mul,neg_mul_neg] using dispersion N
  · simp [coeff]
  · linear_combination -(dispersion N)
  · simp [coeff]

end SeedCore.L6_StandingModes.Standing
end

/-! ## Normy gałęzi i ortogonalność po ograniczeniu do kostki
Wyraz mieszany nie musi znikać punktowo. Jego suma znika niezależnie w obu obszarach. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)


def density (N : ℕ) (p : Y) : ℝ :=
  2 * (coeff N ^ 2 * f p ^ 2 + sin (angle N) ^ 2 *
    (g 0 p ^ 2 + g 1 p ^ 2 + g 2 p ^ 2))

def size (N : ℕ) := 2 * (coeff N ^ 2 + tau N) * (side N / 2) ^ 3

def amount (N k : ℕ) : ℝ := ∑ x ∈ box N k, density N (chart N x)

def mixing (N : ℕ) : ℂ := -4 * Complex.I * coeff N * sin (angle N)

set_option maxHeartbeats 600000 in
theorem high_sq (N : ℕ) (p : Y) :
    diracInner (high N p) (high N p) = (density N p : ℂ) := by
  apply Complex.ext <;> norm_num [high,packet,lane,baseP,kinP,diracInner,pairInner,
    density,Complex.star_def, -Complex.ofReal_sin,sq,Complex.mul_re,Complex.mul_im] <;> ring

set_option maxHeartbeats 600000 in
theorem low_sq (N : ℕ) (p : Y) :
    diracInner (low N p) (low N p) = (density N p : ℂ) := by
  apply Complex.ext <;> norm_num [low,packet,lane,baseP,kinP,diracInner,pairInner,
    density,Complex.star_def, -Complex.ofReal_sin,sq,Complex.mul_re,Complex.mul_im] <;> ring

set_option maxHeartbeats 600000 in
theorem high_low (N : ℕ) (p : Y) :
    diracInner (high N p) (low N p) = mixing N * ↑(f p * g 2 p) := by
  apply Complex.ext <;> norm_num [high,low,packet,lane,baseP,kinP,diracInner,pairInner,
    mixing,Complex.star_def, -Complex.ofReal_sin,Complex.mul_re,Complex.mul_im] <;> ring

theorem low_high (N : ℕ) (p : Y) :
    diracInner (low N p) (high N p) = star (mixing N) * ↑(f p * g 2 p) := by
  have hh := congrArg star (high_low N p)
  rw [diracInner,star_add,pairInner_conj,pairInner_conj,star_mul,Complex.star_def,Complex.conj_ofReal,
    mul_comm] at hh
  exact hh

variable {N k : ℕ}
theorem size_pos (hn : 3 ≤ N) : 0 < size N := by
  have hc : 0 < coeff N := by linarith [coeff_large hn]
  have hs := side_pos N
  have ht := tau_nonneg N
  unfold size
  positivity

theorem box_amount (hk : k ≤ N+1) : amount N k =
    2 * (coeff N ^ 2 * squareC N k ^ 3 + tau N * (squareC N k ^ 2 * squareS N k)) := by
  unfold amount density
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,box_f hk,box_g hk,tau]
  ring

theorem total_amount (hn : 3 ≤ N) : amount N (N+1) = size N := by
  rw [box_amount le_rfl,total_C hn,total_S hn,size]
  ring

theorem amount_floor (hn : 3 ≤ N) :
    8748/17303 * size N ≤ amount N (width N) := by
  have hp := side_pos N
  have hw : 0 ≤ squareS N (width N) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi := mul_nonneg (tau_nonneg N) (mul_nonneg (sq_nonneg (squareC N (width N))) hw)
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (core_fraction hn) 3) (sq_nonneg (coeff N))
  have hg : 12 * tau N ≤ coeff N ^ 2 := by nlinarith [tau_le N,coeff_large hn]
  have hm := mul_le_mul_of_nonneg_right hg (show 0 ≤ (side N/2)^3 by positivity)
  rw [box_amount (width_le N), size]
  linarith only [hi,he,hm]

theorem half_amount (hn : 3 ≤ N) : size N / 2 < amount N (width N) :=
  by linarith [size_pos hn,amount_floor hn]

end SeedCore.L6_StandingModes.Standing
end

/-! ## Oba pasma i bilans energii
Wspólny czynnik fazowy znika ze wszystkich iloczynów. Sumowanie po rdzeniu zachowuje ortogonalność. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)


def blend (N : ℕ) (c d : ℂ) (p : Y) := c • high N p + d • low N p
def states (N : ℕ) (q : ℝ) (c d : ℂ) : DiracField (uniformDims N) :=
  wave N q (blend N c d)

theorem blend_anti (N : ℕ) (c d : ℂ) : Anti (blend N c d) :=
  by
    have hh : Anti (high N) := packet_anti _ _ _ _ _
    have hl : Anti (low N) := packet_anti _ _ _ _ _
    intro p a
    simp only [blend,hh p a,hl p a,smul_neg,neg_add]

theorem states_split (N : ℕ) (q : ℝ) (c d : ℂ) :
    states N q c d = c • wave N q (high N) + d • wave N q (low N) := by
  funext x
  simp only [states,wave,blend,Pi.add_apply,Pi.smul_apply,smul_add]
  rw [smul_comm c,smul_comm d]

theorem pair_common (q : ℝ) (p : Y) (u v : SeedPair) :
    pairInner (factor q p • u) (factor q p • v) = pairInner u v := by
  rw [pairInner_smul_left,pairInner_smul_right,← mul_assoc,factor,rot_star_mul_self,one_mul]

theorem wave_inner (N : ℕ) (q : ℝ) (u v : Y → DiracSpinor) (x : X N) :
    diracInner (wave N q u x) (wave N q v x) =
      diracInner (u (chart N x)) (v (chart N x)) := by
  simp only [wave,diracInner,Prod.smul_fst,Prod.smul_snd,pair_common]

theorem inner_blend (N : ℕ) (c d e l : ℂ) (p : Y) :
    diracInner (blend N c d p) (blend N e l p) =
      (star c * e + star d * l) * ↑(density N p) +
      (star c * l * mixing N + star d * e * star (mixing N)) * ↑(f p * g 2 p) := by
  have hh (u v : DiracSpinor) :
      diracInner (c • u + d • v) (e • u + l • v) =
      star c * e * diracInner u u + star d * l * diracInner v v +
      (star c * l * diracInner u v + star d * e * diracInner v u) := by
    simp only [diracInner,pairInner,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,star_add,star_mul]
    ring
  rw [blend,blend,hh,high_sq,low_sq,high_low,low_high]
  ring

variable {N k : ℕ} {q : ℝ}

theorem states_inner (hk : k ≤ N + 1) (hz : crossCS N k = 0) (q : ℝ) (c d e l : ℂ) :
    ∑ x ∈ box N k, diracInner (states N q c d x) (states N q e l x) =
      (star c * e + star d * l) * ↑(amount N k) := by
  simp only [states,wave_inner,inner_blend,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Complex.ofReal_sum,box_fg hk,hz,mul_zero,Complex.ofReal_zero,add_zero,amount]

theorem norm_star (z : ℂ) : star z * z = ↑(‖z‖^2) := by
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem box_norm (hk : k ≤ N + 1) (hz : crossCS N k = 0) (q : ℝ) (c d : ℂ) :
    ∑ x ∈ box N k, diracDensity (states N q c d x) =
      (‖c‖ ^ 2 + ‖d‖ ^ 2) * amount N k := by
  apply Complex.ofReal_injective
  simpa only [diracInner_self,norm_star,Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul]
    using states_inner hk hz q c d c d

theorem states_norm (hn : 3 ≤ N) (q : ℝ) (c d : ℂ) :
    ∑ x, diracDensity (states N q c d x) = (‖c‖ ^ 2 + ‖d‖ ^ 2) * size N := by
  rw [← box_full N,box_norm le_rfl (total_cross hn),total_amount hn]

theorem core_norm (hn : 3 ≤ N) (q : ℝ) (c d : ℂ) :
    ∑ x ∈ physCoreBox N, diracDensity (states N q c d x) =
      (‖c‖ ^ 2 + ‖d‖ ^ 2) * amount N (width N) := by
  rw [← box_core N,box_norm (width_le _) (core_cross hn)]

theorem states_H (hq : UnitSign q) (N : ℕ) (c d : ℂ) :
    diracWilsonH (meshH N) 1 q (Aflat N) (states N q c d) =
      states N q (omega N * c) (-(omega N:ℂ)*d) := by
  rw [states_split,states_split,diracWilsonH_add,diracWilsonH_smul,diracWilsonH_smul,
    high_eigen hq,low_eigen hq,smul_smul,smul_smul,mul_comm c,mul_comm d]

theorem states_energy (hn : 3 ≤ N) (hq : UnitSign q) (c d : ℂ) :
    matterEnergy (meshH N) 1 q (Aflat N) (states N q c d) =
      omega N * (‖c‖ ^ 2 - ‖d‖ ^ 2) * size N := by
  rw [matterEnergy,states_H hq,← Complex.re_sum,← box_full N,
    states_inner le_rfl (total_cross hn),total_amount hn,mul_left_comm (star c),
    mul_left_comm (star d),norm_star,norm_star]
  simp only [Complex.mul_re,Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  ring

theorem states_square (hn : 3 ≤ N) (hq : UnitSign q) (c d : ℂ) :
    ∑ x, diracDensity (diracWilsonH (meshH N) 1 q (Aflat N) (states N q c d) x) =
      omega N ^ 2 * (‖c‖ ^ 2 + ‖d‖ ^ 2) * size N := by
  have hw : 0 ≤ omega N := by linarith [omega_large hn]
  rw [states_H hq,states_norm hn,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hw]
  ring

end SeedCore.L6_StandingModes.Standing
end

/-! ## Zerowe źródła i płaskie pole
Kasowanie prądów na każdym łączu zachodzi także dla dowolnej wspólnej antyokresowej obwiedni. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)


variable {q : ℝ} {v : Y → DiracSpinor}

def linkForm (r : ℝ) (a : Fin 3) (z w : DiracSpinor) : ℝ :=
  1 * (pairInner z.1 (pauli a w.1)).re + (-1) * (pairInner z.2 (pauli a w.2)).re +
  r * (pairInner z.1 w.2 + pairInner z.2 w.1).im

theorem linkForm_common (r : ℝ) (a : Fin 3) (z w : DiracSpinor) (q : ℝ) (p : Y) :
    linkForm r a (factor q p • z) (factor q p • w) = linkForm r a z w := by
  simp only [linkForm,Prod.smul_fst,Prod.smul_snd,pauli_smul,pair_common]

theorem wave_current (hv : Anti v) (hq : UnitSign q) (r : ℝ) (N : ℕ) (a : Fin 3) (x : X N) :
    diracWilsonCurrent r q (Aflat N) (wave N q v) a x =
      linkForm r a (v (chart N x)) (-v (slide (chart N x) a (angle N))) := by
  change linkForm r a (wave N q v x)
    (star (gridLink q (Aflat N) a x) • wave N q v (after a x)) = _
  rw [hv.forward hq,wave,linkForm_common]

theorem wave_density (N : ℕ) (q : ℝ) (v : Y → DiracSpinor) (x : X N) :
    diracDensity (wave N q v x) = diracDensity (v (chart N x)) := by
  apply Complex.ofReal_injective
  rw [← diracInner_self,← diracInner_self,wave_inner]

theorem wave_neutral (v : Y → DiracSpinor) (N : ℕ) :
    twoSpeciesGauss 1 (wave N 1 v) (wave N (-1) v) 0 = 0 := by
  funext x
  simp [twoSpeciesGauss,wave_density,divergence,diff]

theorem wave_source_zero (hv : Anti v) (N : ℕ) (r : ℝ) :
    twoSpeciesCurrent r 1 (Aflat N) (wave N 1 v) (wave N (-1) v) = 0 := by
  funext a x
  rw [twoSpeciesCurrent,wave_current hv (Or.inl rfl),wave_current hv (Or.inr rfl),sub_self]
  rfl

theorem flux_zero (N : ℕ) (a b : Fin 3) (x : X N) : flux (Aflat N) a b x = 0 := by
  unfold flux Aflat
  ring

theorem magnetic_zero (N : ℕ) : magnetic (Aflat N) = 0 := by
  funext a x
  simp [magnetic,coDiv,diff,flux_zero]

theorem electromagnetic_zero (N : ℕ) : emEnergy (Aflat N) 0 = 0 := by
  simp [emEnergy,flux_zero]

theorem no_current (N : ℕ) (c d : ℂ) :
    twoSpeciesCurrent 1 1 (Aflat N) (states N 1 c d) (states N (-1) c d) = 0 :=
  wave_source_zero (blend_anti _ _ _) _ _

theorem empty_gauss (N : ℕ) (c d : ℂ) :
    twoSpeciesGauss 1 (states N 1 c d) (states N (-1) c d) 0 = 0 :=
  wave_neutral _ _

end SeedCore.L6_StandingModes.Standing
end

/-! ## Orbita unitarna z dokładnymi dwoma pierwszymi momentami energii
Stosunek amplitud dobrano tak, by energia materii na gatunek była dokładnie h. Czas siatkowy jest dowolny. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)


def harmonic (a w t : ℝ) : ℂ := ↑(Real.sqrt a) * rot (w*t)
def weightP (N : ℕ) := (1 + meshH N / omega N) / (2 * size N)
def weightM (N : ℕ) := (1 - meshH N / omega N) / (2 * size N)
def plus (N : ℕ) := harmonic (weightP N) (-omega N)
def minus (N : ℕ) := harmonic (weightM N) (omega N)

def field (N : ℕ) (q t : ℝ) := states N q (plus N t) (minus N t)
def orbit (N : ℕ) (t : ℝ) : State2 (uniformDims N) :=
  ((field N 1 t,field N (-1) t),Aflat N,0)

variable {N : ℕ} {q : ℝ}

theorem scale_le_one (N : ℕ) : meshH N ≤ 1 :=
  (div_le_one (side_pos N)).mpr (by unfold side; simp)

theorem speed_pos (hn : 3 ≤ N) : 0 < omega N := by linarith [omega_large hn]

theorem weightP_pos (hn : 3 ≤ N) : 0 < weightP N := by
  have hh := hpos N
  have hw := speed_pos hn
  have hs := size_pos hn
  unfold weightP
  positivity

theorem weightM_pos (hn : 3 ≤ N) : 0 < weightM N :=
  div_pos (sub_pos.mpr ((div_lt_one (speed_pos hn)).mpr (by
    linarith [scale_le_one N,omega_large hn]))) (mul_pos (by norm_num) (size_pos hn))

theorem harmonic_norm {a : ℝ} (ha : 0 ≤ a) (w t : ℝ) : ‖harmonic a w t‖ ^ 2 = a := by
  have h : ‖rot (w*t)‖ = 1 := by
    rw [← fourierPhase_eq, fourierPhase]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [harmonic,norm_mul,h,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt ha]

theorem plus_norm (hn : 3 ≤ N) (t : ℝ) : ‖plus N t‖ ^ 2 = weightP N :=
  harmonic_norm (weightP_pos hn).le _ _

theorem minus_norm (hn : 3 ≤ N) (t : ℝ) : ‖minus N t‖ ^ 2 = weightM N :=
  harmonic_norm (weightM_pos hn).le _ _

theorem unit_weight (hn : 3 ≤ N) (t : ℝ) :
    ‖plus N t‖ ^ 2 + ‖minus N t‖ ^ 2 = (size N)⁻¹ := by
  rw [plus_norm hn,minus_norm hn,weightP,weightM,← add_div]
  ring

theorem net_weight (hn : 3 ≤ N) (t : ℝ) :
    omega N * (‖plus N t‖ ^ 2 - ‖minus N t‖ ^ 2) * size N = meshH N := by
  rw [plus_norm hn,minus_norm hn,weightP,weightM,← sub_div]
  have hw := (speed_pos hn).ne'
  have hs := (size_pos hn).ne'
  field_simp
  ring

theorem field_norm (hn : 3 ≤ N) (q t : ℝ) : ∑ x, diracDensity (field N q t x) = 1 := by
  rw [field,states_norm hn,unit_weight hn,inv_mul_cancel₀ (size_pos hn).ne']

theorem field_core (hn : 3 ≤ N) (q t : ℝ) :
    ∑ x ∈ physCoreBox N, diracDensity (field N q t x) = amount N (width N) / size N := by
  rw [field,core_norm hn,unit_weight hn,mul_comm,div_eq_mul_inv]

theorem field_bound (hn : 3 ≤ N) (q t : ℝ) :
    8748/17303 ≤ ∑ x ∈ physCoreBox N, diracDensity (field N q t x) := by
  rw [field_core hn]
  exact (le_div_iff₀ (size_pos hn)).mpr (amount_floor hn)

theorem field_energy (hn : 3 ≤ N) (hq : UnitSign q) (t : ℝ) :
    matterEnergy (meshH N) 1 q (Aflat N) (field N q t) = meshH N := by
  rw [field,states_energy hn hq,net_weight hn]

theorem field_square (hn : 3 ≤ N) (hq : UnitSign q) (t : ℝ) :
    ∑ x, diracDensity (diracWilsonH (meshH N) 1 q (Aflat N) (field N q t) x) =
      omega N ^ 2 := by
  rw [field,states_square hn hq,unit_weight hn,mul_assoc,inv_mul_cancel₀ (size_pos hn).ne',mul_one]

theorem harmonic_deriv (a w t : ℝ) :
    HasDerivAt (harmonic a w) (Complex.I * w * harmonic a w t) t := by
  have hw : HasDerivAt (fun s : ℝ => w*s) w t := by
    simpa using (hasDerivAt_id' t).const_mul w
  refine (((hasDerivAt_rot (w*t)).scomp t hw).const_mul (Real.sqrt a:ℂ)).congr_deriv ?_
  rw [Complex.real_smul,harmonic]
  ring

theorem field_deriv (hq : UnitSign q) (N : ℕ) (t : ℝ) :
    HasDerivAt (field N q)
      ((-Complex.I) • diracWilsonH (meshH N) 1 q (Aflat N) (field N q t)) t := by
  have hp : HasDerivAt (plus N) (Complex.I * ((-omega N:ℝ):ℂ) * plus N t) t :=
    harmonic_deriv _ _ _
  have hm : HasDerivAt (minus N) (Complex.I * omega N * minus N t) t := harmonic_deriv _ _ _
  have hh := (hp.smul_const (wave N q (high N))).fun_add (hm.smul_const (wave N q (low N)))
  rw [show field N q = (fun s => plus N s • wave N q (high N) +
      minus N s • wave N q (low N)) from funext fun _ => states_split _ _ _ _]
  refine hh.congr_deriv ?_
  rw [diracWilsonH_add,diracWilsonH_smul,diracWilsonH_smul,high_eigen hq,
    low_eigen hq,Complex.ofReal_neg]
  module

end SeedCore.L6_StandingModes.Standing
end

/-! ## Test wystarczalności kryterium trwałej lokalizacji z 31B
To świadek dokładnie zapisanej struktury, bez tezy o nieliniowym wiązaniu.
Krzywizna, źródło elektromagnetyczne oraz pole elektryczne znikają.
Energia fizyczna wynosi 2, lecz jej drugi moment materii rośnie jak h⁻². -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)


theorem orbit_deriv (N : ℕ) (t : ℝ) :
    HasDerivAt (orbit N) (speed2 (meshH N) 1 1 (orbit N t)) t := by
  have hp := field_deriv (q := 1) (Or.inl rfl) N t
  have hm := field_deriv (q := -1) (Or.inr rfl) N t
  have ha := hasDerivAt_const (𝕜 := ℝ) t (Aflat N)
  have he := hasDerivAt_const (𝕜 := ℝ) t (0 : LinkArray (uniformDims N))
  refine ((hp.prodMk hm).prodMk (ha.prodMk he)).congr_deriv ?_
  unfold speed2 orbit field
  simp only [magnetic_zero,no_current,Pi.zero_apply,mul_zero,sub_zero,neg_zero]
  rfl

theorem orbit_solves (N : ℕ) :
    DiracMaxwellTwoSpecies (meshH N) 1 1
      (fun t => (orbit N t).1.1) (fun t => (orbit N t).1.2)
      (fun t => (orbit N t).2.1) (fun t => (orbit N t).2.2) := by
  have hh (t : ℝ) := (hasDerivAt_speed2_iff_pointwise _ _ _ _ _).mp (orbit_deriv N t)
  exact ⟨fun t => (hh t).1,fun t => (hh t).2.1,fun t => (hh t).2.2.1,fun t => (hh t).2.2.2⟩

def scaledEnergy (N : ℕ) (s : State2 (uniformDims N)) := (meshH N)⁻¹ *
  twoSpeciesTotalEnergy (meshH N) 1 1 s.1.1 s.1.2 s.2.1 s.2.2

def moment2 (N : ℕ) (q : ℝ) (A : LinkArray (uniformDims N)) (ψ : DiracField (uniformDims N)) :=
  (meshH N)⁻¹ ^ 2 * ∑ x, diracDensity (diracWilsonH (meshH N) 1 q A ψ x)

variable {N : ℕ} {q : ℝ}

theorem orbit_energy (hn : 3 ≤ N) (t : ℝ) : scaledEnergy N (orbit N t) = 2 := by
  rw [scaledEnergy,twoSpeciesTotalEnergy,orbit]
  dsimp only
  rw [electromagnetic_zero,field_energy hn (Or.inl rfl),field_energy hn (Or.inr rfl)]
  have hh := (hpos N).ne'
  field_simp
  ring

theorem orbit_moment (hn : 3 ≤ N) (hq : UnitSign q) (t : ℝ) :
    moment2 N q (Aflat N) (field N q t) = (side N * omega N) ^ 2 := by
  rw [moment2,field_square hn hq,meshH,one_div,inv_inv,mul_pow,side]

theorem large_moment (hn : 3 ≤ N) (hq : UnitSign q) (t : ℝ) :
    9 * side N ^ 2 < moment2 N q (Aflat N) (field N q t) := by
  rw [orbit_moment hn hq,mul_pow,mul_comm (side N ^ 2)]
  exact mul_lt_mul_of_pos_right (by nlinarith [omega_large hn]) (pow_pos (side_pos _) _)

theorem moment_diverges (hq : UnitSign q) (t : ℕ → ℝ) :
    Filter.Tendsto (fun N => moment2 N q (Aflat N) (field N q (t N))) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Filter.eventually_ge_atTop 3] with N hn
  refine le_trans ?_ (large_moment hn hq _).le
  unfold side
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

theorem core_strict (hn : 3 ≤ N) (q t : ℝ) :
    1/2 < ∑ x ∈ physCoreBox N, diracDensity (field N q t x) :=
  lt_of_lt_of_le (by norm_num) (field_bound hn _ _)

/-- Ten obiekt realizuje wszystkie pola istniejącej bramki w ich oryginalnym brzmieniu. -/
def gate : PhysicalSolitonLocalizationGate where
  gap := 2
  hgap := by norm_num
  sol := orbit
  solves := fun N _ => orbit_solves N
  unit_norms := fun _ h t => ⟨field_norm h _ t,field_norm h _ t⟩
  gauss_zero_empty_bg := fun _ _ _ => empty_gauss _ _ _
  uniform_physical_localization := fun _ h t => ⟨(core_strict h _ t).le,(core_strict h _ t).le⟩
  uniform_energy_gap := fun _ h t => (orbit_energy h t).ge

/-- Słaba bramka ma świadka w postaci bezźródłowych fal stojących.
Ich współistnienie nie dowodzi fizycznego wiązania. Wzmocniony filtr
`LocalizationCandidate` jest osobnym otwartym celem. -/
theorem literal_gate : Nonempty PhysicalSolitonLocalizationGate := ⟨gate⟩

end SeedCore.L6_StandingModes.Standing
end

/-! ## Zredukowane łącza o wielkości co najwyżej πh
Po liniowej zmianie cechowania pozostaje wielokrotność 2π na szwie.
Zastępujemy ją małym stałym potencjałem, porównując osobno fazy i rzeczywiste
strumienie. Samo odjęcie wielokrotności okresu na pojedynczym łączu mogłoby zmienić strumień. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)


def turn (N : ℕ) := (N / 2 : ℕ)
def gauge (N : ℕ) (x : X N) : ℝ := -((turn N:ℝ)*2) * ∑ a, chart N x a
def smallA (N : ℕ) : LinkArray (uniformDims N) := fun _ _ => (N%2:ℕ) * angle N
def movedA (N : ℕ) := gaugeLinks (gauge N) (Aflat N)
def shifted (N : ℕ) (q t : ℝ) := gaugeSpinor q (gauge N) (field N q t)
def shiftedOrbit (N : ℕ) (t : ℝ) : State2 (uniformDims N) :=
  ((shifted N 1 t,shifted N (-1) t),smallA N,0)

theorem small_A_bound (N : ℕ) (a : Fin 3) (x : X N) : |smallA N a x| ≤ pi * meshH N := by
  have hh : ((N%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show N % 2 ≤ 1 by omega)
  have he : pi * meshH N = angle N := by rw [meshH,angle,side]; ring
  have hw := angle_pos N
  rw [smallA,he,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left hw.le hh

theorem small_A_even (j : ℕ) : smallA (2*j) = 0 := by
  funext a x
  simp [smallA]

theorem winding (N : ℕ) (a : Fin 3) (x : X N) :
    movedA N a x = smallA N a x ∨
    movedA N a x = smallA N a x + turn N * (2*pi) := by
  have hs : ((N % 2:ℕ):ℝ) + 2 * turn N + 1 = side N := by
    unfold side turn
    exact_mod_cast congrArg (· + 1) (Nat.mod_add_div N 2)
  have ha := angle_side N
  rw [← hs] at ha
  have hb : pi - angle N = ((N % 2:ℕ):ℝ) * angle N + 2*(turn N:ℝ)*angle N := by
    linear_combination -ha
  unfold movedA gaugeLinks Aflat smallA gauge
  rw [hb]
  rcases chart_next N x a with h|h
  · left
    rw [← h,slide_sum]
    ring
  · right
    have hu := congrArg (fun p : Y => ∑ i, p i) h
    simp only [slide_sum] at hu
    linear_combination (2 * (turn N:ℝ)) * hu

variable {N : ℕ} {q : ℝ}

theorem shift_phases (hq : UnitSign q) (N : ℕ) :
    gridLink q (movedA N) = gridLink q (smallA N) := by
  funext a x
  rw [gridLink,gridLink]
  rcases winding N a x with h|h
  · rw [h]
  · have hh : fourierPhase (smallA N a x + turn N * (2*pi)) = fourierPhase (smallA N a x) := by
      simp only [fourierPhase_eq,rot,Real.cos_add_nat_mul_two_pi,Real.sin_add_nat_mul_two_pi]
    rw [h]
    rcases hq with rfl|rfl
    · simpa only [one_mul] using hh
    · simp only [neg_one_mul,phase_neg,hh]

theorem shift_H (hq : UnitSign q) (N : ℕ) (ψ : DiracField (uniformDims N)) :
    diracWilsonH (meshH N) 1 q (movedA N) ψ = diracWilsonH (meshH N) 1 q (smallA N) ψ := by
  funext x
  simp only [diracWilsonH,weylKin,covDiff,massWilsonOp,wilsonLap,shift_phases hq]

theorem shift_current (hq : UnitSign q) (N : ℕ) (t : ℝ) :
    diracWilsonCurrent 1 q (smallA N) (shifted N q t) =
      diracWilsonCurrent 1 q (Aflat N) (field N q t) := by
  refine Eq.trans ?_ (diracWilsonCurrent_gauge_invariant _ _ (gauge N) _ _)
  funext a x
  simp only [diracWilsonCurrent,diracCurrent,chiralLinkCurrent,wilsonLinkCurrent,
    shifted,← movedA.eq_def,shift_phases hq]

theorem shift_flat (N : ℕ) (a b : Fin 3) (x : X N) : flux (smallA N) a b x = 0 := by
  unfold flux smallA
  ring

theorem shift_magnetic (N : ℕ) : magnetic (movedA N) = magnetic (smallA N) := by
  rw [movedA,magnetic_gauge_invariant,magnetic_zero]
  funext a x
  simp [magnetic,coDiv,diff,shift_flat]

theorem shift_source (N : ℕ) (t : ℝ) :
    twoSpeciesCurrent 1 1 (smallA N) (shifted N 1 t) (shifted N (-1) t) = 0 := by
  funext a x
  rw [twoSpeciesCurrent,shift_current (Or.inl rfl),shift_current (Or.inr rfl)]
  exact congrFun (congrFun (no_current N (plus N t) (minus N t)) a) x

theorem gauge_density (N : ℕ) (q : ℝ) (ψ : DiracField (uniformDims N)) (x : X N) :
    diracDensity (gaugeSpinor q (gauge N) ψ x) = diracDensity (ψ x) := by
  simp only [diracDensity,gaugeSpinor,fourierPhase_eq,normSq_rot_smul]

theorem shift_density (N : ℕ) (q t : ℝ) (x : X N) :
    diracDensity (shifted N q t x) = diracDensity (field N q t x) :=
  gauge_density _ _ _ _

theorem shift_moment (hq : UnitSign q) (N : ℕ) (t : ℝ) :
    moment2 N q (smallA N) (shifted N q t) = moment2 N q (Aflat N) (field N q t) := by
  rw [moment2,moment2,← shift_H hq]
  simp only [movedA,shifted,diracWilsonH_gauge_covariant,gauge_density]

theorem shift_energy (hn : 3 ≤ N) (hq : UnitSign q) (t : ℝ) :
    matterEnergy (meshH N) 1 q (smallA N) (shifted N q t) = meshH N := by
  refine Eq.trans ?_ ((matterEnergy_gauge_invariant _ _ _ (gauge N) _ _).trans (field_energy hn hq t))
  rw [matterEnergy,matterEnergy,← shift_H hq]
  rfl

end SeedCore.L6_StandingModes.Standing
end

/-! ## Bramka z potencjałem w skali kontinuum
Dla każdej nieparzystej długości boku zostają dokładnie swobodne fermiony przy A = E = 0. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)


theorem shift_solves (N : ℕ) :
    DiracMaxwellTwoSpecies (meshH N) 1 1 (shifted N 1) (shifted N (-1))
      (fun _ => smallA N) (fun _ => 0) := by
  have hd : DiracMaxwellTwoSpecies (meshH N) 1 1 (shifted N 1) (shifted N (-1))
      (fun _ => movedA N) (fun _ => 0) :=
    (twoSpecies_gauge_covariant (meshH N) 1 1 (gauge N)
      (fun t => (orbit N t).1.1) (fun t => (orbit N t).1.2)
      (fun t => (orbit N t).2.1) (fun t => (orbit N t).2.2) (orbit_solves N)).1
  have hu (t : ℝ) :
      twoSpeciesCurrent 1 1 (movedA N) (shifted N 1 t) (shifted N (-1) t) =
      twoSpeciesCurrent 1 1 (smallA N) (shifted N 1 t) (shifted N (-1) t) := by
    funext a x
    simp only [twoSpeciesCurrent,diracWilsonCurrent,diracCurrent,
      chiralLinkCurrent,wilsonLinkCurrent,shift_phases (q := 1) (Or.inl rfl),
      shift_phases (q := -1) (Or.inr rfl)]
  unfold DiracMaxwellTwoSpecies at hd
  simp only [shift_H (q := 1) (Or.inl rfl),shift_H (q := -1) (Or.inr rfl),shift_magnetic,hu] at hd
  refine ⟨hd.1,hd.2.1,?_,hd.2.2.2⟩
  intro t a x
  simpa using hasDerivAt_const (𝕜 := ℝ) t (smallA N a x)

theorem shift_free (j : ℕ) :
    DiracMaxwellTwoSpecies (meshH (2*j)) 1 1 (shifted (2*j) 1) (shifted (2*j) (-1))
      (fun _ => 0) (fun _ => 0) := by
  simpa only [small_A_even] using shift_solves (2*j)

variable {N : ℕ}

theorem shift_total (hn : 3 ≤ N) (t : ℝ) : scaledEnergy N (shiftedOrbit N t) = 2 := by
  have hz : emEnergy (smallA N) 0 = 0 := by simp [emEnergy,shift_flat]
  rw [scaledEnergy,twoSpeciesTotalEnergy,shiftedOrbit]
  dsimp only
  rw [hz,shift_energy hn (Or.inl rfl),shift_energy hn (Or.inr rfl)]
  have hh := (hpos N).ne'
  field_simp
  ring

theorem shift_unit (hn : 3 ≤ N) (q t : ℝ) :
    ∑ x, diracDensity (shifted N q t x) = 1 := by
  simp only [shift_density,field_norm hn]

theorem shift_box (hn : 3 ≤ N) (q t : ℝ) :
    1/2 ≤ ∑ x ∈ physCoreBox N, diracDensity (shifted N q t x) := by
  simpa only [shift_density] using (core_strict hn q t).le

theorem shift_gauss (N : ℕ) (t : ℝ) :
    twoSpeciesGauss 1 (shifted N 1 t) (shifted N (-1) t) 0 = 0 := by
  funext x
  simp [twoSpeciesGauss,divergence,diff,shift_density,field,states,wave_density]

def reducedGate : PhysicalSolitonLocalizationGate where
  gap := 2
  hgap := by norm_num
  sol := shiftedOrbit
  solves := fun N _ => shift_solves N
  unit_norms := fun _ h t => ⟨shift_unit h _ t,shift_unit h _ t⟩
  gauss_zero_empty_bg := fun N _ t => shift_gauss N t
  uniform_physical_localization := fun _ h t => ⟨shift_box h _ t,shift_box h _ t⟩
  uniform_energy_gap := fun _ h t => (shift_total h t).ge

end SeedCore.L6_StandingModes.Standing
end

/-! ## Ścisła asymptotyka koncentracji i energii
Wyniki pozostają prawdziwe dla dowolnych ciągów czasów, również nieograniczonych. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)


open Filter (Tendsto atTop)

def widthRatio (N : ℕ) := (width N:ℝ) / side N
def coreRatio (N : ℕ) := squareC N (width N) / (side N / 2)
def sideRatio (N : ℕ) := squareS N (width N) / (side N / 2)
def cLimit := 1/2 + 1/pi

theorem limit_h : Tendsto meshH atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem limit_angle : Tendsto angle atTop (𝓝 0) := by
  have he : angle = fun N => pi * meshH N := by funext N; rw [angle,meshH,side]; ring
  rw [he]
  simpa using limit_h.const_mul pi

theorem limit_width : Tendsto widthRatio atTop (𝓝 (1/2)) := by
  have hn : Tendsto (fun N => 1/2 + meshH N/2) atTop (𝓝 (1/2)) := by
    simpa only [zero_div,add_zero] using (limit_h.div_const 2).const_add (1/2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hn ?_ ?_
  · intro N
    rw [widthRatio,le_div_iff₀ (side_pos N)]
    rcases width_cases N with h|h <;> linarith
  · intro N
    change widthRatio N ≤ 1/2 + 1/side N/2
    rw [widthRatio,div_le_iff₀ (side_pos N),add_mul,
      show 1 / side N / 2 * side N = 1/2 by have := (side_pos N).ne'; field_simp]
    rcases width_cases N with h|h <;> linarith

theorem core_ratio_eq {N : ℕ} (hn : 3 ≤ N) : coreRatio N =
    widthRatio N + sin (widthRatio N * pi) / (pi * Real.sinc (angle N)) := by
  have hh : widthRatio N * pi = (width N:ℝ) * angle N := by
    rw [widthRatio,angle]
    ring
  rw [hh,Real.sinc_of_ne_zero (angle_pos N).ne',coreRatio,core_square hn,widthRatio]
  have hw : pi * (sin (angle N) / angle N) = side N * sin (angle N) := by
    nth_rw 1 [← angle_side N]
    have ha := (angle_pos N).ne'
    field_simp
  rw [hw]
  have hs := (side_pos N).ne'
  have ht := (sine_pos hn).ne'
  field_simp

theorem limit_core_ratio : Tendsto coreRatio atTop (𝓝 cLimit) := by
  have hs : Tendsto (fun N => Real.sinc (angle N)) atTop (𝓝 1) := by
    simpa only [Real.sinc_zero,Function.comp_def] using
      (Real.continuous_sinc.tendsto 0).comp limit_angle
  have ht : Tendsto (fun N => sin (widthRatio N * pi)) atTop (𝓝 1) := by
    simpa only [show (1:ℝ)/2*pi = pi/2 by ring,Real.sin_pi_div_two,Function.comp_def] using
      (Real.continuous_sin.tendsto _).comp (limit_width.mul_const pi)
  have hh := limit_width.add (ht.div (hs.const_mul pi) (by linarith [Real.pi_pos]))
  have he : coreRatio =ᶠ[atTop]
      (fun N => widthRatio N + sin (widthRatio N * pi) / (pi * Real.sinc (angle N))) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with N hn using core_ratio_eq hn
  rw [Filter.tendsto_congr' he]
  simpa only [mul_one,cLimit] using! hh

theorem side_ratio_eq (N : ℕ) : sideRatio N = 2 * widthRatio N - coreRatio N := by
  rw [sideRatio,coreRatio,widthRatio,← square_sc]
  ring

theorem limit_side_ratio : Tendsto sideRatio atTop (𝓝 (1-cLimit)) := by
  have he : sideRatio = (fun N => 2 * widthRatio N - coreRatio N) := funext side_ratio_eq
  rw [he]
  simpa using (limit_width.const_mul 2).sub limit_core_ratio

theorem limit_mass : Tendsto mass atTop (𝓝 6) := by
  have hh := limit_h.add ((((Real.continuous_cos.tendsto _).comp limit_angle).const_add 1).const_mul 3)
  norm_num at hh
  exact hh

theorem limit_tau : Tendsto tau atTop (𝓝 0) := by
  simpa only [Real.sin_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] using!
    (((Real.continuous_sin.tendsto _).comp limit_angle).pow 2).const_mul 3

theorem limit_omega : Tendsto omega atTop (𝓝 6) := by
  simpa only [add_zero,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6)] using!
    ((limit_mass.pow 2).add limit_tau).sqrt

theorem limit_coeff : Tendsto coeff atTop (𝓝 12) := by
  have hh := limit_mass.add limit_omega
  norm_num at hh
  exact hh

theorem amount_eq (N : ℕ) :
    amount N (width N) / size N =
      (coeff N ^ 2 * coreRatio N ^ 3 + tau N * (coreRatio N ^ 2 * sideRatio N)) /
        (coeff N ^ 2 + tau N) := by
  rw [box_amount (width_le N),size,coreRatio,sideRatio]
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

theorem amount_limit :
    Tendsto (fun N => amount N (width N) / size N) atTop (𝓝 (cLimit ^ 3)) := by
  simp_rw [amount_eq]
  have hh := (((limit_coeff.pow 2).mul (limit_core_ratio.pow 3)).add
    (limit_tau.mul ((limit_core_ratio.pow 2).mul limit_side_ratio))).div
      ((limit_coeff.pow 2).add limit_tau) (by norm_num)
  convert hh using 2
  ring

theorem concentration_limit (q : ℝ) (t : ℕ → ℝ) :
    Tendsto (fun N => ∑ x ∈ physCoreBox N, diracDensity (shifted N q (t N) x))
      atTop (𝓝 ((1/2 + 1/pi)^3)) := by
  apply amount_limit.congr'
  filter_upwards [Filter.eventually_ge_atTop 3] with N hn
  simp only [shift_density,field_core hn]

theorem scaled_moment_limit {q : ℝ} (hq : UnitSign q) (t : ℕ → ℝ) :
    Tendsto (fun N => meshH N ^ 2 * moment2 N q (smallA N) (shifted N q (t N)))
      atTop (𝓝 36) := by
  have hh := limit_omega.pow 2
  norm_num at hh
  apply hh.congr'
  filter_upwards [Filter.eventually_ge_atTop 3] with N hn
  rw [shift_moment hq,orbit_moment hn hq,meshH,side]
  have hu : (N:ℝ) + 1 ≠ 0 := by positivity
  field_simp

end SeedCore.L6_StandingModes.Standing
end

/-! ## Optymalna jednolita dolna granica w skonstruowanej rodzinie
Kres dotyczy jawnego świadka. Inne rodziny trajektorii mogą mieć inne ułamki normy.
Ścisła nierówność dla każdej siatki i granica przy zagęszczaniu wyznaczają infimum. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)


theorem sin_half (x : ℝ) : sin x = 2 * sin (x/2) * cos (x/2) := by
  have hh := Real.sin_two_mul (x/2)
  rw [show 2*(x/2) = x by ring] at hh
  exact hh

theorem cos_half (x : ℝ) : cos (x/2) = 1 - 2 * sin (x/4)^2 := by
  have hh := Real.cos_two_mul' (x/4)
  rw [show 2*(x/4) = x/2 by ring] at hh
  linarith [Real.sin_sq_add_cos_sq (x/4)]

theorem half_bound {x : ℝ} (hx : 0 < x) (hu : x ≤ pi/4) :
    sin x ≤ x * cos (x/2) := by
  have hc : 0 ≤ cos (x/2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  rw [sin_half]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.sin_le (half_pos hx).le]) hc

theorem sharp_sine {x : ℝ} (hx : 0 < x) (hu : x ≤ pi/4) :
    (1 + x^2/10) * sin x ≤ x := by
  have ht : x ≤ 1 := by linarith [Real.pi_lt_d4]
  have hi : 9/10 * (x/4) ≤ sin (x/4) := by
    have hk := Real.sin_ge_sub_cube (show 0 ≤ x/4 by positivity)
    have hm := pow_le_pow_left₀ hx.le ht 2
    have he := mul_le_mul_of_nonneg_left hm hx.le
    linarith
  have hc : cos (x/2) ≤ 1-x^2/10 := by
    rw [cos_half]
    nlinarith [pow_le_pow_left₀ (by positivity) hi 2]
  refine (mul_le_mul_of_nonneg_left (half_bound hx hu) (by positivity : 0 ≤ 1+x^2/10)).trans ?_
  rw [mul_left_comm]
  apply mul_le_of_le_one_right hx.le
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1+x^2/10)).trans ?_
  nlinarith [sq_nonneg (x^2)]

theorem cLimit_pos : 0 < cLimit := by unfold cLimit; positivity

theorem cLimit_pi : cLimit * pi ≤ 3 := by
  unfold cLimit
  rw [add_mul,div_mul_cancel₀ _ Real.pi_pos.ne']
  linarith [Real.pi_lt_d4]

variable {N : ℕ}

theorem ratio_sharp (hn : 3 ≤ N) :
    cLimit * (1 + angle N ^ 2 / 36) ≤ coreRatio N := by
  have hp := Real.pi_pos
  have ht := angle_pos N
  have hu := angle_le hn
  have hs := side_pos N
  have hh := angle_side N
  have hk : coreRatio N =
      widthRatio N + sin ((width N:ℝ)*angle N) / (side N * sin (angle N)) := by
    rw [coreRatio,widthRatio,core_square hn]
    ring
  have hdiv : 0 < side N * sin (angle N) := mul_pos hs (sine_pos hn)
  have he : cLimit * (angle N ^ 2 / 36) ≤ (angle N ^ 2 / 10) / pi := by
    rw [le_div_iff₀ hp]
    have := mul_le_mul_of_nonneg_right cLimit_pi (sq_nonneg (angle N))
    linarith [sq_nonneg (angle N)]
  rw [hk,mul_add,mul_one]
  refine le_trans (add_le_add_right he cLimit) ?_
  unfold cLimit widthRatio
  rcases width_cases N with h|h
  · have hw : (width N:ℝ)*angle N = pi/2 := by
      rw [← h] at hh
      linarith
    have hW : (width N:ℝ)/side N = 1/2 := by rw [div_eq_iff hs.ne']; linarith
    rw [hw,Real.sin_pi_div_two,hW,add_assoc,add_le_add_iff_left,← add_div,
      div_le_div_iff₀ hp hdiv,one_mul]
    have hz := mul_le_mul_of_nonneg_left (sharp_sine ht hu) hs.le
    linarith only [hz,hh]
  · have hw : (width N:ℝ)*angle N = pi/2 + angle N/2 := by
      have hh₁ := congrArg (fun x : ℝ => x * angle N) h
      linarith only [hh₁, hh]
    have hW : (width N:ℝ)/side N = 1/2 + (angle N/2)/pi := by
      rw [div_eq_iff hs.ne',add_mul,div_mul_eq_mul_div (angle N/2) pi]
      rw [show (angle N/2 * side N) = pi/2 by linarith,show pi/2/pi = 1/2 by field_simp]
      linarith
    rw [hw,Real.sin_add,Real.sin_pi_div_two,Real.cos_pi_div_two,one_mul,zero_mul,add_zero,hW,
      add_assoc,add_assoc (1/2:ℝ) (angle N/2/pi),add_le_add_iff_left,add_comm]
    refine add_le_add (div_le_div_of_nonneg_right ?_ hp.le) ?_
    · have hsmall : angle N ≤ 1 := by linarith [Real.pi_lt_d4]
      nlinarith
    · rw [div_le_div_iff₀ hp hdiv,one_mul]
      have hz := mul_le_mul_of_nonneg_left (half_bound ht hu) hs.le
      rw [← mul_assoc, mul_comm (side N) (angle N),hh,mul_comm pi] at hz
      exact hz

theorem tau_strict (hn : 3 ≤ N) : tau N < coeff N ^ 2 * (angle N ^ 2/12) := by
  have hs : sin (angle N)^2 < angle N ^ 2 :=
    pow_lt_pow_left₀ (Real.sin_lt (angle_pos N)) (sine_pos hn).le (by decide)
  have hb : (36:ℝ) ≤ coeff N ^ 2 := by nlinarith [coeff_large hn]
  unfold tau
  linarith only [hs,mul_le_mul_of_nonneg_right hb (sq_nonneg (angle N))]

theorem strict_amount (hn : 3 ≤ N) :
    cLimit ^ 3 < amount N (width N) / size N := by
  rw [amount_eq,lt_div_iff₀ (by have := coeff_large hn; have := tau_nonneg N; positivity)]
  have hw : 0 ≤ sideRatio N :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (half_pos (side_pos _)).le
  have hz := mul_nonneg (tau_nonneg N) (mul_nonneg (sq_nonneg (coreRatio N)) hw)
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right hz)
  have hc := cLimit_pos
  have hcube := pow_le_pow_left₀ (by positivity) (ratio_sharp hn) 3
  rw [mul_pow] at hcube
  have ht : 1 + angle N ^ 2 / 12 ≤ (1 + angle N ^ 2 / 36) ^ 3 := by
    have hh := sq_nonneg (angle N)
    linarith [sq_nonneg (angle N ^ 2), pow_nonneg hh 3]
  have h₁ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ht (pow_pos hc 3).le).trans hcube) (sq_nonneg (coeff N))
  have h₂ := mul_lt_mul_of_pos_left (tau_strict hn) (pow_pos hc 3)
  linarith only [h₁,h₂]

theorem optimal_fraction (q : ℝ) (t : ℕ → ℝ) (r : ℝ) :
    (∀ N, 3 ≤ N → r ≤ ∑ x ∈ physCoreBox N, diracDensity (shifted N q (t N) x)) ↔
      r ≤ (1/2 + 1/pi)^3 := by
  constructor
  · intro h
    apply ge_of_tendsto (concentration_limit q t)
    filter_upwards [Filter.eventually_ge_atTop 3] with N hn using h N hn
  · intro h N hn
    simp only [shift_density,field_core hn]
    exact h.trans (strict_amount hn).le

end SeedCore.L6_StandingModes.Standing
end

/-! ## Rozbieżność obserwabli chiralnej w zanikającym czasie fizycznym
Suma różnic norm prawych i lewych składowych jest niezmiennicza względem
dowolnych lokalnych faz U(1). Ta obserwabla traci równociągłość już w t = 0. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)


open Filter (Tendsto atTop)

def imbalance (z : DiracSpinor) := normSq z.2 - normSq z.1
def polarization {N : ℕ} (u : DiracField (uniformDims N)) := ∑ x, imbalance (u x)
def imbalanceShape (N : ℕ) (p : Y) :=
  coeff N ^ 2 * f p ^ 2 - sin (angle N) ^ 2 * (g 0 p ^ 2 + g 1 p ^ 2 + g 2 p ^ 2)

theorem imbalance_common (z : DiracSpinor) (φ : ℝ) :
    imbalance (rot φ • z) = imbalance z := by
  simp only [imbalance,Prod.smul_fst,Prod.smul_snd,normSq_rot_smul]

theorem polarization_gauge {N : ℕ} (q : ℝ) (φ : X N → ℝ) (ψ : DiracField (uniformDims N)) :
    polarization (gaugeSpinor q φ ψ) = polarization ψ := by
  simp only [polarization,gaugeSpinor,fourierPhase_eq,imbalance,normSq_rot_smul]

set_option maxHeartbeats 1500000 in
theorem imbalance_blend (N : ℕ) (c d : ℂ) (p : Y) :
    imbalance (blend N c d p) = (4 * (c * star d).re) * imbalanceShape N p := by
  have he (z : SeedPair) : normSq z = (pairInner z z).re := by
    rw [pairInner_self,Complex.ofReal_re]
  rw [imbalance,he,he]
  norm_num [pairInner,blend,high,low,packet,lane,baseP,kinP,imbalanceShape,
    Complex.star_def,-Complex.ofReal_sin,sq,Complex.mul_re,Complex.mul_im]
  ring

variable {N : ℕ}

theorem shape_sum (hn : 3 ≤ N) :
    ∑ x, imbalanceShape N (chart N x) = (coeff N ^ 2 - tau N) * (side N / 2) ^ 3 := by
  rw [← box_full N]
  unfold imbalanceShape
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    box_f le_rfl,box_g le_rfl,total_C hn,total_S hn,tau]
  ring

theorem polarization_eq (hn : 3 ≤ N) (q t : ℝ) :
    polarization (shifted N q t) =
      4 * (plus N t * star (minus N t)).re * ((coeff N ^ 2 - tau N) * (side N / 2) ^ 3) := by
  rw [shifted,polarization_gauge,polarization]
  simp only [field,states,wave,factor,imbalance_common,imbalance_blend,
    ← Finset.mul_sum,shape_sum hn]

def contrast (N : ℕ) :=
  4 * (Real.sqrt (weightP N) * Real.sqrt (weightM N)) *
    ((coeff N ^ 2 - tau N) * (side N / 2) ^ 3)

def tick (N : ℕ) := (pi / 2) / omega N
def obs (N : ℕ) (q t : ℝ) := polarization (shifted N q (t / meshH N))

theorem obs_zero (hn : 3 ≤ N) (q : ℝ) : obs N q 0 = contrast N := by
  simp [obs,polarization_eq hn,plus,minus,harmonic,rot,contrast]

theorem obs_later (hn : 3 ≤ N) (q : ℝ) : obs N q (meshH N * tick N) = -contrast N := by
  have hh : omega N * tick N = pi / 2 := by
    rw [tick,mul_div_cancel₀ _ (speed_pos hn).ne']
  rw [obs,mul_div_cancel_left₀ _ (hpos N).ne',polarization_eq hn,plus,minus,harmonic,harmonic,
    neg_mul,hh]
  simp [rot,contrast]

theorem contrast_eq (hn : 3 ≤ N) :
    contrast N = Real.sqrt (1 - (meshH N / omega N)^2) *
      ((coeff N ^ 2 - tau N) / (coeff N ^ 2 + tau N)) := by
  have hw := (size_pos hn).ne'
  have hu : 0 < coeff N ^ 2 + tau N :=
    add_pos_of_pos_of_nonneg (pow_pos (by linarith [coeff_large hn]) 2) (tau_nonneg N)
  have he : Real.sqrt (1 - (meshH N / omega N)^2) =
      2 * size N * (Real.sqrt (weightP N) * Real.sqrt (weightM N)) := by
    have hh := size_pos hn
    rw [Real.sqrt_eq_iff_eq_sq (by
      have hh₁ : 0 < meshH N / omega N := div_pos (hpos _) (speed_pos hn)
      have hh₂ : meshH N / omega N ≤ 1 := (div_le_one (speed_pos hn)).mpr
        (by linarith [omega_large hn,scale_le_one N])
      nlinarith) (by positivity)]
    rw [mul_pow,mul_pow (Real.sqrt _),Real.sq_sqrt (weightP_pos hn).le,
      Real.sq_sqrt (weightM_pos hn).le,weightP,weightM]
    field_simp
    ring
  rw [he,contrast,size]
  have hz := hu.ne'
  field_simp
  ring

theorem contrast_limit : Tendsto contrast atTop (𝓝 1) := by
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).sub
    ((limit_h.div limit_omega (by norm_num)).pow 2)).sqrt
  have he := hh.mul (((limit_coeff.pow 2).sub limit_tau).div ((limit_coeff.pow 2).add limit_tau)
    (by norm_num))
  norm_num at he
  apply he.congr'
  filter_upwards [Filter.eventually_ge_atTop 3] with N hn
  exact (contrast_eq hn).symm

theorem tick_limit : Tendsto (fun N => meshH N * tick N) atTop (𝓝 0) := by
  simpa only [zero_mul] using! limit_h.mul
    ((tendsto_const_nhds (x := pi/2)).div limit_omega (by norm_num))

theorem opposite_limits (q : ℝ) :
    Tendsto (fun N => obs N q 0) atTop (𝓝 1) ∧
    Tendsto (fun N => obs N q (meshH N * tick N)) atTop (𝓝 (-1)) := by
  constructor
  · apply contrast_limit.congr'
    filter_upwards [Filter.eventually_ge_atTop 3] with N hn using (obs_zero hn q).symm
  · apply contrast_limit.neg.congr'
    filter_upwards [Filter.eventually_ge_atTop 3] with N hn using (obs_later hn q).symm

theorem no_continuous_limit_at_zero (q : ℝ) :
    ¬ ∃ c : ℝ, ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) →
      Tendsto (fun N => obs N q (t N)) atTop (𝓝 c) := by
  rintro ⟨c,h⟩
  have hp := tendsto_nhds_unique ((opposite_limits q).1) (h _ tendsto_const_nhds)
  have hm := tendsto_nhds_unique ((opposite_limits q).2) (h _ tick_limit)
  linarith

end SeedCore.L6_StandingModes.Standing
end

namespace SeedCore.L6_StandingModes

/-! ## Audyt zależności -/

#print axioms Standing.side
#print axioms Standing.width
#print axioms Standing.center
#print axioms Standing.angle
#print axioms Standing.arg
#print axioms Standing.chart
#print axioms Standing.slide
#print axioms Standing.Aflat
#print axioms Standing.side_pos
#print axioms Standing.angle_side
#print axioms Standing.angle_pos
#print axioms Standing.angle_le
#print axioms Standing.sine_pos
#print axioms Standing.cosine_nonneg
#print axioms Standing.slide_add
#print axioms Standing.slide_zero
#print axioms Standing.slide_sum
#print axioms Standing.Anti
#print axioms Standing.chart_next
#print axioms Standing.factor
#print axioms Standing.UnitSign
#print axioms Standing.factor_norm
#print axioms Standing.factor_slide
#print axioms Standing.rot_sign_pi
#print axioms Standing.factor_pi
#print axioms Standing.wave
#print axioms Standing.Anti.slide_pair
#print axioms Standing.Anti.next
#print axioms Standing.Anti.prev
#print axioms Standing.Anti.forward
#print axioms Standing.Anti.backward
#print axioms Standing.f
#print axioms Standing.g
#print axioms Standing.g0
#print axioms Standing.g1
#print axioms Standing.g2
#print axioms Standing.baseP
#print axioms Standing.kinP
#print axioms Standing.EvenMode
#print axioms Standing.kin
#print axioms Standing.base_anti
#print axioms Standing.kin_anti
#print axioms Standing.base_even
#print axioms Standing.kin_even
#print axioms Standing.base_kin
#print axioms Standing.kin_kin
#print axioms Standing.Anti.lin
#print axioms Standing.EvenMode.lin
#print axioms Standing.kin_lin
#print axioms Standing.C
#print axioms Standing.S
#print axioms Standing.squareC
#print axioms Standing.crossCS
#print axioms Standing.cut
#print axioms Standing.cut_left
#print axioms Standing.cut_right
#print axioms Standing.squareC_sum
#print axioms Standing.crossCS_sum
#print axioms Standing.cut_all
#print axioms Standing.cut_core
#print axioms Standing.total_C
#print axioms Standing.total_cross
#print axioms Standing.core_cross
#print axioms Standing.core_square
#print axioms Standing.width_cases
#print axioms Standing.core_sine_bound
#print axioms Standing.core_fraction
#print axioms Standing.axisBox
#print axioms Standing.box
#print axioms Standing.box_full
#print axioms Standing.box_core
#print axioms Standing.width_le
#print axioms Standing.axis_sum
#print axioms Standing.box_sum
#print axioms Standing.squareS
#print axioms Standing.square_sc
#print axioms Standing.total_S
#print axioms Standing.box_f
#print axioms Standing.box_g
#print axioms Standing.box_fg
#print axioms Standing.mass
#print axioms Standing.tau
#print axioms Standing.omega
#print axioms Standing.coeff
#print axioms Standing.tau_nonneg
#print axioms Standing.tau_le
#print axioms Standing.omega_sq
#print axioms Standing.omega_ge
#print axioms Standing.mass_large
#print axioms Standing.omega_large
#print axioms Standing.coeff_large
#print axioms Standing.dispersion
#print axioms Standing.wave_kin
#print axioms Standing.wave_mass
#print axioms Standing.lane
#print axioms Standing.packet
#print axioms Standing.lane_anti
#print axioms Standing.packet_anti
#print axioms Standing.lane_even
#print axioms Standing.lane_kin
#print axioms Standing.packet_eigen
#print axioms Standing.high
#print axioms Standing.low
#print axioms Standing.high_eigen
#print axioms Standing.low_eigen
#print axioms Standing.density
#print axioms Standing.size
#print axioms Standing.amount
#print axioms Standing.mixing
#print axioms Standing.high_sq
#print axioms Standing.low_sq
#print axioms Standing.high_low
#print axioms Standing.low_high
#print axioms Standing.size_pos
#print axioms Standing.box_amount
#print axioms Standing.total_amount
#print axioms Standing.amount_floor
#print axioms Standing.half_amount
#print axioms Standing.blend
#print axioms Standing.states
#print axioms Standing.blend_anti
#print axioms Standing.states_split
#print axioms Standing.pair_common
#print axioms Standing.wave_inner
#print axioms Standing.inner_blend
#print axioms Standing.states_inner
#print axioms Standing.norm_star
#print axioms Standing.box_norm
#print axioms Standing.states_norm
#print axioms Standing.core_norm
#print axioms Standing.states_H
#print axioms Standing.states_energy
#print axioms Standing.states_square
#print axioms Standing.linkForm
#print axioms Standing.linkForm_common
#print axioms Standing.wave_current
#print axioms Standing.wave_density
#print axioms Standing.wave_neutral
#print axioms Standing.wave_source_zero
#print axioms Standing.flux_zero
#print axioms Standing.magnetic_zero
#print axioms Standing.electromagnetic_zero
#print axioms Standing.no_current
#print axioms Standing.empty_gauss
#print axioms Standing.harmonic
#print axioms Standing.weightP
#print axioms Standing.weightM
#print axioms Standing.plus
#print axioms Standing.minus
#print axioms Standing.field
#print axioms Standing.orbit
#print axioms Standing.scale_le_one
#print axioms Standing.speed_pos
#print axioms Standing.weightP_pos
#print axioms Standing.weightM_pos
#print axioms Standing.harmonic_norm
#print axioms Standing.plus_norm
#print axioms Standing.minus_norm
#print axioms Standing.unit_weight
#print axioms Standing.net_weight
#print axioms Standing.field_norm
#print axioms Standing.field_core
#print axioms Standing.field_bound
#print axioms Standing.field_energy
#print axioms Standing.field_square
#print axioms Standing.harmonic_deriv
#print axioms Standing.field_deriv
#print axioms Standing.orbit_deriv
#print axioms Standing.orbit_solves
#print axioms Standing.scaledEnergy
#print axioms Standing.moment2
#print axioms Standing.orbit_energy
#print axioms Standing.orbit_moment
#print axioms Standing.large_moment
#print axioms Standing.moment_diverges
#print axioms Standing.core_strict
#print axioms Standing.gate
#print axioms Standing.literal_gate
#print axioms Standing.turn
#print axioms Standing.gauge
#print axioms Standing.smallA
#print axioms Standing.movedA
#print axioms Standing.shifted
#print axioms Standing.shiftedOrbit
#print axioms Standing.small_A_bound
#print axioms Standing.small_A_even
#print axioms Standing.winding
#print axioms Standing.shift_phases
#print axioms Standing.shift_H
#print axioms Standing.shift_current
#print axioms Standing.shift_flat
#print axioms Standing.shift_magnetic
#print axioms Standing.shift_source
#print axioms Standing.gauge_density
#print axioms Standing.shift_density
#print axioms Standing.shift_moment
#print axioms Standing.shift_energy
#print axioms Standing.shift_solves
#print axioms Standing.shift_free
#print axioms Standing.shift_total
#print axioms Standing.shift_unit
#print axioms Standing.shift_box
#print axioms Standing.shift_gauss
#print axioms Standing.reducedGate
#print axioms Standing.widthRatio
#print axioms Standing.coreRatio
#print axioms Standing.sideRatio
#print axioms Standing.cLimit
#print axioms Standing.limit_h
#print axioms Standing.limit_angle
#print axioms Standing.limit_width
#print axioms Standing.core_ratio_eq
#print axioms Standing.limit_core_ratio
#print axioms Standing.side_ratio_eq
#print axioms Standing.limit_side_ratio
#print axioms Standing.limit_mass
#print axioms Standing.limit_tau
#print axioms Standing.limit_omega
#print axioms Standing.limit_coeff
#print axioms Standing.amount_eq
#print axioms Standing.amount_limit
#print axioms Standing.concentration_limit
#print axioms Standing.scaled_moment_limit
#print axioms Standing.sin_half
#print axioms Standing.cos_half
#print axioms Standing.half_bound
#print axioms Standing.sharp_sine
#print axioms Standing.cLimit_pos
#print axioms Standing.cLimit_pi
#print axioms Standing.ratio_sharp
#print axioms Standing.tau_strict
#print axioms Standing.strict_amount
#print axioms Standing.optimal_fraction
#print axioms Standing.imbalance
#print axioms Standing.polarization
#print axioms Standing.imbalanceShape
#print axioms Standing.imbalance_common
#print axioms Standing.polarization_gauge
#print axioms Standing.imbalance_blend
#print axioms Standing.shape_sum
#print axioms Standing.polarization_eq
#print axioms Standing.contrast
#print axioms Standing.tick
#print axioms Standing.obs
#print axioms Standing.obs_zero
#print axioms Standing.obs_later
#print axioms Standing.contrast_eq
#print axioms Standing.contrast_limit
#print axioms Standing.tick_limit
#print axioms Standing.opposite_limits
#print axioms Standing.no_continuous_limit_at_zero

end SeedCore.L6_StandingModes
