import SeedCore.L5_TransverseMaxwellAndOpticsImpact

/-! # B8.1. Rzeczywiste wielomiany trygonometryczne na torusie jednostkowym

Indeks siatki N daje N + 1 węzłów na oś, zgodnie z konwencją SEED.
Kontinuum opisujemy przez funkcje na ℝ³ okresowe w każdej zmiennej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell
open SeedCore.L0_Seed
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add rot_zero)
open SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge (rot_eq_exp)
open SeedCore.L4_DiracWilsonConservation (hasDerivAt_rot)
open Filter Topology

abbrev Wave := Fin 3 → ℤ
abbrev Coord := Fin 3 → ℝ
abbrev Grid (N : ℕ) := Sites (cube (N + 1))

def spacing (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)
def node (N : ℕ) (x : Grid N) : Coord := fun a => ((x a).val : ℝ) * spacing N

theorem spacing_pos (N : ℕ) : 0 < spacing N := by unfold spacing; positivity

theorem spacing_limit : Tendsto spacing atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def momentum (k : Wave) (a : Fin 3) : ℝ := 2 * Real.pi * (k a : ℝ)
def eigen (k : Wave) : ℝ := radiusSq (momentum k)
def phase (k : Wave) (y : Coord) : ℂ := rot (∑ a, momentum k a * y a)
def tone (k : Wave) (c : ℂ) (y : Coord) : ℝ := (c * phase k y).re

theorem eigen_pos {k : Wave} (hk : k ≠ 0) : 0 < eigen k := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hk
  have hp : momentum k a ≠ 0 := by
    change k a ≠ 0 at ha
    unfold momentum
    exact mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr ha)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ _, sq_pos_of_ne_zero hp⟩

theorem eigen_zero : eigen 0 = 0 := by simp [eigen, radiusSq, momentum]

theorem waveNum_eq (N : ℕ) (k : Wave) (a : Fin 3) :
    waveNum (n := cube (N + 1)) k a = spacing N * momentum k a := by
  simp only [waveNum, cube, spacing, momentum, Nat.cast_add, Nat.cast_one]
  ring

theorem phase_exp (k : Wave) (y : Coord) :
    phase k y = Complex.exp (((∑ a, momentum k a * y a : ℝ) : ℂ) * Complex.I) :=
  rot_eq_exp _

theorem phase_norm (k : Wave) (y : Coord) : ‖phase k y‖ = 1 := by
  unfold phase
  generalize (∑ a, momentum k a * y a) = s
  nlinarith [rot_norm_sq_eq_one s, norm_nonneg (rot s)]

theorem tone_bound (k : Wave) (c : ℂ) (y : Coord) : |tone k c y| ≤ ‖c‖ := by
  refine (Complex.abs_re_le_norm (c * phase k y)).trans ?_
  rw [norm_mul, phase_norm, mul_one]

theorem tone_const (c : ℂ) (y : Coord) : tone 0 c y = c.re := by
  simp [tone, phase, momentum, rot_zero]

theorem tone_origin (k : Wave) (c : ℂ) : tone k c 0 = c.re := by
  simp [tone, phase, rot_zero]

theorem phase_node (N : ℕ) (k : Wave) (x : Grid N) :
    phase k (node N x) = planeWave k x := by
  have h (a : Fin 3) : rot (momentum k a * node N x a) = modePhase k a x := by
    have e : ZMod.finEquiv (cube (N + 1) a) (x a) =
        ((x a).val : ZMod (cube (N + 1) a)) :=
      (ZMod.natCast_zmod_val (ZMod.finEquiv (cube (N + 1) a) (x a))).symm
    rw [modePhase, e, ← Int.cast_natCast, ← Int.cast_mul, SeedAlternatives.sampled_rotation]
    apply congrArg rot
    simp only [node, spacing, momentum, cube, Int.cast_mul, Int.cast_natCast, Nat.cast_add,
      Nat.cast_one]
    ring
  simp only [phase, planeWave, Fin.sum_univ_three, Fin.prod_univ_three, rot_add, h]

theorem phase_update (k : Wave) (y : Coord) (a : Fin 3) (s : ℝ) :
    phase k (Function.update y a s) = rot (momentum k a * (s - y a)) * phase k y := by
  unfold phase
  rw [← rot_add]
  apply congrArg rot
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), Function.update_self,
    ← Finset.sum_erase_add _ (fun b => momentum k b * y b) (Finset.mem_univ a)]
  have he : (∑ b ∈ Finset.univ.erase a, momentum k b * Function.update y a s b) =
      ∑ b ∈ Finset.univ.erase a, momentum k b * y b :=
    Finset.sum_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
  rw [he]
  ring

theorem momentum_period (k : Wave) (a : Fin 3) : rot (momentum k a) = 1 := by
  rw [rot_eq_exp, momentum]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I (k a) using 2
  ring

theorem phase_period (k : Wave) (y : Coord) (a : Fin 3) :
    phase k (Function.update y a (y a + 1)) = phase k y := by
  rw [phase_update, add_sub_cancel_left, mul_one, momentum_period, one_mul]

theorem phase_deriv (k : Wave) (y : Coord) (a : Fin 3) :
    HasDerivAt (fun s => phase k (Function.update y a s))
      (Complex.I * (momentum k a : ℂ) * phase k y) (y a) := by
  simp_rw [phase_update]
  have h := (hasDerivAt_rot (momentum k a * (y a - y a))).scomp (y a)
    (((hasDerivAt_id' (y a)).sub_const (y a)).const_mul (momentum k a))
  refine (h.mul_const _).congr_deriv ?_
  simp only [sub_self, mul_zero, rot_zero, Complex.real_smul, mul_one]
  ring

def diffAmp (k : Wave) (a : Fin 3) (c : ℂ) : ℂ := c * (Complex.I * (momentum k a : ℂ))

theorem tone_deriv (k : Wave) (c : ℂ) (y : Coord) (a : Fin 3) :
    HasDerivAt (fun s => tone k c (Function.update y a s))
      (tone k (diffAmp k a c) y) (y a) := by
  have he : HasDerivAt (fun s => c * phase k (Function.update y a s))
      (diffAmp k a c * phase k y) (y a) := by
    rw [diffAmp, mul_assoc]
    exact (phase_deriv k y a).const_mul _
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ he

theorem tone_second (k : Wave) (a : Fin 3) (c : ℂ) (y : Coord) :
    tone k (diffAmp k a (diffAmp k a c)) y = -(momentum k a) ^ 2 * tone k c y := by
  have he : diffAmp k a (diffAmp k a c) * phase k y =
      (((-(momentum k a) ^ 2 : ℝ)) : ℂ) * (c * phase k y) := by
    unfold diffAmp
    push_cast
    linear_combination c * (momentum k a : ℂ) ^ 2 * phase k y * Complex.I_sq
  rw [tone, he, Complex.re_ofReal_mul, tone]

/-- Klasyczna pochodna cząstkowa zdefiniowana przez faktyczną pochodną w ℝ. -/
def dAxis (a : Fin 3) (u : Coord → ℝ) (y : Coord) : ℝ :=
  deriv (fun s => u (Function.update y a s)) (y a)

/-- Znak zgodny z operatorem `lap` w SEED. -/
def minusDelta (u : Coord → ℝ) (y : Coord) : ℝ := -(∑ a, dAxis a (dAxis a u) y)

variable {ι : Type} [Fintype ι]

/-- Dowolne widmo skończone. Dozwolone są powtórzenia i mody zerowe. -/
def packet (k : ι → Wave) (c : ι → ℂ) (w : Wave → ℝ) (y : Coord) : ℝ :=
  ∑ i, w (k i) * tone (k i) (c i) y

def source (k : ι → Wave) (c : ι → ℂ) : Coord → ℝ := packet k c (fun _ => 1)
def inverse (k : ι → Wave) (c : ι → ℂ) : Coord → ℝ := packet k c (fun j => (eigen j)⁻¹)

def zeroPart (k : ι → Wave) (c : ι → ℂ) : ℝ :=
  ∑ i, if k i = 0 then (c i).re else 0

theorem packet_period (k : ι → Wave) (c : ι → ℂ) (w : Wave → ℝ) (y : Coord) (a : Fin 3) :
    packet k c w (Function.update y a (y a + 1)) = packet k c w y := by
  simp only [packet, tone, phase_period]

theorem packet_dAxis (k : ι → Wave) (c : ι → ℂ) (w : Wave → ℝ) (a : Fin 3) :
    dAxis a (packet k c w) = packet k (fun i => diffAmp (k i) a (c i)) w := by
  funext y
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (tone_deriv (k i) (c i) y a).const_mul (w (k i))).deriv

theorem packet_lap (k : ι → Wave) (c : ι → ℂ) (w : Wave → ℝ) (y : Coord) :
    minusDelta (packet k c w) y = packet k c (fun j => eigen j * w j) y := by
  simp only [minusDelta, packet_dAxis, packet, tone_second]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eigen, radiusSq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Równanie Poissona z usuniętą stałą, obliczone przez dwie pochodne. -/
theorem inverse_pde (k : ι → Wave) (c : ι → ℂ) (y : Coord) :
    minusDelta (inverse k c) y = source k c y - zeroPart k c := by
  rw [inverse, packet_lap, source, packet, packet, zeroPart, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : k i = 0
  · simp [hi, eigen_zero, tone_const]
  · simp [hi, mul_inv_cancel₀ (eigen_pos hi).ne']

end SeedCore.V5.B8Green

end
