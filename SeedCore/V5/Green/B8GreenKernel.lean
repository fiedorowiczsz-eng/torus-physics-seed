import SeedCore.V5.Green.B8GreenFourier
import SeedCore.V5.Green.B8GreenTorus

/-! # B8.1. Jądro, tło neutralizujące i dwie konwencje splotu -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_CoulombAndGreen
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Usunięcie średniej przed wywołaniem częściowej odwrotności z L5. -/
def centre (f : ScalarField n) : ScalarField n :=
  fun x => f x - (∑ y, f y) / (Fintype.card (Sites n) : ℝ)

theorem centre_neutral (f : ScalarField n) : ∑ x, centre f x = 0 := by
  have hc : (Fintype.card (Sites n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [show (∑ x, centre f x) = ∑ x, (f x - (∑ y, f y) / (Fintype.card (Sites n) : ℝ))
      from rfl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hc, sub_self]

omit [∀ a, NeZero (n a)] in
theorem centre_eq (f : ScalarField n) (hf : ∑ x, f x = 0) : centre f = f := by
  funext x
  simp [centre, hf]

/-- Współczynniki poza zerem nie widzą stałego tła. -/
theorem centre_coefficient (m : Mode n) (hm : m ≠ 0) (f : ScalarField n) :
    coefficient m (centre f) = coefficient m f := by
  have he : lap (centre f) = lap f := by
    funext x
    unfold lap divergence diff electro centre
    exact Finset.sum_congr rfl fun _ _ => by ring
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (symbolSq_pos m hm).ne')
  rw [← coefficient_lap, ← coefficient_lap, he]

/-- Jednostka masy w węźle y, do sumowania miarą liczącą. -/
def point (y : Sites n) : ScalarField n := fun x => if x = y then 1 else 0

omit [∀ a, NeZero (n a)] in
theorem point_mass (y : Sites n) : ∑ x, point y x = 1 := by simp [point]

theorem point_obstruction (y : Sites n) :
    lapGreen (point y) = 0 ∧ ¬ ∃ p : ScalarField n, lap p = point y := by
  have h : ∑ x, point y x ≠ 0 := by rw [point_mass]; exact one_ne_zero
  refine ⟨green_off_domain _ h, ?_⟩
  rintro ⟨p, hp⟩
  exact h (hp ▸ lap_sum_zero p)

theorem point_coefficient (y : Sites n) (m : Mode n) :
    coefficient m (point y) = star (planeWave (index m) y) := by
  unfold coefficient
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · simp [point]
  · intro z _ h
    simp [point, h]

/-- Charakter w różnicy węzłów, z odejmowaniem modulo okres. -/
theorem planeWave_sub (k : Fin 3 → ℤ) (x y : Sites n) :
    planeWave k (x - y) = planeWave k x * star (planeWave k y) := by
  rw [planeWave, planeWave, planeWave, Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [modePhase, modePhase, modePhase, Pi.sub_apply, map_sub, mul_sub, sub_eq_add_neg,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

/-- Potencjał jednostki z jednorodnym ładunkiem kompensującym. -/
def kernel (z : Sites n) : ℂ :=
  (Fintype.card (Sites n) : ℂ)⁻¹ *
    ∑ m ∈ Finset.univ.erase (0 : Mode n), planeWave (index m) z / (symbolSq m : ℂ)

theorem lapGreen_point (x y : Sites n) :
    (lapGreen (centre (point y)) x : ℂ) = kernel (x - y) := by
  rw [lapGreen_fourier _ (centre_neutral _) x, kernel]
  refine congrArg (fun z : ℂ => (Fintype.card (Sites n) : ℂ)⁻¹ * z) ?_
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [centre_coefficient m (Finset.mem_erase.mp hm).1, point_coefficient, planeWave_sub]
  ring

theorem kernel_real (x : Sites n) :
    kernel x = (lapGreen (centre (point (0 : Sites n))) x : ℂ) := by
  rw [lapGreen_point, sub_zero]

theorem kernel_neutral (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] :
    ∑ x : Sites n, kernel x = 0 := by
  simp_rw [kernel_real]
  rw [← Complex.ofReal_sum, sum_lapGreen, Complex.ofReal_zero]

/-- Równanie dla impulsu w jednostkach kratowych. -/
theorem kernel_lap (x y : Sites n) :
    lap (fun z => (kernel (z - y)).re) x =
      (if x = y then 1 else 0) - (Fintype.card (Sites n) : ℝ)⁻¹ := by
  have h : (fun z => (kernel (z - y)).re) = lapGreen (centre (point y)) := by
    funext z
    rw [← lapGreen_point, Complex.ofReal_re]
  rw [h, lap_lapGreen (centre_neutral _), centre, point_mass, one_div, point]

/-- Splot z jądrem zwraca odwrotność po usunięciu średniej także dla
danych nieneutralnych. -/
theorem lapGreen_centre_convolution (f : ScalarField n) (x : Sites n) :
    (lapGreen (centre f) x : ℂ) = ∑ y, (f y : ℂ) * kernel (x - y) := by
  rw [lapGreen_fourier _ (centre_neutral _) x]
  simp only [kernel, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.erase (0 : Mode n))]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [centre_coefficient m (Finset.mem_erase.mp hm).1, coefficient, Finset.sum_div,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [planeWave_sub]
  ring

theorem lapGreen_convolution (f : ScalarField n) (hf : ∑ x, f x = 0) (x : Sites n) :
    (lapGreen f x : ℂ) = ∑ y, (f y : ℂ) * kernel (x - y) := by
  simpa only [centre_eq f hf] using lapGreen_centre_convolution f x

/-- Dla splotu z miarą h³ przypadającą na węzeł jądro należy podzielić
przez h po uwzględnieniu skali h² odwrotności. -/
def densityKernel (h : ℝ) (z : Sites n) : ℝ := (kernel z).re / h

theorem scaledGreen_density {h : ℝ} (hh : 0 < h) (f : ScalarField n)
    (hf : ∑ x, f x = 0) (x : Sites n) :
    scaledGreen h f x = h ^ 3 * ∑ y, f y * densityKernel h (x - y) := by
  have hc := congrArg Complex.re (lapGreen_convolution f hf x)
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hc
  rw [scaledGreen, hc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold densityKernel
  field_simp

end SeedCore.V5.B8Green

end

/-! # B8.1. Wykładnik zespolony i normalizacja źródła punktowego -/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_CoulombAndGreen
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell
open SeedCore.L0_Seed
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge (rot_eq_exp)
open SeedCore.L5_DiracMaxwellPhysics
open Filter Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Kąt iloczynu charakterów w rzeczywistych współrzędnych. -/
def latticeAngle (m : Mode n) (x : Sites n) : ℝ :=
  ∑ a, 2 * Real.pi * ((m a).val : ℝ) * ((x a).val : ℝ) / (n a : ℝ)

private theorem finEquiv_val (N : ℕ) [NeZero N] (x : Fin N) :
    ZMod.finEquiv N x = (x.val : ZMod N) := by
  cases N with
  | zero => exact Fin.elim0 x
  | succ N => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (N + 1) x)).symm

theorem character_exp (m : Mode n) (x : Sites n) :
    planeWave (index m) x = Complex.exp ((latticeAngle m x : ℂ) * Complex.I) := by
  have he (a : Fin 3) : modePhase (index m) a x =
      rot (2 * Real.pi * ((m a).val : ℝ) * ((x a).val : ℝ) / (n a : ℝ)) := by
    have e : ZMod.finEquiv (n a) (x a) = ((x a).val : ZMod (n a)) :=
      finEquiv_val _ _
    rw [modePhase, e, ← Int.cast_natCast, ← Int.cast_mul, SeedAlternatives.sampled_rotation]
    apply congrArg rot
    simp only [index, Int.cast_mul, Int.cast_natCast]
    ring
  rw [← rot_eq_exp]
  simp only [planeWave, latticeAngle, Fin.sum_univ_three, Fin.prod_univ_three, rot_add, he]

theorem scaledSymbol_sin (h : ℝ) (m : Mode n) :
    scaledSymbol h m = 4 / h ^ 2 *
      ∑ a, Real.sin (Real.pi * ((m a).val : ℝ) / (n a : ℝ)) ^ 2 := by
  have he := symbolSq_modeOf (n := n) (index m)
  rw [modeOf_index] at he
  rw [scaledSymbol, he, waveDispersionSq3D, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hw : waveNum (n := n) (index m) a / 2 =
      Real.pi * ((m a).val : ℝ) / (n a : ℝ) := by
    simp only [waveNum, index, Int.cast_natCast]
    ring
  rw [hw]
  ring

/-- Jawne jądro dla delty Kroneckera z tłem kompensującym.
Odejmowanie węzłów jest okresowe w każdym kierunku. -/
theorem scaled_point_fourier (N : ℕ) [NeZero N] (h : ℝ) (x y : Sites (cube N)) :
    (scaledGreen h (centre (point y)) x : ℂ) =
      ((N : ℂ) ^ 3)⁻¹ * ∑ m ∈ Finset.univ.erase (0 : Mode (cube N)),
        Complex.exp ((latticeAngle m (x - y) : ℂ) * Complex.I) /
          ((4 / h ^ 2 * ∑ a, Real.sin (Real.pi * ((m a).val : ℝ) / N) ^ 2 : ℝ) : ℂ) := by
  rw [scaledGreen_fourier_cube _ _ _ (centre_neutral _)]
  refine congrArg (fun z : ℂ => ((N : ℂ) ^ 3)⁻¹ * z) ?_
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [centre_coefficient m (Finset.mem_erase.mp hm).1, point_coefficient, ← character_exp,
    planeWave_sub, scaledSymbol_sin]
  unfold cube
  ring

/-- Dla splotu z miarą h³ delta ma wysokość h⁻³. -/
theorem density_lap (h : ℝ) (x y : Sites n) :
    lap (fun z => densityKernel h (z - y)) x / h ^ 2 =
      ((if x = y then 1 else 0) - (Fintype.card (Sites n) : ℝ)⁻¹) / h ^ 3 := by
  have he : lap (fun z => densityKernel h (z - y)) x =
      lap (fun z => (kernel (z - y)).re) x / h := by
    unfold lap divergence diff electro densityKernel
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he, kernel_lap, ← div_mul_eq_div_div, show h * h ^ 2 = h ^ 3 by ring]

theorem cube_spacing_volume (N : ℕ) :
    (Fintype.card (Grid N) : ℝ) * spacing N ^ 3 = 1 := by
  rw [card_cube, spacing, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  field_simp

theorem density_lap_unit (N : ℕ) (x y : Grid N) :
    lap (fun z => densityKernel (spacing N) (z - y)) x / spacing N ^ 2 =
      (if x = y then 1 else 0) / spacing N ^ 3 - 1 := by
  have he : (Fintype.card (Grid N) : ℝ)⁻¹ = spacing N ^ 3 :=
    inv_eq_of_mul_eq_one_right (cube_spacing_volume N)
  rw [density_lap, he, sub_div, div_self (pow_ne_zero _ (spacing_pos N).ne')]

/-- Diagonalna wartość jądra w jednostkach kratowych. -/
theorem kernel_origin (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] :
    (kernel (0 : Sites n)).re =
      (Fintype.card (Sites n) : ℝ)⁻¹ *
        ∑ m ∈ Finset.univ.erase (0 : Mode n), (symbolSq m)⁻¹ := by
  have he : kernel (0 : Sites n) =
      (((Fintype.card (Sites n) : ℝ)⁻¹ *
        ∑ m ∈ Finset.univ.erase (0 : Mode n), (symbolSq m)⁻¹ : ℝ) : ℂ) := by
    simp [kernel, planeWave, modePhase]
  rw [he, Complex.ofReal_re]

theorem symbol_le_twelve (m : Mode n) : symbolSq m ≤ 12 := by
  have he := symbolSq_modeOf (n := n) (index m)
  rw [modeOf_index] at he
  rw [he, waveDispersionSq3D]
  calc
    _ ≤ ∑ _ : Fin 3, (4 : ℝ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      nlinarith [Real.sin_sq_add_cos_sq (waveNum (n := n) (index m) a / 2),
        sq_nonneg (Real.cos (waveNum (n := n) (index m) a / 2))]
    _ = _ := by norm_num

theorem kernel_origin_lower (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] :
    (1 - (Fintype.card (Sites n) : ℝ)⁻¹) / 12 ≤ (kernel (0 : Sites n)).re := by
  have hn : 1 ≤ Fintype.card (Sites n) := Fintype.card_pos
  have hc : (Fintype.card (Sites n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard : (Finset.univ.erase (0 : Mode n)).card = Fintype.card (Sites n) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_modes]
  rw [kernel_origin]
  calc
    _ = (Fintype.card (Sites n) : ℝ)⁻¹ *
          ∑ _ ∈ Finset.univ.erase (0 : Mode n), (12 : ℝ)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub hn, Nat.cast_one]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun m hm => ?_
      exact (inv_le_inv₀ (by norm_num) (symbolSq_pos m (Finset.mem_erase.mp hm).1)).mpr
        (symbol_le_twelve m)

/-- W szczególności nie ma skończonej granicy punktowej znormalizowanego
jądra na przekątnej. -/
theorem density_origin_diverges :
    Tendsto (fun N => densityKernel (spacing N) (0 : Grid N)) atTop atTop := by
  have hb : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / 24) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hb
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hc : 2 ≤ (Fintype.card (Grid N) : ℝ) := by
    rw [card_cube]
    exact_mod_cast (show 2 ≤ (N + 1) ^ 3 by
      exact le_trans (by decide : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega) _))
  have hi : (Fintype.card (Grid N) : ℝ)⁻¹ ≤ 2⁻¹ :=
    (inv_le_inv₀ (by positivity) (by norm_num)).mpr hc
  have hk : 1 / 24 ≤ (kernel (0 : Grid N)).re := by
    linarith [kernel_origin_lower (cube (N + 1))]
  rw [densityKernel, spacing, div_div_eq_mul_div, div_one]
  exact (show ((N : ℝ) + 1) / 24 = 1 / 24 * (N + 1) by ring).trans_le
    (mul_le_mul_of_nonneg_right hk (by positivity))

end SeedCore.V5.B8Green

end

/-! # B8.1. Próbkowanie, aliasing i dokładne rozwiązanie dla dowolnej siatki

Wyniki są ważne również przy kolizjach różnych modów. Neutralność
na siatce zależy od sumy wszystkich amplitud z resztą zerową.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_CoulombAndGreen
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell
open SeedCore.L5_DiracMaxwellPhysics

def residue (N : ℕ) (k : Wave) : Mode (cube (N + 1)) := modeOf (cube (N + 1)) k

def gridEigen (N : ℕ) (k : Wave) : ℝ := scaledSymbol (spacing N) (residue N k)

theorem symbol_zero {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] :
    symbolSq (0 : Mode n) = 0 := by
  simp [symbolSq, forward]

theorem residue_zero (N : ℕ) : residue N 0 = 0 := by
  funext a
  simp [residue, modeOf]

theorem gridEigen_zero (N : ℕ) : gridEigen N 0 = 0 := by
  rw [gridEigen, residue_zero, scaledSymbol, symbol_zero, zero_div]

theorem gridEigen_pos_iff (N : ℕ) (k : Wave) :
    0 < gridEigen N k ↔ residue N k ≠ 0 := by
  constructor
  · intro h he
    rw [gridEigen, he, scaledSymbol, symbol_zero, zero_div] at h
    exact lt_irrefl _ h
  · intro h
    exact div_pos (symbolSq_pos _ h) (pow_pos (spacing_pos N) _)

theorem phase_alias (N : ℕ) (k l : Wave) (he : residue N k = residue N l) (x : Grid N) :
    phase k (node N x) = phase l (node N x) := by
  rw [phase_node, phase_node, planeWave, planeWave]
  refine Finset.prod_congr rfl fun a _ => ?_
  have h : (k a : ZMod (cube (N + 1) a)) = (l a : ZMod (cube (N + 1) a)) := congrFun he a
  rw [modePhase, modePhase, h]

theorem tone_alias_zero (N : ℕ) (k : Wave) (c : ℂ) (he : residue N k = 0) (x : Grid N) :
    tone k c (node N x) = c.re := by
  rw [tone, phase_alias N k 0 (he.trans (residue_zero N).symm)]
  exact tone_const _ _

theorem tone_grid_lap (N : ℕ) (k : Wave) (c : ℂ) (x : Grid N) :
    lap (n := cube (N + 1)) (fun z => tone k c (node N z)) x =
      symbolSq (residue N k) * tone k c (node N x) := by
  simp only [tone, phase_node, residue, symbolSq_modeOf]
  exact profile3D_lap k (fun _ => c) 0 x

theorem tone_grid_sum (N : ℕ) (k : Wave) (c : ℂ) :
    ∑ x : Grid N, tone k c (node N x) =
      (Fintype.card (Grid N) : ℝ) * (if residue N k = 0 then c.re else 0) := by
  by_cases h : residue N k = 0
  · simp [tone_alias_zero N k c h, h]
  · have hs := lap_sum_zero (n := cube (N + 1)) (fun z => tone k c (node N z))
    simp only [tone_grid_lap, ← Finset.mul_sum] at hs
    rw [ite_eq_right h, mul_zero]
    exact (mul_eq_zero.mp hs).resolve_left (symbolSq_pos _ h).ne'

theorem lap_superpose {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {ι : Type} [Fintype ι]
    (w : ι → ℝ) (f : ι → ScalarField n) (x : Sites n) :
    lap (fun z => ∑ i, w i * f i z) x = ∑ i, w i * lap (f i) x := by
  simp only [lap, divergence, diff, electro, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {ι : Type} [Fintype ι]

def sample (N : ℕ) (k : ι → Wave) (c : ι → ℂ) : ScalarField (cube (N + 1)) :=
  fun x => source k c (node N x)

def aliasMean (N : ℕ) (k : ι → Wave) (c : ι → ℂ) : ℝ :=
  ∑ i, if residue N (k i) = 0 then (c i).re else 0

/-- Przedłużenie według oryginalnych indeksów częstotliwości. Przy kolizjach
to jeden określony wybór przedłużenia z węzłów na torus. -/
def interpolant (N : ℕ) (k : ι → Wave) (c : ι → ℂ) : Coord → ℝ :=
  packet k c (fun j => (gridEigen N j)⁻¹)

theorem sample_sum (N : ℕ) (k : ι → Wave) (c : ι → ℂ) :
    (∑ x, sample N k c x) = (Fintype.card (Grid N) : ℝ) * aliasMean N k c := by
  simp only [sample, source, packet, one_mul, aliasMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => tone_grid_sum N (k i) (c i)

theorem sample_neutral_iff (N : ℕ) (k : ι → Wave) (c : ι → ℂ) :
    (∑ x, sample N k c x) = 0 ↔ aliasMean N k c = 0 := by
  have hc : (Fintype.card (Grid N) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sample_sum, mul_eq_zero, or_iff_right hc]

theorem centre_sample (N : ℕ) (k : ι → Wave) (c : ι → ℂ) (x : Grid N) :
    centre (sample N k c) x = sample N k c x - aliasMean N k c := by
  have hc : (Fintype.card (Grid N) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [centre, sample_sum, mul_div_cancel_left₀ _ hc]

/-- Działanie L5 przed przeskalowaniem. -/
theorem lapGreen_sample_centre (N : ℕ) (k : ι → Wave) (c : ι → ℂ) :
    lapGreen (centre (sample N k c)) =
      fun x => packet k c (fun j => (symbolSq (residue N j))⁻¹) (node N x) := by
  symm
  apply lapGreen_unique
  · unfold packet
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, tone_grid_sum]
    by_cases h : residue N (k i) = 0
    · simp [h, symbol_zero]
    · rw [ite_eq_right h, mul_zero, mul_zero]
  · funext x
    rw [centre_sample, sample, source, packet, aliasMean, ← Finset.sum_sub_distrib]
    unfold packet
    rw [lap_superpose (fun i => (symbolSq (residue N (k i)))⁻¹)
      (fun i z => tone (k i) (c i) (node N z))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tone_grid_lap, one_mul]
    by_cases h : residue N (k i) = 0
    · rw [ite_eq_left h, tone_alias_zero N _ _ h, sub_self, h, symbol_zero, zero_mul, mul_zero]
    · rw [ite_eq_right h, sub_zero, inv_mul_cancel_left₀ (symbolSq_pos _ h).ne']

theorem scaledGreen_sample_centre (N : ℕ) (k : ι → Wave) (c : ι → ℂ) (x : Grid N) :
    scaledGreen (spacing N) (centre (sample N k c)) x = interpolant N k c (node N x) := by
  simp only [scaledGreen, lapGreen_sample_centre, interpolant, packet, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gridEigen, scaledSymbol, inv_div, div_eq_mul_inv, mul_assoc]

/-- Charakterystyka dokładna z uwzględnieniem umownej wartości L5 poza dziedziną. -/
theorem scaledGreen_sample (N : ℕ) (k : ι → Wave) (c : ι → ℂ) (x : Grid N) :
    scaledGreen (spacing N) (sample N k c) x =
      if aliasMean N k c = 0 then interpolant N k c (node N x) else 0 := by
  by_cases h : aliasMean N k c = 0
  · rw [ite_eq_left h, ← scaledGreen_sample_centre, centre_eq _ ((sample_neutral_iff _ _ _).mpr h)]
  · rw [ite_eq_right h, scaledGreen, green_off_domain _ (mt (sample_neutral_iff _ _ _).mp h),
      Pi.zero_apply, mul_zero]

end SeedCore.V5.B8Green

end
