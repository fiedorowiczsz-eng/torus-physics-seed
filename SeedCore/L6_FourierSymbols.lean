import SeedCore.L6_UnifiedGatesV2
import SeedCore.L5_TransverseMaxwellAndOpticsImpact

/-! # T³ o okresie jeden. Wspólne konwencje dla gałęzi niesprzężonej

Czas fizyczny t, czas siatki t/h. Liczba węzłów na osi to N+1.
Spinor jest na węźle, a pola A i E na środku łącza wychodzącego.
Widmo ma skończony nośnik, z dowolnymi rzeczywistymi częstotliwościami
symboli po dyskretyzacji. Krotności i aliasowane mody są dozwolone.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

abbrev K := Fin 3 → ℤ
abbrev Pol := Fin 3 → ℂ
abbrev EM := Pol × Pol

def freq (k : K) (a : Fin 3) : ℝ := 2 * Real.pi * (k a : ℝ)
def phase (k : K) (y : Y) : ℂ := rot (∑ a, freq k a * y a)
def mid (N : ℕ) (a : Fin 3) (y : Y) : Y := Function.update y a (y a + meshH N / 2)
def angle (N : ℕ) (k : K) (a : Fin 3) : ℝ := meshH N * freq k a
def center (N : ℕ) (k : K) (p : Pol) (a : Fin 3) : ℂ := rot (angle N k a / 2) * p a
def sid (N : ℕ) (k : K) (a : Fin 3) : ℝ := Real.sin (angle N k a) / meshH N
def sim (N : ℕ) (k : K) (a : Fin 3) : ℝ := 2 * Real.sin (angle N k a / 2) / meshH N
def massN (m r : ℝ) (N : ℕ) (k : K) :=
  m + r * (∑ a, (1 - Real.cos (angle N k a))) / meshH N

/-- Niesprzężony hamiltonian o rzeczywistym wektorze częstości, w konwencji SEED. -/
def dHam (m : ℝ) (p : Y) (u : DiracSpinor) : DiracSpinor :=
  ((∑ a, (p a : ℂ) • pauli a u.1) + (m : ℂ) • u.2,
   -(∑ a, (p a : ℂ) • pauli a u.2) + (m : ℂ) • u.1)

def dRhs (m : ℝ) (p : Y) (u : DiracSpinor) := (-Complex.I) • dHam m p u

/-- Symbol curl* curl, bez wycinania składowej podłużnej i bez dzielenia przez |p|. -/
def curlSq (p : Y) (u : Pol) (a : Fin 3) : ℂ :=
  ∑ b, (p b : ℂ) * ((p b : ℂ) * u a - (p a : ℂ) * u b)
def mRhs (p : Y) (u : EM) : EM := (-u.2, curlSq p u.1)

def atSpin (k : K) (u : DiracSpinor) (y : Y) : DiracSpinor :=
  phase k y • u
def atLink (k : K) (u : Pol) (a : Fin 3) (y : Y) : ℝ :=
  (u a * phase k y).re
def gridSpin (N : ℕ) (k : K) (u : DiracSpinor) : DiracField (uniformDims N) :=
  fun x => planeWave k x • u
def gridLinkMode (N : ℕ) (k : K) (u : Pol) : LinkArray (uniformDims N) :=
  profile3D k (center N k u)

theorem angle_eq (N : ℕ) (k : K) : angle N k = waveNum (n := uniformDims N) k := by
  funext a
  simp only [angle, meshH, freq, waveNum, uniformDims, Nat.cast_add, Nat.cast_one]
  ring

end SeedCore.L6_FourierSymbols.Fourier
end

/-! ## Symbol Diraca–Wilsona na torusie jednostkowym (L6)

Parametr `p` jest rzeczywistym wektorem częstości. W kontinuum podstawiamy
`freq k`, a na siatce `sid N k` i masę `massN m r N k`. W jednostkach
kratowych hamiltonian ma masę `meshH N * m`. Tożsamość z operatorem L4
oraz oszacowania obowiązują dla dowolnych modów całkowitych i każdego N.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

/-- Blok Weyla jest liniowy nad ℂ dla każdego rzeczywistego wektora częstości. -/
def DSweyl (p : Y) : SeedPair →ₗ[ℂ] SeedPair where
  toFun u := ∑ a, (p a : ℂ) • pauli a u
  map_add' u v := by
    simp only [pauli_add, smul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [RingHom.id_apply, Finset.smul_sum, pauli_smul]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- Rozkład na dwa bloki Weyla o przeciwnych znakach i sprzężenie masowe. -/
theorem d_ham_blocks (m : ℝ) (p : Y) (u : DiracSpinor) :
    dHam m p u = (DSweyl p u.1 + (m : ℂ) • u.2, -DSweyl p u.2 + (m : ℂ) • u.1) :=
  rfl

/-- Generator czasu fizycznego −iH jako ciągły operator liniowy nad ℂ. -/
def dGen (m : ℝ) (p : Y) : DiracSpinor →L[ℂ] DiracSpinor :=
  LinearMap.toContinuousLinearMap {
    toFun := dRhs m p
    map_add' := by
      intro u v
      unfold dRhs
      rw [← smul_add]
      congr 1
      apply Prod.ext <;>
        simp only [d_ham_blocks, Prod.fst_add, Prod.snd_add, map_add, smul_add, neg_add] <;>
        abel
    map_smul' := by
      intro c u
      simp only [RingHom.id_apply, dRhs]
      rw [smul_comm c]
      congr 1
      apply Prod.ext <;>
        simp only [d_ham_blocks, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add,
          smul_neg, smul_comm (m : ℂ) c]
  }

/-- Działanie operatora na amplitudzie jest dokładnie prawą stroną z konwencji wspólnej. -/
theorem dGen_apply (m : ℝ) (p : Y) (u : DiracSpinor) : dGen m p u = dRhs m p u :=
  rfl

/-! ## Powiązanie z kanonicznym hamiltonianem L4 -/

/-- Przejście z jednostek kratowych do fizycznych obejmuje także przesunięcie Wilsona. -/
theorem d_symbol_scaled (m r : ℝ) (N : ℕ) (k : K) (u : DiracSpinor) :
    diracSymbol (wilsonEffMass (meshH N * m) r (angle N k)) (angle N k) u =
      meshH N • dHam (massN m r N k) (sid N k) u := by
  have hm : wilsonEffMass (meshH N * m) r (angle N k) = meshH N * massN m r N k := by
    unfold wilsonEffMass massN
    rw [mul_add, mul_div_cancel₀ _ (hpos N).ne']
  have hs (a : Fin 3) : Real.sin (angle N k a) = meshH N * sid N k a :=
    (mul_div_cancel₀ _ (hpos N).ne').symm
  rw [← Complex.coe_smul (meshH N)]
  simp only [diracSymbol, dHam, hm, hs, Complex.ofReal_mul, Prod.smul_mk, smul_add,
    smul_neg, Finset.smul_sum, smul_smul]

/-- Przy zerowym ładunku wszystkie łącza mają identyczne działanie na spinor. -/
theorem d_neutral (m r : ℝ) (N : ℕ) (A : LinkArray (uniformDims N))
    (ψ : DiracField (uniformDims N)) (x : X N) :
    diracWilsonH m r 0 A ψ x = diracWilsonH m r 0 0 ψ x := by
  have hA : gridLink 0 A = gridLink 0 (0 : LinkArray (uniformDims N)) := by
    funext a y
    simp only [gridLink, zero_mul]
  simp only [diracWilsonH, weylKin, covDiff, massWilsonOp, wilsonLap, hA]

/-- Dokładne działanie na fali płaskiej w każdym węźle, również dla zbieżnych próbek
różnych modów. Czynnik h odpowiada przejściu od czasu kratowego do fizycznego. -/
theorem d_grid (m r : ℝ) (N : ℕ) (k : K) (u : DiracSpinor)
    (A : LinkArray (uniformDims N)) (x : X N) :
    (-Complex.I) • diracWilsonH (meshH N * m) r 0 A (gridSpin N k u) x =
      meshH N • gridSpin N k (dGen (massN m r N k) (sid N k) u) x := by
  rw [d_neutral, dGen_apply]
  have hw := diracWilsonH_free_planeWave (meshH N * m) r 0 k u x
  rw [← angle_eq, d_symbol_scaled] at hw
  change diracWilsonH (meshH N * m) r 0 0 (gridSpin N k u) x =
    planeWave k x • (meshH N • dHam (massN m r N k) (sid N k) u) at hw
  rw [hw]
  unfold gridSpin dRhs
  rw [smul_comm (planeWave k x) (meshH N), smul_comm (-Complex.I) (meshH N),
    smul_comm (-Complex.I) (planeWave k x)]

/-! ## Norma operatorowa dla normy maksimum na iloczynie czterech kopii ℂ -/

/-- Każda macierz Pauliego jest izometrią także dla normy maksimum na parze. -/
theorem d_pauli_norm (a : Fin 3) (v : SeedPair) : ‖pauli a v‖ = ‖v‖ := by
  fin_cases a <;> simp [pauli, linearStep, Prod.norm_def, max_comm]

/-- Norma bloku Weyla jest ograniczona przez sumę modułów współczynników. -/
theorem d_weyl_bound (p : Y) (v : SeedPair) :
    ‖DSweyl p v‖ ≤ (∑ a, |p a|) * ‖v‖ := by
  change ‖∑ a, (p a : ℂ) • pauli a v‖ ≤ _
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, d_pauli_norm]

/-- Odejmowanie generatorów odpowiada odejmowaniu ich rzeczywistych parametrów. -/
theorem d_gen_sub (m₁ m₂ : ℝ) (p₁ p₂ : Y) :
    dGen m₁ p₁ - dGen m₂ p₂ = dGen (m₁ - m₂) (p₁ - p₂) := by
  apply ContinuousLinearMap.ext
  intro u
  rw [sub_apply, dGen_apply, dGen_apply, dGen_apply]
  unfold dRhs
  rw [← smul_sub]
  congr 1
  apply Prod.ext <;>
    simp only [dHam, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Complex.ofReal_sub,
      sub_smul, Finset.sum_sub_distrib] <;>
    abel

/-- Oszacowanie w normie operatorowej bez stałej od zamiany norm spinora. -/
theorem d_op_bound (m : ℝ) (p : Y) : ‖dGen m p‖ ≤ (∑ a, |p a|) + |m| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have h₁ : ‖u.1‖ ≤ ‖u‖ := by rw [Prod.norm_def u]; exact le_max_left _ _
  have h₂ : ‖u.2‖ ≤ ‖u‖ := by rw [Prod.norm_def u]; exact le_max_right _ _
  have hw (v : SeedPair) (hv : ‖v‖ ≤ ‖u‖) : ‖DSweyl p v‖ ≤ (∑ a, |p a|) * ‖u‖ :=
    (d_weyl_bound p v).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have hm (v : SeedPair) (hv : ‖v‖ ≤ ‖u‖) : ‖(m : ℂ) • v‖ ≤ |m| * ‖u‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  rw [dGen_apply, dRhs, norm_smul, norm_neg, Complex.norm_I, one_mul, d_ham_blocks,
    Prod.norm_mk, add_mul]
  refine max_le ((norm_add_le _ _).trans (add_le_add (hw _ h₁) (hm _ h₂))) ?_
  refine (norm_add_le _ _).trans (add_le_add ?_ (hm _ h₁))
  rw [norm_neg]
  exact hw _ h₂

/-- Spinor z jednym niezerowym blokiem wykrywa masę bez wkładu kinetyki w drugim bloku. -/
theorem d_mass_lower (m : ℝ) (p : Y) : |m| ≤ ‖dGen m p‖ := by
  let u : DiracSpinor := ((1, 0), 0)
  have hu : ‖u‖ = 1 := by simp [u, Prod.norm_def]
  have hv : ‖(dHam m p u).2‖ = |m| := by
    simp [d_ham_blocks, u, Prod.norm_def]
  have h := (dGen m p).le_opNorm u
  rw [dGen_apply, dRhs, norm_smul, norm_neg, Complex.norm_I, one_mul, hu, mul_one,
    Prod.norm_def, hv] at h
  exact (le_max_right _ _).trans h

/-- Przy stałym pędzie zmiana masy daje dokładnie jej moduł w normie operatorowej. -/
theorem d_mass_exact (m₁ m₂ : ℝ) (p : Y) :
    ‖dGen m₁ p - dGen m₂ p‖ = |m₁ - m₂| := by
  rw [d_gen_sub, sub_self]
  refine le_antisymm ?_ (d_mass_lower _ _)
  simpa only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, zero_add] using
    d_op_bound (m₁ - m₂) 0

/-! ## Osobne stałe dla różnicy centralnej i poprawki Wilsona -/

/-- Współczynnik h² w błędzie kinetycznym ustalonego modu. -/
def DSkinErr (k : K) : ℝ := ∑ a, |freq k a| ^ 3 / 6

/-- Współczynnik h w błędzie bloku masowego ustalonego modu. -/
def DSwilsonErr (r : ℝ) (k : K) : ℝ := |r| * ∑ a, (freq k a) ^ 2 / 2

/-- Wspólna stała dla 0 < h ≤ 1, niezależna od masy, siatki i amplitudy. -/
def dErr (r : ℝ) (k : K) : ℝ := DSkinErr k + DSwilsonErr r k

/-- Obie składowe stałej są nieujemne nawet dla ujemnego parametru Wilsona. -/
theorem dErr_nonneg (r : ℝ) (k : K) : 0 ≤ dErr r k := by
  unfold dErr DSkinErr DSwilsonErr
  positivity

/-- Globalna reszta sinusa daje drugi rząd bez założenia małości kąta. -/
theorem d_sid_bound (N : ℕ) (k : K) (a : Fin 3) :
    |sid N k a - freq k a| ≤ (|freq k a| ^ 3 / 6) * meshH N ^ 2 := by
  have hh := hpos N
  rw [sid, angle, div_sub' hh.ne', abs_div, abs_of_pos hh, abs_sub_comm]
  refine (div_le_div_of_nonneg_right (Real.abs_sub_sin_le _) hh.le).trans_eq ?_
  rw [abs_mul, abs_of_pos hh, div_eq_iff hh.ne']
  ring

/-- Z oszacowania 1 − cos θ ≤ θ²/2 wynika liniowy błąd masy fizycznej. -/
theorem d_mass_bound (m r : ℝ) (N : ℕ) (k : K) :
    |massN m r N k - m| ≤ DSwilsonErr r k * meshH N := by
  have hh := hpos N
  have hs : |∑ a, (1 - Real.cos (angle N k a))| ≤
      (∑ a, (freq k a) ^ 2 / 2) * meshH N ^ 2 := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    calc
      _ ≤ (angle N k a) ^ 2 / 2 := sub_le_comm.mpr Real.one_sub_sq_div_two_le_cos
      _ = _ := by unfold angle; ring
  rw [massN, add_sub_cancel_left, abs_div, abs_mul, abs_of_pos hh]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (abs_nonneg r))
    hh.le).trans_eq ?_
  rw [div_eq_iff hh.ne', DSwilsonErr]
  ring

/-- Błąd kinetyki w normie operatorowej dla ustalonej masy ma rząd h². -/
theorem d_kinetic_bound (m : ℝ) (N : ℕ) (k : K) :
    ‖dGen m (sid N k) - dGen m (freq k)‖ ≤ DSkinErr k * meshH N ^ 2 := by
  rw [d_gen_sub, sub_self]
  refine (d_op_bound _ _).trans ?_
  rw [abs_zero, add_zero, DSkinErr, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => d_sid_bound N k a

/-- Poprawka Wilsona w normie operatorowej przy ustalonym pędzie ma rząd h. -/
theorem d_wilson_bound (m r : ℝ) (N : ℕ) (k : K) (p : Y) :
    ‖dGen (massN m r N k) p - dGen m p‖ ≤ DSwilsonErr r k * meshH N := by
  rw [d_mass_exact]
  exact d_mass_bound m r N k

/-- Dokładniejsze oszacowanie zachowuje oba rzędy i zeruje składnik liniowy przy r = 0. -/
theorem d_bound_split (m r : ℝ) (N : ℕ) (k : K) :
    ‖dGen (massN m r N k) (sid N k) - dGen m (freq k)‖ ≤
      DSkinErr k * meshH N ^ 2 + DSwilsonErr r k * meshH N := by
  rw [← sub_add_sub_cancel _ (dGen (massN m r N k) (freq k)) (dGen m (freq k))]
  exact (norm_add_le _ _).trans (add_le_add (d_kinetic_bound _ N k)
    (d_wilson_bound m r N k (freq k)))

/-- Wersja liniowa dla dowolnego parametru Wilsona i dowolnej rozdzielczości. -/
theorem d_bound (m r : ℝ) (N : ℕ) (k : K) :
    ‖dGen (massN m r N k) (sid N k) - dGen m (freq k)‖ ≤ dErr r k * meshH N := by
  have hh : meshH N ≤ 1 := by
    unfold meshH
    exact div_le_self (by norm_num) (by simp)
  refine (d_bound_split m r N k).trans ?_
  rw [dErr, add_mul]
  have h₂ : meshH N ^ 2 ≤ meshH N := pow_le_of_le_one (hpos N).le hh (by decide)
  exact add_le_add (mul_le_mul_of_nonneg_left h₂ (by unfold DSkinErr; positivity)) le_rfl

/-! ## Dokładny współczynnik wyrazu liniowego -/

open Filter Topology

/-- Iloraz błędu masy i h zapisany bez dzielenia przez składowe częstości. -/
theorem d_mass_ratio (m r : ℝ) (N : ℕ) (k : K) :
    |massN m r N k - m| / meshH N =
      |r| * ∑ a, (freq k a ^ 2 / 2) * Real.sinc (angle N k a / 2) ^ 2 := by
  have hh := hpos N
  have hsin (t : ℝ) : Real.sin t = t * Real.sinc t := by
    by_cases ht : t = 0
    · simp [ht]
    rw [Real.sinc_of_ne_zero ht, mul_div_cancel₀ _ ht]
  have hs : 0 ≤ ∑ a, (1 - Real.cos (angle N k a)) :=
    Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)
  have hc : (∑ a, (1 - Real.cos (angle N k a))) =
      (∑ a, (freq k a ^ 2 / 2) * Real.sinc (angle N k a / 2) ^ 2) * meshH N ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ht := Real.cos_two_mul_eq_one_sub (angle N k a / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at ht
    rw [ht, hsin]
    unfold angle
    ring
  rw [massN, add_sub_cancel_left, abs_div, abs_mul, abs_of_nonneg hs, abs_of_pos hh,
    hc, div_eq_iff hh.ne', div_eq_iff hh.ne']
  ring

/-- Stała Wilsona jest dokładną granicą ilorazu błędu masy i h. -/
theorem d_mass_limit (m r : ℝ) (k : K) :
    Tendsto (fun N => |massN m r N k - m| / meshH N) atTop (𝓝 (DSwilsonErr r k)) := by
  have hh : Tendsto meshH atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simp_rw [d_mass_ratio, DSwilsonErr]
  apply Tendsto.const_mul
  refine tendsto_finsetSum _ fun a _ => ?_
  have hz : Tendsto (fun N => angle N k a / 2) atTop (𝓝 0) := by
    simpa [angle] using (hh.mul_const (freq k a)).div_const 2
  have hc : Tendsto (fun N => Real.sinc (angle N k a / 2)) atTop (𝓝 1) := by
    simpa only [Real.sinc_zero, Function.comp_def] using
      (Real.continuous_sinc.tendsto 0).comp hz
  simpa only [one_pow, mul_one] using (hc.pow 2).const_mul (freq k a ^ 2 / 2)

/-- Dla ustalonego modu kinetyka znika po podzieleniu błędu przez h.
Wyraz liniowy w normie operatorowej pochodzi w całości od Wilsona. -/
theorem d_error_limit (m r : ℝ) (k : K) :
    Tendsto (fun N => ‖dGen (massN m r N k) (sid N k) - dGen m (freq k)‖ / meshH N)
      atTop (𝓝 (DSwilsonErr r k)) := by
  have hh : Tendsto meshH atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hi : Tendsto (fun N => DSkinErr k * meshH N + DSwilsonErr r k) atTop
      (𝓝 (DSwilsonErr r k)) := by
    simpa using (hh.const_mul (DSkinErr k)).add_const (DSwilsonErr r k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (d_mass_limit m r k) hi ?_ ?_
  · intro N
    dsimp only
    rw [d_gen_sub]
    exact div_le_div_of_nonneg_right (d_mass_lower _ _) (hpos N).le
  · intro N
    rw [div_le_iff₀ (hpos N)]
    exact (d_bound_split m r N k).trans_eq (by ring)

/-- Współczynnik liniowy znika dokładnie przy r = 0 lub dla modu stałego. -/
theorem d_wilsonErr_eq_zero (r : ℝ) (k : K) :
    DSwilsonErr r k = 0 ↔ r = 0 ∨ k = 0 := by
  have hs : (∑ a, freq k a ^ 2 / 2) = 0 ↔ k = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)]
    constructor
    · intro h
      funext a
      change k a = 0
      simpa [freq, Real.pi_ne_zero] using h a (Finset.mem_univ a)
    · rintro rfl a _
      simp [freq]
  rw [DSwilsonErr, mul_eq_zero, abs_eq_zero, hs]

/-! ## Hermitowskość względem kanonicznej formy spinorowej z L4 -/

/-- Rzeczywista kombinacja macierzy Pauliego jest hermitowska. -/
theorem d_weyl_hermitian (p : Y) (u v : SeedPair) :
    pairInner u (DSweyl p v) = pairInner (DSweyl p u) v := by
  have hexp (w z : SeedPair) :
      pairInner w (DSweyl p z) = ∑ a, (p a : ℂ) * pairInner w (pauli a z) := by
    change pairInner w (∑ a, (p a : ℂ) • pauli a z) = _
    simp only [Fin.sum_univ_three, pairInner_add_right, pairInner_smul_right]
  rw [← pairInner_conj v (DSweyl p u), hexp, hexp, star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_mul, pairInner_conj, pauli_hermitian]
  simp [mul_comm]

/-- Hermitowskość H(m,p) zarówno dla symbolu ciągłego, jak i dla kratowego. -/
theorem d_ham_hermitian (m : ℝ) (p : Y) (u v : DiracSpinor) :
    diracInner u (dHam m p v) = diracInner (dHam m p u) v := by
  have hadd (w z t : SeedPair) : pairInner (w + z) t = pairInner w t + pairInner z t := by
    rw [← pairInner_conj, pairInner_add_right, star_add, pairInner_conj, pairInner_conj]
  have hnegL (w z : SeedPair) : pairInner (-w) z = -pairInner w z := by
    simpa using pairInner_smul_left (-1) w z
  have hnegR (w z : SeedPair) : pairInner w (-z) = -pairInner w z := by
    simpa using pairInner_smul_right (-1) w z
  have hm : star (m : ℂ) = (m : ℂ) := by simp
  simp only [diracInner, d_ham_blocks, hadd, pairInner_add_right, hnegL, hnegR,
    pairInner_smul_left, pairInner_smul_right, hm, d_weyl_hermitian]
  abel

/-- Antyhermitowskość generatora względem `diracInner`. -/
theorem d_gen_skew (m : ℝ) (p : Y) (u v : DiracSpinor) :
    diracInner u (dGen m p v) = -diracInner (dGen m p u) v := by
  have h := d_ham_hermitian m p u v
  unfold diracInner at h
  simp only [dGen_apply, dRhs, diracInner, Prod.smul_fst, Prod.smul_snd,
    pairInner_smul_left, pairInner_smul_right, ← mul_add, h, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg]
  rw [neg_mul]

/-! ## Dyspersja bez dzielenia przez energię -/

/-- Kwadrat bloku Weyla wynika z algebry macierzy Pauliego. -/
theorem d_weyl_sq (p : Y) (u : SeedPair) :
    DSweyl p (DSweyl p u) = ((∑ a, p a ^ 2 : ℝ) : ℂ) • u := by
  change (∑ a, (p a : ℂ) • pauli a (∑ b, (p b : ℂ) • pauli b u)) = _
  apply Prod.ext <;>
    simp only [Fin.sum_univ_three, pauli, linearStep, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_pow]
  · linear_combination -(p 1 : ℂ) ^ 2 * u.1 * Complex.I_sq
  · linear_combination -(p 1 : ℂ) ^ 2 * u.2 * Complex.I_sq

/-- Kwadrat hamiltonianu jest skalarem o wartości m² + |p|². -/
theorem d_ham_sq (m : ℝ) (p : Y) (u : DiracSpinor) :
    dHam m p (dHam m p u) = (((∑ a, p a ^ 2) + m ^ 2 : ℝ) : ℂ) • u := by
  apply Prod.ext <;>
    simp only [d_ham_blocks, map_add, map_neg, map_smul, d_weyl_sq, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_add, smul_neg, smul_smul,
      Complex.ofReal_add, Complex.ofReal_mul, add_smul, sq] <;> abel

/-- Dyspersja generatora −iH z właściwym znakiem, również przy zerowej energii. -/
theorem d_gen_sq (m : ℝ) (p : Y) (u : DiracSpinor) :
    dGen m p (dGen m p u) = -(((∑ a, p a ^ 2) + m ^ 2 : ℝ) : ℂ) • u := by
  rw [dGen_apply m p u, dRhs, map_smul, dGen_apply, dRhs, d_ham_sq, smul_smul,
    neg_mul_neg, Complex.I_mul_I, neg_one_smul, neg_smul]

end SeedCore.L6_FourierSymbols.Fourier
end

/-!
## L6. Symbol Maxwella w konwencji środków łączy

Pełny generator działa na parze amplitud zespolonych (A,E). Podstawienie
`p = sim N k` uwzględnia położenie każdego łącza, zanim bierzemy część
rzeczywistą. Ani wzory na siatce, ani oszacowanie błędu nie wymagają
poprzeczności, niezerowej częstości czy ograniczenia zakresu modów.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_FourierSymbols.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_TransverseMaxwellAndOpticsImpact
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

/-- Generator Maxwella w czasie fizycznym. Ciągłość wynika ze skończonego wymiaru. -/
def mGen (p : Y) : EM →L[ℂ] EM :=
  LinearMap.toContinuousLinearMap {
    toFun := mRhs p
    map_add' := by
      intro u v
      refine Prod.ext ?_ ?_
      · simp [mRhs, add_comm]
      · funext a
        simp only [mRhs, curlSq, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
    map_smul' := by
      intro c u
      refine Prod.ext ?_ ?_
      · simp [mRhs]
      · funext a
        simp only [mRhs, curlSq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring }

/-- Działanie generatora ma znaki odpowiadające A' = −E i E' = curl* curl A. -/
theorem mGen_apply (p : Y) (u : EM) : mGen p u = mRhs p u := rfl

/-! ## Przejście od symbolu SEED do środków łączy -/

/-- Przeskalowanie częstości nie wymaga dzielenia przez pęd. -/
theorem m_hsim (N : ℕ) (k : K) (a : Fin 3) :
    meshH N * sim N k a = 2 * Real.sin (angle N k a / 2) := by
  unfold sim
  field_simp [(hpos N).ne']

/-- Różnica przednia zawiera dokładnie fazę przesunięcia o pół kroku. -/
theorem m_forward (N : ℕ) (k : K) (a : Fin 3) :
    Maxwell.forward (Maxwell.modeOf (uniformDims N) k) a =
      (meshH N : ℂ) * Complex.I * (sim N k a : ℂ) * rot (angle N k a / 2) := by
  rw [Maxwell.forward_modeOf, ← angle_eq]
  have hr (t : ℝ) : rot t - 1 =
      ((2 * Real.sin (t / 2) : ℝ) : ℂ) * Complex.I * rot (t / 2) := by
    have ht : rot t = rot (t / 2) * rot (t / 2) := by
      rw [← SeedCore.Bridges.Book_LekcjaModulo_CircleBridge.rot_add, add_halves]
    rw [ht, ← rot_star_mul_self (t / 2), ← sub_mul, SeedAlternatives.rot_reverse]
    unfold rot
    rw [Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hr, ← m_hsim, Complex.ofReal_mul]
  ring

/-- Wiersz hermitowski po przesunięciu fazy. Dywergencja ma przeciwny znak. -/
theorem m_divTest (N : ℕ) (k : K) (u : Pol) :
    Maxwell.divTest (Maxwell.modeOf (uniformDims N) k) (center N k u) =
      -((meshH N : ℂ) * Complex.I * ∑ a, (sim N k a : ℂ) * u a) := by
  change (∑ a, star (Maxwell.forward (Maxwell.modeOf (uniformDims N) k) a) *
    center N k u a) = _
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hconj (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal _
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  rw [m_forward, star_mul, star_mul, star_mul, hconj, hconj, hi, center,
    mul_mul_mul_comm, rot_star_mul_self, one_mul]
  ring

/-- Uzgodnienie całego bloku magnetycznego, łącznie z częścią podłużną. -/
theorem m_block (N : ℕ) (k : K) (u : Pol) (a : Fin 3) :
    Maxwell.block (Maxwell.modeOf (uniformDims N) k) (center N k u) a =
      (meshH N : ℂ) ^ 2 * center N k (curlSq (sim N k) u) a := by
  rw [Maxwell.block_apply, Maxwell.symbolSq_modeOf, waveDispersionSq3D, ← angle_eq,
    m_forward, m_divTest, mul_neg, sub_neg_eq_add]
  simp only [← m_hsim, center, curlSq, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  linear_combination ((meshH N : ℂ) ^ 2 * (sim N k a : ℂ) * (sim N k b : ℂ) *
    rot (angle N k a / 2) * u b) * Complex.I_sq

/-- Dokładny operator magnetyczny na rzeczywistym profilu pojedynczego modu. -/
theorem m_grid (N : ℕ) (k : K) (u : Pol) :
    magnetic (gridLinkMode N k u) =
      (meshH N ^ 2) • gridLinkMode N k (curlSq (sim N k) u) := by
  rw [gridLinkMode, Maxwell.full_symbol, gridLinkMode]
  funext a x
  simp only [profile3D, Pi.smul_apply, smul_eq_mul, m_block, ← Complex.ofReal_pow,
    mul_assoc, Complex.re_ofReal_mul]

/-- Dywergencja na węźle po zestawieniu łączy wychodzących i wchodzących. -/
theorem m_div (N : ℕ) (k : K) (u : Pol) (x : X N) :
    divergence (gridLinkMode N k u) x =
      meshH N * ((Complex.I * (∑ a, (sim N k a : ℂ) * u a)) * planeWave k x).re := by
  rw [gridLinkMode, Maxwell.profile_divergence, m_divTest, neg_neg,
    mul_assoc (meshH N : ℂ) Complex.I, mul_assoc, Complex.re_ofReal_mul]

/-! ## Błąd w normie operatorowej -/

/-- Składowa pędu jest ograniczona normą maksimum na `Y`. -/
theorem m_freq_le (k : K) (a : Fin 3) : |freq k a| ≤ ‖freq k‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm (freq k) a

/-- Przejście do pędu siatkowego nie powiększa żadnej składowej. -/
theorem m_sim_abs (N : ℕ) (k : K) (a : Fin 3) :
    |sim N k a| ≤ |freq k a| := by
  apply le_of_mul_le_mul_left _ (hpos N)
  calc
    meshH N * |sim N k a| = |meshH N * sim N k a| := by
      rw [abs_mul, abs_of_pos (hpos N)]
    _ = 2 * |Real.sin (angle N k a / 2)| := by
      rw [m_hsim, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * |angle N k a / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = meshH N * |freq k a| := by
      rw [angle, abs_div, abs_mul, abs_of_pos (hpos N), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring

/-- Globalny błąd częstości dla różnicy liczonej względem środka łącza. -/
theorem m_sim_sub (N : ℕ) (k : K) (a : Fin 3) :
    |sim N k a - freq k a| ≤ ‖freq k‖ ^ 3 / 24 * meshH N ^ 2 := by
  apply le_of_mul_le_mul_left _ (hpos N)
  calc
    meshH N * |sim N k a - freq k a| = |meshH N * (sim N k a - freq k a)| := by
      rw [abs_mul, abs_of_pos (hpos N)]
    _ = 2 * |angle N k a / 2 - Real.sin (angle N k a / 2)| := by
      rw [mul_sub, m_hsim, abs_sub_comm,
        show meshH N * freq k a - 2 * Real.sin (angle N k a / 2) =
          2 * (angle N k a / 2 - Real.sin (angle N k a / 2)) by unfold angle; ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * (|angle N k a / 2| ^ 3 / 6) :=
      mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le _) (by norm_num)
    _ = meshH N * (|freq k a| ^ 3 / 24 * meshH N ^ 2) := by
      rw [angle, abs_div, abs_mul, abs_of_pos (hpos N), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ meshH N * (‖freq k‖ ^ 3 / 24 * meshH N ^ 2) := by
      have hh := hpos N
      gcongr
      exact m_freq_le k a

/-- Kontrola jednego iloczynu pędów w macierzy curl* curl, także poza przekątną. -/
theorem m_coeff_bound (N : ℕ) (k : K) (a b : Fin 3) :
    |sim N k a * sim N k b - freq k a * freq k b| ≤
      ‖freq k‖ ^ 4 / 12 * meshH N ^ 2 := by
  calc
    _ = |(sim N k a - freq k a) * sim N k b + freq k a * (sim N k b - freq k b)| := by
      congr 1
      ring
    _ ≤ |sim N k a - freq k a| * |sim N k b| + |freq k a| * |sim N k b - freq k b| := by
      rw [← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    _ ≤ (‖freq k‖ ^ 3 / 24 * meshH N ^ 2) * ‖freq k‖ +
          ‖freq k‖ * (‖freq k‖ ^ 3 / 24 * meshH N ^ 2) :=
      add_le_add
        (mul_le_mul (m_sim_sub N k a) ((m_sim_abs N k b).trans (m_freq_le k b))
          (abs_nonneg _) (by positivity))
        (mul_le_mul (m_freq_le k a) (m_sim_sub N k b) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- Stała błędu w normie maksimum. W każdym wierszu zostają dwie osie
i dla każdej z nich dwa iloczyny pędów o błędzie najwyżej ‖freq k‖⁴ h² / 12. -/
def mErr (k : K) : ℝ := ‖freq k‖ ^ 4 / 3

/-- Stała jest nieujemna, w szczególności dopuszczamy mod zerowy. -/
theorem mErr_nonneg (k : K) : 0 ≤ mErr k := by
  unfold mErr
  positivity

/-- Błąd wiersza symbolu magnetycznego działającego na dowolną amplitudę. -/
theorem m_row_bound (N : ℕ) (k : K) (u : Pol) (a : Fin 3) :
    ‖curlSq (sim N k) u a - curlSq (freq k) u a‖ ≤ mErr k * meshH N ^ 2 * ‖u‖ := by
  let z (b c : Fin 3) : ℂ := ↑(sim N k b * sim N k c - freq k b * freq k c)
  let C := ‖freq k‖ ^ 4 / 12 * meshH N ^ 2 * ‖u‖
  have hz (b c d : Fin 3) : ‖z b c * u d‖ ≤ C := by
    rw [norm_mul]
    refine mul_le_mul ?_ (norm_le_pi_norm u d) (norm_nonneg _) (by positivity)
    unfold z
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact m_coeff_bound N k b c
  let f (b : Fin 3) := z b b * u a - z b a * u b
  have hf : curlSq (sim N k) u a - curlSq (freq k) u a = ∑ b, f b := by
    unfold curlSq
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [f, z]
    push_cast
    ring
  have hd : f a = 0 := sub_self _
  rw [hf, ← Finset.sum_erase_add _ _ (Finset.mem_univ a), hd, add_zero]
  let s := Finset.univ.erase a
  calc
    _ ≤ ∑ b ∈ s, ‖f b‖ := norm_sum_le _ _
    _ ≤ s.card • (C + C) := Finset.sum_le_card_nsmul _ _ _ fun b _ =>
      (norm_sub_le _ _).trans (add_le_add (hz b b a) (hz b a b))
    _ = _ := by
      have hs : s.card = 2 := by
        rw [show s = Finset.univ.erase a from rfl, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin]
      rw [hs, two_smul]
      unfold C mErr
      ring

/-- Błąd całego generatora w normie operatorowej na parze amplitud. -/
theorem m_bound (N : ℕ) (k : K) :
    ‖mGen (sim N k) - mGen (freq k)‖ ≤ mErr k * meshH N ^ 2 := by
  have hC := mul_nonneg (mErr_nonneg k) (sq_nonneg (meshH N))
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u => ?_
  have hU := mul_nonneg hC (norm_nonneg u)
  rw [sub_apply, mGen_apply, mGen_apply, Prod.norm_def, max_le_iff]
  refine ⟨?_, (pi_norm_le_iff_of_nonneg hU).mpr fun a => ?_⟩
  · simpa only [mRhs, Prod.fst_sub, sub_self, norm_zero] using hU
  · exact (m_row_bound N k u.1 a).trans (mul_le_mul_of_nonneg_left (norm_fst_le u) hC)

/-! ## Prawo Gaussa i próżnia optyczna -/

/-- Obraz symbolu magnetycznego jest poprzeczny do użytego pędu.
Dotyczy to zarówno `freq k`, jak i `sim N k`. -/
theorem m_curl_transverse (p : Y) (u : Pol) :
    ∑ a, (p a : ℂ) * curlSq p u a = 0 := by
  simp only [curlSq, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [sub_eq_zero, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Poprzeczność zespolona jest równoważna zerowej dywergencji obu kwadratur.
Przy aliasowaniu nie wolno w kierunku odwrotnym testować tylko jednej z nich. -/
theorem m_gauss_iff (N : ℕ) (k : K) (u : Pol) :
    (divergence (gridLinkMode N k u) = 0 ∧
     divergence (gridLinkMode N k ((-Complex.I) • u)) = 0) ↔
      (∑ a, (sim N k a : ℂ) * u a) = 0 := by
  have he : center N k ((-Complex.I) • u) = (-Complex.I) • center N k u := by
    funext a
    simp only [center, Pi.smul_apply, smul_eq_mul]
    ring
  rw [gridLinkMode, gridLinkMode, he, Maxwell.both_quadratures, ← Maxwell.transverse_iff,
    LinearMap.mem_ker, m_divTest, neg_eq_zero]
  simp only [mul_eq_zero, Complex.ofReal_eq_zero, (hpos N).ne', Complex.I_ne_zero, false_or]

/-- Przy q = 0 poprzeczność amplitudy elektrycznej wystarcza dla dowolnego
spinora i tła. Skala c obejmuje w szczególności fizyczne próbkowanie przez h². -/
theorem m_gauss (N : ℕ) (k : K) (u : Pol) (hu : (∑ a, (sim N k a : ℂ) * u a) = 0)
    (c : ℝ) (bg : X N → ℝ) (ψ : DiracField (uniformDims N)) :
    gaussDW 0 bg ψ (c • gridLinkMode N k u) = 0 := by
  have hd := ((m_gauss_iff N k u).mpr hu).1
  funext x
  have hs : divergence (c • gridLinkMode N k u) x = c * divergence (gridLinkMode N k u) x := by
    simp only [divergence, diff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub]
  simp [gaussDW, hs, hd]

/-- Dla każdego ustalonego N i k istnieje niezerowa amplituda elektryczna
poprzeczna jednocześnie do pędu ciągłego i siatkowego. Amplituda może zależeć od N. -/
theorem m_common_transverse (N : ℕ) (k : K) :
    ∃ u : Pol, u ≠ 0 ∧ (∑ a, (freq k a : ℂ) * u a) = 0 ∧
      (∑ a, (sim N k a : ℂ) * u a) = 0 := by
  let row (p : Y) : Pol →ₗ[ℂ] ℂ := {
    toFun := fun u => ∑ a, (p a : ℂ) * u a
    map_add' := by intro u v; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c u
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring }
  let D := (row (freq k)).prod (row (sim N k))
  by_contra hn
  have hi : Function.Injective D := by
    intro u v huv
    have hz : D (u - v) = 0 := by rw [map_sub, huv, sub_self]
    by_contra hne
    exact hn ⟨u - v, sub_ne_zero.mpr hne, congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  have h := LinearMap.finrank_le_finrank_of_injective hi
  norm_num [Pol, Module.finrank_pi, Module.finrank_prod] at h

/-- Dla jednostkowych wag plakietek operator Plebańskiego ma ten sam pełny symbol. -/
theorem m_optical_grid (N : ℕ) (k : K) (u : Pol) :
    opticalCurlB (fun _ _ _ => 1) (gridLinkMode N k u) =
      (meshH N ^ 2) • gridLinkMode N k (curlSq (sim N k) u) :=
  (opticalCurlB_vacuum _).trans (m_grid N k u)

/-- Dla jednostkowej przenikalności na łączach obowiązuje ta sama dywergencja. -/
theorem m_optical_div (N : ℕ) (k : K) (u : Pol) (x : X N) :
    opticalGauss (fun _ _ => 1) (gridLinkMode N k u) x =
      meshH N * ((Complex.I * (∑ a, (sim N k a : ℂ) * u a)) * planeWave k x).re := by
  simpa only [opticalGauss, one_mul] using m_div N k u x

end SeedCore.L6_FourierSymbols.Fourier
end

namespace SeedCore.L6_FourierSymbols

/-! ## Audyt zależności -/

#print axioms Fourier.K
#print axioms Fourier.Pol
#print axioms Fourier.EM
#print axioms Fourier.freq
#print axioms Fourier.phase
#print axioms Fourier.mid
#print axioms Fourier.angle
#print axioms Fourier.center
#print axioms Fourier.sid
#print axioms Fourier.sim
#print axioms Fourier.massN
#print axioms Fourier.dHam
#print axioms Fourier.dRhs
#print axioms Fourier.curlSq
#print axioms Fourier.mRhs
#print axioms Fourier.atSpin
#print axioms Fourier.atLink
#print axioms Fourier.gridSpin
#print axioms Fourier.gridLinkMode
#print axioms Fourier.angle_eq
#print axioms Fourier.DSweyl
#print axioms Fourier.d_ham_blocks
#print axioms Fourier.dGen
#print axioms Fourier.dGen_apply
#print axioms Fourier.d_symbol_scaled
#print axioms Fourier.d_neutral
#print axioms Fourier.d_grid
#print axioms Fourier.d_pauli_norm
#print axioms Fourier.d_weyl_bound
#print axioms Fourier.d_gen_sub
#print axioms Fourier.d_op_bound
#print axioms Fourier.d_mass_lower
#print axioms Fourier.d_mass_exact
#print axioms Fourier.DSkinErr
#print axioms Fourier.DSwilsonErr
#print axioms Fourier.dErr
#print axioms Fourier.dErr_nonneg
#print axioms Fourier.d_sid_bound
#print axioms Fourier.d_mass_bound
#print axioms Fourier.d_kinetic_bound
#print axioms Fourier.d_wilson_bound
#print axioms Fourier.d_bound_split
#print axioms Fourier.d_bound
#print axioms Fourier.d_mass_ratio
#print axioms Fourier.d_mass_limit
#print axioms Fourier.d_error_limit
#print axioms Fourier.d_wilsonErr_eq_zero
#print axioms Fourier.d_weyl_hermitian
#print axioms Fourier.d_ham_hermitian
#print axioms Fourier.d_gen_skew
#print axioms Fourier.d_weyl_sq
#print axioms Fourier.d_ham_sq
#print axioms Fourier.d_gen_sq
#print axioms Fourier.mGen
#print axioms Fourier.mGen_apply
#print axioms Fourier.m_hsim
#print axioms Fourier.m_forward
#print axioms Fourier.m_divTest
#print axioms Fourier.m_block
#print axioms Fourier.m_grid
#print axioms Fourier.m_div
#print axioms Fourier.m_freq_le
#print axioms Fourier.m_sim_abs
#print axioms Fourier.m_sim_sub
#print axioms Fourier.m_coeff_bound
#print axioms Fourier.mErr
#print axioms Fourier.mErr_nonneg
#print axioms Fourier.m_row_bound
#print axioms Fourier.m_bound
#print axioms Fourier.m_curl_transverse
#print axioms Fourier.m_gauss_iff
#print axioms Fourier.m_gauss
#print axioms Fourier.m_common_transverse
#print axioms Fourier.m_optical_grid
#print axioms Fourier.m_optical_div

end SeedCore.L6_FourierSymbols
