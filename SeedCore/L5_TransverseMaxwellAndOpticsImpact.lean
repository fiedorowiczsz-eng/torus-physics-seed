import SeedCore.L5_DiracMaxwellPhysics
import SeedCore.L5_OpticalMaxwellLattice
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import SeedCore.L5_WeakFieldOpticsIntegrals
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fala 30B · I.5 i I.6 · widmo poprzeczne oraz pochodne optyczne

Oba sektory są rozłączne. Krok czasowy na kracie nie wyprowadza profilu
radialnego ani prostoliniowego przybliżenia dla promienia.
-/

/-!
## 29.a–d. Próżnia na trójosiowym torusie SEED. 29.e. Identyfikacja z dwóch gęstości

Okresy są dodatnie, krok przestrzenny i obie wagi wynoszą 1. Przednia różnica ma
mnożnik `d = exp(i k) - 1`, dywergencja SEED ma mnożnik `-d†`, a `lap` jest dodatni.
Pola fizyczne są rzeczywiste. Wymiar nad ℂ dotyczy włókna amplitud przed wzięciem
części rzeczywistej. W 29.e osobno ustalamy model odpowiedzi przy ustalonym tle.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_OpticalMaxwellLattice
open Filter Topology

/-! ### 29.a. Symbol całego włókna i jego związek z kratą -/

/-- 29.a. Mod jest klasą reszt osobno na każdej z trzech osi. -/
abbrev Mode (n : Fin 3 → ℕ) := (a : Fin 3) → ZMod (n a)

/-- 29.a. Redukcja dowolnego indeksu SEED, również ujemnego. -/
def modeOf (n : Fin 3 → ℕ) (k : Fin 3 → ℤ) : Mode n := fun a => k a

variable {n : Fin 3 → ℕ}

/-- 29.a. Nieujemny indeks całkowity dla `planeWave`, `profile3D` i `waveOmega3D`. -/
def index (m : Mode n) : Fin 3 → ℤ := fun a => (m a).val

section Grid
variable [∀ a, NeZero (n a)]

/-- 29.a. Wybór indeksu nie zmienia modu. -/
theorem modeOf_index (m : Mode n) : modeOf n (index m) = m := by
  funext a
  simp [modeOf, index]

/-- 29.a. Mnożnik przedniej różnicy dla znaku fazy z `planeWave`. -/
def forward (m : Mode n) (a : Fin 3) : ℂ := ZMod.stdAddChar (m a) - 1

/-- 29.a. Wartość własna dodatniego laplasjanu, wyrażona bez wyboru reprezentanta. -/
def symbolSq (m : Mode n) : ℝ := ∑ a, Complex.normSq (forward m a)

/-- 29.a. Hermitowski wiersz `d†`. Dywergencja działa z przeciwnym znakiem. -/
def divTest (m : Mode n) : (Fin 3 → ℂ) →ₗ[ℂ] ℂ where
  toFun p := ∑ a, star (forward m a) * p a
  map_add' p u := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- 29.a. Pełny symbol magnetyczny `s I - d d†`, łącznie z kierunkiem podłużnym. -/
def block (m : Mode n) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  (symbolSq m : ℂ) • LinearMap.id - (divTest m).smulRight (forward m)

/-- 29.a. Jawna postać wiersza symbolu. -/
theorem block_apply (m : Mode n) (p : Fin 3 → ℂ) (a : Fin 3) :
    block m p a = (symbolSq m : ℂ) * p a - forward m a * divTest m p := by
  change (symbolSq m : ℂ) * p a - divTest m p * forward m a = _
  rw [mul_comm (divTest m p)]

/-- 29.a. Mnożnik jest zgodny z kanonicznym `rot (waveNum k a)`. -/
theorem forward_modeOf (k : Fin 3 → ℤ) (a : Fin 3) :
    forward (modeOf n k) a = rot (waveNum (n := n) k a) - 1 := by
  exact congrArg (· - 1) (SeedAlternatives.sampled_rotation (n a) (k a))

/-- 29.a. Zanik pojedynczej różnicy rozpoznaje dokładnie zerową resztę. -/
theorem forward_eq_zero_iff (m : Mode n) (a : Fin 3) : forward m a = 0 ↔ m a = 0 := by
  rw [forward, sub_eq_zero, ← (ZMod.stdAddChar (N := n a)).map_zero_eq_one,
    ZMod.injective_stdAddChar.eq_iff]

/-- 29.a, 29.b. Kwadrat modułu `d` ma dokładnie normalizację SEED. -/
theorem forward_normSq (k : Fin 3 → ℤ) (a : Fin 3) :
    Complex.normSq (forward (modeOf n k) a) =
      (2 * Real.sin (waveNum (n := n) k a / 2)) ^ 2 := by
  rw [forward_modeOf]
  generalize waveNum (n := n) k a = u
  have hc : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
      Real.cos_two_mul_eq_one_sub (u / 2)
  simp only [Complex.normSq_apply, rot, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  linear_combination Real.cos_sq_add_sin_sq u - 2 * hc

/-- 29.a, 29.b. Zgodność całego symbolu skalarnego z dyspersją SEED. -/
theorem symbolSq_modeOf (k : Fin 3 → ℤ) :
    symbolSq (modeOf n k) = waveDispersionSq3D n k :=
  Finset.sum_congr rfl fun a _ => forward_normSq k a

/-- 29.b. Kwadrat częstości ciągłej dla dowolnego indeksu całkowitego. -/
theorem omega_sq (k : Fin 3 → ℤ) :
    waveOmega3D n k ^ 2 = symbolSq (modeOf n k) := by
  rw [symbolSq_modeOf, waveOmega3D]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- 29.b. Dowolny niezerowy mod ma dodatni symbol na torusie prostokątnym. -/
theorem symbolSq_pos (m : Mode n) (hm : m ≠ 0) : 0 < symbolSq m := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hm
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨a, Finset.mem_univ _, Complex.normSq_pos.mpr (mt (forward_eq_zero_iff m a).mp ha)⟩

/-- 29.a. Sprzężenie w wierszu poprzecznym daje `d†d = s`. -/
theorem divTest_forward (m : Mode n) : divTest m (forward m) = (symbolSq m : ℂ) := by
  simp [divTest, symbolSq, Complex.normSq_eq_conj_mul_self]

/-- 29.a. Ślad po trzech składowych pojedynczego włókna. -/
theorem block_trace (m : Mode n) :
    ∑ a, block m (Pi.single a 1) a = 2 * (symbolSq m : ℂ) := by
  have h (a : Fin 3) : divTest m (Pi.single a 1) = star (forward m a) := by
    simp [divTest, Pi.single_apply]
  have e : ∑ a, forward m a * star (forward m a) = (symbolSq m : ℂ) := by
    rw [← divTest_forward]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  simp only [block_apply, h, Pi.single_eq_same, mul_one, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e]
  push_cast
  ring

/-- 29.a. Pochodna energii SEED przy stałym polu elektrycznym. Kwadrat obiegu
i współczynnik 1/2 dla każdej nieuporządkowanej pary osi są częścią `emEnergy`. -/
theorem magnetic_variation (A E B : LinkArray n) :
    HasDerivAt (fun t : ℝ => emEnergy (A + t • B) E) (dotLinks B (magnetic A)) 0 := by
  have hf (a b : Fin 3) (x : Sites n) :
      HasDerivAt (fun t : ℝ => flux (A + t • B) a b x) (flux B a b x) 0 := by
    have e : (fun t : ℝ => flux (A + t • B) a b x) =
        fun t => flux A a b x + t * flux B a b x := by
      funext t
      simp only [flux, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (flux B a b x)).const_add (flux A a b x))
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    (((hf 0 1 x).fun_pow 2).add ((hf 0 2 x).fun_pow 2)).add
      ((hf 1 2 x).fun_pow 2)).div_const 2
  unfold emEnergy dotLinks
  rw [magnetic_variation_identity]
  refine (h.const_add _).congr_deriv ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [zero_smul, add_zero]
  ring

/-- 29.a. Włożenie pola skalarnego w jedną składową pola łączy. -/
def axisField (a : Fin 3) (f : ScalarField n) : LinkArray n :=
  fun b => if b = a then f else 0

/-- 29.a. Blok diagonalny jako operator na funkcjach na `Sites n`. -/
theorem diagonal_block (f : ScalarField n) (a : Fin 3) (x : Sites n) :
    magnetic (axisField a f) a x = lap f x - diff a (electro f a) x := by
  have hd : divergence (axisField a f) = diff a f := by
    funext y
    unfold divergence
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · simp [axisField]
    · intro b _ hb
      simp [axisField, hb, diff]
  rw [curl_lap_identity, hd, show axisField a f a = f by simp [axisField]]
  simp only [diff, electro, after_before, before_after]
  ring

/-- 29.a. Ślad po blokach łączy, bez sumowania po węzłach i bez założenia falowego. -/
theorem trace_law (f : ScalarField n) (x : Sites n) :
    (∑ a, magnetic (axisField a f) a x) = 2 * lap f x := by
  simp only [diagonal_block, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change ((3 : ℕ) : ℝ) * lap f x - lap f x = 2 * lap f x
  push_cast
  ring

private theorem phase_origin (k : Fin 3 → ℤ) :
    planeWave (n := n) k 0 = 1 := by
  simp [planeWave, modePhase]

private theorem phase_after (k : Fin 3 → ℤ) (a : Fin 3) (x : Sites n) :
    planeWave k (after a x) =
      rot (waveNum (n := n) k a) * planeWave k x := by
  have factor (y : Sites n) : planeWave k y =
      modePhase k a y * ∏ b ∈ Finset.univ.erase a, modePhase k b y :=
    (Finset.mul_prod_erase _ (fun b => modePhase k b y) (Finset.mem_univ a)).symm
  have ha : modePhase k a (after a x) =
      rot (waveNum (n := n) k a) * modePhase k a x := by
    unfold modePhase after waveNum
    rw [Function.update_self, map_add, map_one, mul_add, mul_one, AddChar.map_add_eq_mul,
      mul_comm, SeedAlternatives.sampled_rotation]
  rw [factor, factor, ha, mul_assoc]
  refine congrArg (fun z => rot (waveNum (n := n) k a) * (modePhase k a x * z)) ?_
  refine Finset.prod_congr rfl fun b hb => ?_
  unfold modePhase after
  rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]

private theorem phase_before (k : Fin 3 → ℤ) (a : Fin 3) (x : Sites n) :
    planeWave k (before a x) =
      star (rot (waveNum (n := n) k a)) * planeWave k x := by
  have h := phase_after k a (before a x)
  rw [after_before] at h
  rw [h, ← mul_assoc, rot_star_mul_self, one_mul]

/-- 29.a. Dywergencja rzeczywistej fali, z jawnym znakiem wiersza hermitowskiego. -/
theorem profile_divergence (k : Fin 3 → ℤ) (p : Fin 3 → ℂ) (x : Sites n) :
    divergence (profile3D k p) x = (-(divTest (modeOf n k) p) * planeWave k x).re := by
  change (∑ a, diff a (profile3D k p a) x) =
    ((-(∑ a, star (forward (modeOf n k) a) * p a)) * planeWave k x).re
  rw [← Finset.sum_neg_distrib, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold diff profile3D
  rw [← Complex.sub_re, phase_before, forward_modeOf, star_sub, star_one]
  congr 1
  ring

/-- 29.a. Pełny symbol `C* C` na rzeczywistym `profile3D` dla każdej polaryzacji
zespolonej. Nie zakładamy poprzeczności ani niezerowości modu. -/
theorem full_symbol (k : Fin 3 → ℤ) (p : Fin 3 → ℂ) :
    magnetic (profile3D (n := n) k p) = profile3D k (block (modeOf n k) p) := by
  funext a x
  rw [curl_lap_identity, profile3D_lap, ← symbolSq_modeOf, electro,
    profile_divergence, profile_divergence, phase_after]
  unfold profile3D
  rw [block_apply, forward_modeOf]
  have hr (r : ℝ) (z : ℂ) : r * z.re = ((r : ℂ) * z).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hr, ← Complex.sub_re, ← Complex.neg_re, ← Complex.sub_re]
  congr 1
  ring

/-- 29.a. Wariacja energii na całym włóknie, testowana dowolnym polem rzeczywistym. -/
theorem variation_symbol (k : Fin 3 → ℤ) (p : Fin 3 → ℂ) (E B : LinkArray n) :
    HasDerivAt (fun t : ℝ => emEnergy (profile3D k p + t • B) E)
      (dotLinks B (profile3D k (block (modeOf n k) p))) 0 := by
  rw [← full_symbol]
  exact magnetic_variation _ _ _

/-- 29.a. Ten sam wynik dla całkowitej energii Diraca–Wilsona–Maxwella
w sektorze zerowej materii. Wszystkie trzy parametry mogą być dowolne. -/
theorem vacuum_total_variation (mass r q : ℝ) (k : Fin 3 → ℤ) (p : Fin 3 → ℂ)
    (E B : LinkArray n) :
    HasDerivAt (fun t : ℝ => totalEnergy mass r q 0 (profile3D k p + t • B) E)
      (dotLinks B (profile3D k (block (modeOf n k) p))) 0 := by
  have he (A : LinkArray n) : totalEnergy mass r q 0 A E = emEnergy A E := by
    simp [totalEnergy, matterEnergy, diracInner, pairInner]
  simp_rw [he]
  exact variation_symbol k p E B

/-! ### 29.b. Podprzestrzeń poprzeczna oraz polaryzacje SEED -/

/-- 29.a, 29.b. Jądro wiersza jest dokładnie poprzecznością SEED. -/
theorem transverse_iff (k : Fin 3 → ℤ) (p : Fin 3 → ℂ) :
    p ∈ LinearMap.ker (divTest (modeOf n k)) ↔ IsTransversePol n k p := by
  rw [LinearMap.mem_ker, IsTransversePol]
  have h : divTest (modeOf n k) p =
      -(∑ a, (1 - rot (-waveNum (n := n) k a)) * p a) := by
    change (∑ a, star (forward (modeOf n k) a) * p a) = _
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [forward_modeOf, star_sub, star_one, SeedAlternatives.rot_reverse]
    ring
  rw [h, neg_eq_zero]

/-- 29.a, 29.b. Obie rzeczywiste kwadratury wykrywają cały warunek zespolony,
także dla modów samosprzężonych, np. przy okresie 2. -/
theorem both_quadratures (k : Fin 3 → ℤ) (p : Fin 3 → ℂ) :
    (divergence (profile3D (n := n) k p) = 0 ∧
     divergence (profile3D (n := n) k ((-Complex.I) • p)) = 0) ↔
      IsTransversePol n k p := by
  rw [← transverse_iff, LinearMap.mem_ker]
  constructor
  · rintro ⟨h, g⟩
    have hr := congrFun h 0
    have hi := congrFun g 0
    simp [profile_divergence, phase_origin, map_smul] at hr hi
    exact Complex.ext hr hi
  · intro h
    constructor <;> funext x <;> simp [profile_divergence, map_smul, h]

/-- 29.a. Obraz pełnego symbolu jest poprzeczny. -/
theorem block_transverse (m : Mode n) (p : Fin 3 → ℂ) : divTest m (block m p) = 0 := by
  change divTest m ((symbolSq m : ℂ) • p - divTest m p • forward m) = _
  rw [map_sub, map_smul, map_smul, divTest_forward, smul_eq_mul, smul_eq_mul,
    mul_comm, sub_self]

/-- 29.a, 29.b. Na jądrze wiersza `d†` symbol działa przez skalar `s`. -/
theorem block_on_transverse (m : Mode n) (p : Fin 3 → ℂ) (hp : divTest m p = 0) :
    block m p = (symbolSq m : ℂ) • p := by
  funext a
  rw [block_apply, hp, mul_zero, sub_zero]
  rfl

/-- 29.a. Przy niezerowym modzie jądro symbolu to dokładnie kierunek podłużny. -/
theorem block_kernel_iff (m : Mode n) (hm : m ≠ 0) (p : Fin 3 → ℂ) :
    block m p = 0 ↔ ∃ z : ℂ, p = z • forward m := by
  have hs := Complex.ofReal_ne_zero.mpr (symbolSq_pos m hm).ne'
  constructor
  · intro h
    refine ⟨divTest m p / (symbolSq m : ℂ), ?_⟩
    funext a
    have g := congrFun h a
    rw [block_apply, Pi.zero_apply] at g
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination g
  · rintro ⟨z, rfl⟩
    funext a
    rw [block_apply, map_smul, divTest_forward, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Pi.zero_apply]
    ring

/-- 29.b. Każda niezerowa wartość własna jest równa `s` i wymusza poprzeczność. -/
theorem nonzero_eigenpair_iff (m : Mode n) (p : Fin 3 → ℂ) (hp : p ≠ 0)
    (w : ℂ) (hw : w ≠ 0) :
    block m p = w • p ↔ divTest m p = 0 ∧ w = (symbolSq m : ℂ) := by
  constructor
  · intro h
    have ht := block_transverse m p
    rw [h, map_smul, smul_eq_mul] at ht
    have hz := (mul_eq_zero.mp ht).resolve_left hw
    rw [block_on_transverse m p hz] at h
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hp
    exact ⟨hz, mul_right_cancel₀ (show p a ≠ 0 from ha) (congrFun h.symm a)⟩
  · rintro ⟨hz, rfl⟩
    exact block_on_transverse m p hz

/-- 29.b. Dokładnie dwie zespolone polaryzacje dla każdego niezerowego modu.
Surjektywność wiersza wynika z `d†d > 0`. -/
theorem transverse_finrank (m : Mode n) (hm : m ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (divTest m)) = 2 := by
  have sur : Function.Surjective (divTest m) := by
    intro z
    have hs := Complex.ofReal_ne_zero.mpr (symbolSq_pos m hm).ne'
    refine ⟨(z / (symbolSq m : ℂ)) • forward m, ?_⟩
    rw [map_smul, divTest_forward, smul_eq_mul, div_mul_cancel₀ _ hs]
  have h := (divTest m).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, Module.finrank_pi, Fintype.card_fin,
    CommSemiring.finrank_self] at h
  omega

/-- 29.b. Bez dostarczania wektorów z zewnątrz otrzymujemy dwóch niezależnych
świadków z `exists_two_indep_transverse_pols` we właściwym dwuwymiarowym jądrze. -/
theorem two_seed_polarizations (k : Fin 3 → ℤ) (hk : modeOf n k ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (divTest (modeOf n k))) = 2 ∧
    ∃ p u : Fin 3 → ℂ, IsTransversePol n k p ∧ IsTransversePol n k u ∧
      (∀ α β : ℂ, α • p + β • u = 0 → α = 0 ∧ β = 0) := by
  refine ⟨transverse_finrank _ hk, exists_two_indep_transverse_pols k ?_⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hk
  refine ⟨a, ?_⟩
  intro h
  apply ha
  apply (forward_eq_zero_iff (modeOf n k) a).mp
  have e : star (forward (modeOf n k) a) = 0 := by
    rw [forward_modeOf, star_sub, star_one, SeedAlternatives.rot_reverse]
    exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm
  exact star_eq_zero.mp e

/-- 29.b, 29.e. Każdy niezerowy mod dopuszcza polaryzację z rzeczywistym
odczytem jednostkowym na wybranej składowej w początku torusa. -/
theorem normalized_exists (k : Fin 3 → ℤ) (hk : modeOf n k ≠ 0) :
    ∃ (p : Fin 3 → ℂ) (a : Fin 3), IsTransversePol n k p ∧
      profile3D (n := n) k p a 0 = 1 := by
  have hf : 0 < Module.finrank ℂ (LinearMap.ker (divTest (modeOf n k))) := by
    rw [transverse_finrank _ hk]
    norm_num
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hf
  have hn : (v : Fin 3 → ℂ) ≠ 0 := fun h => hv (Subtype.ext h)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hn
  have h : (v : Fin 3 → ℂ) a ≠ 0 := ha
  refine ⟨((v : Fin 3 → ℂ) a)⁻¹ • (v : Fin 3 → ℂ), a, ?_, ?_⟩
  · exact (transverse_iff _ _).mp (Submodule.smul_mem _ _ v.property)
  · simp [profile3D, phase_origin, h]

/-- 29.b, 29.c. W przypadku zerowym wszystkie trzy amplitudy są dopuszczalne,
symbol i częstość znikają, a rzeczywisty profil jest stały. -/
theorem constant_sector (k : Fin 3 → ℤ) (hk : modeOf n k = 0) :
    Module.finrank ℂ (LinearMap.ker (divTest (modeOf n k))) = 3 ∧
    block (modeOf n k) = 0 ∧ waveOmega3D n k = 0 ∧
    ∀ (p : Fin 3 → ℂ) (a : Fin 3) (x : Sites n), profile3D k p a x = (p a).re := by
  have hd : forward (modeOf n k) = 0 := by
    funext a
    exact (forward_eq_zero_iff _ _).mpr (congrFun hk a)
  have ht : divTest (modeOf n k) = 0 := by
    apply LinearMap.ext
    intro p
    simp [divTest, hd]
  have hs : symbolSq (modeOf n k) = 0 := by simp [symbolSq, hd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ht, LinearMap.ker_zero, finrank_top, Module.finrank_pi, Fintype.card_fin]
  · apply LinearMap.ext
    intro p
    funext a
    simp [block_apply, hd, hs]
  · exact sq_eq_zero_iff.mp ((omega_sq (n := n) k).trans hs)
  · have he (i : Fin 3) : (k i : ZMod (n i)) = 0 := congrFun hk i
    intro p a x
    simp [profile3D, planeWave, modePhase, he]

end Grid

/-! ### 29.b. Dyspersja przestrzenna dla dowolnych reprezentantów modulo 2π -/

/-- 29.b. Kwadrat euklidesowej długości pędu. -/
def radiusSq (ξ : Fin 3 → ℝ) : ℝ := ∑ a, ξ a ^ 2

/-- 29.b. Niezależne przesunięcie każdej współrzędnej o całkowitą wielokrotność 2π. -/
def Represents (m : Mode n) (ξ : Fin 3 → ℝ) : Prop :=
  ∀ a, ∃ z : ℤ, ξ a = waveNum (n := n) (index m) a + z * (2 * Real.pi)

private theorem component_error (u : ℝ) :
    0 ≤ u ^ 2 - 4 * Real.sin (u / 2) ^ 2 ∧
    u ^ 2 - 4 * Real.sin (u / 2) ^ 2 ≤ u ^ 4 / 12 := by
  constructor
  · have e : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := Real.sin_sq_le_sq
    linarith
  · let t := u / 2
    have e : |t + Real.sin t| ≤ 2 * |t| :=
      (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_abs (x := t)])
    calc
      _ = 4 * ((t - Real.sin t) * (t + Real.sin t)) := by unfold t; ring
      _ ≤ 4 * |(t - Real.sin t) * (t + Real.sin t)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      _ ≤ 4 * (|t| ^ 3 / 6 * (2 * |t|)) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.abs_sub_sin_le t) e (abs_nonneg _) (by positivity)) (by norm_num)
      _ = (|t| ^ 2) ^ 2 * (4 / 3) := by ring
      _ = u ^ 4 / 12 := by rw [sq_abs]; unfold t; ring

section Dispersion
variable [∀ a, NeZero (n a)]

/-- 29.b. Każdy indeks całkowity SEED, także ujemny, daje dopuszczalnego reprezentanta. -/
theorem waveNum_represents (k : Fin 3 → ℤ) :
    Represents (modeOf n k) (waveNum (n := n) k) := by
  intro a
  have e : (index (modeOf n k) a : ZMod (n a)) = (k a : ZMod (n a)) :=
    congrFun (modeOf_index (modeOf n k)) a
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
  have h : (k a : ℝ) - (index (modeOf n k) a : ℝ) = (n a : ℝ) * (z : ℝ) := by
    exact_mod_cast hz
  have hn : (n a : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (n a)
  refine ⟨z, ?_⟩
  unfold waveNum
  field_simp
  linear_combination h

/-- 29.b. Dokładna wartość na całej klasie reprezentantów. -/
theorem symbol_representative (m : Mode n) (ξ : Fin 3 → ℝ) (hξ : Represents m ξ) :
    symbolSq m = 4 * ∑ a, Real.sin (ξ a / 2) ^ 2 := by
  have h := symbolSq_modeOf (n := n) (index m)
  rw [modeOf_index] at h
  rw [h, waveDispersionSq3D, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨z, hz⟩ := hξ a
  have half (u : ℝ) : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
      Real.cos_two_mul_eq_one_sub (u / 2)
  have hc : Real.cos (ξ a) = Real.cos (waveNum (n := n) (index m) a) := by
    rw [hz, Real.cos_add_int_mul_two_pi]
  rw [half, half] at hc
  linarith

/-- 29.b. Najpierw oszacowanie kierunkowe przez sumę czwartych potęg,
następnie jednolite przez czwartą potęgę długości, bez ograniczenia na kąt. -/
theorem directional_error (m : Mode n) (ξ : Fin 3 → ℝ) (hξ : Represents m ξ) :
    0 ≤ radiusSq ξ - symbolSq m ∧
    radiusSq ξ - symbolSq m ≤ (∑ a, ξ a ^ 4) / 12 ∧
    (∑ a, ξ a ^ 4) / 12 ≤ (radiusSq ξ) ^ 2 / 12 := by
  rw [symbol_representative m ξ hξ, radiusSq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun a _ => (component_error (ξ a)).1, ?_, ?_⟩
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun a _ => (component_error (ξ a)).2
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [sq (∑ a, ξ a ^ 2), Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [show ξ a ^ 4 = ξ a ^ 2 * ξ a ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun b => ξ b ^ 2)
      (fun _ _ => sq_nonneg _) ha) (sq_nonneg _)

/-- 29.b. Dla częstości SEED w czasie ciągłym `0 ≤ |ξ|² - ω² ≤ |ξ|⁴ / 12`. -/
theorem dispersion_bound (k : Fin 3 → ℤ) (ξ : Fin 3 → ℝ)
    (hξ : Represents (modeOf n k) ξ) :
    0 ≤ radiusSq ξ - waveOmega3D n k ^ 2 ∧
    radiusSq ξ - waveOmega3D n k ^ 2 ≤ radiusSq ξ ^ 2 / 12 := by
  obtain ⟨h, g, j⟩ := directional_error _ _ hξ
  rw [omega_sq]
  exact ⟨h, g.trans j⟩

/-- 29.b. Dwa wymiary, oszacowanie i rzeczywista dynamika SEED z prawem Gaussa
dla każdej dopuszczalnej polaryzacji przy zerowej materii i tle. -/
theorem with_flow (k : Fin 3 → ℤ) (ξ : Fin 3 → ℝ) (hk : modeOf n k ≠ 0)
    (hξ : Represents (modeOf n k) ξ) (mass r q : ℝ) :
    Module.finrank ℂ (LinearMap.ker (divTest (modeOf n k))) = 2 ∧
    (0 ≤ radiusSq ξ - waveOmega3D n k ^ 2 ∧
      radiusSq ξ - waveOmega3D n k ^ 2 ≤ radiusSq ξ ^ 2 / 12) ∧
    ∀ p ∈ LinearMap.ker (divTest (modeOf n k)),
      DiracMaxwellDynamics (n := n) mass r q (fun _ _ => (0, 0))
        (maxwellWave3DA k p) (maxwellWave3DE k p) ∧
      ∀ t, gaussDW q 0 (fun _ => (0, 0)) (maxwellWave3DE (n := n) k p t) = 0 := by
  refine ⟨transverse_finrank _ hk, dispersion_bound k ξ hξ, fun p hp => ?_⟩
  obtain ⟨hd, hg, _⟩ := maxwellWave3D_witness mass r q k p ((transverse_iff _ _).mp hp)
  exact ⟨hd, hg⟩

private theorem relative_error (m : Mode n) (ξ : Fin 3 → ℝ)
    (hm : m ≠ 0) (hξ : Represents m ξ) :
    1 - radiusSq ξ / 12 ≤ symbolSq m / radiusSq ξ ∧ symbolSq m / radiusSq ξ ≤ 1 := by
  obtain ⟨h, g, j⟩ := directional_error _ _ hξ
  have hr : 0 < radiusSq ξ := by linarith [symbolSq_pos m hm]
  exact ⟨(le_div_iff₀ hr).mpr (by nlinarith), (div_le_iff₀ hr).mpr (by linarith)⟩

end Dispersion

/-- 29.b. Granica długofalowa wzdłuż dowolnej rodziny torusów i reprezentantów
modów niezerowych. Jest to iloraz fazowy ω/|ξ|, bez twierdzenia o transporcie pakietu. -/
theorem long_wave_limit {α : Type*} {f : Filter α} {periods : α → Fin 3 → ℕ}
    [∀ j a, NeZero (periods j a)] (k : α → Fin 3 → ℤ) (ξ : α → Fin 3 → ℝ)
    (hk : ∀ j, modeOf (periods j) (k j) ≠ 0)
    (hξ : ∀ j, Represents (modeOf (periods j) (k j)) (ξ j))
    (h : Tendsto (fun j => radiusSq (ξ j)) f (𝓝 0)) :
    Tendsto (fun j => waveOmega3D (periods j) (k j) / Real.sqrt (radiusSq (ξ j))) f (𝓝 1) ∧
    Tendsto (fun j => waveOmega3D (periods j) (k j)) f (𝓝 0) := by
  let s := fun j => symbolSq (modeOf (periods j) (k j))
  have hs (j) : 0 ≤ s j := (symbolSq_pos _ (hk j)).le
  have hw (j) : waveOmega3D (periods j) (k j) = Real.sqrt (s j) := by
    rw [waveOmega3D, ← symbolSq_modeOf]
  have low : Tendsto (fun j => 1 - radiusSq (ξ j) / 12) f (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h.div_const 12)
  have bounds (j) := relative_error _ _ (hk j) (hξ j)
  have hr : Tendsto (fun j => s j / radiusSq (ξ j)) f (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
      (fun j => (bounds j).1) (fun j => (bounds j).2)
  have hz : Tendsto s f (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h hs
      (fun j => sub_nonneg.mp (directional_error _ _ (hξ j)).1)
  simp_rw [hw]
  exact ⟨by simpa only [fun j => Real.sqrt_div (hs j) (radiusSq (ξ j)), Real.sqrt_one]
              using hr.sqrt, by simpa using hz.sqrt⟩

/-! ### 29.b. Krok czasowy SEED z jednostkowymi wagami -/

/-- 29.b. Obie amplitudy w symetrycznym kroku dla `A' = -E`, `E' = s A`. -/
def amplitudeStep (s h : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  let a := u.1 - h / 2 * u.2
  let e := u.2 + h * (s * a)
  (a - h / 2 * e, e)

/-- 29.b. Rekurencja obowiązuje dla dowolnych amplitud początkowych i każdego
rzeczywistego kroku. W tym miejscu nie wymaga jeszcze istnienia częstości. -/
theorem amplitude_recurrence (s h : ℝ) (u : ℝ × ℝ) (j : ℕ) :
    let v := fun l => (amplitudeStep s h)^[l] u
    (v (j + 2)).1 + (v j).1 = (2 - h ^ 2 * s) * (v (j + 1)).1 ∧
    (v (j + 2)).2 + (v j).2 = (2 - h ^ 2 * s) * (v (j + 1)).2 := by
  simp only [Function.iterate_succ_apply', amplitudeStep]
  constructor <;> ring

/-- 29.b. Główna rzeczywista gałąź częstości kroku w zakresie z `step_frequency`. -/
def stepFrequency (s h : ℝ) : ℝ := 2 / h * Real.arcsin (h * Real.sqrt s / 2)

/-- 29.b. Jawny zakres czasu. Na brzegu `h √s = 2` współczynnik to -2,
co samo przez się nie orzeka ograniczoności wszystkich iteracji. -/
theorem step_frequency (s h : ℝ) (hs : 0 ≤ s) (hh : 0 < h) (hb : h * Real.sqrt s ≤ 2) :
    2 * Real.cos (stepFrequency s h * h) = 2 - h ^ 2 * s ∧
    2 * Real.sin (stepFrequency s h * h / 2) / h = Real.sqrt s := by
  have he : stepFrequency s h * h / 2 = Real.arcsin (h * Real.sqrt s / 2) := by
    unfold stepFrequency
    field_simp
  have hd : Real.sin (stepFrequency s h * h / 2) = h * Real.sqrt s / 2 := by
    have hz : 0 ≤ h * Real.sqrt s := by positivity
    rw [he, Real.sin_arcsin (by linarith) (by linarith)]
  constructor
  · have hc := Real.cos_two_mul_eq_one_sub (stepFrequency s h * h / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), hd, div_pow, mul_pow, Real.sq_sqrt hs] at hc
    rw [hc]
    ring
  · rw [hd]
    field_simp

/-- 29.b. Powyżej granicy nie istnieje rzeczywisty kąt dla tej rekurencji.
Przy dodatnim kroku otrzymujemy warunek konieczny i wystarczający. -/
theorem real_frequency_iff (s h : ℝ) (hs : 0 ≤ s) (hh : 0 < h) :
    (∃ w : ℝ, 2 * Real.cos (w * h) = 2 - h ^ 2 * s) ↔ h * Real.sqrt s ≤ 2 := by
  constructor
  · rintro ⟨w, hw⟩
    have hb : (h * Real.sqrt s) ^ 2 ≤ 4 := by
      rw [mul_pow, Real.sq_sqrt hs]
      linarith [Real.neg_one_le_cos (w * h)]
    nlinarith [sq_nonneg (h * Real.sqrt s - 2)]
  · intro hb
    exact ⟨stepFrequency s h, (step_frequency s h hs hh hb).1⟩

section TimeStep
variable [∀ a, NeZero (n a)]

/-- 29.b, 29.d. Dokładnie `opticalYeeStep` z dwiema wagami jednostkowymi. -/
def vacuumStep (h : ℝ) (u : LinkArray n × LinkArray n) : LinkArray n × LinkArray n :=
  opticalYeeStep h (fun _ _ => 1) (fun _ _ _ => 1) u

/-- 29.b, 29.d. Wyprowadzenie jawnego kroku z kanonicznego operatora optycznego. -/
theorem vacuum_step_eq (h : ℝ) (u : LinkArray n × LinkArray n) :
    vacuumStep h u =
      let mid := u.1 + (-(h / 2)) • u.2
      let e := u.2 + h • magnetic mid
      (mid + (-(h / 2)) • e, e) := by
  simp only [vacuumStep, opticalYeeStep, opticalCurlB_vacuum, inv_one, one_mul]
  have sub (A E : LinkArray n) :
      A + (-(h / 2)) • E = fun a x => A a x - h / 2 * E a x := by
    funext a x
    simp [sub_eq_add_neg]
  simp only [sub]
  rfl

private theorem magnetic_combination (A B : LinkArray n) (c : ℝ) :
    magnetic (A + c • B) = magnetic A + c • magnetic B := by
  funext a x
  simp only [magnetic, coDiv, diff, flux, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem eigen_combination {A B : LinkArray n} {s : ℝ} (hA : magnetic A = s • A)
    (hB : magnetic B = s • B) (c : ℝ) : magnetic (A + c • B) = s • (A + c • B) := by
  rw [magnetic_combination, hA, hB, smul_add, smul_comm c s]

private theorem eigen_step {u : LinkArray n × LinkArray n} {s : ℝ} (h : ℝ)
    (hA : magnetic u.1 = s • u.1) (hE : magnetic u.2 = s • u.2) :
    magnetic (vacuumStep h u).1 = s • (vacuumStep h u).1 ∧
    magnetic (vacuumStep h u).2 = s • (vacuumStep h u).2 ∧
    ∀ a x, ((vacuumStep h u).1 a x, (vacuumStep h u).2 a x) =
      amplitudeStep s h (u.1 a x, u.2 a x) := by
  have hmid := eigen_combination hA hE (-(h / 2))
  have he := eigen_combination hE hmid (h * s)
  rw [vacuum_step_eq]
  dsimp only
  rw [hmid, smul_smul]
  refine ⟨eigen_combination hmid he _, he, ?_⟩
  intro a x
  simp only [amplitudeStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply Prod.ext <;> dsimp only <;> ring

private theorem eigen_iter {u : LinkArray n × LinkArray n} {s : ℝ} (h : ℝ)
    (hA : magnetic u.1 = s • u.1) (hE : magnetic u.2 = s • u.2) (j : ℕ) :
    let v := (vacuumStep h)^[j] u
    magnetic v.1 = s • v.1 ∧ magnetic v.2 = s • v.2 ∧
    ∀ a x, (v.1 a x, v.2 a x) = (amplitudeStep s h)^[j] (u.1 a x, u.2 a x) := by
  induction j with
  | zero => exact ⟨hA, hE, fun _ _ => rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨ha, he, same⟩ := ih
    obtain ⟨ha', he', step⟩ := eigen_step h ha he
    refine ⟨ha', he', fun a x => ?_⟩
    rw [step, same, Function.iterate_succ_apply']

/-- 29.a, 29.b. Wartość własna rzeczywistej fali wynika z poprzeczności. -/
theorem profile_eigen (k : Fin 3 → ℤ) (p : Fin 3 → ℂ) (hp : IsTransversePol n k p) :
    magnetic (profile3D (n := n) k p) = symbolSq (modeOf n k) • profile3D k p := by
  funext a x
  rw [curl_lap_identity, profile3D_div_zero k p hp, profile3D_lap, symbolSq_modeOf]
  simp [electro]

/-- 29.b. Zamknięcie rzeczywistego kroku na modzie. Polaryzacje potencjału i pola
elektrycznego można wybrać niezależnie, bez warunku wspólnej fazy obu amplitud. -/
theorem transverse_iterate (k : Fin 3 → ℤ) (p u : Fin 3 → ℂ)
    (hp : IsTransversePol n k p) (hu : IsTransversePol n k u)
    (h : ℝ) (j : ℕ) (a : Fin 3) (x : Sites n) :
    let v := (vacuumStep h)^[j] (profile3D k p, profile3D k u)
    (v.1 a x, v.2 a x) =
      (amplitudeStep (symbolSq (modeOf n k)) h)^[j] (profile3D k p a x, profile3D k u a x) :=
  (eigen_iter (u := (profile3D k p, profile3D k u)) h
    (profile_eigen k p hp) (profile_eigen k u hu) j).2.2 a x

/-- 29.b. Rekurencja obu składowych rzeczywistej iteracji SEED we wszystkich
węzłach dla dowolnych amplitud poprzecznych, również przy `h = 0`. -/
theorem transverse_recurrence (k : Fin 3 → ℤ) (p u : Fin 3 → ℂ)
    (hp : IsTransversePol n k p) (hu : IsTransversePol n k u) (h : ℝ) (j : ℕ) :
    let v := fun l => (vacuumStep h)^[l] (profile3D (n := n) k p, profile3D k u)
    let c := 2 - h ^ 2 * waveDispersionSq3D n k
    (v (j + 2)).1 + (v j).1 = c • (v (j + 1)).1 ∧
    (v (j + 2)).2 + (v j).2 = c • (v (j + 1)).2 := by
  intro v c
  have eq (a : Fin 3) (x : Sites n) (l : ℕ) :
      (v l |>.1 a x, v l |>.2 a x) =
        (amplitudeStep (symbolSq (modeOf n k)) h)^[l] (profile3D k p a x, profile3D k u a x) :=
    transverse_iterate k p u hp hu h l a x
  have point (a : Fin 3) (x : Sites n) :=
    amplitude_recurrence (symbolSq (modeOf n k)) h (profile3D k p a x, profile3D k u a x) j
  constructor <;> funext a x
  · have r := point a x
    dsimp only at r
    rw [← eq, ← eq, ← eq, symbolSq_modeOf] at r
    exact r.1
  · have r := point a x
    dsimp only at r
    rw [← eq, ← eq, ← eq, symbolSq_modeOf] at r
    exact r.2

end TimeStep

/-! ### 29.c. Pierwsza dodatnia częstość przy skończonym okresie -/

/-- 29.c. Sześcian okresowy o boku `N` w jednostkach kroku przestrzennego. -/
abbrev cube (N : ℕ) : Fin 3 → ℕ := fun _ => N

/-- 29.c. Indeks SEED świadka minimum, bez żądania jego jednoznaczności. -/
def firstIndex : Fin 3 → ℤ := ![1, 0, 0]

/-- 29.b, 29.c. Dokładne rozpoznanie dodatniej gałęzi na torusie prostokątnym. -/
theorem omega_pos_iff [∀ a, NeZero (n a)] (k : Fin 3 → ℤ) :
    0 < waveOmega3D n k ↔ modeOf n k ≠ 0 := by
  constructor
  · intro h hz
    exact h.ne' (constant_sector _ hz).2.2.1
  · intro h
    rw [waveOmega3D, ← symbolSq_modeOf, Real.sqrt_pos]
    exact symbolSq_pos _ h

private theorem half_first (N : ℕ) (hN : 2 ≤ N) :
    0 < Real.pi / N ∧ Real.pi / N ≤ Real.pi / 2 := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨div_pos Real.pi_pos (by linarith),
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn⟩

private theorem sin_first_pos (N : ℕ) (hN : 2 ≤ N) : 0 < Real.sin (Real.pi / N) := by
  obtain ⟨ha, hb⟩ := half_first N hN
  exact Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])

/-- 29.c. Indeks (1,0,0) osiąga ściśle dodatnią częstość również dla `N = 2`. -/
theorem cube_first (N : ℕ) (hN : 2 ≤ N) :
    waveOmega3D (cube N) firstIndex = 2 * Real.sin (Real.pi / N) ∧
    0 < 2 * Real.sin (Real.pi / N) := by
  have hp := mul_pos (by norm_num : (0 : ℝ) < 2) (sin_first_pos N hN)
  have he : waveDispersionSq3D (cube N) firstIndex = (2 * Real.sin (Real.pi / N)) ^ 2 := by
    simp [waveDispersionSq3D, Fin.sum_univ_three, waveNum, firstIndex, cube,
      show 2 * Real.pi / (N : ℝ) / 2 = Real.pi / N by ring]
  exact ⟨by rw [waveOmega3D, he, Real.sqrt_sq hp.le], hp⟩

private theorem cube_coordinate (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (m : Mode (cube N)) (a : Fin 3) (ha : m a ≠ 0) :
    Real.sin (Real.pi / N) ≤ Real.sin (waveNum (n := cube N) (index m) a / 2) := by
  have lo : 1 ≤ (m a).val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr ha)
  have hi : (m a).val + 1 ≤ N := (m a).val_lt
  have l : (1 : ℝ) ≤ (m a).val := by exact_mod_cast lo
  have u : ((m a).val : ℝ) + 1 ≤ N := by exact_mod_cast hi
  have hn : 0 < (N : ℝ) := by positivity
  let t := waveNum (n := cube N) (index m) a / 2
  have ht : t = Real.pi * (m a).val / N := by
    unfold t waveNum cube index
    push_cast
    ring
  have a₀ : Real.pi / N ≤ t := by
    rw [ht]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hn.le
  have a₁ : Real.pi / N ≤ Real.pi - t := by
    rw [ht, le_sub_iff_add_le, ← add_div, div_le_iff₀ hn]
    nlinarith [Real.pi_pos]
  have h := (half_first N hN).1
  change _ ≤ Real.sin t
  by_cases b : t ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) b a₀
  · rw [← Real.sin_pi_sub t]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) a₁

/-- 29.c. Każda niezerowa klasa reszt spełnia tę samą dolną granicę.
Obejmuje ujemne indeksy i osie przylegające do końca przedziału okresowego. -/
theorem cube_lower_bound (N : ℕ) (hN : 2 ≤ N) (k : Fin 3 → ℤ)
    (hk : modeOf (cube N) k ≠ 0) :
    2 * Real.sin (Real.pi / N) ≤ waveOmega3D (cube N) k := by
  let _ : NeZero N := ⟨by omega⟩
  let m := modeOf (cube N) k
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hk
  have h := cube_coordinate N hN m a ha
  have he := symbolSq_modeOf (n := cube N) (index m)
  rw [modeOf_index] at he
  have hl : (2 * Real.sin (Real.pi / N)) ^ 2 ≤ waveOmega3D (cube N) k ^ 2 := by
    rw [omega_sq, he, waveDispersionSq3D]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun b => (2 * Real.sin (waveNum (n := cube N) (index m) b / 2)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    exact pow_le_pow_left₀ (cube_first N hN).2.le (by linarith) 2
  nlinarith [(omega_pos_iff k).mpr hk]

/-- 29.c. Minimum zbioru dodatnich częstości SEED na sześcianie `N³`, z osiąganiem.
Mod stały ma częstość zero i nie wchodzi do tego zbioru. -/
theorem cube_minimum (N : ℕ) (hN : 2 ≤ N) :
    IsLeast {w : ℝ | 0 < w ∧ ∃ k : Fin 3 → ℤ, waveOmega3D (cube N) k = w}
      (2 * Real.sin (Real.pi / N)) := by
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨he, hp⟩ := cube_first N hN
  refine ⟨⟨hp, firstIndex, he⟩, ?_⟩
  rintro w ⟨hw, k, rfl⟩
  exact cube_lower_bound N hN k ((omega_pos_iff k).mp hw)

/-- 29.c, 29.e. Graniczny przypadek okresu 2. Kwadrat najniższej częstości to 4. -/
theorem cube_two :
    waveOmega3D (cube 2) firstIndex = 2 ∧
    symbolSq (modeOf (cube 2) firstIndex) = 4 ∧
    IsLeast {w : ℝ | 0 < w ∧ ∃ k : Fin 3 → ℤ, waveOmega3D (cube 2) k = w} 2 := by
  have he : waveOmega3D (cube 2) firstIndex = 2 := by
    simpa [Real.sin_pi_div_two] using (cube_first 2 le_rfl).1
  refine ⟨he, ?_, ?_⟩
  · rw [← omega_sq, he]
    norm_num
  · simpa [Real.sin_pi_div_two] using cube_minimum 2 le_rfl

private theorem example_profile :
    IsTransversePol (cube 2) firstIndex ![0, 1, 0] ∧
    profile3D (n := cube 2) firstIndex ![0, 1, 0] 1 0 = 1 := by
  constructor
  · simp [IsTransversePol, Fin.sum_univ_three, waveNum, firstIndex, rot]
  · simp [profile3D, phase_origin]

/-- 29.b, 29.c. Na brzegu zakresu częstości krok h = 1 dla pierwszego modu
torusa 2³ ma hω = 2. Pole elektryczne w jednym węźle rośnie co do modułu
jak 4j. Samo istnienie rzeczywistej fazy nie zapewnia stabilności. -/
theorem critical_step_growth (j : ℕ) :
    let F := profile3D (n := cube 2) firstIndex ![0, 1, 0]
    let v := (vacuumStep 1)^[j] (F, 0)
    1 * waveOmega3D (cube 2) firstIndex = 2 ∧
    v.1 1 0 = (-1 : ℝ) ^ j ∧ |v.2 1 0| = 4 * (j : ℝ) := by
  have amp (l : ℕ) : (amplitudeStep 4 1)^[l] (1, 0) =
      ((-1 : ℝ) ^ l, -(4 * (l : ℝ)) * (-1 : ℝ) ^ l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ]
      simp only [amplitudeStep, Nat.cast_add, Nat.cast_one]
      apply Prod.ext <;> dsimp only <;> ring
  have hu : IsTransversePol (cube 2) firstIndex 0 := by simp [IsTransversePol]
  have hz : profile3D (n := cube 2) firstIndex 0 = 0 := by
    funext a x
    simp [profile3D]
  have he := transverse_iterate firstIndex ![0, 1, 0] 0 example_profile.1 hu 1 j 1 0
  dsimp only at he
  rw [hz, example_profile.2, Pi.zero_apply, Pi.zero_apply, cube_two.2.1, amp] at he
  refine ⟨by rw [one_mul, cube_two.1], (Prod.mk.inj he).1, ?_⟩
  rw [(Prod.mk.inj he).2, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  exact abs_of_nonneg (by positivity)

/-- 29.c. Zanik dokładnego dodatniego minimum przy rosnącym okresie. -/
theorem cube_no_gap :
    Tendsto (fun N : ℕ => 2 * Real.sin (Real.pi / N)) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => waveOmega3D (cube N) firstIndex) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => 2 * Real.sin (Real.pi / N)) atTop (𝓝 0) := by
    have hs := (Real.continuous_sin.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat Real.pi)
    simpa [Function.comp_def] using hs.const_mul (2 : ℝ)
  exact ⟨h, h.congr' ((eventually_ge_atTop 2).mono fun N hN => (cube_first N hN).1.symm)⟩

/-! ### 29.a, 29.c, 29.d. Współczynniki dowolnego rzeczywistego pola -/

section Fourier
variable [∀ a, NeZero (n a)]

/-- 29.a, 29.d. Nienormalizowana analiza, ze sprzężoną fazą SEED.
Delta w początku ma współczynnik 1, czynnik odwrotny do objętości należy do syntezy. -/
def coefficient (m : Mode n) (f : ScalarField n) : ℂ :=
  ∑ x, (f x : ℂ) * star (planeWave (index m) x)

/-- 29.a, 29.d. Wektor współczynników trzech składowych łączy. -/
def coefficients (m : Mode n) (A : LinkArray n) : Fin 3 → ℂ :=
  fun a => coefficient m (A a)

private theorem coefficient_sub (m : Mode n) (f g : ScalarField n) :
    coefficient m (f - g) = coefficient m f - coefficient m g := by
  simp only [coefficient, Pi.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]

private theorem coefficient_neg (m : Mode n) (f : ScalarField n) :
    coefficient m (-f) = -coefficient m f := by
  simp only [coefficient, Pi.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]

private theorem coefficient_smul (m : Mode n) (c : ℝ) (f : ScalarField n) :
    coefficient m (c • f) = (c : ℂ) * coefficient m f := by
  simp only [coefficient, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc,
    Finset.mul_sum]

private theorem forward_index (m : Mode n) (a : Fin 3) :
    forward m a = rot (waveNum (n := n) (index m) a) - 1 := by
  simpa only [modeOf_index] using forward_modeOf (n := n) (index m) a

/-- 29.a, 29.d. Różnica wsteczna działa ze znakiem minus przy sprzężeniu. -/
theorem coefficient_diff (m : Mode n) (a : Fin 3) (f : ScalarField n) :
    coefficient m (diff a f) = -star (forward m a) * coefficient m f := by
  have h : coefficient m (fun x => f (before a x)) =
      star (rot (waveNum (n := n) (index m) a)) * coefficient m f := by
    unfold coefficient
    rw [← Equiv.sum_comp (translation (n := n) a), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (f (before a (after a x)) : ℂ) * star (planeWave (index m) (after a x)) = _
    rw [before_after, phase_after, star_mul]
    ring
  change coefficient m (f - fun x => f (before a x)) = _
  rw [coefficient_sub, h, forward_index, star_sub, star_one]
  ring

/-- 29.a. `electro` to ujemna różnica przednia. -/
theorem coefficient_electro (m : Mode n) (a : Fin 3) (f : ScalarField n) :
    coefficient m (electro f a) = -forward m a * coefficient m f := by
  have h : coefficient m (fun x => f (after a x)) =
      rot (waveNum (n := n) (index m) a) * coefficient m f := by
    unfold coefficient
    rw [← Equiv.sum_comp (translation (n := n) a).symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (f (after a (before a x)) : ℂ) * star (planeWave (index m) (before a x)) = _
    rw [after_before, phase_before, star_mul, star_star]
    ring
  change coefficient m (-((fun x => f (after a x)) - f)) = _
  rw [coefficient_neg, coefficient_sub, h, forward_index]
  ring

/-- 29.a, 29.d. Pełny wiersz dywergencji po analizie rzeczywistych danych. -/
theorem coefficient_divergence (m : Mode n) (A : LinkArray n) :
    coefficient m (divergence A) = -divTest m (coefficients m A) := by
  change coefficient m (divergence A) = -(∑ a, star (forward m a) * coefficient m (A a))
  have h : coefficient m (divergence A) = ∑ a, coefficient m (diff a (A a)) := by
    simp only [coefficient, divergence, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [coefficient_diff, neg_mul]

/-- 29.a, 29.d. Dodatni laplasjan na dowolnym polu skalarnym. -/
theorem coefficient_lap (m : Mode n) (f : ScalarField n) :
    coefficient m (lap f) = (symbolSq m : ℂ) * coefficient m f := by
  have e : coefficients m (electro f) = (-coefficient m f) • forward m := by
    funext a
    rw [coefficients, coefficient_electro, Pi.smul_apply, smul_eq_mul]
    ring
  rw [lap, coefficient_divergence, e, map_smul, divTest_forward, smul_eq_mul]
  ring

/-- 29.a. Pełny symbol po analizie dowolnego pola, także spoza jądra dywergencji. -/
theorem coefficients_magnetic (m : Mode n) (A : LinkArray n) :
    coefficients m (magnetic A) = block m (coefficients m A) := by
  funext a
  have he : magnetic A a = lap (A a) - electro (divergence A) a :=
    funext fun x => curl_lap_identity A a x
  rw [coefficients, he, coefficient_sub, coefficient_lap, coefficient_electro,
    coefficient_divergence, block_apply]
  change _ = (symbolSq m : ℂ) * coefficient m (A a) - _
  ring

private theorem index_cast (m : Mode n) (a : Fin 3) :
    (index m a : ZMod (n a)) = m a := congrFun (modeOf_index m) a

private theorem phase_add (m u : Mode n) (x : Sites n) :
    planeWave (index (m + u)) x = planeWave (index m) x * planeWave (index u) x := by
  simp only [planeWave, modePhase, index_cast, Pi.add_apply, add_mul,
    AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

private theorem phase_single (a : Fin 3) (x : Sites n) :
    planeWave (index (Pi.single a 1 : Mode n)) x = ZMod.stdAddChar (ZMod.finEquiv (n a) (x a)) := by
  simp only [planeWave, modePhase, index_cast]
  rw [Finset.prod_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, one_mul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_mul, AddChar.map_zero_eq_one]

private theorem char_unit {N : ℕ} [NeZero N] (v : ZMod N) :
    star (ZMod.stdAddChar v) * ZMod.stdAddChar v = 1 := by
  have h := SeedAlternatives.sampled_rotation N (v.val : ℤ)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [h, rot_star_mul_self]

private theorem phase_unit (m : Mode n) (x : Sites n) :
    star (planeWave (index m) x) * planeWave (index m) x = 1 := by
  rw [planeWave, Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ => char_unit _

private theorem phase_orthogonal (x y : Sites n) (hxy : y ≠ x) :
    ∑ m : Mode n, star (planeWave (index m) y) * planeWave (index m) x = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hxy
  let v : Mode n := Pi.single a 1
  let χ (z : Sites n) := planeWave (index v) z
  have hne : star (χ y) * χ x ≠ 1 := by
    intro h
    have hu := phase_unit v y
    have he := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hu) (h.trans hu.symm)
    change planeWave (index (Pi.single a 1 : Mode n)) x =
      planeWave (index (Pi.single a 1 : Mode n)) y at he
    rw [phase_single, phase_single] at he
    exact ha ((ZMod.finEquiv (n a)).injective (ZMod.injective_stdAddChar he)).symm
  let g (m : Mode n) := star (planeWave (index m) y) * planeWave (index m) x
  have he : (star (χ y) * χ x) * (∑ m, g m) = ∑ m, g m := by
    calc
      _ = ∑ m, g (m + v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold g χ
        rw [phase_add, phase_add, star_mul]
        ring
      _ = _ := Equiv.sum_comp (Equiv.addRight v) g
  exact (mul_eq_zero.mp (show (star (χ y) * χ x - 1) * (∑ m, g m) = 0 by
    rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hne)

/-- 29.a, 29.c. Rzeczywiste pola są rozdzielane przez użyte współczynniki.
W szczególności sprawdzamy normalizację na torusie o nierównych okresach. -/
theorem fourier_synthesis (f : ScalarField n) (x : Sites n) :
    (∑ m : Mode n, coefficient m f * planeWave (index m) x) =
      (Fintype.card (Mode n) : ℂ) * (f x : ℂ) := by
  simp only [coefficient, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp only [phase_unit, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro y _ hy
    rw [← Finset.mul_sum, phase_orthogonal x y hy, mul_zero]

private theorem detected_field (A : LinkArray n) (hA : A ≠ 0) :
    ∃ m : Mode n, coefficients m A ≠ 0 := by
  by_contra! h
  apply hA
  funext a x
  have hz (m : Mode n) : coefficient m (A a) = 0 := congrFun (h m) a
  have he := fourier_synthesis (A a) x
  simp only [hz, zero_mul, Finset.sum_const_zero] at he
  have hc : (Fintype.card (Mode n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hc)

end Fourier

/-- 29.b, 29.c. Nie ma innych dodatnich częstości rzeczywistych pól własnych.
Kierunek wprost korzysta z zupełności analizy, odwrotny z polaryzacji
znormalizowanej w jednym węźle, więc świadek nie znika po wzięciu części rzeczywistej. -/
theorem positive_spectrum_iff [∀ a, NeZero (n a)] (w : ℝ) (hw : 0 < w) :
    (∃ A : LinkArray n, A ≠ 0 ∧ magnetic A = w ^ 2 • A) ↔
      ∃ k : Fin 3 → ℤ, waveOmega3D n k = w := by
  constructor
  · rintro ⟨A, hA, he⟩
    obtain ⟨m, hm⟩ := detected_field A hA
    have eig : block m (coefficients m A) = ((w ^ 2 : ℝ) : ℂ) • coefficients m A := by
      rw [← coefficients_magnetic, he]
      funext a
      exact coefficient_smul m (w ^ 2) (A a)
    have hne := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hw.ne')
    have hs := Complex.ofReal_injective
      (((nonzero_eigenpair_iff m _ hm _ hne).mp eig).2)
    refine ⟨index m, ?_⟩
    have h := omega_sq (n := n) (index m)
    rw [modeOf_index, ← hs] at h
    have hp : 0 ≤ waveOmega3D n (index m) := Real.sqrt_nonneg _
    nlinarith
  · rintro ⟨k, rfl⟩
    obtain ⟨p, a, hp, ha⟩ := normalized_exists k ((omega_pos_iff k).mp hw)
    refine ⟨profile3D k p, ?_, ?_⟩
    · intro hz
      rw [hz] at ha
      exact zero_ne_one ha
    · rw [omega_sq]
      exact profile_eigen k p hp

/-- 29.c. Minimum na zbiorze wszystkich niezerowych rzeczywistych pól własnych
o dodatniej częstości, bez uprzedniego założenia postaci fali płaskiej. -/
theorem cube_spectral_minimum (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    IsLeast {w : ℝ | 0 < w ∧ ∃ A : LinkArray (cube N), A ≠ 0 ∧ magnetic A = w ^ 2 • A}
      (2 * Real.sin (Real.pi / N)) := by
  obtain ⟨⟨hp, he⟩, hl⟩ := cube_minimum N hN
  refine ⟨⟨hp, (positive_spectrum_iff _ hp).mpr he⟩, ?_⟩
  rintro w ⟨hw, hA⟩
  exact hl ⟨hw, (positive_spectrum_iff w hw).mp hA⟩

/-! ### 29.d. Jeden rzeczywisty impuls i dwa kanały odczytu -/

section Impulse
variable [∀ a, NeZero (n a)]

/-- 29.d. Delta w początku torusa. -/
def pin (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : ScalarField n :=
  fun x => if x = 0 then 1 else 0

/-- 29.d. Ten sam rzeczywisty potencjał dla wszystkich modów. -/
def pulse (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : LinkArray n :=
  ![diff 2 (pin n), diff 2 (pin n), -diff 0 (pin n) - diff 1 (pin n)]

/-- 29.d. Odczytujemy składową z przy `m_z = 0` oraz x przy `m_z ≠ 0`. -/
def readAxis (m : Mode n) : Fin 3 := if m 2 = 0 then 2 else 0

/-- 29.d. Zespolony współczynnik wybranej rzeczywistej składowej. -/
def read (m : Mode n) (A : LinkArray n) : ℂ := coefficient m (A (readAxis m))

/-- 29.d. Tożsamość w węzłach, z przemienności różnic wstecznych. -/
theorem pulse_transverse (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] :
    divergence (pulse n) = 0 := by
  funext x
  simp only [divergence, Fin.sum_univ_three, pulse, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, diff, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]
  rw [before_comm 0 2 x, before_comm 1 2 x]
  ring

/-- 29.d. Wektor zerowej materii i elektryczności jest zgodny z próżniowym Gaussem. -/
theorem pulse_admissible (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (q : ℝ) :
    divergence (pulse n) = 0 ∧
    gaussDW (n := n) q 0 (fun _ => (0, 0)) 0 = 0 := by
  refine ⟨pulse_transverse n, ?_⟩
  funext x
  simp [gaussDW, divergence, diff, diracDensity, normSq]

/-- 29.d. Normalizacja delty jest niezależna od rozmiaru pudełka. -/
theorem coefficient_pin (m : Mode n) : coefficient m (pin n) = 1 := by
  unfold coefficient
  rw [Finset.sum_eq_single_of_mem (0 : Sites n) (Finset.mem_univ _)]
  · simp [pin, phase_origin]
  · intro y _ hy
    simp [pin, hy]

private theorem diff_pin (m : Mode n) (a : Fin 3) :
    coefficient m (diff a (pin n)) = -star (forward m a) := by
  rw [coefficient_diff, coefficient_pin, mul_one]

private theorem forward_real (m : Mode n) (a : Fin 3) :
    (forward m a).re = -Complex.normSq (forward m a) / 2 := by
  rw [forward_index]
  generalize waveNum (n := n) (index m) a = t
  simp only [Complex.normSq_apply, rot, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  linear_combination (1 / 2 : ℝ) * Real.cos_sq_add_sin_sq t

/-- 29.d. Gdy `m_z = 0`, składowa z ma część rzeczywistą dokładnie `-s/2`.
Nie może zajść pełne skasowanie przy niezerowym modzie w płaszczyźnie. -/
theorem pulse_read_z (m : Mode n) (hz : m 2 = 0) :
    readAxis m = 2 ∧ read m (pulse n) = star (forward m 0) + star (forward m 1) ∧
    (read m (pulse n)).re = -symbolSq m / 2 := by
  have ha : readAxis m = 2 := ite_eq_left hz
  have he : read m (pulse n) = star (forward m 0) + star (forward m 1) := by
    rw [read, ha]
    change coefficient m (-diff 0 (pin n) - diff 1 (pin n)) = _
    rw [coefficient_sub, coefficient_neg, diff_pin, diff_pin]
    ring
  refine ⟨ha, he, ?_⟩
  rw [he, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.conj_re,
    forward_real, forward_real, symbolSq, Fin.sum_univ_three, (forward_eq_zero_iff m 2).mpr hz,
    map_zero]
  ring

/-- 29.d. Gdy `m_z ≠ 0`, składowa x czyta bezpośrednio niezerowy mnożnik osi z. -/
theorem pulse_read_x (m : Mode n) (hz : m 2 ≠ 0) :
    readAxis m = 0 ∧ read m (pulse n) = -star (forward m 2) ∧ read m (pulse n) ≠ 0 := by
  have ha : readAxis m = 0 := ite_eq_right hz
  have he : read m (pulse n) = -star (forward m 2) := by
    rw [read, ha]
    exact diff_pin m 2
  refine ⟨ha, he, ?_⟩
  rw [he, neg_ne_zero, star_ne_zero]
  exact mt (forward_eq_zero_iff m 2).mp hz

/-- 29.d. Jeden impuls wykrywa dokładnie wszystkie mody niestałe. -/
theorem pulse_detects_iff (m : Mode n) : read m (pulse n) ≠ 0 ↔ m ≠ 0 := by
  constructor
  · intro h hm
    apply h
    have hz : m 2 = 0 := congrFun hm 2
    rw [(pulse_read_z m hz).2.1, (forward_eq_zero_iff m 0).mpr (congrFun hm 0),
      (forward_eq_zero_iff m 1).mpr (congrFun hm 1), star_zero, add_zero]
  · intro hm
    by_cases hz : m 2 = 0
    · intro he
      have h := (pulse_read_z m hz).2.2
      rw [he, Complex.zero_re] at h
      linarith [symbolSq_pos _ hm]
    · exact (pulse_read_x m hz).2.2

/-- 29.d. W całym modzie stałym znikają wszystkie trzy współczynniki impulsu. -/
theorem pulse_constant_zero (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] :
    coefficients (0 : Mode n) (pulse n) = 0 := by
  have h (a : Fin 3) : coefficient (0 : Mode n) (diff a (pin n)) = 0 := by
    rw [diff_pin, (forward_eq_zero_iff _ a).mpr rfl, star_zero, neg_zero]
  funext a
  fin_cases a <;> simp [coefficients, pulse, coefficient_sub, coefficient_neg, h]

end Impulse

section Response
variable [∀ a, NeZero (n a)]

/-- 29.d. Diagnostyczne rozdzielenie siły na dwa półkroki o niezależnych
współczynnikach. W obu półkrokach potencjał środkowy pozostaje ten sam. -/
def splitStep (c₁ c₂ h : ℝ) (u : LinkArray n × LinkArray n) : LinkArray n × LinkArray n :=
  let mid := u.1 + (-(h / 2)) • u.2
  let e₁ := u.2 + (c₁ * h / 2) • magnetic mid
  let e₂ := e₁ + (c₂ * h / 2) • magnetic mid
  (mid + (-(h / 2)) • e₂, e₂)

/-- 29.d. Wzorcowy wariant z obiema połówkami jest dokładnie krokiem SEED
na każdym stanie, nie tylko na impulsie. -/
theorem split_step_unit (h : ℝ) (u : LinkArray n × LinkArray n) :
    splitStep 1 1 h u = vacuumStep h u := by
  rw [vacuum_step_eq]
  have join (E B : LinkArray n) :
      E + (1 * h / 2) • B + (1 * h / 2) • B = E + h • B := by
    rw [add_assoc, ← add_smul, show 1 * h / 2 + 1 * h / 2 = h by ring]
  simp only [splitStep, join]

/-- 29.d. Usunięcie obu półkroków pozostawia każdy stan `(A,0)` bez zmian
przez dowolną liczbę kroków, w szczególności dla `A = pulse n`. -/
theorem magnetic_off_frozen (h : ℝ) (A : LinkArray n) (j : ℕ) :
    (splitStep 0 0 h)^[j] (A, 0) = (A, 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [splitStep]

/-- 29.b, 29.d. Krok zerowy niczego nie zmienia, także dla niezerowego `E`. -/
theorem zero_step (u : LinkArray n × LinkArray n) : vacuumStep 0 u = u := by
  rw [vacuum_step_eq]
  simp

/-- 29.d. Rzeczywista odpowiedź elektryczna po pojedynczym kroku próżniowym. -/
theorem vacuum_response (h : ℝ) (A : LinkArray n) :
    (vacuumStep h (A, 0)).2 = h • magnetic A := by
  rw [vacuum_step_eq]
  simp

/-- 29.d. Dokładna odpowiedź wybranej składowej, z tą samą normalizacją
co w `pulse_read_z` i `pulse_read_x`. -/
theorem pulse_signal (m : Mode n) (h : ℝ) :
    read m (vacuumStep h (pulse n, 0)).2 =
      (h : ℂ) * ((symbolSq m : ℂ) * read m (pulse n)) := by
  have he : magnetic (pulse n) (readAxis m) = lap (pulse n (readAxis m)) := by
    funext x
    rw [curl_lap_identity, pulse_transverse]
    simp [electro]
  rw [vacuum_response, read, Pi.smul_apply, coefficient_smul, he, coefficient_lap]
  rfl

/-- 29.d. Odpowiedź niezerowa dokładnie przy niezerowym kroku i modzie.
Nie wynika stąd dolna granica odporna na błąd pomiarowy. -/
theorem pulse_signal_ne_iff (m : Mode n) (h : ℝ) :
    read m (vacuumStep h (pulse n, 0)).2 ≠ 0 ↔ h ≠ 0 ∧ m ≠ 0 := by
  rw [pulse_signal]
  constructor
  · intro hn
    exact ⟨Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hn),
      (pulse_detects_iff m).mp (right_ne_zero_of_mul (right_ne_zero_of_mul hn))⟩
  · rintro ⟨hh, hm⟩
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hh)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (symbolSq_pos _ hm).ne')
        ((pulse_detects_iff _).mpr hm))

/-- 29.d. Na torusie dopuszczającym mod niezerowy impuls ma niezerowy obieg.
Na torusie jednopunktowym hipoteza ta nie zachodzi. -/
theorem pulse_flux_ne (m : Mode n) (hm : m ≠ 0) :
    ∃ (a b : Fin 3) (x : Sites n), flux (pulse n) a b x ≠ 0 := by
  by_contra! h
  have hz : magnetic (pulse n) = 0 := by
    funext a x
    simp [magnetic, coDiv, diff, h]
  apply (pulse_signal_ne_iff m 1).mpr ⟨one_ne_zero, hm⟩
  rw [vacuum_response, hz, smul_zero]
  simp [read, coefficient]

/-- 29.d. Próby kontrolne tego samego impulsu przy `h ≠ 0` i `m ≠ 0`.
Wyłączenie zeruje odczyt. Odwrócenie obu znaków odwraca odpowiedź. -/
theorem pulse_controls (m : Mode n) (hm : m ≠ 0) (h : ℝ) (hh : h ≠ 0) :
    read m (vacuumStep h (pulse n, 0)).2 ≠ 0 ∧
    read m (splitStep 0 0 h (pulse n, 0)).2 = 0 ∧
    read m (splitStep (-1) (-1) h (pulse n, 0)).2 =
      -read m (vacuumStep h (pulse n, 0)).2 := by
  have off : splitStep 0 0 h (pulse n, 0) = (pulse n, 0) := magnetic_off_frozen h (pulse n) 1
  have rev : (splitStep (-1) (-1) h (pulse n, 0)).2 =
      -(vacuumStep h (pulse n, 0)).2 := by
    rw [vacuum_response]
    simp only [splitStep, smul_zero, add_zero, zero_add]
    rw [← add_smul, show (-1) * h / 2 + (-1) * h / 2 = -h by ring, neg_smul]
  refine ⟨(pulse_signal_ne_iff m h).mpr ⟨hh, hm⟩, ?_, ?_⟩
  · rw [off]
    simp [read, coefficient]
  · rw [rev, read, Pi.neg_apply, coefficient_neg]
    rfl

end Response

/-! ### 29.e. Dwie gęstości i warunek niezdegenerowanej kalibracji

Tu jawnie wybieramy prąd `current` jednorodnego pola dwuskładnikowego przy
ustalonym spinorze i odczyt ze znakiem `κ lap` tego samego unormowanego profilu.
Jest to pochodna siły po potencjale przy ustalonym tle. Nie zakładamy równości
z pełną odpowiedzią dynamiczną materii Diraca–Wilsona.
-/

/-- 29.e. Estymator nachylenia z dwóch zmierzonych wartości `T²` i gęstości. -/
def densitySlope (n₀ n₁ t₀ t₁ : ℝ) : ℝ := (t₁ - t₀) / (n₁ - n₀)

/-- 29.e. Ekstrapolowany wyraz wolny bez dostarczania wartości próżniowej. -/
def densityIntercept (n₀ n₁ t₀ t₁ : ℝ) : ℝ := t₀ - densitySlope n₀ n₁ t₀ t₁ * n₀

/-- 29.e. Estymator z danych. Warunki dzielenia są jawne w twierdzeniu o odzyskiwaniu. -/
def chargeEstimator (n₀ n₁ t₀ t₁ O : ℝ) : ℝ :=
  densitySlope n₀ n₁ t₀ t₁ * densityIntercept n₀ n₁ t₀ t₁ / (2 * O)

section Readout
variable [∀ a, NeZero (n a)]

/-- 29.e. Siła dla jednorodnego spinora `u`, z łącznikiem SEED i prądem `current`. -/
def fixedForce (κ q : ℝ) (u : Fin 2 → ℂ) (A : LinkArray n) : LinkArray n :=
  magnetic A - q • current κ (gridLink q A) (fun _ => u)

/-- 29.e. Odczyt oznaczany `T²` jest pochodną siły w zerze w kierunku `F`.
Sam zapis nie zakłada znaku tej pochodnej. -/
def transverseSq (κ q : ℝ) (u : Fin 2 → ℂ) (F : LinkArray n) (a : Fin 3) : ℝ :=
  deriv (fun t : ℝ => fixedForce κ q u (t • F) a 0) 0

/-- 29.e. Osobny odczyt kalibracyjny ze znakiem i wspólną normalizacją. -/
def orientation (κ : ℝ) (F : LinkArray n) (a : Fin 3) : ℝ := κ * lap (F a) 0

/-- 29.e. Ustalone pole jednorodne daje sinus, a gęstość to norma SEED. -/
theorem uniform_current (κ q : ℝ) (u : Fin 2 → ℂ) (A : LinkArray n)
    (a : Fin 3) (x : Sites n) :
    current κ (gridLink q A) (fun _ => u) a x =
      -(2 * κ * density u * Real.sin (q * A a x)) := by
  rw [current_eq_seed, gridLink, fourierPhase_eq, density_eq]
  change 2 * κ * (pairInner (ketEquiv u)
    (star (rot (q * A a x)) • ketEquiv u)).im = _
  rw [pairInner_smul_right, pairInner_self, SeedAlternatives.rot_reverse, rot]
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, Real.sin_neg]
  ring

/-- 29.e. Pierwsza wariacja bez hipotezy o prawie afinicznym.
Współczynnik wkładu prądu to `2κ q² density(u)`. Nie zakładamy dodatniości κ. -/
theorem fixed_force_derivative (κ q : ℝ) (u : Fin 2 → ℂ) (F : LinkArray n)
    (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun t : ℝ => fixedForce κ q u (t • F) a x)
      (magnetic F a x + 2 * κ * q ^ 2 * density u * F a x) 0 := by
  have linear (t : ℝ) : magnetic (t • F) = t • magnetic F := by
    have hz : magnetic (0 : LinkArray n) = 0 := funext fun i => funext (magnetic_zero i)
    simpa only [zero_add, hz] using magnetic_combination 0 F t
  simp only [fixedForce, Pi.sub_apply, linear, Pi.smul_apply, smul_eq_mul, uniform_current]
  have da := (hasDerivAt_id' (0 : ℝ)).mul_const (magnetic F a x)
  have dg := (((hasDerivAt_id' (0 : ℝ)).mul_const (F a x)).const_mul q).sin
  refine (da.sub (((dg.const_mul (2 * κ * density u)).neg).const_mul q)).congr_deriv ?_
  simp only [zero_mul, mul_zero, Real.cos_zero]
  ring

/-- 29.e. Wspólny mod i wybrana składowa jednostkowa dają `O = κ s`. -/
theorem orientation_eq (κ : ℝ) (k : Fin 3 → ℤ) (p : Fin 3 → ℂ) (a : Fin 3)
    (ha : profile3D (n := n) k p a 0 = 1) :
    orientation κ (profile3D (n := n) k p) a = κ * symbolSq (modeOf n k) := by
  rw [orientation, profile3D_lap, ha, mul_one, symbolSq_modeOf]

/-- 29.e. Przy wspólnej normalizacji niezerowe `O` jest równoważne
niezerowej kalibracji i niezerowemu modowi kratowemu. -/
theorem orientation_ne_iff (κ : ℝ) (k : Fin 3 → ℤ) (p : Fin 3 → ℂ) (a : Fin 3)
    (ha : profile3D (n := n) k p a 0 = 1) :
    orientation κ (profile3D (n := n) k p) a ≠ 0 ↔ κ ≠ 0 ∧ modeOf n k ≠ 0 := by
  rw [orientation_eq κ k p a ha]
  constructor
  · intro h
    refine ⟨left_ne_zero_of_mul h, fun hz => ?_⟩
    apply h
    rw [← omega_sq, (constant_sector _ hz).2.2.1, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  · rintro ⟨hκ, hm⟩
    exact mul_ne_zero hκ (symbolSq_pos _ hm).ne'

/-- 29.e. Afiniczna zależność `T² = s + 2 κ q² n` jako wniosek z wariacji
siły i poprzeczności rzeczywistej fali. -/
theorem transverseSq_eq (κ q : ℝ) (u : Fin 2 → ℂ) (k : Fin 3 → ℤ)
    (p : Fin 3 → ℂ) (a : Fin 3) (hp : IsTransversePol n k p)
    (ha : profile3D (n := n) k p a 0 = 1) :
    transverseSq κ q u (profile3D (n := n) k p) a =
      symbolSq (modeOf n k) + 2 * κ * q ^ 2 * density u := by
  rw [transverseSq, (fixed_force_derivative κ q u _ _ _).deriv, profile_eigen k p hp,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ha, mul_one, mul_one]

/-- 29.e. Dwie różne gęstości przy tym samym modzie, polaryzacji i normalizacji
wyznaczają nachylenie `K = Δ(T²)/Δn = 2κq²` oraz wyraz wolny `s`, nawet bez `O`. -/
theorem two_density_fit (κ q : ℝ) (u v : Fin 2 → ℂ) (k : Fin 3 → ℤ)
    (p : Fin 3 → ℂ) (a : Fin 3) (hp : IsTransversePol n k p)
    (ha : profile3D (n := n) k p a 0 = 1) (hd : density v ≠ density u) :
    let F := profile3D (n := n) k p
    let t₀ := transverseSq κ q u F a
    let t₁ := transverseSq κ q v F a
    densitySlope (density u) (density v) t₀ t₁ = 2 * κ * q ^ 2 ∧
    densityIntercept (density u) (density v) t₀ t₁ = symbolSq (modeOf n k) := by
  dsimp only
  rw [transverseSq_eq κ q u k p a hp ha, transverseSq_eq κ q v k p a hp ha]
  have slope (s : ℝ) : densitySlope (density u) (density v)
      (s + 2 * κ * q ^ 2 * density u) (s + 2 * κ * q ^ 2 * density v) = 2 * κ * q ^ 2 := by
    rw [densitySlope, div_eq_iff (sub_ne_zero.mpr hd)]
    ring
  exact ⟨slope _, by rw [densityIntercept, slope]; ring⟩

/-- 29.e. Poprawiona identyfikacja z dwóch gęstości i osobnej kalibracji
`O = κ s ≠ 0`. Estymator zawiera jedynie dane. Nie wymaga podania `s` z zewnątrz. -/
theorem recover_charge_sq (κ q : ℝ) (u v : Fin 2 → ℂ) (k : Fin 3 → ℤ)
    (p : Fin 3 → ℂ) (a : Fin 3) (hp : IsTransversePol n k p)
    (ha : profile3D (n := n) k p a 0 = 1) (hd : density v ≠ density u)
    (hO : orientation κ (profile3D (n := n) k p) a ≠ 0) :
    let F := profile3D (n := n) k p
    let t₀ := transverseSq κ q u F a
    let t₁ := transverseSq κ q v F a
    let O := orientation κ F a
    let K := (t₁ - t₀) / (density v - density u)
    O = κ * symbolSq (modeOf n k) ∧ K = 2 * κ * q ^ 2 ∧
    densityIntercept (density u) (density v) t₀ t₁ = symbolSq (modeOf n k) ∧
    K * symbolSq (modeOf n k) / (2 * O) = q ^ 2 ∧
    chargeEstimator (density u) (density v) t₀ t₁ O = q ^ 2 := by
  obtain ⟨hK, hs⟩ := two_density_fit κ q u v k p a hp ha hd
  have ho := orientation_eq κ k p a ha
  have h : (2 * κ * q ^ 2) * symbolSq (modeOf n k) /
      (2 * orientation κ (profile3D (n := n) k p) a) = q ^ 2 := by
    rw [div_eq_iff (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hO), ho]
    ring
  refine ⟨ho, hK, hs, ?_, ?_⟩
  · rw [← hK] at h
    exact h
  · rw [chargeEstimator, hK, hs]
    exact h

end Readout

section Identification
variable [∀ a, NeZero (n a)]

/-- 29.e. Dwa odczyty pochodnej przy różnych tłach i jedna wspólna kalibracja. -/
def readings (κ q : ℝ) (u v : Fin 2 → ℂ) (F : LinkArray n) (a : Fin 3) : ℝ × ℝ × ℝ :=
  (transverseSq κ q u F a, transverseSq κ q v F a, orientation κ F a)

/-- 29.e. Zmiana znaku ładunku nie zmienia żadnego z trzech odczytów,
również przed specjalizacją do profilu poprzecznego. -/
theorem sign_blind (κ q : ℝ) (u v : Fin 2 → ℂ) (F : LinkArray n) (a : Fin 3) :
    readings κ (-q) u v F a = readings κ q u v F a := by
  have he (z : Fin 2 → ℂ) : transverseSq κ (-q) z F a = transverseSq κ q z F a := by
    rw [transverseSq, transverseSq, (fixed_force_derivative κ (-q) z F a 0).deriv,
      (fixed_force_derivative κ q z F a 0).deriv, neg_sq]
  rw [readings, readings, he, he]

/-- 29.e. Przy `O ≠ 0` i różnych gęstościach jedyną niejednoznacznością ładunku
w tych danych jest znak. -/
theorem charge_ambiguity_iff (κ q q' : ℝ) (u v : Fin 2 → ℂ) (k : Fin 3 → ℤ)
    (p : Fin 3 → ℂ) (a : Fin 3) (hp : IsTransversePol n k p)
    (ha : profile3D (n := n) k p a 0 = 1) (hd : density v ≠ density u)
    (hO : orientation κ (profile3D (n := n) k p) a ≠ 0) :
    readings κ q' u v (profile3D (n := n) k p) a =
      readings κ q u v (profile3D (n := n) k p) a ↔ q' = q ∨ q' = -q := by
  let estimate (t : ℝ × ℝ × ℝ) := chargeEstimator (density u) (density v) t.1 t.2.1 t.2.2
  have he (r : ℝ) :
      estimate (readings κ r u v (profile3D (n := n) k p) a) = r ^ 2 :=
    (recover_charge_sq κ r u v k p a hp ha hd hO).2.2.2.2
  constructor
  · intro h
    have e := congrArg estimate h
    rw [he, he] at e
    exact sq_eq_sq_iff_eq_or_eq_neg.mp e
  · rintro (rfl | rfl)
    · rfl
    · exact sign_blind κ q u v _ a

end Identification

private theorem example_data (κ q : ℝ) :
    readings κ q ![1, 0] ![2, 0] (profile3D (n := cube 2) firstIndex ![0, 1, 0]) 1 =
      (4 + 2 * κ * q ^ 2, 4 + 8 * κ * q ^ 2, 4 * κ) := by
  obtain ⟨hp, ha⟩ := example_profile
  rw [readings, transverseSq_eq κ q _ _ _ _ hp ha, transverseSq_eq κ q _ _ _ _ hp ha,
    orientation_eq κ _ _ _ ha, cube_two.2.1]
  norm_num [density, Complex.normSq_apply]
  constructor <;> ring

/-- 29.e. Kontrprzykład `s = 4, κ = 0` na rzeczywistym modzie (1,0,0) torusa 2³.
Gęstości 1 i 4 są różne. Ładunki 1 i 2 dają te same dane mimo różnych kwadratów.
Wartość dzielenia przez zero w Lean nie ratuje estymatora. -/
theorem zero_orientation_counterexample :
    let k := firstIndex
    let p : Fin 3 → ℂ := ![0, 1, 0]
    let F := profile3D (n := cube 2) k p
    let u : Fin 2 → ℂ := ![1, 0]
    let v : Fin 2 → ℂ := ![2, 0]
    IsTransversePol (cube 2) k p ∧ F 1 0 = 1 ∧
    symbolSq (modeOf (cube 2) k) = 4 ∧ density u = 1 ∧ density v = 4 ∧
    readings 0 1 u v F 1 = (4, 4, 0) ∧ readings 0 2 u v F 1 = (4, 4, 0) ∧
    (1 : ℝ) ^ 2 ≠ (2 : ℝ) ^ 2 ∧ chargeEstimator 1 4 4 4 0 ≠ (1 : ℝ) ^ 2 ∧
    ¬ ∃ decode : ℝ × ℝ × ℝ → ℝ, ∀ q : ℝ, decode (readings 0 q u v F 1) = q ^ 2 := by
  refine ⟨example_profile.1, example_profile.2, cube_two.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [density]
  · norm_num [density, Complex.normSq_apply]
  · simpa using example_data 0 1
  · simpa using example_data 0 2
  · norm_num
  · norm_num [chargeEstimator]
  · rintro ⟨decode, h⟩
    have e := h 1
    have g := h 2
    rw [example_data] at e g
    norm_num at e g
    linarith

/-- 29.e. Nawet przy `O = 4 ≠ 0` ładunki +1 i -1 dają te same odczyty
na tej samej znormalizowanej polaryzacji i przy różnych gęstościach. -/
theorem sign_counterexample :
    let F := profile3D (n := cube 2) firstIndex ![0, 1, 0]
    let u : Fin 2 → ℂ := ![1, 0]
    let v : Fin 2 → ℂ := ![2, 0]
    (1 : ℝ) ≠ -1 ∧ readings 1 1 u v F 1 = (6, 12, 4) ∧
    readings 1 (-1) u v F 1 = (6, 12, 4) ∧ chargeEstimator 1 4 6 12 4 = 1 := by
  dsimp only
  rw [sign_blind, example_data]
  norm_num [chargeEstimator, densityIntercept, densitySlope]

end SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell
end

/-!
## 26.a i 27.c · prawo radialne i pochodne przy ustalonych końcach parametryzacji

W 26.a przyjmujemy sferyczną symetrię i równanie próżniowe na (R,∞).
Wartość strumienia nie wynika z wyprowadzenia stałości. W 27.c różniczkujemy
po b na rodzinie prostych x ∈ [−L,L] w przybliżeniu pierwszego rzędu.
Konwencja ugięcia w L5 całkuje −∂ᵦn, zaś pochodna nadwyżki drogi optycznej
daje całkę +∂ᵦn. Granica dużego L dotyczy tej pochodnej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics
open Filter Topology
open SeedCore.L5_WeakFieldOpticsIntegrals

private theorem constant (R : ℝ) {f : ℝ → ℝ} (hd : ∀ r, R < r → HasDerivAt f 0 r) :
    ∃ a : ℝ, ∀ r, R < r → f r = a :=
  isOpen_Ioi.exists_is_const_of_deriv_eq_zero (s:=Set.Ioi R) isPreconnected_Ioi
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun {r} hr => (hd r hr).deriv)

/-- 26.a. Na zewnętrznym przedziale istnieje jedna dodatnia stała dla danego
profilu. Jej znak ustala dodatnia pochodna w jednym punkcie. -/
theorem exterior (R : ℝ) (hR : 0 ≤ R) (Φ g : ℝ → ℝ)
    (diff : ∀ r, R < r → HasDerivAt Φ (g r) r)
    (vac : ∀ r, R < r → HasDerivAt (fun x => x^2*g x) 0 r)
    (far : Tendsto Φ atTop (𝓝 0)) (sign : ∃ r, R < r ∧ 0 < g r) :
    ∃! a : ℝ, 0 < a ∧ ∀ r, R < r → g r = a/r^2 ∧ Φ r = -(a/r) := by
  obtain ⟨a,ha⟩ := constant R vac
  obtain ⟨r₀,hr₀,hg₀⟩ := sign
  have hrp : 0 < r₀ := lt_of_le_of_lt hR hr₀
  have ap : 0 < a := (ha r₀ hr₀) ▸ (mul_pos (sq_pos_of_pos hrp) hg₀)
  have he (r : ℝ) (hr : R < r) : g r = a/r^2 := by
    have pr := lt_of_le_of_lt hR hr
    exact (eq_div_iff (pow_ne_zero _ pr.ne')).mpr ((mul_comm _ _).trans (ha r hr))
  have hd (r : ℝ) (hr : R < r) : HasDerivAt (fun x => Φ x + a/x) 0 r := by
    have pr := lt_of_le_of_lt hR hr
    convert (diff r hr).add ((hasDerivAt_const r a).div (hasDerivAt_id' r) pr.ne') using 1
    rw [he r hr]
    ring
  obtain ⟨c,hc⟩ := constant R hd
  have hlim : Tendsto (fun r => Φ r + a/r) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun r : ℝ => a/r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero] using far.add h₀
  have hz : c = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' ((eventually_gt_atTop R).mono fun r hr => (hc r hr).symm)) hlim
  refine ⟨a,⟨ap,fun r hr => ⟨he r hr,?_⟩⟩,?_⟩
  · exact eq_neg_of_add_eq_zero_left ((hc r hr).trans hz)
  · intro y hy
    calc
      y = g r₀ * r₀ ^2 := ((eq_div_iff (pow_ne_zero _ hrp.ne')).mp (hy.2 r₀ hr₀).1).symm
      _ = a := by rw [mul_comm];exact ha r₀ hr₀

/-- 26.a. Bez warunku na strumień zgodność dwóch sił w jednym punkcie
i wspólny znak nie rozstrzygają o wykładniku. -/
theorem two_laws (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    let F (x : ℝ) := -a / x^2
    let G (x : ℝ) := -(a*r) / x^3
    F r = G r ∧ (∀ x, 0 < x → F x < 0 ∧ G x < 0) ∧ F (2*r) = 2*G (2*r) ∧
      F (2*r) ≠ G (2*r) := by
  dsimp only
  have h : ∀ x : ℝ, 0 < x → -a / x^2 < 0 ∧ -(a*r) / x^3 < 0 := by
    intro x hx
    exact ⟨div_neg_of_neg_of_pos (by linarith) (by positivity),
      div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos ha hr)) (by positivity)⟩
  have ht : -a / (2*r)^2 = 2 * (-(a*r) / (2*r)^3) := by field_simp
  exact ⟨by field_simp,h,ht,by linarith [(h (2*r) (by positivity)).2]⟩

/-- 26.a. Przy przyspieszeniu −Φ′ i γ = 1 ten sam strumień a określa
pierwszy rząd współczynnika optycznego L5. -/
theorem exterior_index (R : ℝ) (hR : 0 ≤ R) (Φ g : ℝ → ℝ)
    (diff : ∀ r, R < r → HasDerivAt Φ (g r) r)
    (vac : ∀ r, R < r → HasDerivAt (fun x => x^2*g x) 0 r)
    (far : Tendsto Φ atTop (𝓝 0)) (sign : ∃ r, R < r ∧ 0 < g r) :
    ∃ a : ℝ, 0 < a ∧ ∀ r, R < r →
      -g r = -a/r^2 ∧ weakOpticalIndex 1 a r = 1 - 2*Φ r := by
  obtain ⟨a,⟨ha,h⟩,_⟩ := exterior R hR Φ g diff vac far sign
  refine ⟨a,ha,fun r hr => ?_⟩
  rw [(h r hr).1,(h r hr).2,weakOpticalIndex]
  constructor <;> ring

private theorem scale {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Real.sqrt (1 + (x/b)^2) = Real.sqrt (x^2+b^2) / b := by
  rw [show 1+(x/b)^2 = (x^2+b^2)/b^2 by field_simp; ring,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hb.le]

/-- 27.c. Wartość cΔt na odcinku z tym samym parametrem zderzenia co w L5. -/
theorem delay (γ GM : ℝ) {b : ℝ} (hb : 0 < b) (L : ℝ) :
    shapiroIntegral γ GM b L = 2*(1+γ)*GM*Real.arsinh (L/b) := by
  rw [shapiroIntegral_exact γ GM hb,Real.arsinh,scale hb,add_div]

/-- 27.c. Pochodna cΔt po b przy ustalonym L ma znak przeciwny do ugięcia L5. -/
theorem delay_slope (γ GM : ℝ) {b : ℝ} (hb : 0 < b) (L : ℝ) :
    HasDerivAt (fun u => shapiroIntegral γ GM u L) (-(deflectionIntegral γ GM b L)) b := by
  have d := (((hasDerivAt_const b L).div (hasDerivAt_id' b) hb.ne').arsinh.const_mul
    (2*(1+γ)*GM))
  refine HasDerivAt.congr_of_eventuallyEq (f := fun u => 2*(1+γ)*GM*Real.arsinh (L/u)) ?_
    ((lt_mem_nhds hb).mono fun u hu => delay γ GM hu L)
  rw [deflectionIntegral_exact γ GM hb]
  convert d using 1
  simp only [Pi.div_apply,smul_eq_mul,scale hb]
  have hp : 0 < Real.sqrt (L^2+b^2) := by positivity
  field_simp
  ring

/-- 27.c. Jawne uzgodnienie odczytu +∂ᵦn z −∂ᵦn w L5 na tej samej prostej. -/
theorem signed_gradient (γ GM : ℝ) {b : ℝ} (hb : 0 < b) (L : ℝ) :
    deriv (fun u => shapiroIntegral γ GM u L) b =
      ∫ x in (-L)..L, deriv (fun u => weakOpticalIndex γ GM (Real.sqrt (x^2+u^2))) b := by
  have each (x : ℝ) :
      deriv (fun u => weakOpticalIndex γ GM (Real.sqrt (x^2+u^2))) b =
        -deflectionIntegrand γ GM b x := by
    have d := (neg_deriv_weakOpticalIndex γ GM hb x).neg
    rw [show -(fun u => -weakOpticalIndex γ GM (Real.sqrt (x^2+u^2))) =
        (fun u => weakOpticalIndex γ GM (Real.sqrt (x^2+u^2))) by
      funext y
      simp only [Pi.neg_apply,neg_neg]] at d
    exact d.deriv
  simp_rw [each]
  rw [intervalIntegral.integral_neg,(delay_slope γ GM hb L).deriv]
  rfl

/-- 27.c. Przy γ = 1 dostajemy współczynnik 4a i ujemne nachylenie dla a,L > 0. -/
theorem unit_gamma (a : ℝ) {b : ℝ} (hb : 0 < b) (L : ℝ) :
    shapiroIntegral 1 a b L = 4*a*Real.arsinh (L/b) ∧
    HasDerivAt (fun u => shapiroIntegral 1 a u L) (-4*a*L/(b*Real.sqrt (L^2+b^2))) b := by
  constructor
  · rw [delay 1 a hb]
    ring
  · convert delay_slope 1 a hb L using 1
    rw [deflectionIntegral_exact 1 a hb]
    ring

/-- 27.c. Granica pochodnej po parametrze zderzenia przy γ = 1. -/
theorem slope_limit (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L => deriv (fun u => shapiroIntegral 1 a u L) b) atTop (𝓝 (-4*a/b)) := by
  simp_rw [(delay_slope 1 a hb _).deriv]
  rw [show -4*a/b = -(4*a/b) by ring]
  exact (deflectionIntegral_gr_and_scalar a hb).1.neg

/-- 27.c. Osobno różniczkujemy samo ugięcie SEED, także dla skończonego L. -/
theorem deflection_slope (γ GM : ℝ) {b : ℝ} (hb : 0 < b) (L : ℝ) :
    HasDerivAt (fun u => deflectionIntegral γ GM u L)
      (-(2*(1+γ)*GM)*L*(L^2+2*b^2)/(b^2*(Real.sqrt (L^2+b^2))^3)) b := by
  have hp : 0 < Real.sqrt (L^2+b^2) := by positivity
  have hs : Real.sqrt (L^2+b^2)^2 = L^2+b^2 := Real.sq_sqrt (by positivity)
  have hr : HasDerivAt (fun u => Real.sqrt (L^2+u^2)) (b/Real.sqrt (L^2+b^2)) b := by
    have d := (((hasDerivAt_id' b).pow 2).const_add (L^2)).sqrt
      (by simp only [Pi.pow_apply]; positivity)
    simp only [Pi.pow_apply] at d
    convert d using 1
    ring
  have d := ((hasDerivAt_const b (2*(1+γ)*GM)).div (hasDerivAt_id' b) hb.ne').mul
    ((hasDerivAt_const b L).div hr hp.ne')
  have e : HasDerivAt (fun u => (2*(1+γ)*GM/u)*(L/Real.sqrt (L^2+u^2)))
      (-(2*(1+γ)*GM)*L*(L^2+2*b^2)/(b^2*(Real.sqrt (L^2+b^2))^3)) b := by
    convert d using 1
    simp only [Pi.div_apply]
    field_simp
    rw [hs]
    ring
  exact e.congr_of_eventuallyEq ((lt_mem_nhds hb).mono fun _ hu => deflectionIntegral_exact γ GM hu L)

end SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics
end

/-! ## Audyt aksjomatów obu sektorów -/

namespace SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.Mode
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.modeOf
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.index
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.forward
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.symbolSq
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.divTest
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.block
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.axisField
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.radiusSq
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.Represents
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.amplitudeStep
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.stepFrequency
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.vacuumStep
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.cube
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.firstIndex
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.coefficient
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.coefficients
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.pin
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.pulse
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.readAxis
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.read
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.splitStep
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.densitySlope
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.densityIntercept
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.chargeEstimator
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.fixedForce
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.transverseSq
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.orientation
#print axioms SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.readings
#print axioms modeOf_index
#print axioms block_apply
#print axioms forward_modeOf
#print axioms forward_eq_zero_iff
#print axioms forward_normSq
#print axioms symbolSq_modeOf
#print axioms omega_sq
#print axioms symbolSq_pos
#print axioms divTest_forward
#print axioms block_trace
#print axioms magnetic_variation
#print axioms diagonal_block
#print axioms trace_law
#print axioms profile_divergence
#print axioms full_symbol
#print axioms variation_symbol
#print axioms vacuum_total_variation
#print axioms transverse_iff
#print axioms both_quadratures
#print axioms block_transverse
#print axioms block_on_transverse
#print axioms block_kernel_iff
#print axioms nonzero_eigenpair_iff
#print axioms transverse_finrank
#print axioms two_seed_polarizations
#print axioms normalized_exists
#print axioms constant_sector
#print axioms waveNum_represents
#print axioms symbol_representative
#print axioms directional_error
#print axioms dispersion_bound
#print axioms with_flow
#print axioms long_wave_limit
#print axioms amplitude_recurrence
#print axioms step_frequency
#print axioms real_frequency_iff
#print axioms vacuum_step_eq
#print axioms profile_eigen
#print axioms transverse_iterate
#print axioms transverse_recurrence
#print axioms omega_pos_iff
#print axioms cube_first
#print axioms cube_lower_bound
#print axioms cube_minimum
#print axioms cube_two
#print axioms critical_step_growth
#print axioms cube_no_gap
#print axioms coefficient_diff
#print axioms coefficient_electro
#print axioms coefficient_divergence
#print axioms coefficient_lap
#print axioms coefficients_magnetic
#print axioms fourier_synthesis
#print axioms positive_spectrum_iff
#print axioms cube_spectral_minimum
#print axioms pulse_transverse
#print axioms pulse_admissible
#print axioms coefficient_pin
#print axioms pulse_read_z
#print axioms pulse_read_x
#print axioms pulse_detects_iff
#print axioms pulse_constant_zero
#print axioms split_step_unit
#print axioms magnetic_off_frozen
#print axioms zero_step
#print axioms vacuum_response
#print axioms pulse_signal
#print axioms pulse_signal_ne_iff
#print axioms pulse_flux_ne
#print axioms pulse_controls
#print axioms uniform_current
#print axioms fixed_force_derivative
#print axioms orientation_eq
#print axioms orientation_ne_iff
#print axioms transverseSq_eq
#print axioms two_density_fit
#print axioms recover_charge_sq
#print axioms sign_blind
#print axioms charge_ambiguity_iff
#print axioms zero_orientation_counterexample
#print axioms sign_counterexample
end SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell

namespace SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics
#print axioms exterior
#print axioms two_laws
#print axioms exterior_index
#print axioms delay
#print axioms delay_slope
#print axioms signed_gradient
#print axioms unit_gamma
#print axioms slope_limit
#print axioms deflection_slope
end SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics
