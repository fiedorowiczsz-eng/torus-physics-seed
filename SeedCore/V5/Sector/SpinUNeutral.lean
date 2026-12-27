import SeedCore.V5.Sector.SpinUPopulation
import SeedCore.V5.Sector.SpinUCurl
import SeedCore.V5.Sector.SpinUYukawa

/-!
# Oba smaki i oba kolory pozostają obsadzone

Ten sam stan pozwala rozdzielić wzbudzanie rzeczywistego strumienia
od ostrzejszego warunku zachowania podziału chiralnego.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.Product
namespace SeedCore.V5.SpinU

theorem pair_line_density (i j : Fin 2) : diracDensity (pair i j) = 2 := by
  have he (p : DiracSpinor) : diracDensity p = (diracInner p p).re := by
    rw [diracInner_self, Complex.ofReal_re]
  rw [he]
  fin_cases i <;> fin_cases j <;> norm_num [pair, diracInner, pairInner,
    Complex.mul_re, Complex.mul_im]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem witness_population (K : Color) (i j : Fin 2) :
    population (witness n K) i j = 2 * occupied n := by
  rw [population, occupied, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x 0 = 0
  · simp [witness, layer, hx, pair_line_density]
  · simp [witness, layer, hx, diracDensity, normSq]

/-- Zmieniamy wyłącznie potencjał rzeczywisty. Ustawiamy go na pustych
warstwach, co pozwala zadać dowolny strumień bez zmiany prądu początkowego. -/
def phased (A : LinkArray n) : World n (Fin 2) :=
  (((fun _ _ => 1, fun _ => fromSeed pole), A, layer), (0,0), 0)

theorem phased_sector (A : LinkArray n) : Sector (phased A) := by
  have hs := witness_sector (n := n)
  exact ⟨hs.links,hs.electric,hs.higgs,hs.momentum,hs.spin⟩

theorem phased_current (d : Model (Fin 2)) {A : LinkArray n}
    (hA : ∀ (a : Fin 3) (x : Sites n), x 0 = 0 → A a x = 0) :
    currentR d (phased A).1 = currentR d (witness n (fromSeed pole)).1 := by
  funext a x
  apply congrArg (fun r : ℝ => d.weight * r)
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x 0 = 0
  · have hl : linksAt d (phased A).1 i a x =
        linksAt d (witness n (fromSeed pole)).1 i a x := by
      simp only [linksAt, parallelLink, phased, witness, gridLink, hA a x hx, Pi.zero_apply]
    rw [jrNumberCurrent, jrNumberCurrent, jrCurrent_eval, jrCurrent_eval, hl]
    rfl
  · have he : layer i x = 0 := by simp [layer, hx]
    simp only [jrNumberCurrent, jrCurrent_eval, phased, witness, he,
      SeedCore.V5.B1Restrict.zero_left_bond]

/-- Brak ograniczenia na strumień w samych danych. Nie jest to teza
o zachowaniu identyczności łączy kolorowych wzdłuż ruchu. -/
theorem arbitrary_initial_flux (hn : 1 < n 0) (c : Couplings) (b : Mode)
    (q R : ℝ) (hr : c.r = 0) :
    ∃ s : World n (Fin 2), valid s ∧ Law (duo c b q) s ∧ sigma s = s ∧
      Aligned (duo c b q) s ∧ (∀ i j, 0 < population s i j) ∧
      flux s.1.2.1 2 0 0 = R ∧ currentR (duo c b q) s.1 2 0 = 2 * q ∧
      flux (currentR (duo c b q) s.1) 2 0 0 = 2 * q := by
  let A : LinkArray n := fun a x => if a = 2 ∧ x 0 ≠ 0 then -R else 0
  have h1 : (1 : Fin (n 0)) ≠ 0 := by
    intro he
    have hh := congrArg Fin.val he
    rw [Fin.val_one', Nat.mod_eq_of_lt hn, Fin.val_zero] at hh
    exact Nat.one_ne_zero hh
  have he : flux A 2 0 0 = R := by simp [flux, A, after, h1]
  have hA (a : Fin 3) (x : Sites n) (hx : x 0 = 0) : A a x = 0 := by simp [A,hx]
  have hs := phased_sector A
  refine ⟨phased A,witness_valid (n := n) (fromSeed pole),
    witness_law (n := n) c b q (fromSeed pole),
    (fixed_iff _).mpr hs,hs.aligned hr,?_,he,?_,?_⟩
  · intro i j
    change 0 < population (witness n (fromSeed pole)) i j
    rw [witness_population]
    exact mul_pos (by norm_num) occupied_pos
  · rw [phased_current _ hA]
    exact witness_current _ _ _ _
  · rw [phased_current _ hA]
    exact witness_curl hn _ _ _ _

omit [∀ a, NeZero (n a)] in
theorem line_nonzero {s : World n (Fin 2)} {i j : Fin 2}
    (h : 0 < population s i j) : (fun x => s.1.2.2 i x j) ≠ 0 := by
  intro he
  have hz (x : Sites n) : s.1.2.2 i x j = 0 := congrFun he x
  simp [population, hz, diracDensity, normSq] at h

/-- Łączny wniosek dodatni. W szczególności pełny ruch o tych danych
zachowuje cztery dodatnie obsady bez założenia osiowości w czasie. -/
theorem neutral_all_times {c : Couplings} {b : Mode} {q : ℝ} {z : ℝ → World n (Fin 2)}
    (hm : c.m = 0) (hr : c.r = 0) (hy : c.gY = 0) (he : c.lam = 0 ∨ c.v ^ 2 = 1)
    (hz : Motion (duo c b q) z) (h0 : z 0 = witness n (fromSeed pole)) (t : ℝ) :
    valid (z t) ∧ sigma (z t) = z t ∧ Sector (z t) ∧ Aligned (duo c b q) (z t) ∧
    Rest (z t) 1 ∧ ∀ i j, population (z t) i j = 2 * occupied n ∧
      0 < population (z t) i j ∧ (fun x => (z t).1.2.2 i x j) ≠ 0 := by
  have hv : valid (z 0) := by rw [h0]; exact witness_valid _
  have hs : Sector (z 0) := by rw [h0]; exact witness_sector
  obtain ⟨hv',hf,hs',ha,_,hφ,hπ⟩ :=
    initial_sector (d := duo c b q) hm hr hy he hz hv hs
      (by rw [h0]; rfl) (by rw [h0]; rfl) t
  refine ⟨hv',hf,hs',ha,(pole_rest_iff _).mpr ⟨hφ,hπ⟩,fun i j => ?_⟩
  have hn : population (z t) i j = 2 * occupied n := by
    rw [population_constant (d := duo c b q) hm hr hy hz hv hs, h0, witness_population]
  have hp : 0 < population (z t) i j := by rw [hn]; exact mul_pos (by norm_num) occupied_pos
  exact ⟨hn,hp,line_nonzero hp⟩

/-- Dla neutralnego świadka jest to pełna klasyfikacja zamrożenia
Higgsa. Przy gY ≠ 0 nie pomoże żaden dobór λ i v. -/
theorem witness_higgs_iff {c : Couplings} {b : Mode} {q : ℝ} {z : ℝ → World n (Fin 2)}
    (hm : c.m = 0) (hr : c.r = 0) (hz : Motion (duo c b q) z)
    (h0 : z 0 = witness n (fromSeed pole)) :
    (∀ t, Rest (z t) 1) ↔ c.gY = 0 ∧ (c.lam = 0 ∨ c.v ^ 2 = 1) := by
  have hi (hy : c.gY = 0) : (∀ t, Rest (z t) 1) ↔ c.lam = 0 ∨ c.v ^ 2 = 1 := by
    simp only [pole_rest_iff]
    exact initial_higgs_iff (d := duo c b q) hm hr hy hz
      (by rw [h0]; exact witness_valid _) (by rw [h0]; exact witness_sector)
      (by rw [h0]; rfl) (by rw [h0]; rfl)
  constructor
  · intro h
    have hy : c.gY = 0 := by
      by_contra hn
      obtain ⟨t,_,_,ht⟩ := (witness_departure hn hz h0 zero_lt_one).1
      apply ht
      rw [(h t).2]
      exact ⟨0,(zero_smul _ _).symm⟩
    exact ⟨hy,(hi hy).mp h⟩
  · rintro ⟨hy,he⟩
    exact (hi hy).mpr he

/-- Kontrprzykład dla obu trybów na trajektorii pełnego układu.
Niespełnienie symetrii równań wynika już z wartości pochodnej w zerze. -/
theorem neutral_motion_failure {c : Couplings} (hy : c.gY ≠ 0) {b : Mode} {q : ℝ}
    {z : ℝ → World n (Fin 2)} (hz : Motion (duo c b q) z)
    (h0 : z 0 = witness n (fromSeed pole)) :
    ¬Motion (duo c b q) (fun u => sigma (z u)) := by
  intro h
  have he : speed (duo c b q) (sigma (z 0)) = sigma (speed (duo c b q) (z 0)) :=
    (h 0).unique (transform_deriv sigma (hz 0))
  rw [h0] at he
  exact witness_speed_failure hy b q he

open Filter Topology

/-- Wspólny przedział przekłuty dla obu efektów. Orientację strumienia
wybiera q, a poprzeczną siłę i wychylenie Higgsa wybiera gY. -/
theorem joint_onset {c : Couplings} {b : Mode} {q : ℝ} {z : ℝ → World n (Fin 2)}
    (hn : 1 < n 0) (hq : q ≠ 0) (hy : c.gY ≠ 0) (hz : Motion (duo c b q) z)
    (h0 : z 0 = witness n (fromSeed pole)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < q * flux (z t).1.2.1 2 0 0 ∧
      flux (z t).1.2.1 2 0 0 ≠ 0 ∧ ¬Along ((z t).2.1.2 0) ∧
      ¬Along ((z t).1.1.2 0) ∧ ¬Sector (z t) := by
  have hb := quadratic_punctured (B := fun t => flux (z t).1.2.1 2 0 0) hq
    (witness_flux_limit hn hz h0)
  filter_upwards [hb, witness_prompt hy hz h0] with t ht he
  exact ⟨ht.1,ht.2,he.1,he.2,fun hs => he.2 (hs.higgs 0)⟩

/-- Dane o zerowym tle i prądzie z niezerową rotacją. Warunek na gY
jest potrzebny do niezmienniczości sektora, nie do samego wzbudzenia B. -/
theorem neutral_signal (hn : 1 < n 0) {q : ℝ} (hq : q ≠ 0) (c : Couplings) (b : Mode) :
    let s := witness n (fromSeed pole)
    valid s ∧ Law (duo c b q) s ∧ sigma s = s ∧
    (∀ i j, 0 < population s i j) ∧ flux s.1.2.1 = 0 ∧
    currentR (duo c b q) s.1 2 0 = 2 * q ∧ flux (currentR (duo c b q) s.1) 2 0 0 = 2 * q ∧
    ∀ z : ℝ → World n (Fin 2), Motion (duo c b q) z → z 0 = s →
      ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ flux (z t).1.2.1 2 0 0 ≠ 0 := by
  refine ⟨witness_valid _, witness_law c b q _, witness_fixed, ?_, ?_,
    witness_current c b q _, witness_curl hn c b q _, fun _ hz h0 _ hε => ?_⟩
  · intro i j
    rw [witness_population]
    exact mul_pos (by norm_num) occupied_pos
  · funext a k x
    exact flux_zero a k x
  · exact witness_flux hn hq hz h0 hε

end SeedCore.V5.SpinU
