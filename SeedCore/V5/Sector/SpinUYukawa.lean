import SeedCore.V5.Sector.SpinUDefect
import SeedCore.V5.Witness.UniPulse

/-!
# Co łamie niezerowa Yukawa w neutralnym dublecie

Dwa testy są logicznie różne. Przy Φ = σ₁ mierzymy zmianę energii
po transformacji, przy Φ = σ₃ mierzymy poprzeczną siłę na zbiorze Fix.
W obu testach łącza są jednostkowe i oba więzy Gaussa zerowe.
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
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.Product
namespace SeedCore.V5.SpinU

open Filter Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Pole powierzchni zajętej warstwy w jednostkach kratowych. -/
def occupied (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : ℝ :=
  ∑ x : Sites n, if x 0 = 0 then (1 : ℝ) else 0

theorem occupied_pos : 0 < occupied n := by
  refine Finset.sum_pos' (fun x _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩
  · split <;> norm_num
  · simp

theorem layer_source (b : Mode) (y : ℝ) (i : Fin 2) :
    (∑ x : Sites n, sourceY b y (layer i x) transverseC) = occupied n * (y * 2) := by
  rw [occupied, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x 0 = 0
  · simp [layer, hx, pair_source]
  · simp [layer, hx, sourceY, jrInner, diracInner, pairInner]

/-- Dwa smaki o ładunkach ±q i tej samej orientacji dają defekt energii
−4gY na każdy obsadzony węzeł. Ten test obraca Φ, pozostawiając Ψ stałe. -/
theorem witness_energy_defect (c : Couplings) (b : Mode) (q : ℝ) :
    energy (duo c b q) (sigma (witness n transverseC)) =
      energy (duo c b q) (witness n transverseC) - 4 * c.gY * occupied n := by
  have hu : reflLinks (witness n transverseC).1.1.1 = (witness n transverseC).1.1.1 :=
    funext fun _ => funext fun _ => reflect_one
  have hx (i : Fin 2) :
      reflSpin ((witness n transverseC).1.2.2 i) = (witness n transverseC).1.2.2 i :=
    funext fun x => (twist_iff _).mpr (layer_split i x)
  rw [energy_defect _ _ hu hx]
  simp only [witness, Fin.sum_univ_two, layer_source, Model.y, duo]
  ring

theorem witness_energy_failure {c : Couplings} (hy : c.gY ≠ 0) (b : Mode) (q : ℝ) :
    energy (duo c b q) (sigma (witness n transverseC)) ≠
      energy (duo c b q) (witness n transverseC) := by
  rw [witness_energy_defect, ne_eq, sub_eq_self]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hy) occupied_pos.ne'

/-- W nieruchomym punkcie Φ = σ₃ energia z definicji nie zmieni wartości.
Jednak poprzeczna składowa pełnej siły jest równa −2gY. -/
theorem witness_rhs (c : Couplings) (b : Mode) (q : ℝ) :
    phiRHS (duo c b q) (witness n (fromSeed pole)).1 0 transverseC = -(2 * c.gY) := by
  have hl : adjointLaplacian (witness n (fromSeed pole)).1.1.1
      (witness n (fromSeed pole)).1.1.2 0 = 0 := by
    simp [adjointLaplacian, covariantDiff, witness]
  have hp : trPair ((witness n (fromSeed pole)).1.1.2 0).val transverseC.val = 0 :=
    transverse_orthogonal
  have hz : trPair 0 transverseC.val = 0 := by simp [trPair]
  rw [phiRHS, hl, hz, hp, mul_zero, sub_zero, zero_sub]
  simp only [witness, layer_origin, pair_source, Model.y, duo, Fin.sum_univ_two]
  ring

theorem witness_force (c : Couplings) (b : Mode) (q : ℝ) :
    trPair ((forceU (duo c b q) (witness n (fromSeed pole)).1).2 0).val transverseC.val =
      -(2 * c.gY) := by
  rw [scalar_force_pair, witness_rhs]

/-- Niekomutowanie na poprawnych neutralnych danych punktu stałego.
Nie wymaga ograniczeń na m, r ani minimum potencjału skalarnego. -/
theorem witness_speed_failure {c : Couplings} (hy : c.gY ≠ 0) (b : Mode) (q : ℝ) :
    speed (duo c b q) (sigma (witness n (fromSeed pole))) ≠
      sigma (speed (duo c b q) (witness n (fromSeed pole))) := by
  rw [witness_fixed]
  intro h
  have ht := (((fixed_iff _).mp h.symm).momentum 0).no_transverse
  change trPair ((forceU (duo c b q) (witness n (fromSeed pole)).1).2 0).val
    transverseC.val = 0 at ht
  rw [witness_force] at ht
  exact (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hy)) ht

/-- Dwa współczynniki początkowe dla dokładnego ruchu. Granice są
obustronne, bez postulowania rozwinięcia Taylora. -/
theorem witness_transverse_limits {c : Couplings} {b : Mode} {q : ℝ}
    {z : ℝ → World n (Fin 2)} (hz : Motion (duo c b q) z)
    (h0 : z 0 = witness n (fromSeed pole)) :
    Tendsto (fun t => trPair ((z t).2.1.2 0).val transverseC.val / t)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(2 * c.gY))) ∧
    Tendsto (fun t => trPair ((z t).1.1.2 0).val transverseC.val / t^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-c.gY)) := by
  let p := fun t => trPair ((z t).2.1.2 0).val transverseC.val
  let f := fun t => trPair ((z t).1.1.2 0).val transverseC.val
  have hp : p 0 = 0 := by simp [p, h0, witness, trPair]
  have hf : f 0 = 0 := by unfold f; rw [h0]; exact transverse_orthogonal
  have hd : HasDerivAt p (-(2 * c.gY)) 0 := by
    have hh := (higgs_motion hz 0).2.2 0 transverseC
    rw [h0, witness_rhs] at hh
    exact hh
  have he (t : ℝ) : HasDerivAt f (p t) t :=
    trPair_deriv_iff.mp ((higgs_motion hz t).2.1 0) transverseC
  constructor
  · change Tendsto (fun t => p t / t) _ _
    simpa only [zero_add, hp, sub_zero, smul_eq_mul, div_eq_inv_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp hd
  · exact quadratic_limit he hf hp (by rw [mul_neg]; exact hd)

/-- Nieosiowość obu pól w każdej dostatecznie małej niezerowej chwili,
a nie tylko w pewnym ciągu czasów zbiegającym do zera. -/
theorem witness_prompt {c : Couplings} (hy : c.gY ≠ 0) {b : Mode} {q : ℝ}
    {z : ℝ → World n (Fin 2)} (hz : Motion (duo c b q) z)
    (h0 : z 0 = witness n (fromSeed pole)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬Along ((z t).2.1.2 0) ∧ ¬Along ((z t).1.1.2 0) := by
  obtain ⟨hp,hf⟩ := witness_transverse_limits hz h0
  have hn : -(2 * c.gY) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hy)
  have he := quadratic_punctured (B := fun t => trPair ((z t).1.1.2 0).val transverseC.val)
    (neg_ne_zero.mpr hy) hf
  filter_upwards [hp.eventually_ne hn,he] with t ht ht'
  refine ⟨fun h => ht ?_, fun h => ht'.2 h.no_transverse⟩
  rw [h.no_transverse, zero_div]

/-- Rzeczywista ucieczka pędu i pola z osi w dowolnie małym czasie
dodatnim. W drugim wniosku korzystamy z dwóch kolejnych równań ruchu. -/
theorem witness_departure {c : Couplings} (hy : c.gY ≠ 0) {b : Mode} {q : ℝ}
    {z : ℝ → World n (Fin 2)} (hz : Motion (duo c b q) z)
    (h0 : z 0 = witness n (fromSeed pole)) {ε : ℝ} (hε : 0 < ε) :
    (∃ t, 0 < t ∧ t < ε ∧ ¬Along ((z t).2.1.2 0)) ∧
    (∃ t, 0 < t ∧ t < ε ∧ ¬Along ((z t).1.1.2 0)) := by
  have hh := (witness_prompt hy hz h0).filter_mono (nhdsGT_le_nhdsNE (a := 0))
  have hl : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < ε :=
    (gt_mem_nhds hε).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,⟨⟨hp,hf⟩,ht⟩,ht₀⟩ := ((hh.and hl).and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from
    self_mem_nhdsWithin)).exists
  exact ⟨⟨t,ht₀,ht,hp⟩,⟨t,ht₀,ht,hf⟩⟩

end SeedCore.V5.SpinU
