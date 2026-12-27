import SeedCore.V5.Green.B8Transport
import SeedCore.V5.Green.B8Reference

/-!
A one-direction test for the spinor phase. Microscopic time steps need not
hit any continuum period exactly. No evaluation at a negative observation
index and no assumption on a lower bound for a trigonometric eigenvector.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B8Time

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open Filter Topology
open SeedCore.L6_VariantB.Fourier.VariantB

open NormedSpace
open SeedCore.V5.B8Ref.Dispersion hiding discrete

def front (m : ℝ) (N : ℕ) (s : ℝ) := sumSpin kd (full.psiAmp m s) (physCoord N 0)
def behind (m r : ℝ) (N : ℕ) (s : ℝ) := sumSpin kd (full.psiN m r N s) (physCoord N 0)
def lip (m r : ℝ) := ∑ i, dSize m r (kd i) * (2 * ‖spin i‖)

theorem speed_bound (m r M : ℝ) (p : Y) (k : K) (x : DiracSpinor) (s t d : ℝ)
    (hg : ‖dGen M p‖ ≤ dSize m r k) (hst : |s-t| ≤ d) :
    ‖flow (dGen M p) s x - flow (dGen M p) t x‖ ≤ dSize m r k * (2*‖x‖) * d := by
  let G := dGen M p
  let z := flow G t x
  have hc : ∀ u, ‖G (flow G u z)‖ ≤ dSize m r k * (2*‖x‖) := by
    intro u
    unfold z
    rw [flow_shift]
    refine (G.le_opNorm _).trans (mul_le_mul hg ?_ (norm_nonneg _) ((norm_nonneg _).trans hg))
    exact ((exp ((u+t) • G)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (dirac_exp_bound _ _ _) (norm_nonneg _))
  have hs := increment (fun v => flow_deriv G v z) (s-t) (fun u _ => hc u)
  rw [flow_zero] at hs
  unfold z at hs
  rw [flow_shift,sub_add_cancel,mul_comm] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hst ((norm_nonneg _).trans (hc 0)))

theorem pair_bounds (m r : ℝ) (N : ℕ) (s t d : ℝ) (hst : |s-t| ≤ d) :
    dist (front m N s) (front m N t) ≤ lip m r*d ∧
    dist (behind m r N s) (behind m r N t) ≤ lip m r*d := by
  constructor
  · exact spin_nonexpanding kd _ _ _ (fun i => dSize m r (kd i) * (2*‖spin i‖)) d
      (fun i => speed_bound m r m (freq (kd i)) (kd i) (spin i) s t d
        (le_add_of_nonneg_right (dErr_nonneg r _)) hst)
  · exact spin_nonexpanding kd _ _ _ (fun i => dSize m r (kd i) * (2*‖spin i‖)) d
      (fun i => speed_bound m r (massN m r N (kd i)) (sid N (kd i)) (kd i) (spin i)
        s t d (dSize_bound m r N _) hst)

def orient (d u : ℝ) := if d < 0 then -u else u

theorem reach (d u : ℝ) (hd : 0 < |d|) (hu : 0 ≤ u) :
    ∃ k : ℕ, (k:ℝ)*|d| ≤ u ∧ |orient d u - k*d| ≤ |d| := by
  let k := ⌊u / |d|⌋₊
  have hlo : (k : ℝ) * |d| ≤ u := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have hup : u < ((k:ℝ)+1) * |d| := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  rw [add_mul,one_mul] at hup
  refine ⟨k,hlo,?_⟩
  rw [orient,abs_le]
  split
  next h => rw [abs_of_neg h] at *; constructor <;> linarith
  next h => rw [abs_of_nonneg (le_of_not_gt h)] at *; constructor <;> linarith

theorem sample_transfer (m r : ℝ) (T t : ℕ → ℝ)
    (ht : ∀ N, 0 < |t N|) (hz : Tendsto (fun N => |t N|) atTop (𝓝 0))
    (hf : Tendsto (fun N => T N*t N^2) atTop (𝓝 0))
    (hw : TickWindow T t centeredRead (fullSteps m r t) (full.limit m)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ T N →
      dist (behind m r N (orient (t N) u)) (front m N (orient (t N) u)) < ε := by
  have hb : ∀ᶠ N in atTop, |t N| ≤ 1 := hz.eventually (ge_mem_nhds zero_lt_one)
  have he4 : 0 < ε/4 := by positivity
  have hp := growing_clock full m r emN (fun _ => C)
    ((eventually_ge_atTop 7).mono fun N h => em_bound N h) T t hb hf true _ he4
  have hc := hz.const_mul (lip m r)
  rw [mul_zero] at hc
  filter_upwards [eventually_ge_atTop 2, hp, hw _ he4, hc.eventually (gt_mem_nhds he4)]
    with N hN h1 h2 h3 u hu hT
  obtain ⟨k,hk,hk'⟩ := reach (t N) u (ht N) hu
  have h := h2 k (hk.trans hT) 0
  rw [full_eq m r t N hN] at h
  have htick := (dist_triangle _ _ _).trans_lt
    (add_lt_add ((dist_comm _ _).trans_lt (h1 k (hk.trans hT) 0)) h)
  change dist (centeredRead N (full.lattice m r N (emN N) (k*t N / meshH N)) 0)
    (full.limit m (k*t N) (physCoord N 0)) < _ at htick
  rw [Data.lattice,read_average,Prod.dist_eq,max_lt_iff] at htick
  have hmid : dist (behind m r N (k*t N)) (front m N (k*t N)) < ε/4 + ε/4 := htick.1
  obtain ⟨hf',hg'⟩ := pair_bounds m r N _ _ _ hk'
  rw [dist_comm] at hf'
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (hg'.trans_lt h3) ((dist_triangle _ _ _).trans_lt
      (add_lt_add hmid (hf'.trans_lt h3)))).trans_eq (by ring))

theorem double_formula (w s : ℝ) (v : ℝ → Fin 6 → DiracSpinor) (b : Fin 6 → DiracSpinor)
    (h : ∀ u i, v u i = Real.cos (w*u) • spin i + Real.sin (w*u) • b i) (y : Y) :
    sumSpin kd (v (2*s)) y + contInitPsi y = (2 * Real.cos (w*s)) • sumSpin kd (v s) y := by
  rw [sumSpin, sumSpin, ← spin_init, ← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [atSpin,atSpin,atSpin,← smul_add,smul_comm (2 * Real.cos (w*s)),h,h,
    mul_left_comm w 2 s,Real.cos_two_mul,Real.sin_two_mul]
  congr 1
  module

theorem first_period (m b : ℝ) (N : ℕ) (d : ℝ) :
    front m N (orient d (times m b N)) = contInitPsi (physCoord N 0) := by
  have hs (j : ℕ) : Real.sin ((j:ℝ)*(2*Real.pi)) = 0 := by
    simpa only [zero_add,Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 j
  have he (i : Fin 6) : full.psiAmp m (orient d (times m b N)) i = spin i := by
    rw [continuum,orient]
    split <;> simp [time_period, hs, Real.cos_nat_mul_two_pi]
  unfold front
  rw [show full.psiAmp m (orient d (times m b N)) = spin by funext i; exact he i]
  exact spin_init _

theorem recover_drift {x y z : DiracSpinor} {c ε : ℝ} (hx : ‖x‖ = 1)
    (hc : |c| ≤ 1) (hz : z + x = (2*c) • y) (hy : dist y x < ε) (hw : dist z x < ε) :
    |c - 1| < 2 * ε := by
  have hε := (dist_nonneg.trans_lt hy)
  have h₁ : dist ((2*c) • x) ((2*c) • y) < 2*ε := by
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      ← dist_eq_norm,dist_comm x y]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hc)
      dist_nonneg).trans_lt (mul_lt_mul_of_pos_left hy (by norm_num))
  have h₂ : dist ((2*c) • y) ((2:ℝ) • x) < ε := by
    rw [← hz,two_smul,dist_add_right]
    exact hw
  have hu := (dist_triangle _ _ _).trans_lt (add_lt_add h₁ h₂)
  rw [dist_eq_norm,← sub_smul,norm_smul,hx,mul_one,Real.norm_eq_abs,
    show 2*c - 2 = 2*(c-1) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hu
  linarith

theorem phase_test (m r : ℝ) (T t : ℕ → ℝ)
    (ht : ∀ N, 0 < |t N|) (hz : Tendsto (fun N => |t N|) atTop (𝓝 0))
    (hf : Tendsto (fun N => T N*t N^2) atTop (𝓝 0))
    (hw : TickWindow T t centeredRead (fullSteps m r t) (full.limit m))
    (b ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, 2 * times m b N ≤ T N →
      |Real.cos (enN m r N * times m b N) - Real.cos (en m * times m b N)| < ε := by
  filter_upwards [sample_transfer m r T t ht hz hf hw _ (half_pos he),eventual_en m r]
    with N h hw' hu
  let s := orient (t N) (times m b N)
  have ht0 := time_pos m b N
  have hs := h _ ht0 (by linarith)
  have h2 := h _ (mul_nonneg (by norm_num : (0:ℝ)≤2) ht0) hu
  have hor : orient (t N) (2*times m b N) = 2*s := by
    unfold s orient
    split <;> ring
  have hor' (w : ℝ) : Real.cos (w*s) = Real.cos (w*times m b N) := by
    unfold s orient
    split <;> simp
  have h1 := first_period m b N (t N)
  have heq : Real.cos (en m * times m b N) = 1 := by rw [time_period,Real.cos_nat_mul_two_pi]
  have hc : front m N (2*s) = contInitPsi (physCoord N 0) := by
    have hh := double_formula (en m) s _ _ (continuum m) (physCoord N 0)
    change front m N (2*s) + _ = _ • front m N (orient (t N) (times m b N)) at hh
    rw [h1,hor',heq,mul_one,two_smul] at hh
    exact add_right_cancel hh
  rw [h1] at hs
  rw [hor,hc] at h2
  have hv : ‖contInitPsi (physCoord N 0)‖ = 1 := by
    simp [contInitPsi,physCoord,Prod.norm_def,uniformDims]
  have hh := double_formula (enN m r N) s (full.psiN m r N) (coeffN m r N)
    (fun u i => SeedCore.V5.B8Ref.Dispersion.discrete m r u N i hw') (physCoord N 0)
  rw [hor'] at hh
  rw [heq]
  exact (recover_drift hv (Real.abs_cos_le_one _) hh hs h2).trans_eq (by ring)

end SeedCore.V5.B8Time
