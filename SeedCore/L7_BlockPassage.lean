import SeedCore.L7_MeshCauchy
import SeedCore.L6_LocalConsistency

/-! # Przeliczenie silnych równań z ładunkiem q na reszty lokalne

Wyraźnie oddzielamy lokalną zgodność operatorów od stabilności ciągu siatek.
Dla q = 1 uzyskujemy dokładnie równania L6, dla q = 0 mamy świadka liniowego. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_BlockPassage
open SeedCore.L7_CanonicalFlow SeedCore.L7_MeshCauchy
open SeedCore.L6_LocalConsistency

open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier SeedCore.L6_VariantB.Fourier SeedCore.L6_NonlinearCoupledContinuumGate
open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open Filter Topology
open SeedCore.L6_LocalConsistency.Local


theorem magnetic_formula {A : OneForm} {D B : Fin 3 → Fin 3 → Y → ℝ}
    (hA : ∀ a b y, HasDerivAt (fun s => A b (Function.update y a s)) (D a b y) (y a))
    (hB : ∀ a b y, HasDerivAt (fun s => D a b (Function.update y b s) -
      D b a (Function.update y b s)) (B a b y) (y b)) (a : Fin 3) (y : Y) :
    magneticC A a y = ∑ b, B a b y := by
  refine Finset.sum_congr rfl fun b _ => ?_
  have he : curlC A a b = fun z => D a b z - D b a z := by
    funext z
    rw [curlC, partialD_eq_of_hasDerivAt (f := A b) (hA a b z),
      partialD_eq_of_hasDerivAt (f := A a) (hA b a z)]
  rw [he]
  exact partialD_eq_of_hasDerivAt (f := fun z => D a b z - D b a z) (hB a b y)

theorem spinor_formula (q : ℝ) (A : OneForm) {Ψ : Y → DiracSpinor}
    {D : Fin 3 → Y → DiracSpinor}
    (hΨ : ∀ a y, HasDerivAt (fun s => Ψ (Function.update y a s)) (D a y) (y a)) (y : Y) :
    diracC 1 q A Ψ y =
      contDiracH (fun a => q * A a y) (Ψ y) (fun a => D a y) := by
  have he : diracC 1 q A Ψ y = diracC 1 1 (fun a z => q * A a z) Ψ y := by
    simp only [diracC, weylC, covD, one_mul]
  have hp : spinPartial Ψ y = fun a => D a y := by
    funext a
    exact Prod.ext (partialD_eq_of_hasDerivAt (f := fun z => (Ψ z).1) (deriv_left (hΨ a y)))
      (partialD_eq_of_hasDerivAt (f := fun z => (Ψ z).2) (deriv_right (hΨ a y)))
  rw [he, diracC_eq_contDiracH, hp]

theorem charged_local {q : ℝ} (g : ChargeProblem q) (t : ℝ) :
    LocalPDEAt 1 q g.ψ g.A g.E t := by
  refine ⟨fun y => ?_, g.faraday t, fun a y => ?_⟩
  · rw [spinor_formula q (g.A t) (g.spatial_psi t)]
    exact g.dirac t y
  · rw [ampereC, magnetic_formula (g.spatial_A t) (g.spatial_B t)]
    exact g.ampere t a y

theorem charged_residual {q : ℝ} (g : ChargeProblem q) (T : ℝ)
    (hc : JointForm 4 g.A) (hs : ContDiff ℝ 3 (Function.uncurry g.ψ)) :
    ∃ C₂ C₁ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₁ ∧ ∀ t, |t| ≤ T → ∀ (r : ℝ) (N : ℕ),
      systemResidual 1 r q g.ψ g.A g.E t N ≤ C₂ * meshH N ^ 2 + |r| * C₁ * meshH N :=
  local_residual_uniform (fun t _ => charged_local g t) g.periodic_A hc g.periodic_psi hs

theorem trace_residual {q : ℝ} (h : MeshCauchy q) (laws : RemainingLaws q (traceAt q))
    (T : ℝ) (hc : JointForm 4 (pot (traceAt q)))
    (hs : ContDiff ℝ 3 (Function.uncurry (psi (traceAt q)))) :
    ∃ C₂ C₁ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₁ ∧ ∀ t, |t| ≤ T → ∀ (r : ℝ) (N : ℕ),
      systemResidual 1 r q (psi (traceAt q)) (pot (traceAt q)) (elec (traceAt q)) t N ≤
        C₂ * meshH N ^ 2 + |r| * C₁ * meshH N :=
  charged_residual (fromMesh h laws) T hc hs

end SeedCore.L7_BlockPassage
end

/-! ## Zbieżność lokalna przy przemieszczającym się punkcie i dobór skali

Warunek Tracks pozwala jednocześnie zmieniać czas, miejsce i numer siatki.
Z samej zbieżności, bez znanego tempa, wybieramy podciąg i całkowitą
liczbę kroków o zanikającej długości fizycznej. Błąd dzielony przez tę
długość nadal zanika lokalnie jednostajnie. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_BlockPassage
open SeedCore.L7_CanonicalFlow SeedCore.L7_MeshCauchy
open SeedCore.L6_LocalConsistency

open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier SeedCore.L6_VariantB.Fourier SeedCore.L6_NonlinearCoupledContinuumGate
open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open Filter Topology
open SeedCore.L6_LocalConsistency.Local (shift shift_zero shift_add shift_comm)
namespace Passage


abbrev MapAt (V : Type) := ℕ → Point → V
abbrev nearAt (z : Point) := (atTop : Filter ℕ) ×ˢ 𝓝 z

def Tracks {V : Type} [TopologicalSpace V] (f : MapAt V) (g : Point → V) : Prop :=
  ∀ z, Tendsto (fun p : ℕ × Point => f p.1 p.2) (nearAt z) (𝓝 (g z))

section Algebra
variable {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
variable {f : MapAt V} {g : Point → V}

theorem Tracks.at (hf : Tracks f g) (z : Point) :
    Tendsto (fun n => f n z) atTop (𝓝 (g z)) :=
  (hf z).comp (tendsto_id.prodMk tendsto_const_nhds)

theorem Tracks.along (hf : Tracks f g) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tracks (fun j => f (n j)) g :=
  fun z => (hf z).comp ((hn.comp tendsto_fst).prodMk tendsto_snd)

theorem Tracks.map (hf : Tracks f g) {u : V → W} (hu : Continuous u) :
    Tracks (fun n z => u (f n z)) (fun z => u (g z)) :=
  fun z => (hu.tendsto _).comp (hf z)

theorem Tracks.pair (hf : Tracks f g) {j : MapAt W} {k : Point → W} (hj : Tracks j k) :
    Tracks (fun n z => (f n z, j n z)) (fun z => (g z, k z)) :=
  fun z => (hf z).prodMk_nhds (hj z)

theorem Tracks.pi {ι : Type} {p : ι → MapAt V} {u : ι → Point → V}
    (h : ∀ a, Tracks (p a) (u a)) :
    Tracks (fun n z a => p a n z) (fun z a => u a z) :=
  fun z => tendsto_pi_nhds.mpr fun a => h a z

theorem Tracks.const (c : V) : Tracks (fun _ _ => c) (fun _ => c) :=
  fun _ => tendsto_const_nhds

theorem Tracks.congr (hf : Tracks f g) {p : MapAt V} {q : Point → V}
    (he : ∀ n z, f n z = p n z) (hu : ∀ z, g z = q z) : Tracks p q := by
  rw [← funext (fun n => funext (he n)), ← funext hu]
  exact hf

def move (a : Fin 3) (r : ℝ) (z : Point) : Point := (z.1, shift z.2 a r)

theorem move_add (a : Fin 3) (r s : ℝ) (z : Point) :
    move a s (move a r z) = move a (r+s) z := by simp [move, shift_add]

theorem move_zero (a : Fin 3) (z : Point) : move a 0 z = z := by simp [move,shift_zero]

theorem move_comm (a b : Fin 3) (r s : ℝ) (z : Point) :
    move b s (move a r z) = move a r (move b s z) :=
  Prod.ext rfl (shift_comm z.2 a b r s)

theorem move_dist (a : Fin 3) (r : ℝ) (z : Point) : dist (move a r z) z ≤ |r| := by
  rw [Prod.dist_eq, show (move a r z).1 = z.1 from rfl, dist_self]
  refine max_le (abs_nonneg _) ((dist_pi_le_iff (abs_nonneg r)).mpr fun b => ?_)
  by_cases hb : b = a
  · subst b; simp [move, Local.shift]
  · simp [move, Local.shift, Function.update_of_ne hb]

theorem Tracks.moved (hf : Tracks f g) (a : Fin 3) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) :
    Tracks (fun n z => f n (move a (s n) z)) g := by
  intro z
  have hm : Tendsto (fun p : ℕ × Point => move a (s p.1) p.2) (nearAt z) (𝓝 z) := by
    have hc : Continuous (fun p : ℝ × Point => move a p.1 p.2) := by
      unfold move Local.shift
      refine continuous_snd.fst.prodMk (continuous_pi fun b => ?_)
      by_cases h : b = a
      · subst b; simp only [Function.update_self]; fun_prop
      · simp only [Function.update_of_ne h]; fun_prop
    have h := (hc.tendsto (0,z)).comp ((hs.comp (tendsto_fst (g := 𝓝 z))).prodMk_nhds tendsto_snd)
    simp only [move_zero] at h
    exact h
  exact (hf z).comp (tendsto_fst.prodMk hm)
end Algebra

section Convergence
variable {V : Type} [NormedAddCommGroup V] {f : MapAt V} {g : Point → V}

theorem Tracks.continuous (hf : Tracks f g) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro z
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨pn,hn,ps,hz,h⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (hf z) (ε/2) (half_pos hε))
  refine hz.mono fun w hw => ?_
  exact lt_of_le_of_lt (le_of_tendsto ((hf.at w).dist tendsto_const_nhds)
    (hn.mono fun _ hN => (h hN hw).le)) (half_lt_self hε)

theorem Tracks.local_uniform (hf : Tracks f g) : TendstoLocallyUniformly f g atTop := by
  refine tendstoLocallyUniformly_iff_filter.mpr fun z =>
    Metric.tendstoUniformlyOnFilter_iff.mpr fun ε hε => ?_
  have h := ((hf.continuous.tendsto z).comp (tendsto_snd (f := atTop (α := ℕ)))).dist (hf z)
  rw [dist_self] at h
  exact h.eventually (gt_mem_nhds hε)

theorem Tracks.of_uniform (hg : Continuous g) (hu : TendstoLocallyUniformly f g atTop) :
    Tracks f g := by
  intro z
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h := Metric.tendstoUniformlyOnFilter_iff.mp
    (tendstoLocallyUniformly_iff_filter.mp hu z) (ε/2) (half_pos he)
  have hc := (hg.tendsto z).comp (tendsto_snd (f := atTop (α := ℕ)))
  filter_upwards [h, Metric.tendsto_nhds.mp hc _ (half_pos he)] with p hp hq
  rw [dist_comm] at hp
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hp hq).trans_eq (add_halves ε))

theorem sample_tracks {q : ℝ} (h : MeshCauchy q) : Tracks (sampleAt q) (traceAt q) := by
  refine Tracks.of_uniform h.continuous (tendstoLocallyUniformly_iff_filter.mpr fun z =>
    Metric.tendstoUniformlyOnFilter_iff.mpr fun ε he => ?_)
  obtain ⟨i,hi⟩ := h.uniform (‖z‖+1) ε (by positivity) he
  refine eventually_prod_iff.mpr ⟨_,eventually_ge_atTop i,fun w => ‖w‖ < ‖z‖+1,
    (continuous_norm.tendsto z).eventually (gt_mem_nhds (by linarith)), ?_⟩
  intro N hN w hw
  exact (dist_comm _ _).trans_lt (hi N hN w hw.le)

structure Scale (h : ℕ → ℝ) where
  ix : ℕ → ℕ
  k : ℕ → ℕ
  cofinal : Tendsto ix atTop atTop
  positive : ∀ j, 0 < k j
  step : ∀ j, 0 < h (ix j)
  shrink : Tendsto (fun j => (k j : ℝ) * h (ix j)) atTop (𝓝 0)

def Accurate {h : ℕ → ℝ} (s : Scale h) (f : MapAt V) (g : Point → V) : Prop :=
  ∀ z, Tendsto (fun p : ℕ × Point => dist (f (s.ix p.1) p.2) (g p.2) /
      ((s.k p.1 : ℝ) * h (s.ix p.1))) (nearAt z) (𝓝 0)

theorem choose_blocks {h : ℕ → ℝ} (hp : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0))
    (hf : Tracks f g) : ∃ s : Scale h, Accurate s f g := by
  have choose (j : ℕ) : ∃ n : ℕ, j ≤ n ∧ h n ≤ meshH j ∧
      ∀ z : Point, ‖z‖ ≤ (j:ℝ) → dist (f n z) (g z) < meshH j ^ 2 := by
    have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp hf.local_uniform
      _ (isCompact_closedBall (0 : Point) (j:ℝ))
    obtain ⟨n,hn,hs,hh⟩ := ((eventually_ge_atTop j).and ((hl.eventually
      (gt_mem_nhds (hpos j))).and (Metric.tendstoUniformlyOn_iff.mp hu _
        (pow_pos (hpos j) 2)))).exists
    exact ⟨n,hn,hs.le,fun z hz => (dist_comm _ _).trans_lt
      (hh z (Metric.mem_closedBall.mpr (by simpa using hz)))⟩
  choose ix hix hsmall herr using choose
  let k := fun j => ⌈meshH j / h (ix j)⌉₊
  have hk (j : ℕ) : 0 < k j := Nat.ceil_pos.mpr (div_pos (hpos j) (hp _))
  have hb (j : ℕ) : meshH j ≤ (k j : ℝ) * h (ix j) :=
    (div_le_iff₀ (hp _)).mp (Nat.le_ceil _)
  have hs : Tendsto (fun j => (k j : ℝ) * h (ix j)) atTop (𝓝 0) := by
    have hc := hlim.add hlim
    rw [zero_add] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim hc hb fun j => ?_
    have hi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (div_pos (hpos j) (hp (ix j))).le) (hp (ix j))
    rw [add_mul, div_mul_cancel₀ _ (hp _).ne', one_mul] at hi
    exact hi.le.trans (add_le_add_right (hsmall j) _)
  let s : Scale h := ⟨ix,k,tendsto_atTop_mono hix tendsto_id,hk,fun j => hp _,hs⟩
  refine ⟨s,fun z => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (hlim.comp tendsto_fst)
      (Eventually.of_forall fun p => div_nonneg dist_nonneg ((hpos _).le.trans (hb p.1))) ?_
  have hm := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (‖z‖+1))
  refine eventually_prod_iff.mpr ⟨_,hm,fun w => ‖w‖ < ‖z‖+1,
    (continuous_norm.tendsto z).eventually (gt_mem_nhds (by linarith)), ?_⟩
  intro j hj w hw
  have h₀ := hpos j
  change dist (f (ix j) w) (g w) / ((k j : ℝ)*h (ix j)) ≤ meshH j
  rw [div_le_iff₀ (h₀.trans_le (hb j))]
  exact (herr j w (hw.le.trans hj)).le.trans (by
    rw [sq]; exact mul_le_mul_of_nonneg_left (hb j) h₀.le)

end Convergence
end Passage

end SeedCore.L7_BlockPassage
end

/-! ## Średnia po sześcianie węzłów i teleskopowanie różnic
Średnia przesuniętych trajektorii ma dokładnie średnią pochodną w czasie.
Różnica wzdłuż pojedynczej osi przechodzi w iloraz na szerokości bloku. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_BlockPassage
open SeedCore.L7_CanonicalFlow SeedCore.L7_MeshCauchy
open SeedCore.L6_LocalConsistency

open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier SeedCore.L6_VariantB.Fourier SeedCore.L6_NonlinearCoupledContinuumGate
open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open Filter Topology
open SeedCore.L6_LocalConsistency.Local (shift shift_zero shift_add shift_comm)
namespace Passage



variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def delta (h : ℝ) (a : Fin 3) (f : Point → V) (z : Point) : V :=
  h⁻¹ • (f (move a h z) - f z)

def back (h : ℝ) (a : Fin 3) (f : Point → V) (z : Point) : V :=
  h⁻¹ • (f z - f (move a (-h) z))

theorem back_delta (h : ℝ) (a : Fin 3) (f : Point → V) (z : Point) :
    back h a f z = delta h a f (move a (-h) z) := by
  simp only [back, delta, move_add, neg_add_cancel, move_zero]

def avg (h : ℝ) (k : ℕ) (a : Fin 3) : (Point → V) →ₗ[ℝ] (Point → V) where
  toFun f z := (k:ℝ)⁻¹ • ∑ i ∈ Finset.range k, f (move a (i*h) z)
  map_add' f g := by
    funext z
    simp only [Pi.add_apply, Finset.sum_add_distrib, smul_add]
  map_smul' c f := by
    funext z
    simp only [Pi.smul_apply, RingHom.id_apply, ← Finset.smul_sum, smul_comm c (k:ℝ)⁻¹]

theorem avg_eval (h : ℝ) (k : ℕ) (a : Fin 3) (f : Point → V) (z : Point) :
    avg h k a f z = (k:ℝ)⁻¹ • ∑ i ∈ Finset.range k, f (move a (i*h) z) := rfl

theorem avg_move (h r : ℝ) (k : ℕ) (a b : Fin 3) (f : Point → V) (z : Point) :
    avg h k a (fun w => f (move b r w)) z = avg h k a f (move b r z) := by
  simp only [avg_eval, move_comm a b _ r]

theorem avg_comm (h : ℝ) (k : ℕ) (a b : Fin 3) (f : Point → V) :
    avg h k a (avg h k b f) = avg h k b (avg h k a f) := by
  funext z
  simp only [avg_eval, ← Finset.smul_sum]
  conv_lhs => rw [Finset.sum_comm]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg f (move_comm _ _ _ _ _)

theorem telescope (h : ℝ) (k : ℕ) (a : Fin 3) (f : Point → V) :
    avg h k a (delta h a f) = delta (k*h) a f := by
  funext z
  have hd (i : ℕ) : move a h (move a (i*h) z) = move a (((i+1 : ℕ):ℝ)*h) z := by
    rw [move_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  simp only [avg_eval, delta, hd, ← Finset.smul_sum]
  rw [Finset.sum_range_sub (fun i => f (move a (i*h) z)) k, Nat.cast_zero, zero_mul,
    move_zero, smul_smul, mul_inv]

def block (h : ℝ) (k : ℕ) : (Point → V) →ₗ[ℝ] (Point → V) :=
  (avg h k 0).comp ((avg h k 1).comp (avg h k 2))

theorem block_eval (h : ℝ) (k : ℕ) (f : Point → V) :
    block h k f = avg h k 0 (avg h k 1 (avg h k 2 f)) := rfl

theorem block_move (h r : ℝ) (k : ℕ) (a : Fin 3) (f : Point → V) (z : Point) :
    block h k (fun w => f (move a r w)) z = block h k f (move a r z) := by
  simp only [block_eval, show ∀ (b : Fin 3) (u : Point → V),
      avg h k b (fun w => u (move a r w)) = fun w => avg h k b u (move a r w) from
    fun b u => funext (avg_move h r k b a u)]

theorem block_back (h : ℝ) (k : ℕ) (a : Fin 3) (f : Point → V) :
    block h k (back h a f) = back h a (block h k f) := by
  have he : back h a f = h⁻¹ • (f - fun w => f (move a (-h) w)) := rfl
  rw [he, map_smul, map_sub]
  funext z
  rw [Pi.smul_apply, Pi.sub_apply, block_move]
  rfl

def TimeLaw (f d : Point → V) : Prop :=
  ∀ t y, HasDerivAt (fun s => f (s,y)) (d (t,y)) t

theorem TimeLaw.avg_time {f d : Point → V} (hd : TimeLaw f d)
    (h : ℝ) (k : ℕ) (a : Fin 3) : TimeLaw (avg h k a f) (avg h k a d) := by
  intro t y
  simp only [avg_eval,move]
  exact (HasDerivAt.fun_sum (u := Finset.range k)
    (A := fun i s => f (s,shift y a (i*h))) (fun i _ => hd t (shift y a (i*h)))).const_smul _

theorem TimeLaw.block_time {f d : Point → V} (hd : TimeLaw f d)
    (h : ℝ) (k : ℕ) : TimeLaw (block h k f) (block h k d) :=
  ((hd.avg_time h k 2).avg_time h k 1).avg_time h k 0

theorem avg_bound {h b : ℝ} {k : ℕ} (a : Fin 3) (f : Point → V) (z : Point)
    (u : V) (hk : 0 < k) (hb : ∀ i < k, dist (f (move a (i*h) z)) u ≤ b) :
    dist (avg h k a f z) u ≤ b := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsum : (k:ℝ)⁻¹ • (∑ _i ∈ Finset.range k, u) = u := by
    simp only [Finset.sum_const,Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ hp.ne']
  rw [dist_eq_norm, avg_eval, ← hsum, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
  refine (norm_sum_le_of_le _ (n := fun _ => b) ?_).trans (by simp)
  intro i hi
  rw [← dist_eq_norm]
  exact hb i (Finset.mem_range.mp hi)

theorem Tracks.avg_limit {f : MapAt V} {u : Point → V} (hf : Tracks f u)
    {h : ℕ → ℝ} {k : ℕ → ℕ} (hp : ∀ j, 0 < h j) (hk : ∀ j, 0 < k j)
    (hs : Tendsto (fun j => (k j:ℝ) * h j) atTop (𝓝 0)) (a : Fin 3) :
    Tracks (fun j => avg (h j) (k j) a (f j)) u := by
  intro z
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨pn,hn,ps,hz,hh⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (hf z) (ε/2) (half_pos hε))
  obtain ⟨δ,hδ,hw⟩ := Metric.eventually_nhds_iff.mp hz
  refine eventually_prod_iff.mpr ⟨_,hn.and (hs.eventually (gt_mem_nhds (half_pos hδ))),
    fun w => dist w z < δ/2,Metric.ball_mem_nhds _ (half_pos hδ), ?_⟩
  intro j hj w hy
  refine lt_of_le_of_lt (avg_bound a (f j) w (u z) (hk j) ?_) (half_lt_self hε)
  intro i hi
  refine (hh hj.1 (hw ?_)).le
  have ht := (move_dist a (i*h j) w).trans (le_of_eq (abs_of_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hp j).le)))
  have hb := ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) (hp j).le)
  exact (dist_triangle _ w _).trans_lt ((add_lt_add (hb.trans_lt hj.2) hy).trans_eq (add_halves δ))

theorem Tracks.block_limit {f : MapAt V} {u : Point → V} (hf : Tracks f u)
    {h : ℕ → ℝ} (s : Scale h) :
    Tracks (fun j => block (h (s.ix j)) (s.k j) (f (s.ix j))) u := by
  have hb := (hf.along s.cofinal).avg_limit s.step s.positive s.shrink 2
  exact (hb.avg_limit s.step s.positive s.shrink 1).avg_limit s.step s.positive s.shrink 0

end Passage

end SeedCore.L7_BlockPassage
end

/-! ## Przechodzenie do granicy średnich różnic
Potrzebna jest zwykła pochodna w kierunku, ciągła względem (t,y).
Bez założenia o różniczkowalności odczytów siatki względem y. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_BlockPassage
open SeedCore.L7_CanonicalFlow SeedCore.L7_MeshCauchy
open SeedCore.L6_LocalConsistency

open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier SeedCore.L6_VariantB.Fourier SeedCore.L6_NonlinearCoupledContinuumGate
open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open Filter Topology
open SeedCore.L6_LocalConsistency.Local (shift shift_zero shift_add shift_comm)
namespace Passage



variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Spatial (a : Fin 3) (f d : Point → V) : Prop where
  deriv : ∀ t y, HasDerivAt (fun x => f (t, Function.update y a x)) (d (t,y)) (y a)
  joint : Continuous d

variable {a : Fin 3} {g d : Point → V} {h : ℕ → ℝ} {f : MapAt V}

theorem Spatial.line (hd : Spatial a g d) (z : Point) (r : ℝ) :
    HasDerivAt (fun x => g (move a x z)) (d (move a r z)) r := by
  have he := hd.deriv z.1 (shift z.2 a r)
  rw [Local.shift, Function.update_self] at he
  simp only [Function.update_idem] at he
  simpa only [Function.comp_def, move, Local.shift, mul_one, one_smul,
    smul_eq_mul] using he.scomp r ((hasDerivAt_id' r).const_add (z.2 a))

theorem Spatial.quotient (hd : Spatial a g d) (hp : ∀ j, 0 < h j)
    (hl : Tendsto h atTop (𝓝 0)) :
    Tracks (fun j => delta (h j) a g) d := by
  intro z
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hw⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (hd.joint.tendsto z) (ε/2) (half_pos hε))
  refine eventually_prod_iff.mpr ⟨_,hl.eventually (gt_mem_nhds (half_pos hδ)),
    fun w => dist w z < δ/2,Metric.ball_mem_nhds _ (half_pos hδ), ?_⟩
  intro j hj w hy
  let F (r : ℝ) := g (move a r w) - r • d z
  have hb : ‖F (h j) - F 0‖ ≤ ε/2 * ‖h j - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun r => d (move a r w) - d z) (fun r _ => ?_) (fun r hr => ?_)
      (convex_Icc 0 (h j)) ⟨le_rfl, (hp j).le⟩ ⟨(hp j).le,le_rfl⟩
    · have h₁ := (hd.line w r).sub ((hasDerivAt_id' r).smul_const (d z))
      simpa only [one_smul, F, Pi.sub_def] using h₁.hasDerivWithinAt (s := Set.Icc 0 (h j))
    · rw [← dist_eq_norm]
      refine (hw ?_).le
      have hh := (move_dist a r w).trans (le_of_eq (abs_of_nonneg hr.1))
      exact (dist_triangle _ w _).trans_lt
        ((add_lt_add ((hh.trans hr.2).trans_lt hj) hy).trans_eq (add_halves δ))
  simp only [F, move_zero, zero_smul, sub_zero, Real.norm_eq_abs, abs_of_pos (hp j)] at hb
  have ha : delta (h j) a g w - d z = (h j)⁻¹ • (g (move a (h j) w) - h j • d z - g w) := by
    simp only [delta, smul_sub, inv_smul_smul₀ (hp j).ne']
    abel
  change dist (delta (h j) a g w) (d z) < ε
  rw [dist_eq_norm, ha, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp j)),
    inv_mul_lt_iff₀ (hp j)]
  exact hb.trans_lt (by nlinarith [hp j])

omit [NormedSpace ℝ V] in
theorem Accurate.component {s : Scale h} {ι : Type} [Fintype ι]
    {F : MapAt (ι → V)} {G : Point → ι → V} (ha : Accurate s F G) (i : ι) :
    Accurate s (fun n z => F n z i) (fun z => G z i) := by
  intro z
  have hp (p : ℕ × Point) : 0 < (s.k p.1:ℝ) * h (s.ix p.1) :=
    mul_pos (by exact_mod_cast s.positive _) (s.step _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ha z)
    (fun p => div_nonneg dist_nonneg (hp p).le)
    (fun p => div_le_div_of_nonneg_right (dist_le_pi_dist _ _ i) (hp p).le)

theorem Accurate.coarse {s : Scale h} (ha : Accurate s f g) (hd : Spatial a g d) :
    Tracks (fun j => delta ((s.k j:ℝ)*h (s.ix j)) a (f (s.ix j))) d := by
  let l := fun j => (s.k j:ℝ)*h (s.ix j)
  have hl (j : ℕ) : 0 < l j := mul_pos (by exact_mod_cast s.positive _) (s.step _)
  let e (j : ℕ) (z : Point) := (l j)⁻¹ • (f (s.ix j) z - g z)
  have he : Tracks e (fun _ => 0) := by
    intro z
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hl _)),
      div_eq_inv_mul, dist_eq_norm, l] using ha z
  have hc := hd.quotient hl s.shrink
  intro z
  have hh := (hc z).add (((he.moved a s.shrink) z).sub (he z))
  rw [sub_zero,add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun p => ?_)
  simp only [delta,e,l,smul_sub]; abel

theorem Accurate.forward {s : Scale h} (ha : Accurate s f g) (hd : Spatial a g d) :
    Tracks (fun j => block (h (s.ix j)) (s.k j) (delta (h (s.ix j)) a (f (s.ix j)))) d := by
  have hc := ha.coarse hd
  have hm (b c : Fin 3) :=
    (hc.avg_limit s.step s.positive s.shrink b).avg_limit s.step s.positive s.shrink c
  simp only [block_eval]
  fin_cases a
  · have he (r : ℝ) (k : ℕ) (p : Point → V) :
        avg r k 0 (avg r k 1 (avg r k 2 p)) = avg r k 1 (avg r k 2 (avg r k 0 p)) := by
      rw [avg_comm r k 0 1, avg_comm r k 0 2]
    apply (hm 2 1).congr _ (fun _ => rfl)
    intro j z
    rw [he, ← telescope]
    rfl
  · apply (hm 2 0).congr _ (fun _ => rfl)
    intro j z
    rw [avg_comm _ _ 1 2, ← telescope]
    rfl
  · apply (hm 1 0).congr _ (fun _ => rfl)
    intro j z
    rw [← telescope]
    rfl

theorem Accurate.backward {s : Scale h} (ha : Accurate s f g) (hd : Spatial a g d)
    (hl : Tendsto h atTop (𝓝 0)) :
    Tracks (fun j => block (h (s.ix j)) (s.k j) (back (h (s.ix j)) a (f (s.ix j)))) d := by
  have hs : Tendsto (fun j => -h (s.ix j)) atTop (𝓝 0) := by
    simpa using (hl.comp s.cofinal).neg
  apply ((ha.forward hd).moved a hs).congr _ (fun _ => rfl)
  intro j z
  rw [← block_move, show ∀ v : ℝ, back v a (f (s.ix j)) =
      (fun p => delta v a (f (s.ix j)) (move a (-v) p)) from fun v => funext (back_delta v a _)]

end Passage

end SeedCore.L7_BlockPassage
end

/-! ## Granica dyskretnego prawa bilansu
Uśrednienie pochodnej po czasie i teleskopowanie różnic w przestrzeni.
Siatki nie muszą mieć zbieżnych pochodnych ani oszacowania tempa błędu. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_BlockPassage
open SeedCore.L7_CanonicalFlow SeedCore.L7_MeshCauchy
open SeedCore.L6_LocalConsistency

open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier SeedCore.L6_VariantB.Fourier SeedCore.L6_NonlinearCoupledContinuumGate
open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open Filter Topology
open SeedCore.L6_LocalConsistency.Local (shift shift_zero shift_add shift_comm)
namespace Passage



variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def balance (h : ℝ) (P : Fin 3 → Point → V) (J : Point → V) : Point → V :=
  (∑ a, back h a (P a)) + J

theorem balance_apply (h : ℝ) (P : Fin 3 → Point → V) (J : Point → V) (z : Point) :
    balance h P J z = (∑ a, back h a (P a) z) + J z := by
  rw [balance, Pi.add_apply, Finset.sum_apply]

theorem balance_block (h : ℝ) (k : ℕ) (P : Fin 3 → Point → V) (J : Point → V) :
    block h k (balance h P J) = balance h (fun a => block h k (P a)) (block h k J) := by
  simp only [balance,map_add,map_sum,block_back]

variable {f j : MapAt V} {g u : Point → V} {h : ℕ → ℝ}
  {p : Fin 3 → MapAt V} {v d : Fin 3 → Point → V}

theorem Tracks.time_limit [CompleteSpace V] (hf : Tracks f g) (hj : Tracks j u)
    (ht : ∀ n, TimeLaw (f n) (j n)) : TimeLaw g u := by
  intro t y
  have htend : Tendsto (fun r : ℕ × ℝ => j r.1 (r.2,y))
      ((atTop : Filter ℕ) ×ˢ 𝓝 t) (𝓝 (u (t,y))) :=
    (hj (t,y)).comp (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds))
  have hu : TendstoUniformlyOnFilter (fun n t' => j n (t',y))
      (fun _ => u (t,y)) atTop (𝓝 t) := by
    refine Metric.tendstoUniformlyOnFilter_iff.mpr fun ε hε => ?_
    exact (Metric.tendsto_nhds.mp htend ε hε).mono fun _ he => (dist_comm _ _).trans_lt he
  exact hasDerivAt_of_tendstoUniformlyOnFilter (f := fun n t' => f n (t',y))
    (g := fun w => g (w,y)) hu (Eventually.of_forall fun r => ht r.1 r.2 y)
      (Eventually.of_forall fun w => hf.at (w,y))

theorem smoothed_balance (hp : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0))
    (hv : ∀ a, Tracks (p a) (v a)) (hd : ∀ a, Spatial a (v a) (d a))
    (hj : Tracks j u) :
    ∃ s : Scale h, Tracks
      (fun l => block (h (s.ix l)) (s.k l)
        (balance (h (s.ix l)) (fun a => p a (s.ix l)) (j (s.ix l))))
      (fun z => (∑ a, d a z) + u z) := by
  obtain ⟨s,hs⟩ := choose_blocks hp hl (Tracks.pi hv)
  have he (a : Fin 3) := (hs.component a).backward (hd a) hl
  refine ⟨s,fun z => ?_⟩
  have hb := tendsto_finsetSum (f := fun a (r : ℕ × Point) =>
    block (h (s.ix r.1)) (s.k r.1) (back (h (s.ix r.1)) a (p a (s.ix r.1))) r.2)
      (a := fun a => d a z) Finset.univ (fun a _ => he a z)
  refine (hb.add (hj.block_limit s z)).congr' (Eventually.of_forall fun r => ?_)
  simp only [balance, map_add, map_sum, Pi.add_apply, Finset.sum_apply]

/-- Żadne równanie dla g nie jest przesłanką. -/
theorem first_order [CompleteSpace V] (hp : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0))
    (hf : Tracks f g) (hv : ∀ a, Tracks (p a) (v a)) (hd : ∀ a, Spatial a (v a) (d a))
    (hj : Tracks j u)
    (ht : ∀ n, TimeLaw (f n) (balance (h n) (fun a => p a n) (j n))) :
    TimeLaw g (fun z => (∑ a, d a z) + u z) := by
  obtain ⟨s,hs⟩ := smoothed_balance hp hl hv hd hj
  exact (hf.block_limit s).time_limit hs fun l => (ht _).block_time _ _

/-- Wersja bez pochodnej w czasie, do przejścia z dyskretnego prawa Gaussa. -/
theorem static_balance (hp : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0))
    (hv : ∀ a, Tracks (p a) (v a)) (hd : ∀ a, Spatial a (v a) (d a))
    (hj : Tracks j u)
    (ht : ∀ n, balance (h n) (fun a => p a n) (j n) = 0) :
    ∀ z, (∑ a, d a z) + u z = 0 := by
  obtain ⟨s,hs⟩ := smoothed_balance hp hl hv hd hj
  intro z
  have he := hs.at z
  simp only [ht, map_zero, Pi.zero_apply] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

def face (r : ℝ) (A : Fin 3 → Point → ℝ) (a b : Fin 3) :=
  delta r a (A b) - delta r b (A a)

theorem second_order (hp : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0))
    {E J : MapAt ℝ} {e j₀ : Point → ℝ}
    {A : Fin 3 → MapAt ℝ} {A₀ : Fin 3 → Point → ℝ}
    {G B : Fin 3 → Fin 3 → Point → ℝ}
    (he : Tracks E e) (hA : ∀ b, Tracks (A b) (A₀ b))
    (hg : ∀ a b, Spatial a (A₀ b) (G a b))
    (hb : ∀ a b, Spatial b (G a b - G b a) (B a b))
    (hj : Tracks J j₀) (a : Fin 3)
    (ht : ∀ n, TimeLaw (E n) (balance (h n) (face (h n) (fun b => A b n) a) (J n))) :
    TimeLaw e (fun z => (∑ b, B a b z) + j₀ z) := by
  obtain ⟨s,hs⟩ := choose_blocks hp hl (Tracks.pi hA)
  let fac := fun b l => block (h (s.ix l)) (s.k l)
    (face (h (s.ix l)) (fun i => A i (s.ix l)) a b)
  have hf (b : Fin 3) : Tracks (fac b) (G a b - G b a) := by
    intro z
    have hu := (hs.component b).forward (hg a b) z
    have hv := (hs.component a).forward (hg b a) z
    refine (hu.sub hv).congr' (Eventually.of_forall fun r => ?_)
    simp only [fac, face, map_sub, Pi.sub_apply]
  refine first_order s.step (hl.comp s.cofinal) (he.block_limit s) hf (hb a)
    (hj.block_limit s) (fun l => ?_)
  have hu := (ht (s.ix l)).block_time (h (s.ix l)) (s.k l)
  rw [balance_block] at hu
  exact hu

end Passage

end SeedCore.L7_BlockPassage
end

/-! ## Podniesienie siatki na nakrycie i usunięcie skali
Odczyt jest stały na półotwartych komórkach. Przesunięcie o h działa na
nim dosłownie jak after, włącznie z granicami komórek i szwem torusa. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_BlockPassage
open SeedCore.L7_CanonicalFlow SeedCore.L7_MeshCauchy
open SeedCore.L6_LocalConsistency

open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier SeedCore.L6_VariantB.Fourier SeedCore.L6_NonlinearCoupledContinuumGate
open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open Filter Topology
open SeedCore.L6_LocalConsistency.Local (shift shift_zero shift_add shift_comm)
namespace Passage



open scoped Fin.CommRing

def node (N : ℕ) (y : Y) := cellNode N (wrap y) (wrap_mem y)

theorem node_int (N : ℕ) (y : Y) (a : Fin 3) :
    node N y a = (↑⌊y a * ((N:ℝ)+1)⌋ : Fin (N+1)) := by
  let L : ℝ := (N:ℝ)+1
  let u := Int.fract (y a) * L
  have hn : 0 ≤ u := mul_nonneg (Int.fract_nonneg _) (by unfold L; positivity)
  have he : u = y a * L - ((⌊y a⌋ * ((N+1:ℕ):ℤ) : ℤ) : ℝ) := by
    unfold u L Int.fract
    push_cast
    ring
  have hv : (node N y a).val = ⌊u⌋₊ := rfl
  have hc : ((node N y a).val : Fin (N+1)) = node N y a := by
    apply Fin.ext
    rw [Fin.val_natCast]
    exact Nat.mod_eq_of_lt (node N y a).isLt
  rw [← hc,hv,show (↑⌊u⌋₊ : Fin (N+1)) = (↑⌊u⌋ : Fin (N+1)) by
    rw [← Int.natCast_floor_eq_floor hn,Int.cast_natCast]]
  rw [he, Int.floor_sub_intCast,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Fin.natCast_self,
    mul_zero,sub_zero]

theorem node_next (N : ℕ) (a : Fin 3) (y : Y) :
    node N (shift y a (meshH N)) = after a (node N y) := by
  funext b
  by_cases hb : b = a
  · subst b
    change node N _ a = Function.update (node N y) a (node N y a + 1) a
    rw [Function.update_self, node_int,node_int, Local.shift,Function.update_self,add_mul,
      meshH,div_mul_cancel₀ _ (by positivity), Int.floor_add_one, Int.cast_add,Int.cast_one]
    rfl
  · rw [after,Function.update_of_ne hb, node_int,node_int,Local.shift,Function.update_of_ne hb]

theorem node_prev (N : ℕ) (a : Fin 3) (y : Y) :
    node N (shift y a (-meshH N)) = before a (node N y) := by
  have he := node_next N a (shift y a (-meshH N))
  rw [shift_add,neg_add_cancel,shift_zero] at he
  exact ((translation a).left_inv _).symm.trans (congrArg (before a) he.symm)

def state (q : ℝ) (N : ℕ) (t : ℝ) := trajectory q N (t/meshH N)
def spin (q : ℝ) (N : ℕ) (z : Point) := (sampleAt q N z).1
def link (q : ℝ) (a : Fin 3) (N : ℕ) (z : Point) := (sampleAt q N z).2.1 a
def field (q : ℝ) (a : Fin 3) (N : ℕ) (z : Point) := (sampleAt q N z).2.2 a
def ψlim (q : ℝ) (z : Point) := (traceAt q z).1
def Alim (q : ℝ) (a : Fin 3) (z : Point) := (traceAt q z).2.1 a
def Elim (q : ℝ) (a : Fin 3) (z : Point) := (traceAt q z).2.2 a

theorem spin_tracks {q : ℝ} (h : MeshCauchy q) : Tracks (spin q) (ψlim q) :=
  fun z => (sample_tracks h z).fst_nhds

theorem link_tracks {q : ℝ} (h : MeshCauchy q) (a : Fin 3) :
    Tracks (link q a) (Alim q a) :=
  fun z => (sample_tracks h z).snd_nhds.fst_nhds.apply_nhds a

theorem field_tracks {q : ℝ} (h : MeshCauchy q) (a : Fin 3) :
    Tracks (field q a) (Elim q a) :=
  fun z => (sample_tracks h z).snd_nhds.snd_nhds.apply_nhds a

def normalized (q : ℝ) (N : ℕ) (t : ℝ) : DiracField (uniformDims N) :=
  fun x => (Local.spinScale N)⁻¹ • (state q N t).1 x

theorem spin_eq (q : ℝ) (N : ℕ) (z : Point) :
    spin q N z = normalized q N z.1 (node N z.2) := by
  simp only [spin, sampleAt, reconstructT, readState, normalized, node, state,
    Local.spinScale, Complex.ofReal_inv]
  rfl

theorem spin_recover (q : ℝ) (N : ℕ) (z : Point) :
    (state q N z.1).1 (node N z.2) = Local.spinScale N • spin q N z := by
  rw [spin_eq,normalized, smul_inv_smul₀ (Local.spinScale_ne_zero N)]

theorem link_recover (q : ℝ) (a : Fin 3) (N : ℕ) (z : Point) :
    (state q N z.1).2.1 a (node N z.2) = meshH N * link q a N z :=
  (mul_inv_cancel_left₀ (hpos N).ne' _).symm

theorem density_recover (q : ℝ) (N : ℕ) (z : Point) :
    diracDensity ((state q N z.1).1 (node N z.2)) = meshH N ^ 3 * diracDensity (spin q N z) := by
  rw [spin_recover]
  simp only [diracDensity, normSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul,
    mul_pow, Local.norm_spinScale_sq, mul_add]

theorem grid_spin (q : ℝ) (N : ℕ) :
    TimeLaw (spin q N) (fun z => (-Complex.I) • ((meshH N)⁻¹ •
      diracWilsonH (meshH N) 1 q (state q N z.1).2.1 (normalized q N z.1) (node N z.2))) := by
  intro t y
  let v := fun t' => (trajectory q N t').1 (node N y)
  let H := diracWilsonH (meshH N) 1 q (state q N t).2.1 (state q N t).1 (node N y)
  obtain ⟨hl,hl',hr,hr'⟩ := (trajectory_spec q N).dyn.1 (t/meshH N) (node N y)
  have hv : HasDerivAt v ((-Complex.I) • H) (t/meshH N) :=
    (hl.prodMk hl').prodMk (hr.prodMk hr')
  have hh := (hv.scomp t ((hasDerivAt_id' t).div_const (meshH N))).fun_const_smul
    (Local.spinScale N)⁻¹
  simp only [spin_eq]
  unfold normalized
  rw [Local.diracWilsonH_const_smul]
  refine hh.congr_deriv ?_
  rw [one_div,smul_comm (Local.spinScale N)⁻¹ (meshH N)⁻¹,smul_comm (Local.spinScale N)⁻¹
    (-Complex.I),smul_comm (meshH N)⁻¹ (-Complex.I)]

end Passage

end SeedCore.L7_BlockPassage
end

/-! ## Strumień spinorowy z pełnym członem Wilsona
Dla r = 1 część różnicową zapisujemy jako kowariantną różnicę wsteczną
strumienia. Po odjęciu zwykłej różnicy pozostaje ciągły składnik rzędu zerowego. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_BlockPassage
open SeedCore.L7_CanonicalFlow SeedCore.L7_MeshCauchy
open SeedCore.L6_LocalConsistency

open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier SeedCore.L6_VariantB.Fourier SeedCore.L6_NonlinearCoupledContinuumGate
open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open Filter Topology
open SeedCore.L6_LocalConsistency.Local (shift shift_zero shift_add shift_comm)
namespace Passage



def betaD (u : DiracSpinor) : DiracSpinor := (u.2,u.1)
def kinD (a : Fin 3) : DiracSpinor →L[ℂ] DiracSpinor :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => ((-Complex.I) • pauli a u.1, Complex.I • pauli a u.2)
    map_add' := by intro x y; simp [pauli_add, smul_add, Prod.mk_add_mk]
    map_smul' := by
      intro c u
      apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, pauli_smul, RingHom.id_apply] <;>
        exact smul_comm _ _ _ }

theorem kinD_apply (a : Fin 3) (u : DiracSpinor) :
    kinD a u = ((-Complex.I) • pauli a u.1, Complex.I • pauli a u.2) := rfl

def fluxD (a : Fin 3) (u v : DiracSpinor) :=
  (2:ℂ)⁻¹ • (kinD a (v+u) - betaD (v-u))

theorem fluxD_same (a : Fin 3) (u : DiracSpinor) : fluxD a u u = kinD a u := by
  rw [fluxD, map_add, sub_self, show betaD 0 = 0 from rfl, sub_zero, ← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem fluxD_smul (a : Fin 3) (c : ℂ) (u v : DiracSpinor) :
    c • fluxD a u v = fluxD a (c • u) (c • v) := by
  have he (x : DiracSpinor) : betaD (c • x) = c • betaD x := rfl
  rw [fluxD, fluxD, ← smul_add, ← smul_sub, he, map_smul, ← smul_sub, smul_comm c]

theorem fluxD_difference (a : Fin 3) (u v w : DiracSpinor) :
    fluxD a u v - fluxD a w u =
      kinD a ((2:ℂ)⁻¹ • (v-w)) + (((1:ℝ) / 2 : ℝ) : ℂ) • betaD ((2:ℂ) • u - v - w) := by
  have he : betaD (v-u) - betaD (u-w) = -betaD ((2:ℂ) • u - v - w) := by
    apply Prod.ext <;> simp only [betaD,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,
      Prod.fst_add,Prod.snd_add,two_smul] <;> abel
  rw [fluxD, fluxD, ← smul_sub, sub_sub_sub_comm, he, sub_neg_eq_add, smul_add, ← map_sub,
    show v+u-(u+w) = v-w by abel, map_smul]
  simp

section Grid
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def linkFlux (q : ℝ) (A : LinkArray n) (Ψ : DiracField n) (a : Fin 3) (x : Sites n) :=
  fluxD a (Ψ x) (star (gridLink q A a x) • Ψ (after a x))

theorem linkFlux_prev (q : ℝ) (A : LinkArray n) (Ψ : DiracField n) (a : Fin 3) (x : Sites n) :
    gridLink q A a (before a x) • linkFlux q A Ψ a (before a x) =
      fluxD a (gridLink q A a (before a x) • Ψ (before a x)) (Ψ x) := by
  rw [linkFlux,fluxD_smul,smul_smul,mul_comm,gridLink_unit,one_smul,
    show after a (before a x) = x from (translation a).right_inv x]

theorem divergence_dirac (m q : ℝ) (A : LinkArray n) (Ψ : DiracField n) (x : Sites n) :
    diracWilsonH m 1 q A Ψ x = (m:ℂ) • betaD (Ψ x) +
      ∑ a, (linkFlux q A Ψ a x - gridLink q A a (before a x) • linkFlux q A Ψ a (before a x)) := by
  simp only [linkFlux_prev]
  have he (a : Fin 3) : linkFlux q A Ψ a x =
      fluxD a (Ψ x) (star (gridLink q A a x) • Ψ (after a x)) := rfl
  apply Prod.ext <;>
    simp only [he, fluxD_difference, kinD_apply, betaD, Prod.fst_add, Prod.snd_add, Prod.fst_sum,
      Prod.snd_sum,Prod.fst_sub,Prod.snd_sub, Prod.smul_fst,Prod.smul_snd, Finset.sum_add_distrib,
      diracWilsonH,weylKin,massWilsonOp,wilsonLap,covDiff,Complex.ofReal_one, Complex.ofReal_neg,
      neg_neg,neg_one_mul,one_mul, Finset.smul_sum] <;> abel
end Grid

theorem continuum_dirac (A : Fin 3 → ℝ) (u : DiracSpinor) (d : Fin 3 → DiracSpinor) :
    contDiracH A u d = (∑ a, kinD a (d a)) +
      (betaD u - ∑ a, ((A a:ℂ)*Complex.I) • kinD a u) := by
  have hi (a : Fin 3) : (A a:ℂ)*Complex.I*Complex.I = -(A a:ℂ) := by
    rw [mul_assoc, ← sq, Complex.I_sq,mul_neg_one]
  apply Prod.ext <;>
    simp only [contDiracH,kinD_apply,betaD,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_sum,Prod.snd_sum,Prod.smul_fst, Prod.smul_snd, pauli_sub, pauli_smul,smul_smul,
      mul_neg, hi,neg_neg, Finset.sum_sub_distrib] <;>
    simp only [neg_smul,Finset.sum_neg_distrib] <;> abel

def expCoeff (h x : ℝ) : ℂ :=
  let v := (x:ℂ)*Complex.I
  v * dslope Complex.exp 0 ((h:ℂ)*v)

theorem expCoeff_exact (h x : ℝ) :
    (h:ℂ) * expCoeff h x = fourierPhase (h*x) - 1 := by
  have he := sub_smul_dslope Complex.exp 0 ((h:ℂ) * ((x:ℂ)*Complex.I))
  rw [sub_zero, smul_eq_mul, Complex.exp_zero] at he
  rw [expCoeff, fourierPhase, Complex.ofReal_mul]
  dsimp only
  rw [← mul_assoc,he,mul_assoc]

theorem expCoeff_limit {I : Type} {l : Filter I} {h x : I → ℝ} {a : ℝ}
    (hh : Tendsto h l (𝓝 0)) (hx : Tendsto x l (𝓝 a)) :
    Tendsto (fun i => expCoeff (h i) (x i)) l (𝓝 ((a:ℂ)*Complex.I)) := by
  have hv := (Complex.continuous_ofReal.continuousAt.tendsto.comp hx).mul_const Complex.I
  have hz := (Complex.continuous_ofReal.continuousAt.tendsto.comp hh).mul hv
  rw [Complex.ofReal_zero,zero_mul] at hz
  have he := (((continuousAt_dslope_same.mpr
    (Complex.hasDerivAt_exp 0).differentiableAt).tendsto).comp hz)
  rw [dslope_same, (Complex.hasDerivAt_exp 0).deriv,Complex.exp_zero] at he
  have ht := hv.mul he
  rw [mul_one] at ht
  exact ht

end Passage

end SeedCore.L7_BlockPassage
end

/-! ## Granica w równaniu Diraca z dowolnym q
Pełny strumień Wilsona przechodzi w część kinetyczną. Z ilorazu fazy po
jednej stronie łącza wynika składnik qA z właściwym znakiem. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_BlockPassage
open SeedCore.L7_CanonicalFlow SeedCore.L7_MeshCauchy
open SeedCore.L6_LocalConsistency

open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier SeedCore.L6_VariantB.Fourier SeedCore.L6_NonlinearCoupledContinuumGate
open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open Filter Topology
open SeedCore.L6_LocalConsistency.Local (shift shift_zero shift_add shift_comm)
namespace Passage



def edgeD (q : ℝ) (a : Fin 3) (N : ℕ) (z : Point) :=
  (-Complex.I) • linkFlux q (state q N z.1).2.1 (normalized q N z.1) a (node N z.2)

def edgeLim (q : ℝ) (a : Fin 3) (z : Point) :=
  (-Complex.I) • (kinD a) (ψlim q z)

def lowerD (q : ℝ) (N : ℕ) (z : Point) :=
  (-Complex.I) • betaD (spin q N z) -
    ∑ a, expCoeff (meshH N) (q * link q a N (move a (-meshH N) z)) •
      edgeD q a N (move a (-meshH N) z)

def lowerLim (q : ℝ) (z : Point) :=
  (-Complex.I) • betaD (ψlim q z) -
    ∑ a, ((↑(q * Alim q a z) : ℂ)*Complex.I) • edgeLim q a z

theorem edgeD_eval (q : ℝ) (a : Fin 3) (N : ℕ) (z : Point) :
    edgeD q a N z = (-Complex.I) • fluxD a (spin q N z)
      (star (fourierPhase (q * (meshH N * link q a N z))) • spin q N (move a (meshH N) z)) := by
  rw [edgeD, linkFlux, gridLink,link_recover,spin_eq,spin_eq,move,node_next]

theorem edgeD_limit {q : ℝ} (h : MeshCauchy q) (a : Fin 3) :
    Tracks (edgeD q a) (edgeLim q a) := by
  have hc : Continuous (fun v : ℝ × DiracSpinor × DiracSpinor =>
      (-Complex.I) • fluxD a v.2.1 (star (fourierPhase v.1) • v.2.2)) := by
    unfold fluxD betaD fourierPhase
    fun_prop
  have hs := spin_tracks h
  intro z
  have hh := ((hlim.comp (tendsto_fst (g := 𝓝 z))).mul (link_tracks h a z)).const_mul q
  rw [zero_mul,mul_zero] at hh
  have he := hc.tendsto (0,ψlim q z,ψlim q z)
  have he₀ : fourierPhase 0 = 1 := by simp [fourierPhase]
  simp only [he₀, star_one, one_smul,fluxD_same] at he
  refine (he.comp (hh.prodMk_nhds ((hs.pair (hs.moved a hlim)) z))).congr'
    (Eventually.of_forall fun p => ?_)
  exact (edgeD_eval q a p.1 p.2).symm

theorem lowerD_limit {q : ℝ} (h : MeshCauchy q) : Tracks (lowerD q) (lowerLim q) := by
  intro z
  have he : Tendsto (fun n => -meshH n) atTop (𝓝 0) := by simpa using hlim.neg
  have hb : Continuous betaD := by unfold betaD; fun_prop
  refine (tendsto_const_nhds.smul ((hb.tendsto _).comp (spin_tracks h z))).sub ?_
  refine tendsto_finsetSum Finset.univ fun a _ => ?_
  exact (expCoeff_limit (hlim.comp tendsto_fst)
    (((link_tracks h a).moved a he z).const_mul q)).smul ((edgeD_limit h a).moved a he z)

theorem edge_identity {r : ℝ} (hr : 0 < r) (d : ℝ) (u v : DiracSpinor) :
    (-Complex.I) • (r⁻¹ • (u - fourierPhase (r*d) • v)) =
      r⁻¹ • ((-Complex.I) • u - (-Complex.I) • v) - expCoeff r d • (-Complex.I) • v := by
  have he : fourierPhase (r*d) = 1 + (r:ℂ)*expCoeff r d := by rw [expCoeff_exact]; ring
  rw [he, add_smul, one_smul, mul_smul, Complex.coe_smul, ← sub_sub, smul_sub,
    inv_smul_smul₀ hr.ne', smul_sub (-Complex.I), smul_comm (-Complex.I) r⁻¹,
    smul_comm (-Complex.I) (expCoeff _ _), smul_sub (-Complex.I)]

theorem dirac_balance (q : ℝ) (N : ℕ) :
    TimeLaw (spin q N) (balance (meshH N) (fun a => edgeD q a N) (lowerD q N)) := by
  intro t y
  refine (grid_spin q N t y).congr_deriv ?_
  let L := (state q N t).2.1
  let Ψ := normalized q N t
  let x := node N y
  have he (a : Fin 3) :
      (-Complex.I) • ((meshH N)⁻¹ • (linkFlux q L Ψ a x -
        gridLink q L a (before a x) • linkFlux q L Ψ a (before a x))) =
      back (meshH N) a (edgeD q a N) (t,y) -
      expCoeff (meshH N) (q * link q a N (move a (-meshH N) (t,y))) •
        edgeD q a N (move a (-meshH N) (t,y)) := by
    have hu : gridLink q L a (before a x) =
        fourierPhase (meshH N * (q * link q a N (move a (-meshH N) (t,y)))) := by
      rw [gridLink, mul_left_comm (meshH N), ← link_recover, move,node_prev]
    rw [hu,edge_identity (hpos N),back,edgeD,edgeD,move,node_prev]
  dsimp only
  rw [divergence_dirac, smul_add,Complex.coe_smul,inv_smul_smul₀ (hpos _).ne',smul_add,
    Finset.smul_sum,Finset.smul_sum]
  change (-Complex.I) • betaD (Ψ x) + (∑ a, (-Complex.I) • ((meshH N)⁻¹ •
    (linkFlux q L Ψ a x - gridLink q L a (before a x) • linkFlux q L Ψ a (before a x)))) = _
  simp only [he, Finset.sum_sub_distrib,balance_apply,lowerD]
  rw [spin_eq]
  change (-Complex.I) • betaD (Ψ x) + (_ - _) = _ + ((-Complex.I) • betaD (Ψ x) - _)
  abel

theorem dirac_limit {q : ℝ} (h : MeshCauchy q)
    {G : Fin 3 → Point → DiracSpinor} (hg : ∀ a, Spatial a (ψlim q) (G a)) :
    TimeLaw (ψlim q) (fun z => (-Complex.I) • contDiracH (fun a => q * Alim q a z)
      (ψlim q z) (fun a => G a z)) := by
  have hs (a : Fin 3) : Spatial a (edgeLim q a)
      (fun z => (-Complex.I) • kinD a (G a z)) := by
    refine ⟨fun t y => ?_, (continuous_const (y := -Complex.I)).smul ((kinD a).continuous.comp (hg a).joint)⟩
    exact (((kinD a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (y a)
      ((hg a).deriv t y)).fun_const_smul _
  have ht := first_order hpos hlim (spin_tracks h) (edgeD_limit h) hs
    (lowerD_limit h) (dirac_balance q)
  intro t y
  refine (ht t y).congr_deriv ?_
  dsimp only
  rw [continuum_dirac,smul_add,smul_sub,Finset.smul_sum,Finset.smul_sum]
  simp only [lowerLim,edgeLim,smul_comm (-Complex.I) (_ * Complex.I)]

end Passage

end SeedCore.L7_BlockPassage
end

/-! ## Prawo Gaussa i równanie Ampère’a z regularności śladu
Tło z L6 jest dokładnie średnią na każdej siatce. W granicy wnosi 2.
Człon Wilsona w prądzie zanika dzięki ciągłości pól, bez różniczkowania Ψ. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_BlockPassage
open SeedCore.L7_CanonicalFlow SeedCore.L7_MeshCauchy
open SeedCore.L6_LocalConsistency

open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier SeedCore.L6_VariantB.Fourier SeedCore.L6_NonlinearCoupledContinuumGate
open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open Filter Topology
open SeedCore.L6_LocalConsistency.Local (shift shift_zero shift_add shift_comm)
namespace Passage



def bg (N : ℕ) := meanN N / meshH N ^ 3

theorem bg_limit : Tendsto bg atTop (𝓝 2) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
  rw [bg,mean_exact hN, mul_div_cancel_right₀ _ (pow_ne_zero _ (hpos _).ne')]

def source (q : ℝ) (N : ℕ) (z : Point) :=
  -(q * (diracDensity (spin q N z) - bg N))

theorem source_limit {q : ℝ} (h : MeshCauchy q) :
    Tracks (source q) (fun z => -(q * (diracDensity (ψlim q z) - 2))) := by
  have hc : Continuous diracDensity := by unfold diracDensity normSq; fun_prop
  intro z
  exact ((((hc.tendsto _).comp (spin_tracks h z)).sub (bg_limit.comp tendsto_fst)).const_mul q).neg

theorem gauss_balance (q : ℝ) (N : ℕ) :
    balance (meshH N) (fun a => field q a N) (source q N) = 0 := by
  funext z
  have he (a : Fin 3) : back (meshH N) a (field q a N) z =
      diff a ((state q N z.1).2.2 a) (node N z.2) / meshH N ^ 3 := by
    have hh := (hpos N).ne'
    change (meshH N)⁻¹ * ((meshH N ^ 2)⁻¹ * (state q N z.1).2.2 a (node N z.2) -
      (meshH N ^ 2)⁻¹ * (state q N z.1).2.2 a (node N (shift z.2 a (-meshH N)))) = _
    rw [node_prev, diff]
    field_simp
  have hg := congrFun ((trajectory_spec q N).gauss (z.1/meshH N)) (node N z.2)
  change gaussDW q (fun _ => meanN N) (state q N z.1).1 (state q N z.1).2.2 (node N z.2) = 0 at hg
  rw [gaussDW, density_recover, sub_eq_zero] at hg
  rw [balance_apply]
  unfold divergence at hg
  simp only [he, ← Finset.sum_div, hg, source, bg, Pi.zero_apply]
  have hh := (hpos N).ne'
  field_simp
  ring

theorem gauss_limit {q : ℝ} (h : MeshCauchy q)
    {d : Fin 3 → Point → ℝ} (hd : ∀ a, Spatial a (Elim q a) (d a)) (t : ℝ) :
    GaussQ q (psi (traceAt q) t) (elec (traceAt q) t) bgB := by
  intro y
  have hg := static_balance hpos hlim (field_tracks h) hd (source_limit h) (gauss_balance q) (t,y)
  exact ⟨fun a => d a (t,y),fun a => (hd a).deriv t y, sub_eq_zero.mp hg⟩

def bond (a : Fin 3) (θ : ℝ) (u v : DiracSpinor) : ℝ :=
  (star (fourierPhase θ) * Local.bondD a u v).re +
  (star (fourierPhase θ) * Local.bondW u v).im

theorem bond_same (a : Fin 3) (u : DiracSpinor) : bond a 0 u u = contCurrent u a := by
  have hw : (Local.bondW u u).im = 0 := by
    have h := congrArg Complex.im (Local.bondW_reverse u u)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  simp [bond, fourierPhase, hw, Local.bondD, contCurrent]

theorem bond_continuous (a : Fin 3) :
    Continuous (fun z : ℝ × DiracSpinor × DiracSpinor => bond a z.1 z.2.1 z.2.2) := by
  unfold bond Local.bondD Local.bondW pairInner fourierPhase
  have hp : Continuous (pauli a) :=
    (Local.contDiff_pauli (u := fun x => x) contDiff_id a).continuous
  fun_prop

def ampSource (q : ℝ) (a : Fin 3) (N : ℕ) (z : Point) :=
  -(q * bond a (q * (meshH N * link q a N z)) (spin q N z)
      (spin q N (move a (meshH N) z)))

theorem amp_limit {q : ℝ} (h : MeshCauchy q) (a : Fin 3) :
    Tracks (ampSource q a) (fun z => -(q * contCurrent (ψlim q z) a)) := by
  intro z
  have hs := spin_tracks h
  have hh := ((hlim.comp (tendsto_fst (g := 𝓝 z))).mul (link_tracks h a z)).const_mul q
  rw [zero_mul, mul_zero] at hh
  have he := (bond_continuous a).tendsto (0,ψlim q z,ψlim q z)
  simp only [bond_same] at he
  exact ((he.comp (hh.prodMk_nhds ((hs.pair (hs.moved a hlim)) z))).const_mul q).neg

theorem current_scaled (q : ℝ) (a : Fin 3) (N : ℕ) (z : Point) :
    -(q * diracWilsonCurrent 1 q (state q N z.1).2.1 (state q N z.1).1 a (node N z.2)) /
      meshH N ^ 3 = ampSource q a N z := by
  have h₁ : (state q N z.1).1 (after a (node N z.2)) =
      Local.spinScale N • spin q N (move a (meshH N) z) := by
    rw [← spin_recover]
    simp only [move, node_next]
  rw [Local.diracWilsonCurrent_bonds, h₁, spin_recover, gridLink, link_recover,
    Local.bondD_scale, Local.bondW_scale, ampSource, bond]
  simp only [one_mul, mul_left_comm (star _) (↑(meshH N ^ 3 : ℝ) : ℂ),
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have hh := (hpos N).ne'
  field_simp

theorem face_scaled (q : ℝ) (N : ℕ) (a b : Fin 3) (z : Point) :
    face (meshH N) (fun c => link q c N) a b z =
      flux (state q N z.1).2.1 a b (node N z.2) / meshH N ^ 2 := by
  let L := (state q N z.1).2.1
  let x := node N z.2
  have he (c : Fin 3) : link q c N z = (meshH N)⁻¹ * L c x := rfl
  have hm (c d : Fin 3) : link q c N (move d (meshH N) z) = (meshH N)⁻¹ * L c (after d x) := by
    change (meshH N)⁻¹ * L c (node N (shift z.2 d (meshH N))) = _
    rw [node_next]
  rw [face,Pi.sub_apply, delta,delta,hm,hm,he,he]
  change (meshH N)⁻¹ * _ - (meshH N)⁻¹ * _ = flux L a b x / _
  rw [flux]
  have hh := (hpos N).ne'
  field_simp
  ring

theorem magnetic_scaled (q : ℝ) (N : ℕ) (a : Fin 3) (z : Point) :
    (∑ b, back (meshH N) b (face (meshH N) (fun c => link q c N) a b) z) =
      magnetic (state q N z.1).2.1 a (node N z.2) / meshH N ^ 3 := by
  rw [magnetic,coDiv,Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [back,face_scaled,face_scaled,smul_eq_mul,move,node_prev,diff]
  have hh := (hpos N).ne'
  field_simp

theorem ampere_balance (q : ℝ) (N : ℕ) (a : Fin 3) :
    TimeLaw (field q a N) (balance (meshH N)
      (face (meshH N) (fun b => link q b N) a) (ampSource q a N)) := by
  intro t y
  have he := (trajectory_spec q N).dyn.2.2 (t / meshH N) a (node N y)
  have ht := (he.comp t ((hasDerivAt_id' t).div_const (meshH N))).const_mul (meshH N ^ 2)⁻¹
  refine ht.congr_deriv ?_
  rw [balance_apply, magnetic_scaled, ← current_scaled]
  simp only [state]
  have hh := (hpos N).ne'
  field_simp
  ring

theorem ampere_limit {q : ℝ} (h : MeshCauchy q)
    {G B : Fin 3 → Fin 3 → Point → ℝ}
    (hg : ∀ a b, Spatial a (Alim q b) (G a b))
    (hb : ∀ a b, Spatial b (G a b - G b a) (B a b)) (a : Fin 3) :
    TimeLaw (Elim q a) (fun z => (∑ b, B a b z) - q * contCurrent (ψlim q z) a) :=
  second_order hpos hlim (field_tracks h a) (link_tracks h) hg hb (amp_limit h a) a
    (fun N => ampere_balance q N a)

end Passage

end SeedCore.L7_BlockPassage
end

namespace SeedCore.L7_BlockPassage

/-! ## Audyt zależności -/

#print axioms magnetic_formula
#print axioms spinor_formula
#print axioms charged_local
#print axioms charged_residual
#print axioms trace_residual
#print axioms Passage.MapAt
#print axioms Passage.nearAt
#print axioms Passage.Tracks
#print axioms Passage.Tracks.at
#print axioms Passage.Tracks.along
#print axioms Passage.Tracks.map
#print axioms Passage.Tracks.pair
#print axioms Passage.Tracks.pi
#print axioms Passage.Tracks.const
#print axioms Passage.Tracks.congr
#print axioms Passage.move
#print axioms Passage.move_add
#print axioms Passage.move_zero
#print axioms Passage.move_comm
#print axioms Passage.move_dist
#print axioms Passage.Tracks.moved
#print axioms Passage.Tracks.continuous
#print axioms Passage.Tracks.local_uniform
#print axioms Passage.Tracks.of_uniform
#print axioms Passage.sample_tracks
#print axioms Passage.Scale
#print axioms Passage.Accurate
#print axioms Passage.choose_blocks
#print axioms Passage.delta
#print axioms Passage.back
#print axioms Passage.back_delta
#print axioms Passage.avg
#print axioms Passage.avg_eval
#print axioms Passage.avg_move
#print axioms Passage.avg_comm
#print axioms Passage.telescope
#print axioms Passage.block
#print axioms Passage.block_eval
#print axioms Passage.block_move
#print axioms Passage.block_back
#print axioms Passage.TimeLaw
#print axioms Passage.TimeLaw.avg_time
#print axioms Passage.TimeLaw.block_time
#print axioms Passage.avg_bound
#print axioms Passage.Tracks.avg_limit
#print axioms Passage.Tracks.block_limit
#print axioms Passage.Spatial
#print axioms Passage.Spatial.line
#print axioms Passage.Spatial.quotient
#print axioms Passage.Accurate.component
#print axioms Passage.Accurate.coarse
#print axioms Passage.Accurate.forward
#print axioms Passage.Accurate.backward
#print axioms Passage.balance
#print axioms Passage.balance_apply
#print axioms Passage.balance_block
#print axioms Passage.Tracks.time_limit
#print axioms Passage.smoothed_balance
#print axioms Passage.first_order
#print axioms Passage.static_balance
#print axioms Passage.face
#print axioms Passage.second_order
#print axioms Passage.node
#print axioms Passage.node_int
#print axioms Passage.node_next
#print axioms Passage.node_prev
#print axioms Passage.state
#print axioms Passage.spin
#print axioms Passage.link
#print axioms Passage.field
#print axioms Passage.ψlim
#print axioms Passage.Alim
#print axioms Passage.Elim
#print axioms Passage.spin_tracks
#print axioms Passage.link_tracks
#print axioms Passage.field_tracks
#print axioms Passage.normalized
#print axioms Passage.spin_eq
#print axioms Passage.spin_recover
#print axioms Passage.link_recover
#print axioms Passage.density_recover
#print axioms Passage.grid_spin
#print axioms Passage.betaD
#print axioms Passage.kinD
#print axioms Passage.kinD_apply
#print axioms Passage.fluxD
#print axioms Passage.fluxD_same
#print axioms Passage.fluxD_smul
#print axioms Passage.fluxD_difference
#print axioms Passage.linkFlux
#print axioms Passage.linkFlux_prev
#print axioms Passage.divergence_dirac
#print axioms Passage.continuum_dirac
#print axioms Passage.expCoeff
#print axioms Passage.expCoeff_exact
#print axioms Passage.expCoeff_limit
#print axioms Passage.edgeD
#print axioms Passage.edgeLim
#print axioms Passage.lowerD
#print axioms Passage.lowerLim
#print axioms Passage.edgeD_eval
#print axioms Passage.edgeD_limit
#print axioms Passage.lowerD_limit
#print axioms Passage.edge_identity
#print axioms Passage.dirac_balance
#print axioms Passage.dirac_limit
#print axioms Passage.bg
#print axioms Passage.bg_limit
#print axioms Passage.source
#print axioms Passage.source_limit
#print axioms Passage.gauss_balance
#print axioms Passage.gauss_limit
#print axioms Passage.bond
#print axioms Passage.bond_same
#print axioms Passage.bond_continuous
#print axioms Passage.ampSource
#print axioms Passage.amp_limit
#print axioms Passage.current_scaled
#print axioms Passage.face_scaled
#print axioms Passage.magnetic_scaled
#print axioms Passage.ampere_balance
#print axioms Passage.ampere_limit

end SeedCore.L7_BlockPassage
