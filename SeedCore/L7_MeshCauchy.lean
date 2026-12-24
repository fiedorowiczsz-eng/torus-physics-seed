import SeedCore.L7_CanonicalFlow
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Jednostajny warunek Cauchy'ego z ciągłością na coraz drobniejszych siatkach

Porównujemy odczyty dwóch niezależnych siatek w bliskich punktach
czasoprzestrzeni. Warunek uwzględnia szew okresowy. W granicy uzyskujemy
jednoznaczną ciągłą funkcję, jej okresowość, start i pełny odczyt na węzłach.
Nie postulujemy różniczkowalności uzyskanej granicy.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_MeshCauchy
open SeedCore.L7_CanonicalFlow

open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier SeedCore.L6_VariantB.Fourier SeedCore.L6_NonlinearCoupledContinuumGate
open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open Filter Topology

abbrev Point := ℝ × Y

def sampleAt (q : ℝ) (N : ℕ) (z : Point) : Sample :=
  reconstructT (trajectory q) N z.1 z.2

def MeshCauchy (q : ℝ) : Prop :=
  ∀ R ε : ℝ, 0 ≤ R → 0 < ε → ∃ δ > 0, ∃ j : ℕ,
    ∀ N ≥ j, ∀ M ≥ j, ∀ z w : Point, ‖z‖ ≤ R → ‖w‖ ≤ R →
      dist z w < δ → dist (sampleAt q N z) (sampleAt q M w) < ε

/-- Używamy limUnder wyłącznie po wykazaniu zbieżności lub z jawną hipotezą. -/
def traceAt (q : ℝ) (z : Point) : Sample := limUnder atTop (fun N => sampleAt q N z)

theorem sample_periodic (q : ℝ) (N : ℕ) (t : ℝ) (y : Y) (a : Fin 3) :
    sampleAt q N (t, Function.update y a (y a+1)) = sampleAt q N (t,y) := by
  have he : wrap (Function.update y a (y a+1)) = wrap y := by
    funext b
    by_cases h : b = a
    · subst b; simp only [wrap, Function.update_self, Int.fract_add_one]
    · simp only [wrap, Function.update_of_ne h]
  have hnode : cellNode N (wrap (Function.update y a (y a+1))) (wrap_mem _) =
      cellNode N (wrap y) (wrap_mem _) := by
    funext b
    apply Fin.ext
    simp only [cellNode, he]
  exact congrArg (readState N (trajectory q N (t/meshH N))) hnode

theorem node_read (q : ℝ) (N : ℕ) (t : ℝ) (x : X N) :
    sampleAt q N (t,physCoord N x) = readState N (trajectory q N (t/meshH N)) x := by
  have hn : cellNode N (wrap (physCoord N x)) (wrap_mem _) = x := by
    funext a
    have h₀ : physCoord N x a < 1 := by
      change ((x a).val : ℝ) * (1 / ((N:ℝ)+1)) < 1
      rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity), one_mul]
      exact_mod_cast (x a).isLt
    have h₁ : wrap (physCoord N x) a = physCoord N x a :=
      Int.fract_eq_self.mpr ⟨(node_bounds N x).1 a,h₀⟩
    apply Fin.ext
    change ⌊wrap (physCoord N x) a * ((N:ℝ)+1)⌋₊ = (x a).val
    rw [h₁, show physCoord N x a * ((N:ℝ)+1) = ((x a).val:ℝ) by
      change ((x a).val : ℝ) * (1/((N:ℝ)+1)) * ((N:ℝ)+1) = _
      field_simp, Nat.floor_natCast]
  exact congrArg (readState N (trajectory q N (t/meshH N))) hn

theorem required {q : ℝ} (g : ChargeProblem q) : MeshCauchy q := by
  intro R ε hR he
  have hc : IsCompact (Metric.closedBall (0 : Point) R) := isCompact_closedBall _ _
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous g.joint.continuousOn) (ε/3) (by linarith)
  obtain ⟨j,hj⟩ := AllNodes.torus (g := g.fields) g.uniform g.joint g.periodic R (ε/3)
    hR (by linarith)
  rw [charge_grid g] at hj
  have h₁ (N : ℕ) (hN : N ≥ j) (z : Point) (hz : ‖z‖ ≤ R) :
      dist (sampleAt q N z) (g.fields z.1 z.2) < ε/3 :=
    hj N hN _ ((norm_fst_le z).trans hz) _
  refine ⟨δ,hd,j,fun N hN M hM z w hz hw hzw => ?_⟩
  have hb (v : Point) (hv : ‖v‖ ≤ R) : v ∈ Metric.closedBall (0 : Point) R := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hh : dist (g.fields z.1 z.2) (g.fields w.1 w.2) < ε/3 :=
    hδ z (hb z hz) w (hb w hw) hzw
  have he' := h₁ M hM w hw
  rw [dist_comm] at he'
  exact (dist_triangle _ (g.fields z.1 z.2) _).trans_lt
    ((add_lt_add (h₁ N hN z hz) ((dist_triangle _ (g.fields w.1 w.2) _).trans_lt
      (add_lt_add hh he'))).trans_eq (by ring))

namespace MeshCauchy
variable {q : ℝ}

theorem pointwise (h : MeshCauchy q) (z : Point) :
    Tendsto (fun N => sampleAt q N z) atTop (𝓝 (traceAt q z)) := by
  have hc : CauchySeq (fun N => sampleAt q N z) := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨δ,hd,j,hj⟩ := h ‖z‖ ε (norm_nonneg _) he
    exact ⟨j,fun N hN M hM => hj N hN M hM z z le_rfl le_rfl (by simpa using hd)⟩
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  rwa [traceAt, hu.limUnder_eq]

theorem uniform (h : MeshCauchy q) (R ε : ℝ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∃ j : ℕ, ∀ N ≥ j, ∀ z : Point, ‖z‖ ≤ R → dist (sampleAt q N z) (traceAt q z) < ε := by
  obtain ⟨δ,hd,j,hj⟩ := h R (ε/2) hR (half_pos he)
  refine ⟨j,fun N hN z hz => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  exact le_of_tendsto (tendsto_const_nhds.dist (h.pointwise z))
    ((eventually_ge_atTop j).mono (fun M hM => (hj N hN M hM z z hz hz (by simpa using hd)).le))

theorem continuous (h : MeshCauchy q) : Continuous (traceAt q) := by
  refine Metric.continuous_iff.mpr fun z ε he => ?_
  have hz : ‖z‖ ≤ ‖z‖+1 := by linarith
  obtain ⟨δ,hd,j,hj⟩ := h (‖z‖+1) (ε/2) ((norm_nonneg _).trans hz) (half_pos he)
  refine ⟨min δ 1, by positivity, fun w hw => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  obtain ⟨hδ,h₁⟩ := lt_min_iff.mp hw
  have hv : ‖w‖ ≤ ‖z‖ + 1 := by
    rw [dist_eq_norm] at h₁
    linarith [norm_le_norm_sub_add w z]
  exact le_of_tendsto ((h.pointwise w).dist (h.pointwise z))
    ((eventually_ge_atTop j).mono fun n hn => (hj n hn n hn w z hv hz hδ).le)

theorem all_sites (h : MeshCauchy q) :
    AllNodes (trajectory q) (fun t y => traceAt q (t,y)) := by
  intro T ε hT he
  obtain ⟨j,hj⟩ := h.uniform (max T 1) ε (by positivity) he
  refine ⟨j,fun N hN t ht x => ?_⟩
  rw [← node_read]
  refine hj N hN (t,physCoord N x) ?_
  rw [Prod.norm_def, Real.norm_eq_abs]
  refine max_le_max ht ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ((node_bounds N x).1 a)]
  exact (node_bounds N x).2 a

theorem initial (h : MeshCauchy q) (y : Y) : traceAt q (0,y) = start q y :=
  tendsto_nhds_unique (h.pointwise (0,y)) (initial_limit q y)

theorem periodic (h : MeshCauchy q) (t : ℝ) (y : Y) (a : Fin 3) :
    traceAt q (t, Function.update y a (y a+1)) = traceAt q (t,y) := by
  have hw := h.pointwise (t,Function.update y a (y a+1))
  simp only [sample_periodic] at hw
  exact tendsto_nhds_unique hw (h.pointwise (t,y))

end MeshCauchy

end SeedCore.L7_MeshCauchy
end

/-! ## Jawnie pozostałe warunki na kanonicznym odczycie

Równanie Faradaya nie wymaga osobnego założenia. Po odtworzeniu skali czasu
i pól przechodzi do granicy z samego warunku MeshCauchy, dla dowolnego q.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_MeshCauchy
open SeedCore.L7_CanonicalFlow

open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier SeedCore.L6_VariantB.Fourier SeedCore.L6_NonlinearCoupledContinuumGate
open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open Filter Topology

theorem grid_faraday (q : ℝ) (N : ℕ) (a : Fin 3) (y : Y) (t : ℝ) :
    HasDerivAt (fun s => (sampleAt q N (s,y)).2.1 a) (-(sampleAt q N (t,y)).2.2 a) t := by
  let x := cellNode N (wrap y) (wrap_mem y)
  have he := (trajectory_spec q N).dyn.2.1 (t/meshH N) a x
  have hd := (he.comp t ((hasDerivAt_id' t).div_const (meshH N))).const_mul (meshH N)⁻¹
  refine hd.congr_deriv ?_
  change (meshH N)⁻¹ * (-((trajectory q N (t/meshH N)).2.2 a x) * (1/meshH N)) =
    -((meshH N^2)⁻¹ * (trajectory q N (t/meshH N)).2.2 a x)
  ring

theorem MeshCauchy.faraday {q : ℝ} (h : MeshCauchy q) (t : ℝ) (a : Fin 3) (y : Y) :
    HasDerivAt (fun s => (traceAt q (s,y)).2.1 a) (-(traceAt q (t,y)).2.2 a) t := by
  let R := |t|+1
  let S := Set.Ioo (-R) R
  let A (N : ℕ) (s : ℝ) := (sampleAt q N (s,y)).2.1 a
  let E (N : ℕ) (s : ℝ) := -(sampleAt q N (s,y)).2.2 a
  have ht : t ∈ S := abs_lt.mp (by unfold R; linarith)
  have he : TendstoUniformlyOn E (fun s => -(traceAt q (s,y)).2.2 a) atTop S := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    obtain ⟨j,hj⟩ := h.uniform (max R ‖y‖) ε (by positivity) hε
    refine (eventually_ge_atTop j).mono fun N hN s hs => ?_
    have hb : ‖(s,y)‖ ≤ max R ‖y‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact max_le_max (abs_lt.mpr hs).le le_rfl
    have hu := hj N hN (s,y) hb
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff] at hu
    change dist (-(traceAt q (s,y)).2.2 a) (-(sampleAt q N (s,y)).2.2 a) < ε
    rw [dist_neg_neg, dist_comm]
    exact (dist_pi_lt_iff hε).mp (max_lt_iff.mp hu.2).2 a
  have hπ : Continuous (fun x : Sample => x.2.1 a) := by fun_prop
  have ha (s : ℝ) (_hs : s ∈ S) :
      Tendsto (fun N => A N s) atTop (𝓝 ((traceAt q (s,y)).2.1 a)) :=
    (hπ.tendsto _).comp (h.pointwise (s,y))
  exact hasDerivAt_of_tendstoUniformlyOn (g := fun s => (traceAt q (s,y)).2.1 a) isOpen_Ioo
    he (Eventually.of_forall fun N s _ => grid_faraday q N a y s) ha ht

variable (f : Point → Sample)

def psi (t : ℝ) (y : Y) := (f (t,y)).1
def pot (t : ℝ) (a : Fin 3) (y : Y) := (f (t,y)).2.1 a
def elec (t : ℝ) (a : Fin 3) (y : Y) := (f (t,y)).2.2 a

def gradPsi (t : ℝ) (a : Fin 3) (y : Y) : DiracSpinor :=
  deriv (fun s => psi f t (Function.update y a s)) (y a)
def gradA (t : ℝ) (a b : Fin 3) (y : Y) : ℝ :=
  deriv (fun s => pot f t b (Function.update y a s)) (y a)
def dFlux (t : ℝ) (a b : Fin 3) (y : Y) : ℝ :=
  deriv (fun s => gradA f t a b (Function.update y b s) -
    gradA f t b a (Function.update y b s)) (y b)

/-- Każda pochodna użyta jako wartość deriv wymaga osobnego świadectwa.
Nigdzie nie wnioskujemy o różniczkowalności z samego istnienia wartości deriv. -/
structure RemainingLaws (q : ℝ) (u : Point → Sample) : Prop where
  spatial_psi : ∀ t a y, HasDerivAt (fun s => psi u t (Function.update y a s)) (gradPsi u t a y) (y a)
  spatial_A : ∀ t a b y, HasDerivAt (fun s => pot u t b (Function.update y a s)) (gradA u t a b y) (y a)
  spatial_B : ∀ t a b y, HasDerivAt (fun s => gradA u t a b (Function.update y b s) -
    gradA u t b a (Function.update y b s)) (dFlux u t a b y) (y b)
  dirac : ∀ t y, HasDerivAt (fun s => psi u s y)
    ((-Complex.I) • contDiracH (fun a => q * pot u t a y) (psi u t y) (fun a => gradPsi u t a y)) t
  ampere : ∀ t a y, HasDerivAt (fun s => elec u s a y)
    ((∑ b, dFlux u t a b y) - q * contCurrent (psi u t y) a) t
  gauss : ∀ t, GaussQ q (psi u t) (elec u t) bgB


theorem trace_agrees {q : ℝ} (g : ChargeProblem q) :
    traceAt q = fun z => g.fields z.1 z.2 := by
  funext z
  have hh := g.recover z.1 z.2
  rw [charge_grid g] at hh
  exact hh.limUnder_eq

theorem limit_laws {q : ℝ} (g : ChargeProblem q) : RemainingLaws q (traceAt q) := by
  rw [trace_agrees g]
  let u := fun z : Point => g.fields z.1 z.2
  have hψ : gradPsi u = g.dψ := funext fun t => funext fun a => funext fun y =>
    (g.spatial_psi t a y).deriv
  have hA : gradA u = g.dA := funext fun t => funext fun a => funext fun b => funext fun y =>
    (g.spatial_A t a b y).deriv
  have hB : dFlux u = g.dB := by
    funext t a b y
    rw [dFlux, hA]
    exact (g.spatial_B t a b y).deriv
  change RemainingLaws q u
  constructor
  · rw [hψ]; exact g.spatial_psi
  · rw [hA]; exact g.spatial_A
  · rw [hA, hB]; exact g.spatial_B
  · rw [hψ]; exact g.dirac
  · rw [hB]; exact g.ampere
  · exact g.gauss

def fromMesh {q : ℝ} (h : MeshCauchy q) (hl : RemainingLaws q (traceAt q)) : ChargeProblem q where
  ψ := psi (traceAt q)
  A := pot (traceAt q)
  E := elec (traceAt q)
  dψ := gradPsi (traceAt q)
  dA := gradA (traceAt q)
  dB := dFlux (traceAt q)
  grid := trajectory q
  periodic_psi := fun t y a => congrArg Prod.fst (h.periodic t y a)
  periodic_A := fun t b y a => congrArg (fun u : Sample => u.2.1 b) (h.periodic t y a)
  periodic_E := fun t b y a => congrArg (fun u : Sample => u.2.2 b) (h.periodic t y a)
  init_psi := fun y => congrArg Prod.fst (h.initial y)
  init_A := fun a y => congrArg (fun u : Sample => u.2.1 a) (h.initial y)
  init_E := fun a y => congrArg (fun u : Sample => u.2.2 a) (h.initial y)
  spatial_psi := hl.spatial_psi
  spatial_A := hl.spatial_A
  spatial_B := hl.spatial_B
  dirac := hl.dirac
  faraday := h.faraday
  ampere := hl.ampere
  start := fun N => (trajectory_spec q N).start
  solves := fun N => (trajectory_spec q N).dyn
  gauss := hl.gauss
  joint := h.continuous
  uniform := h.all_sites

theorem canonical_criterion (q : ℝ) :
    Nonempty (ChargeProblem q) ↔ MeshCauchy q ∧ RemainingLaws q (traceAt q) :=
  ⟨fun ⟨g⟩ => ⟨required g, limit_laws g⟩, fun h => ⟨fromMesh h.1 h.2⟩⟩

theorem unique_criterion (q : ℝ) :
    (∃! g : ChargeProblem q, g.grid = trajectory q) ↔ MeshCauchy q ∧ RemainingLaws q (traceAt q) := by
  rw [← canonical_criterion]
  exact ⟨fun h => h.exists.elim fun g _ => ⟨g⟩,
    fun ⟨g⟩ => ⟨g,charge_grid g,fun f _ => ChargeProblem.unique f g⟩⟩

theorem gateV2_canonical :
    Nonempty GateV2 ↔ MeshCauchy 1 ∧ RemainingLaws 1 (traceAt 1) := by
  rw [gateV2_iff, NonlinearCoupledContinuumGate, and_iff_right one_ne_zero, canonical_criterion]

theorem nonlinear_canonical (q : ℝ) :
    NonlinearCoupledContinuumGate q ↔ q ≠ 0 ∧ MeshCauchy q ∧ RemainingLaws q (traceAt q) := by
  rw [NonlinearCoupledContinuumGate, canonical_criterion]

theorem linear_canonical : MeshCauchy 0 ∧ RemainingLaws 0 (traceAt 0) :=
  (canonical_criterion 0).mp charge_zero

end SeedCore.L7_MeshCauchy
end

namespace SeedCore.L7_MeshCauchy

/-! ## Audyt zależności -/

#print axioms Point
#print axioms sampleAt
#print axioms MeshCauchy
#print axioms traceAt
#print axioms sample_periodic
#print axioms node_read
#print axioms required
#print axioms MeshCauchy.pointwise
#print axioms MeshCauchy.uniform
#print axioms MeshCauchy.continuous
#print axioms MeshCauchy.all_sites
#print axioms MeshCauchy.initial
#print axioms MeshCauchy.periodic
#print axioms grid_faraday
#print axioms MeshCauchy.faraday
#print axioms psi
#print axioms pot
#print axioms elec
#print axioms gradPsi
#print axioms gradA
#print axioms dFlux
#print axioms RemainingLaws
#print axioms trace_agrees
#print axioms limit_laws
#print axioms fromMesh
#print axioms canonical_criterion
#print axioms unique_criterion
#print axioms gateV2_canonical
#print axioms nonlinear_canonical
#print axioms linear_canonical

end SeedCore.L7_MeshCauchy
