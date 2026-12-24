import SeedCore.L6_VariantB
import SeedCore.L6_LinearContinuum

/-! # Parametr ładunku i granica otwartego problemu

Zmieniamy razem sprzężenie qA, prąd qJ, prawą stronę więzu i część
podłużną pola początkowego. Stare GateV2 to dokładnie specjalizacja q = 1.
Tu konstruujemy świadka przy q = 0. Nie postulujemy istnienia dla q ≠ 0.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_NonlinearCoupledContinuumGate
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier SeedCore.L6_VariantB.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)

def E0 (q : ℝ) (a : Fin 3) (y : Y) := contInitE a y + q * (contInitEB a y - contInitE a y)
def E0N (q : ℝ) (N : ℕ) : LinkArray (uniformDims N) :=
  sampledInitE N + q • (sampledInitEB N - sampledInitE N)

@[simp]
theorem E0_zero : E0 0 = contInitE := by funext a y; simp [E0]
@[simp]
theorem E0_one : E0 1 = contInitEB := by funext a y; simp [E0]
@[simp]
theorem E0N_zero (N : ℕ) : E0N 0 N = sampledInitE N := by simp [E0N]
@[simp]
theorem E0N_one (N : ℕ) : E0N 1 N = sampledInitEB N := by simp [E0N]

theorem initial_gauss_q (q : ℝ) : GaussQ q contInitPsi (E0 q) bgB := by
  intro y
  obtain ⟨d,hd,hs⟩ := corrected_gauss y
  refine ⟨fun a => q * d a, fun a => ?_, ?_⟩
  · have h := transverse y a
    exact (h.add (((hd a).sub h).const_mul q)).congr_deriv (by rw [zero_add, sub_zero])
  · rw [← Finset.mul_sum, hs]
    rfl

theorem start_grid_q (q : ℝ) (N : ℕ) :
    gaussDW q (fun _ => meanN N) (sampledInitPsi N) (E0N q N) = 0 := by
  funext x
  have he : divergence (E0N q N) x = divergence (sampledInitE N) x +
      q * (divergence (sampledInitEB N) x - divergence (sampledInitE N) x) := by
    simp only [E0N, divergence, diff, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  have h := congrFun (sampled_gauss_mean N) x
  rw [gaussDW, one_mul, Pi.zero_apply, sub_eq_zero] at h
  rw [gaussDW, he, (transverse_preserved N).2.1, Pi.zero_apply, h, sub_zero, zero_add, sub_self]

structure ChargeProblem (q : ℝ) where
  ψ : ℝ → Y → DiracSpinor
  A : ℝ → Fin 3 → Y → ℝ
  E : ℝ → Fin 3 → Y → ℝ
  dψ : ℝ → Fin 3 → Y → DiracSpinor
  dA : ℝ → Fin 3 → Fin 3 → Y → ℝ
  dB : ℝ → Fin 3 → Fin 3 → Y → ℝ
  grid : (N : ℕ) → ℝ → State (uniformDims N)
  periodic_psi : ∀ t y a, ψ t (Function.update y a (y a+1)) = ψ t y
  periodic_A : ∀ t b y a, A t b (Function.update y a (y a+1)) = A t b y
  periodic_E : ∀ t b y a, E t b (Function.update y a (y a+1)) = E t b y
  init_psi : ∀ y, ψ 0 y = contInitPsi y
  init_A : ∀ a y, A 0 a y = contInitA a y
  init_E : ∀ a y, E 0 a y = E0 q a y
  spatial_psi : ∀ t a y, HasDerivAt (fun s => ψ t (Function.update y a s)) (dψ t a y) (y a)
  spatial_A : ∀ t a b y, HasDerivAt (fun s => A t b (Function.update y a s)) (dA t a b y) (y a)
  spatial_B : ∀ t a b y, HasDerivAt (fun s => dA t a b (Function.update y b s) -
    dA t b a (Function.update y b s)) (dB t a b y) (y b)
  dirac : ∀ t y, HasDerivAt (fun s => ψ s y)
    ((-Complex.I) • contDiracH (fun a => q * A t a y) (ψ t y) (fun a => dψ t a y)) t
  faraday : ∀ t a y, HasDerivAt (fun s => A s a y) (-E t a y) t
  ampere : ∀ t a y, HasDerivAt (fun s => E s a y)
    ((∑ b, dB t a b y) - q * contCurrent (ψ t y) a) t
  start : ∀ N, grid N 0 = (sampledInitPsi N, sampledInitA N, E0N q N)
  solves : ∀ N, DiracMaxwellDynamics (meshH N) 1 q
    (fun s => (grid N s).1) (fun s => (grid N s).2.1) (fun s => (grid N s).2.2)
  gauss : ∀ t, GaussQ q (ψ t) (E t) bgB
  joint : Continuous (fun z : ℝ × Y => (ψ z.1 z.2, fun a => A z.1 a z.2, fun a => E z.1 a z.2))
  uniform : AllNodes grid (fun t y => (ψ t y, fun a => A t a y, fun a => E t a y))

def NonlinearCoupledContinuumGate (q : ℝ) : Prop := q ≠ 0 ∧ Nonempty (ChargeProblem q)

theorem ChargeProblem.grid_gauss {q : ℝ} (g : ChargeProblem q) (N : ℕ) (s : ℝ) :
    gaussDW q (fun _ => meanN N) (g.grid N s).1 (g.grid N s).2.2 = 0 := by
  rw [gaussDW_conserved (meshH N) 1 q (fun _ => meanN N) _ _ _ (g.solves N) s 0, g.start]
  exact start_grid_q q N

def linearWitness : ChargeProblem 0 := by
  let d := VariantB.neutral
  have h := d.pde 1
  refine {
    ψ := fun t y => (d.limit 1 t y).1
    A := fun t a y => (d.limit 1 t y).2.1 a
    E := fun t a y => (d.limit 1 t y).2.2 a
    dψ := fun t => sumDSpin d.kd (d.psiAmp 1 t)
    dA := fun t => sumDLink d.km (fun i => (d.fieldAmp t i).1)
    dB := fun t => sumDFlux d.km (fun i => (d.fieldAmp t i).1)
    grid := fun N => d.lattice 1 1 N d.em
    periodic_psi := h.periodic_psi
    periodic_A := h.periodic_A
    periodic_E := h.periodic_E
    init_psi := fun y => ?_
    init_A := fun a y => ?_
    init_E := fun a y => ?_
    spatial_psi := h.spatial_psi
    spatial_A := h.spatial_A
    spatial_B := h.spatial_B
    dirac := fun t y => ?_
    faraday := h.faraday
    ampere := fun t a y => ?_
    start := fun N => ?_
    solves := fun N => ?_
    gauss := fun t => VariantB.neutral_constraint 1 t bgB
    joint := h.joint
    uniform := VariantB.neutral_uniform 1 1 }
  · rw [show d = VariantB.neutral from rfl, VariantB.neutral_init]
  · rw [show d = VariantB.neutral from rfl, VariantB.neutral_init]
  · rw [show d = VariantB.neutral from rfl, VariantB.neutral_init, E0_zero]
  · have hd := h.dirac t y
    rw [freeH_seed] at hd
    simp only [zero_mul]
    exact hd
  · simpa only [zero_mul, sub_zero] using h.ampere t a y
  · rw [E0N_zero]
    exact VariantB.neutral_lattice_init 1 1 N
  · simpa only [mul_one] using d.solves 1 1 N d.em

theorem charge_zero : Nonempty (ChargeProblem 0) := ⟨linearWitness⟩

/-- Ten kierunek działa bez przedłużania rozwiązania w parametrze q. -/
def fromGateV2 (g : GateV2) : ChargeProblem 1 where
  ψ := g.contPsi
  A := g.contA
  E := g.contE
  dψ := g.dPsi
  dA := g.dA
  dB := g.dB
  grid := g.latticeSeq
  periodic_psi := g.periodic_psi
  periodic_A := g.periodic_A
  periodic_E := g.periodic_E
  init_psi := g.init_psi
  init_A := g.init_A
  init_E := by rw [E0_one]; exact g.init_E
  spatial_psi := by
    intro t a y
    obtain ⟨p,r,s,w⟩ := g.spatial_dPsi t a y
    exact (p.prodMk r).prodMk (s.prodMk w)
  spatial_A := g.spatial_dA
  spatial_B := g.spatial_dB
  dirac := by
    intro t y
    simp only [one_mul]
    obtain ⟨p,r,s,w⟩ := g.pde_dirac t y
    exact (p.prodMk r).prodMk (s.prodMk w)
  faraday := g.pde_faraday
  ampere := by simpa only [one_mul] using g.pde_ampere
  start := fun N => by rw [E0N_one]; exact g.lattice_init N
  solves := g.lattice_solves
  gauss := fun t => (VariantB.gaussQ_one _ _ _).mpr (g.continuum_gauss t)
  joint := g.joint
  uniform := by
    intro T ε hT hε
    obtain ⟨k,hk⟩ := g.uniform (T+1) ε (by linarith) hε
    exact ⟨k,fun N hN t ht x => hk N hN t (by linarith) x⟩

theorem dirac_coordinates {f : ℝ → DiracSpinor} {H : DiracSpinor} {t : ℝ}
    (h : HasDerivAt f ((-Complex.I) • H) t) :
    HasDerivAt (fun s => (f s).1.1) (-Complex.I * H.1.1) t ∧
    HasDerivAt (fun s => (f s).1.2) (-Complex.I * H.1.2) t ∧
    HasDerivAt (fun s => (f s).2.1) (-Complex.I * H.2.1) t ∧
    HasDerivAt (fun s => (f s).2.2) (-Complex.I * H.2.2) t :=
  ⟨deriv_left (deriv_left h), deriv_right (deriv_left h),
    deriv_left (deriv_right h), deriv_right (deriv_right h)⟩

def toGateV2 (g : ChargeProblem 1) : GateV2 where
  contPsi := g.ψ
  contA := g.A
  contE := g.E
  dPsi := g.dψ
  dA := g.dA
  dB := g.dB
  latticeSeq := g.grid
  periodic_psi := g.periodic_psi
  periodic_A := g.periodic_A
  periodic_E := g.periodic_E
  init_psi := g.init_psi
  init_A := g.init_A
  init_E := by rw [← E0_one]; exact g.init_E
  spatial_dPsi := by
    intro t a y
    have h := g.spatial_psi t a y
    exact ⟨deriv_left (deriv_left h), deriv_right (deriv_left h),
      deriv_left (deriv_right h), deriv_right (deriv_right h)⟩
  spatial_dA := g.spatial_A
  spatial_dB := g.spatial_B
  pde_dirac := by
    intro t y
    have h := g.dirac t y
    simp only [one_mul] at h
    exact dirac_coordinates h
  pde_faraday := g.faraday
  pde_ampere := by simpa only [one_mul] using g.ampere
  lattice_init := fun N => by rw [← E0N_one]; exact g.start N
  lattice_solves := g.solves
  continuum_gauss := fun t => (VariantB.gaussQ_one _ _ _).mp (g.gauss t)
  joint := g.joint
  uniform := fun T ε hT hε => g.uniform T ε hT.le hε

theorem gateV2_iff : Nonempty GateV2 ↔ NonlinearCoupledContinuumGate 1 :=
  ⟨fun ⟨g⟩ => ⟨one_ne_zero, ⟨fromGateV2 g⟩⟩, fun ⟨_,⟨g⟩⟩ => ⟨toGateV2 g⟩⟩

theorem split_gate (q : ℝ) :
    Nonempty (ChargeProblem q) ↔ q = 0 ∨ NonlinearCoupledContinuumGate q := by
  rcases eq_or_ne q 0 with h|h
  · subst q; exact iff_of_true charge_zero (Or.inl rfl)
  · simp [NonlinearCoupledContinuumGate, h]

end SeedCore.L6_NonlinearCoupledContinuumGate
end

/-! ## Jednoznaczność granicy dla tej samej rodziny siatek -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_NonlinearCoupledContinuumGate
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier SeedCore.L6_VariantB.Fourier

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State diracMaxwell_global_well_posed)
open Filter Topology

namespace ChargeProblem
variable {q : ℝ}

def fields (g : ChargeProblem q) (t : ℝ) (y : Y) : Sample :=
  (g.ψ t y, fun a => g.A t a y, fun a => g.E t a y)

theorem periodic (g : ChargeProblem q) (t : ℝ) (y : Y) (a : Fin 3) :
    g.fields t (Function.update y a (y a+1)) = g.fields t y :=
  Prod.ext (g.periodic_psi t y a) (Prod.ext (funext fun b => g.periodic_A t b y a)
    (funext fun b => g.periodic_E t b y a))

theorem grid_unique (f g : ChargeProblem q) : f.grid = g.grid := by
  funext N
  exact (diracMaxwell_global_well_posed (meshH N) 1 q
    (sampledInitPsi N) (sampledInitA N) (E0N q N)).unique
      ⟨f.start N, f.solves N⟩ ⟨g.start N, g.solves N⟩

theorem recover (g : ChargeProblem q) (t : ℝ) (y : Y) :
    Tendsto (fun N => reconstructT g.grid N t y) atTop (𝓝 (g.fields t y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j,hj⟩ := AllNodes.torus (g := g.fields) g.uniform g.joint g.periodic
    |t| ε (abs_nonneg _) hε
  exact ⟨j,fun N hN => hj N hN t le_rfl y⟩

theorem fields_unique (f g : ChargeProblem q) : f.fields = g.fields := by
  funext t y
  have h := f.recover t y
  rw [grid_unique f g] at h
  exact tendsto_nhds_unique h (g.recover t y)

theorem unique (f g : ChargeProblem q) : f = g := by
  have he (t : ℝ) (y : Y) := congrFun (congrFun (fields_unique f g) t) y
  have hψ : f.ψ = g.ψ := funext fun t => funext fun y => congrArg Prod.fst (he t y)
  have hA : f.A = g.A := funext fun t => funext fun a => funext fun y =>
    congrArg (fun u : Sample => u.2.1 a) (he t y)
  have hE : f.E = g.E := funext fun t => funext fun a => funext fun y =>
    congrArg (fun u : Sample => u.2.2 a) (he t y)
  have hdψ : f.dψ = g.dψ := by
    funext t a y
    have h := f.spatial_psi t a y
    rw [hψ] at h
    exact h.unique (g.spatial_psi t a y)
  have hdA : f.dA = g.dA := by
    funext t a b y
    have h := f.spatial_A t a b y
    rw [hA] at h
    exact h.unique (g.spatial_A t a b y)
  have hdB : f.dB = g.dB := by
    funext t a b y
    have h := f.spatial_B t a b y
    rw [hdA] at h
    exact h.unique (g.spatial_B t a b y)
  have hg := grid_unique f g
  cases f
  cases g
  simp only at hψ hA hE hdψ hdA hdB hg
  subst_vars
  rfl

theorem unique_linear (g : ChargeProblem 0) : g = linearWitness := unique g _

end ChargeProblem

theorem gateV2_unique (f g : GateV2) : f = g := by
  have h := congrArg toGateV2 (ChargeProblem.unique (fromGateV2 f) (fromGateV2 g))
  exact h

end SeedCore.L6_NonlinearCoupledContinuumGate
end

namespace SeedCore.L6_NonlinearCoupledContinuumGate

/-! ## Audyt zależności -/

#print axioms E0
#print axioms E0N
#print axioms E0_zero
#print axioms E0_one
#print axioms E0N_zero
#print axioms E0N_one
#print axioms initial_gauss_q
#print axioms start_grid_q
#print axioms ChargeProblem
#print axioms NonlinearCoupledContinuumGate
#print axioms ChargeProblem.grid_gauss
#print axioms linearWitness
#print axioms charge_zero
#print axioms fromGateV2
#print axioms dirac_coordinates
#print axioms toGateV2
#print axioms gateV2_iff
#print axioms split_gate
#print axioms ChargeProblem.fields
#print axioms ChargeProblem.periodic
#print axioms ChargeProblem.grid_unique
#print axioms ChargeProblem.recover
#print axioms ChargeProblem.fields_unique
#print axioms ChargeProblem.unique
#print axioms ChargeProblem.unique_linear
#print axioms gateV2_unique

end SeedCore.L6_NonlinearCoupledContinuumGate
