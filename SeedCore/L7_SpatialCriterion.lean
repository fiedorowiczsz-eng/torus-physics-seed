import SeedCore.L7_BlockPassage

/-! # Kanoniczne kryterium w klasie ciągłych pochodnych przestrzennych

Przesłankami wystarczającymi są warunek Cauchy’ego dla odczytów siatek
i regularność przestrzenna ich śladu. Równania nie są wpisane do założeń.
Kontynuacja na nieskończone czasy nie jest tu granicą jednostajną na ℝ.
Nie zakładamy, że same definicje bramek z 31B wymuszają ciągłość pochodnych. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_SpatialCriterion
open SeedCore.L7_CanonicalFlow SeedCore.L7_MeshCauchy SeedCore.L7_BlockPassage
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

open Passage

def axisE (f : Point → Sample) (a : Fin 3) (z : Point) : ℝ :=
  deriv (fun s => elec f z.1 a (Function.update z.2 a s)) (z.2 a)

/-- Tylko te pochodne, których używają równania L6, wraz z ciągłością w (t,y).
Bez równania w czasie, bez założenia Gaussa, bez wskaźnika tempa zbieżności. -/
structure SpatialRegular (f : Point → Sample) : Prop where
  spin : ∀ a, Spatial a (fun z => (f z).1) (fun z => gradPsi f z.1 a z.2)
  potential : ∀ a b, Spatial a (fun z => (f z).2.1 b) (fun z => gradA f z.1 a b z.2)
  curl : ∀ a b, Spatial b
    ((fun z => gradA f z.1 a b z.2) - fun z => gradA f z.1 b a z.2)
    (fun z => dFlux f z.1 a b z.2)
  electric : ∀ a, Spatial a (fun z => (f z).2.2 a) (axisE f a)

theorem MeshCauchy.derives_laws {q : ℝ} (h : MeshCauchy q) (hs : SpatialRegular (traceAt q)) :
    RemainingLaws q (traceAt q) where
  spatial_psi t a y := (hs.spin a).deriv t y
  spatial_A t a b y := (hs.potential a b).deriv t y
  spatial_B t a b y := (hs.curl a b).deriv t y
  dirac t y := dirac_limit h hs.spin t y
  ampere t a y := ampere_limit h hs.potential hs.curl a t y
  gauss := gauss_limit h hs.electric

/-- Jednoznaczna granica istniejących trajektorii. Dane nie wymagają dopasowywania rozwiązania PDE. -/
def classicalFromMesh {q : ℝ} (h : MeshCauchy q) (hs : SpatialRegular (traceAt q)) :
    ChargeProblem q := fromMesh h (MeshCauchy.derives_laws h hs)

theorem classical_solution {q : ℝ} (h : MeshCauchy q) (hs : SpatialRegular (traceAt q)) :
    ∃! g : ChargeProblem q, g.grid = trajectory q :=
  (unique_criterion q).mpr ⟨h,MeshCauchy.derives_laws h hs⟩

theorem classical_criterion (q : ℝ) :
    (∃ g : ChargeProblem q, SpatialRegular (fun z => g.fields z.1 z.2)) ↔
      MeshCauchy q ∧ SpatialRegular (traceAt q) := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨required g, by rwa [trace_agrees g]⟩
  · rintro ⟨h,hs⟩
    exact ⟨classicalFromMesh h hs,hs⟩

theorem nonlinear_of_spatial {q : ℝ} (hne : q ≠ 0) (h : MeshCauchy q)
    (hs : SpatialRegular (traceAt q)) : NonlinearCoupledContinuumGate q :=
  ⟨hne, ⟨classicalFromMesh h hs⟩⟩

theorem gateV2_spatial (hs : SpatialRegular (traceAt 1)) :
    Nonempty GateV2 ↔ MeshCauchy 1 := by
  rw [gateV2_canonical]
  exact ⟨And.left,fun h => ⟨h,MeshCauchy.derives_laws h hs⟩⟩

theorem regular_gateV2 :
    (∃ g : GateV2, SpatialRegular (fun z => target g.toBase z.1 z.2)) ↔
      MeshCauchy 1 ∧ SpatialRegular (traceAt 1) := by
  rw [← classical_criterion]
  exact ⟨fun ⟨g,hg⟩ => ⟨fromGateV2 g,hg⟩,fun ⟨g,hg⟩ => ⟨toGateV2 g,hg⟩⟩

end SeedCore.L7_SpatialCriterion
end

/-! ## Wystarczająca klasa gładkości dla kryterium

Dla Ψ i E wystarczy C¹, dla A wystarczy C². Kryterium z wcześniejszego
modułu wymaga tylko wybranych ciągłych pochodnych przestrzennych. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_SpatialCriterion
open SeedCore.L7_CanonicalFlow SeedCore.L7_MeshCauchy SeedCore.L7_BlockPassage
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

open Passage

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def alongAxis (u : Point → V) (a : Fin 3) (z : Point) :=
  deriv (fun s => u (z.1,Function.update z.2 a s)) (z.2 a)

theorem restriction_diff {u : Point → V} {k : ℕ} (hc : ContDiff ℝ k u) (a : Fin 3) :
    ContDiff ℝ k (Function.uncurry (fun z : Point => fun s : ℝ =>
      u (z.1,Function.update z.2 a s))) := by
  apply hc.comp
  refine contDiff_fst.fst.prodMk (contDiff_pi.mpr fun b => ?_)
  by_cases hb : b = a
  · subst b; simp only [Function.update_self]; fun_prop
  · simp only [Function.update_of_ne hb]; fun_prop

theorem axis_diff {u : Point → V} {k : ℕ} (hc : ContDiff ℝ (k+1:ℕ) u) (a : Fin 3) :
    ContDiff ℝ k (alongAxis u a) :=
  (Local.contDiff_slice_deriv (restriction_diff hc a)).comp
    (contDiff_id.prodMk ((contDiff_apply ℝ _ a).comp contDiff_snd))

theorem axis_spatial {u : Point → V} (hc : ContDiff ℝ 1 u) (a : Fin 3) :
    Spatial a u (alongAxis u a) := by
  have he : ContDiff ℝ (0+1:ℕ) u := by simpa using hc
  refine ⟨?_,(axis_diff (k := 0) he a).continuous⟩
  intro t y
  have h : ContDiff ℝ 1 (fun s => u (t,Function.update y a s)) := by
    have hh := (restriction_diff he a).comp
      (contDiff_const (c := (t,y)) |>.prodMk (contDiff_id (E := ℝ)))
    simpa only [Function.comp_def, Function.uncurry_apply_pair, Nat.cast_add, Nat.cast_zero,
      Nat.cast_one,zero_add, id_eq] using hh
  exact (h.differentiable one_ne_zero _).hasDerivAt

theorem spatial_regular_of_smooth {f : Point → Sample}
    (hs : ContDiff ℝ 1 (fun z => (f z).1))
    (ha : ∀ a, ContDiff ℝ 2 (fun z => (f z).2.1 a))
    (he : ∀ a, ContDiff ℝ 1 (fun z => (f z).2.2 a)) : SpatialRegular f := by
  have hp (a b : Fin 3) : ContDiff ℝ 1 (fun z : Point => gradA f z.1 a b z.2) := by
    have hu : ContDiff ℝ (1+1:ℕ) (fun z => (f z).2.1 b) := by norm_num; exact ha b
    simpa only [Nat.cast_one] using! (axis_diff (k := 1) hu a)
  exact ⟨axis_spatial hs,fun a b => axis_spatial ((ha b).of_le (by norm_num)) a,
    fun a b => axis_spatial ((hp a b).sub (hp b a)) b,fun a => axis_spatial (he a) a⟩

theorem spatial_of_C2 {f : Point → Sample} (h : ContDiff ℝ 2 f) : SpatialRegular f :=
  spatial_regular_of_smooth (h.fst.of_le (by norm_num))
    (fun a => (contDiff_apply ℝ _ a).comp h.snd.fst)
    (fun a => (contDiff_apply ℝ _ a).comp (h.snd.snd.of_le (by norm_num)))

theorem gateV2_of_C2 (h : MeshCauchy 1) (hs : ContDiff ℝ 2 (traceAt 1)) :
    Nonempty GateV2 :=
  (gateV2_spatial (spatial_of_C2 hs)).mpr h

end SeedCore.L7_SpatialCriterion
end

namespace SeedCore.L7_SpatialCriterion

/-! ## Audyt zależności -/

#print axioms axisE
#print axioms SpatialRegular
#print axioms MeshCauchy.derives_laws
#print axioms classicalFromMesh
#print axioms classical_solution
#print axioms classical_criterion
#print axioms nonlinear_of_spatial
#print axioms gateV2_spatial
#print axioms regular_gateV2
#print axioms alongAxis
#print axioms restriction_diff
#print axioms axis_diff
#print axioms axis_spatial
#print axioms spatial_regular_of_smooth
#print axioms spatial_of_C2
#print axioms gateV2_of_C2

end SeedCore.L7_SpatialCriterion
