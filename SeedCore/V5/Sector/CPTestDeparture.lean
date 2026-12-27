import SeedCore.V5.Sector.CPTestHelicity
import SeedCore.V5.Sector.CPTestFlow
import SeedCore.V5.Sector.CPTestSpatial
import SeedCore.V5.YangMills.B1RestrictLift
import SeedCore.V5.YangMills.B1RestrictCapFlow

/-!
# Natychmiastowa utrata początkowej osiowości prądu w parze C

Na torusie dowolnego rozmiaru bierzemy A(0)=E(0)=0 i niezerowy stały
spinor D(0). W rozwiązaniu dwugatunkowym pole pozostaje zerowe, ale masa
natychmiast miesza chiralności. Dla każdej dostatecznie małej chwili
różnej od zera zanika możliwość utrzymania osiowości pełnego prądu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed
open SID_Canonical.Act0_UnifiedPrimitives (kramersAntipode)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L0_SpinorLorentz SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1Restrict
open Matrix
open SeedCore.L5_DiracMaxwellPhysics
open scoped Fin.CommRing

open Filter hiding join
open scoped Topology

variable {n : Fin 3 → ℕ} {u : SeedPair}

theorem chirality_near {f : ℝ → SeedPair} {v : SeedPair} (hf : HasDerivAt f v 0)
    (h : f 0 ≠ 0 ∨ v ≠ 0) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ≠ 0 := by
  by_cases hz : f 0 = 0
  · have hn := h.resolve_left (not_not.mpr hz)
    have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hf).eventually_ne hn
    filter_upwards [ht] with t hne
    intro he
    apply hne
    rw [zero_add,he,hz,sub_self,smul_zero]
  · exact (hf.continuousAt.tendsto.eventually_ne hz).filter_mono nhdsWithin_le_nhds

variable [∀ a, NeZero (n a)]

theorem const_H (m r q : ℝ) (v : DiracSpinor) (x : Sites n) :
    diracWilsonH m r q 0 (fun _ => v) x = (m : ℂ) • betaSpin v := by
  have hp (a : Fin 3) : pauli a 0 = 0 := by
    simpa only [sub_self] using pauli_sub a v.1 v.1
  have hw (w : SeedPair) : wilsonLap q 0 (fun _ => w) x = 0 := by
    unfold wilsonLap
    refine Finset.sum_eq_zero fun _ _ => ?_
    simp only [gridLink_zero,star_one,one_smul,two_smul]
    abel
  apply Prod.ext <;>
    simp [diracWilsonH,massWilsonOp,hw,weylKin,covDiff,gridLink_zero,hp,betaSpin]

def homogeneousData (v : DiracSpinor) : State2 n :=
  ((fun _ => v,fun _ => chargeConj v),0,0)

variable {m r q : ℝ} {z : ℝ → State2 n} {v : DiracSpinor}

theorem homogeneous_along (h : TwoFlow m r q z) (h₀ : z 0 = homogeneousData v) (t : ℝ) :
    (z t).1.1 = fun _ => (z t).1.1 0 := by
  funext x
  have he := h.propagate (h.translated x) (by rw [h₀]; rfl) t
  have hh := congrArg (fun s => s.1.1 (0 : Sites n)) he
  simpa only [trans,shiftSpin,zero_add] using hh

theorem massive_near (h : TwoFlow m r q z) (h₀ : z 0 = homogeneousData v)
    (hm : m ≠ 0) (hv : v ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ((z t).1.1 0).1 ≠ 0 ∧ ((z t).1.1 0).2 ≠ 0 := by
  have hd := (spinSol_of_twoSpecies h).1 0
  have hs := hasDerivAt_pi.mp hd (0 : Sites n)
  simp only [h₀,homogeneousData,Pi.smul_apply,const_H,smul_smul] at hs
  obtain ⟨hl,hr⟩ := (derivative_prod_iff _ _ _).mp hs
  have hc : -Complex.I * (m : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hm)
  refine (chirality_near hl ?_).and (chirality_near hr ?_)
  · simp only [h₀,homogeneousData,Prod.smul_fst,betaSpin]
    exact or_iff_not_imp_left.mpr fun hL => smul_ne_zero hc fun hR =>
      hv (Prod.ext (not_not.mp hL) hR)
  · simp only [h₀,homogeneousData,Prod.smul_snd,betaSpin]
    exact or_iff_not_imp_left.mpr fun hR => smul_ne_zero hc fun hL =>
      hv (Prod.ext hL (not_not.mp hR))

theorem massive_departure (hu : normSq u = 1) (h : TwoFlow m r q z)
    (h₀ : z 0 = homogeneousData v) (hm : m ≠ 0) (hv : v ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬currentAligned u r (embed u q (z t).2.1)
      (join u (z t).1.2 (z t).1.1) := by
  have hc := C_from_initial h (by rw [h₀]; rfl)
  filter_upwards [massive_near h h₀ hm hv] with t ht
  rw [hc t,homogeneous_along h h₀ t,homogeneous_iff hu]
  exact not_or.mpr ht

theorem massive_initial_aligned (hu : normSq u = 1) (r q : ℝ) (hv : v.1 = 0 ∨ v.2 = 0) :
    let s : State2 n := homogeneousData v
    currentAligned u r (embed u q s.2.1) (join u s.1.2 s.1.1) ∧
    gaussLaw q 0 (embed u q s.2.1) (axisLinks u s.2.2) (constantHiggs u) 0
      (join u s.1.2 s.1.1) := by
  intro s
  refine ⟨(homogeneous_iff hu r q 0 v).mpr hv,?_⟩
  have hw : canonicalWedge v.1 v.2 = 0 := by
    rcases hv with h|h <;> simp [h,canonicalWedge]
  intro x K hK
  change colourDivergence (embed u q 0) (axisLinks u 0) K x - _ +
    q * (colourDensity K (mix u (chargeConj v) v) + _) = 0
  rw [colourDivergence_axis hu,colour_mixed hu hK,chargeConj_density,C_overlap,hw]
  simp [colourPair,divergence,diff]

/-- Nawet gdy w chwili początkowej wszystkie warunki osiowe są spełnione,
żadna pełna dynamika z osiowym gradientem działania nie może pokrywać się
z tą trajektorią L5. Wystarczy zgodność na poziomie równań siły. -/
theorem massive_no_lift (hu : normSq u = 1) (hq : q ≠ 0) (h : TwoFlow m r q z)
    (h₀ : z 0 = homogeneousData v) (hm : m ≠ 0) (hv : v ≠ 0)
    {W : GaugeAction n} (hw : ∀ A, ∃ Z, ActionGradient u q W A Z) (lam b : ℝ) :
    ¬onAxis W u lam b m r 0 q (fun t => join u (z t).1.2 (z t).1.1)
      (fun t => (z t).2.1) (fun t => (z t).2.2) := by
  intro hc
  obtain ⟨t,ht⟩ := (massive_departure hu h h₀ hm hv).exists
  obtain ⟨Z,hZ⟩ := hw (z t).2.1
  exact ht (((forceTests_iff hu hq _ _ _ _ _ Z).mp (canonical_force hu hc t hZ)).2)

theorem massive_both_fail (hu : normSq u = 1) (hq : q ≠ 0) (h : TwoFlow m r q z)
    (h₀ : z 0 = homogeneousData v) (hm : m ≠ 0) (hv : v ≠ 0) (lam b : ℝ) :
    let Ψ := fun t => join u (z t).1.2 (z t).1.1
    let A := fun t => (z t).2.1
    let E := fun t => (z t).2.2
    (¬axisCanonical u lam b m r 0 q Ψ A E) ∧ ¬capCanonical u lam b m r 0 q Ψ A E :=
  ⟨massive_no_lift hu hq h h₀ hm hv (W := wilsonEnergy q)
      (fun A => ⟨_,wilson_gradient hu hq A⟩) lam b,
   massive_no_lift hu hq h h₀ hm hv (W := capEnergy q)
      (fun A => ⟨_,cap_gradient hu hq A⟩) lam b⟩

end SeedCore.V5.CPTest
