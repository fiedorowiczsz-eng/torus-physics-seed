import SeedCore.V5.YangMills.B1RestrictCanonical
import SeedCore.V5.YangMills.B1RestrictForces
import SeedCore.V5.YangMills.B1RestrictVelocity
import SeedCore.V5.YangMills.B1RestrictHamilton

/-!
# Ścisłe kryterium redukcji w układzie zwartym

Nie nakładamy z góry równań dla składowych poprzecznych na trajektorię L5.
Ich bilans wynika z testów energii i jest zarazem warunkiem wystarczającym
wraz z właściwym równaniem magnetycznym i bilansem pola Higgsa.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {lam v m r gY q : ℝ} {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}

variable {W : GaugeAction n}

/-- Ciągłość rzeczywistego współczynnika F wynika z testu na jednej
krawędzi. Nie wymaga podniesienia U ani dodatkowego warunku na Ψ. -/
theorem canonical_E_continuous (hu : normSq u = 1) {U : ℝ → NonAbelianLinks n 2}
    {Φ PiH : ℝ → Sites n → Mat2}
    (h : CanonicalFor W lam v m r gY q U (fun t => axisLinks u (E t)) Φ PiH Ψ) :
    Continuous E := by
  refine continuous_pi fun a => continuous_pi fun x => continuous_iff_continuousAt.mpr fun t => ?_
  have hk := edgeTest_alg a x (axis_alg u)
  obtain ⟨γ,hγ⟩ := leftPath_exists (h.group t) hk
  obtain ⟨d,_,hd⟩ := h.force t _ hk γ hγ
  simp only [edgePair_axis, edgeTest_pair, axis_self hu, one_mul] at hd
  exact hd.continuousAt

theorem canonical_scalar (hu : normSq u = 1) (h : onAxis W u lam v m r gY q Ψ A E)
    (t : ℝ) : scalarBalanced u lam v gY (Ψ t) := by
  apply (frozen_higgs_iff hu lam v m r gY q (A t) (Ψ t)).mp
  intro D hD
  obtain ⟨d,hd,hz⟩ := h.source t D hD
  have he := (full_higgs_rate W hu lam v m r gY q (A t) (axisLinks u (E t)) 0 (Ψ t) D).unique hd
  have h0 : d = 0 := neg_eq_zero.mp (hz.unique (hasDerivAt_const t (sitePair D 0)))
  exact (higgsMatter_rate hu lam v m r gY q (A t) (Ψ t) D).congr_deriv (he.trans h0)

theorem canonical_force (hu : normSq u = 1)
    (h : onAxis W u lam v m r gY q Ψ A E) (t : ℝ) {Z : LinkArray n}
    (hW : ActionGradient u q W (A t) Z) :
    forceTests u r q (embed u q (A t)) (Ψ t) E t Z := by
  intro K hK
  obtain ⟨γ,hγ⟩ := leftPath_exists (h.group t) hK
  obtain ⟨d,hd,he⟩ := h.force t K hK γ hγ
  have hs := hd.unique (full_left_rate hu hW lam v m r gY (axisLinks u (E t)) 0 (Ψ t) hK hγ)
  rw [hs] at he
  simpa only [edgePair_axis] using he

theorem canonical_spin (h : onAxis W u lam v m r gY q Ψ A E) :
    jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u) Ψ := by
  intro t
  obtain ⟨w,hw,hs⟩ := h.spin t
  have he : w = (-Complex.I) • jrDiracH m r gY (embed u q (A t)) (constantHiggs u) (Ψ t) :=
    (full_spin_iff W lam v m r gY _ _ _ _ (h.scalar t) _ _).mp hs
  rw [he] at hw
  exact isoDeriv_vector.mpr hw

/-- Przy F stale na osi, Φ stale równej H i PiH stale równym 0 równania
nieabelowe rozszczepiają się na równania osiowe i dwa dodatkowe testy.
Ciągłość A eliminuje arbitralne skoki między reprezentantami kąta. -/
theorem axis_tests_iff (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    {M : LinkArray n → LinkArray n}
    (hW : ∀ t, ActionGradient u q W (A t) (M (A t))) :
    onAxis W u lam v m r gY q Ψ A E ↔
      (jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u) Ψ ∧
      (∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t) ∧
      (∀ t a x, HasDerivAt (fun s => E s a x)
        (M (A t) a x - jrChargeCurrent u r q (embed u q (A t)) (Ψ t) a x) t)) ∧
      (∀ t, currentAligned u r (embed u q (A t)) (Ψ t)) ∧
      ∀ t, scalarBalanced u lam v gY (Ψ t) := by
  constructor
  · intro h
    have hF (t) := (forceTests_iff hu hq _ _ _ _ _ _).mp (canonical_force hu h t (hW t))
    have hA := velocity_of_motion hu hq hc (canonical_E_continuous hu h) h.linkVelocity
    exact ⟨⟨canonical_spin h, hA, fun t => (hF t).1⟩, fun t => (hF t).2,
      canonical_scalar hu h⟩
  · rintro ⟨⟨hψ,hA,hE⟩,hJ,hΦ⟩
    refine ⟨fun t a x => (embed_stabilizes hu q (A t) a x).1,
      fun t a x => axisSite_alg u (E t a) x, fun _ _ => axis_alg u,
      fun _ _ => by simp [IsSu2Alg], motion_of_velocity hu q hA,
      fun t x => MRate.const _ t, ?_, ?_, ?_⟩
    · intro t
      let w := (-Complex.I) • jrDiracH m r gY (embed u q (A t)) (constantHiggs u) (Ψ t)
      refine ⟨w, isoDeriv_vector.mp (hψ t), ?_⟩
      exact (full_spin_iff W lam v m r gY _ _ _ _ (fun _ => axis_alg u) _ _).mpr rfl
    · intro t K hK γ hγ
      have hf := full_left_rate hu (hW t) lam v m r gY (axisLinks u (E t)) 0 (Ψ t) hK hγ
      have ht := (forceTests_iff hu hq r (embed u q (A t)) (Ψ t) E t
        (M (A t))).mpr ⟨hE t,hJ t⟩
      refine ⟨_,hf,?_⟩
      simpa only [edgePair_axis] using ht K hK
    · intro t D hD
      have hf := full_higgs_rate W hu lam v m r gY q (A t) (axisLinks u (E t)) 0 (Ψ t) D
      refine ⟨0,hf.congr_deriv (Finset.sum_eq_zero fun x _ => hΦ t x _ (hD x)),?_⟩
      rw [neg_zero]
      exact hasDerivAt_const _ _

/-- Specjalizacja do pełnej energii z plakietkami L3. -/
theorem axisCanonical_iff (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A) :
    axisCanonical u lam v m r gY q Ψ A E ↔
      hamiltonPath (compactEnergy u m r gY q) Ψ A E ∧
      (∀ t, currentAligned u r (embed u q (A t)) (Ψ t)) ∧
      ∀ t, scalarBalanced u lam v gY (Ψ t) := by
  rw [hamilton_wilson_iff hu hq]
  exact axis_tests_iff hu hq hc (M := wilsonMagnetic q) (fun t => wilson_gradient hu hq (A t))

/-- Każda wybrana początkowa gałąź rozwiązań stabilizatora wyznacza
jedną ciągłą drogę potencjału z równaniem Wilsona, bez założenia, że U(t)
pozostaje w stabilizatorze po chwili początkowej. -/
theorem canonical_unroll (hu : normSq u = 1) (hq : q ≠ 0)
    {U : ℝ → NonAbelianLinks n 2} {A₀ : LinkArray n} (h₀ : embed u q A₀ = U 0)
    (h : Canonical lam v m r gY q U (fun t => axisLinks u (E t))
      (fun _ => constantHiggs u) (fun _ => 0) Ψ) :
    ∃! P : ℝ → LinkArray n, P 0 = A₀ ∧ Continuous P ∧ (∀ t, embed u q (P t) = U t) ∧
      hamiltonPath (compactEnergy u m r gY q) Ψ P E ∧
      (∀ t, currentAligned u r (U t) (Ψ t)) ∧ ∀ t, scalarBalanced u lam v gY (Ψ t) := by
  have hc := canonical_E_continuous hu h
  let P := liftedPotential A₀ E
  have hp : P 0 = A₀ := liftedPotential_start _ _
  have hp' : Continuous P := liftedPotential_continuous A₀ hc
  have he : ∀ t, embed u q (P t) = U t := embed_follows_motion hu
    (U := U) (E := E) h.linkVelocity ((congrArg (embed u q) hp).trans h₀)
    (liftedPotential_rate A₀ hc)
  have hy : axisCanonical u lam v m r gY q Ψ P E := by
    unfold axisCanonical onAxis
    rw [funext he]
    exact h
  obtain ⟨hw,hj,hs⟩ := (axisCanonical_iff hu hq hp').mp hy
  refine ⟨P, ⟨hp,hp',he,hw,?_,hs⟩,?_⟩
  · simpa only [he] using hj
  · rintro Q ⟨hq₀,hcQ,hQ,_⟩
    exact continuous_lift_unique hu hq hcQ hp' (hq₀.trans hp.symm)
      (fun t => (hQ t).trans (he t).symm)

/-- Ścisłe kryterium podniesienia rozwiązania L5 do pełnych testów.
Prawa strona jest sformułowana bez pochodnych lub nieznanych sił. -/
theorem lift_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (h : embeddedJRMaxwell u m r gY q Ψ A E) :
    axisCanonical u lam v m r gY q Ψ A E ↔
      (∀ t, flux (A t) = 0) ∧
      (∀ t, currentAligned u r (embed u q (A t)) (Ψ t)) ∧
      ∀ t, scalarBalanced u lam v gY (Ψ t) := by
  have hc : Continuous A := continuous_pi fun a => continuous_pi fun x =>
    continuous_iff_continuousAt.mpr fun t => (h.2.1 t a x).continuousAt
  rw [axisCanonical_iff hu hq hc, simultaneous_iff hu hq h]

/-- Kierunek odwrotny. Gdy pełna trajektoria ma już tę postać, konieczny
i wystarczający jest zerowy strumień w danym ciągłym podniesieniu. -/
theorem reduce_iff (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    (h : axisCanonical u lam v m r gY q Ψ A E) :
    embeddedJRMaxwell u m r gY q Ψ A E ↔ ∀ t, flux (A t) = 0 := by
  have hw := ((axisCanonical_iff hu hq hc).mp h).1
  constructor
  · intro hd
    exact (simultaneous_iff hu hq hd).mp hw
  · intro hf
    obtain ⟨hs,ha,he⟩ := (hamilton_wilson_iff hu hq _ _ _ _ _ _).mp hw
    refine ⟨hs, ha, fun t a x => ?_⟩
    have hh := he t a x
    rwa [(wilsonMagnetic_eq_iff hq _).mpr (hf t)] at hh

/-- Po odjęciu stałego potencjału próżni zgodność energii całkowitej
także sprowadza się do zerowego strumienia. -/
theorem full_energy_eq_iff (hu : normSq u = 1) (hq : q ≠ 0) (lam v m r gY : ℝ)
    (P : DoubletField n) (B Z : LinkArray n) :
    fullEnergy lam v m r gY q (embed u q B) (axisLinks u Z) (constantHiggs u) 0 P =
      jrCoupledEnergy u m r gY q (P,B,Z) + higgsPotential (n := n) lam v (constantHiggs u) ↔
      flux B = 0 := by
  rw [← wilsonEnergy_eq_iff hu hq, fullEnergy, fullEnergyWith, kinetic_axis hu, higgsMatter,
    higgsSpatial_zero hu]
  have he : emEnergy B Z = linkPair Z Z / 2 + emEnergy B 0 := by
    rw [emEnergy_faces, emEnergy_faces, linkPair_zero_left]
    ring
  simp only [jrCoupledEnergy, he]
  rw [show (fun _ : Sites n => blochHiggs u) = constantHiggs u from rfl]
  constructor <;> intro h <;> linarith

end SeedCore.V5.B1Restrict
