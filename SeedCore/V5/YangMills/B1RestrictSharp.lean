import SeedCore.V5.YangMills.B1RestrictBranch
import SeedCore.V5.YangMills.B1RestrictEnvelope

/-!
# Najostrzejsze kryterium dla kwadratu głównego kąta

Z pełnych testów odczytujemy pochodną części magnetycznej w kierunku
samego potencjału. Różniczkowalna trajektoria o zadanej gałęzi startowej
nie może przejść przez punkt cięcia. W kierunku z L5 wymagana jest także
zgodność podniesień, a nie tylko brak osobliwości na łączach.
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

theorem canonical_radial (hu : normSq u = 1) (hq : q ≠ 0) {W : GaugeAction n}
    (h : onAxis W u lam v m r gY q Ψ A E) {t : ℝ} {V : LinkArray n}
    (hv : HasDerivAt E V t) :
    HasDerivAt (radialEnergy W u q (A t))
      (linkPair (A t) V + linkPair (A t) (jrChargeCurrent u r q (embed u q (A t)) (Ψ t))) 0 := by
  have hk : AlgLinks (axisLinks u (q • A t)) := fun a x => axisSite_alg u ((q • A t) a) x
  obtain ⟨d,hd,he⟩ := h.force t _ hk _ (cut_left_path hu q (A t))
  have hm : d = linkPair (A t) V := by
    apply mul_left_cancel₀ hq
    simp only [edgePair_axis, axisField_axisLinks hu] at he
    rw [he.unique (linkPair_time _ hv)]
    simp only [linkPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hh : radialEnergy W u q (A t) = fun s : ℝ =>
      fullEnergyWith W lam v m r gY (embed u q ((s + 1) • A t)) (axisLinks u (E t))
        (constantHiggs u) 0 (Ψ t) - kinetic (axisLinks u (E t)) 0 -
        (higgsPotential (n := n) lam v (constantHiggs u) +
        jrEnergy m r gY (embed u q (A t + s • A t)) (constantHiggs u) (Ψ t)) := by
    funext s
    rw [radialEnergy, fullEnergyWith, higgsMatter, higgsSpatial_zero hu, add_smul, one_smul,
      add_comm (s • A t)]
    ring
  rw [hh]
  refine ((hd.sub_const _).fun_sub ((jr_affine_links hu m r gY q (Ψ t) (A t) (A t)).const_add
    (higgsPotential (n := n) lam v (constantHiggs u)))).congr_deriv ?_
  rw [hm, sub_neg_eq_add]

/-- Żaden punkt domkniętej gałęzi na pełnej trajektorii nie leży na jej brzegu. -/
theorem principal_strict (hu : normSq u = 1) (hq : q ≠ 0)
    (h : principalCanonical u lam v m r gY q Ψ A E) (t : ℝ)
    (ht : closedBranch q (A t)) : openBranch q (A t) := by
  obtain ⟨_,hv⟩ := canonical_E_rate hu h t
  exact radial_boundary hu hq ht (canonical_radial hu hq h hv).differentiableAt

theorem principal_stays (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    (h : principalCanonical u lam v m r gY q Ψ A E) (h₀ : openBranch q (A 0)) :
    ∀ t, openBranch q (A t) :=
  branch_stays hc h₀ (principal_strict hu hq h)

/-- Przy zadanej trajektorii L5 konieczna i wystarczająca jest ścisła
gałąź przez cały czas oraz oba bilanse pozamagnetyczne. -/
theorem principal_lift_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (hd : embeddedJRMaxwell u m r gY q Ψ A E) :
    principalCanonical u lam v m r gY q Ψ A E ↔
      (∀ t, openBranch q (A t)) ∧ (∀ t, currentAligned u r (embed u q (A t)) (Ψ t)) ∧
        ∀ t, scalarBalanced u lam v gY (Ψ t) := by
  have hc : Continuous A := continuous_pi fun a => continuous_pi fun x =>
    continuous_iff_continuousAt.mpr fun t => (hd.2.1 t a x).continuousAt
  constructor
  · intro h
    have ho (t) : openBranch q (A t) := by
      have hv : HasDerivAt E (magnetic (A t) -
        jrChargeCurrent u r q (embed u q (A t)) (Ψ t)) t := linkDeriv_vector.mp (hd.2.2 t)
      have hh := canonical_radial hu hq h hv
      rw [linkPair_sub, sub_add_cancel] at hh
      exact radial_exact_forces_open hu hq hh
    exact ⟨ho,((principal_canonical_iff hu hq hc ho).mp h).2⟩
  · rintro ⟨ho,hj,hs⟩
    exact (principal_canonical_iff hu hq hc ho).mpr ⟨hd,hj,hs⟩

/-- W kierunku odwrotnym test wystarczy wykonać w chwili zerowej.
W dowodzie nie korzystamy z progu energii. -/
theorem principal_reduce_iff (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    (h : principalCanonical u lam v m r gY q Ψ A E) :
    embeddedJRMaxwell u m r gY q Ψ A E ↔ openBranch q (A 0) := by
  constructor
  · intro hd
    exact ((principal_lift_iff hu hq hd).mp h).1 0
  · intro h₀
    exact ((principal_canonical_iff hu hq hc (principal_stays hu hq hc h h₀)).mp h).1

end SeedCore.V5.B1Restrict
