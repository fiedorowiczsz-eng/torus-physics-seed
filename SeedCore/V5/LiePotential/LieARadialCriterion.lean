import SeedCore.V5.LiePotential.LieARadialHamilton
import SeedCore.V5.LiePotential.LieAForceRank

/-!
# Kiedy pełne rozwiązanie pokrywa się z radialnym?

Dla niejednorodnego φ część pochodząca z laplasjanu i kwartetu pozostaje
na osi. Do sprawdzenia zostaje jedynie składowa poprzeczna źródła
Yukawy i prąd na krawędziach regularnych. Nie wybieramy symetrii spinu.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.V5.B1Restrict (axis axis_alg axis_self axialSource axial_mixed inFrame_higgs
  offdiag_zero_iff)

variable {n : Fin 3 → ℕ} {u : SeedPair}

/-- Źródło podłużne może być dowolne. Przemnożenie przez gY pozwala
stosować to samo kryterium w teorii bez Yukawy. -/
def SourceAlong (u : SeedPair) (gY : ℝ) (Ψ : DoubletField n) : Prop :=
  ∀ x K, IsSu2Alg K → gY * axialSource K (Ψ x) =
    axis u K * (gY * axialSource (blochHiggs u) (Ψ x))

theorem sourceAlong_join (hu : normSq u = 1) (gY : ℝ) (P D : DiracField n) :
    SourceAlong u gY (join u P D) ↔
      ∀ x, gY = 0 ∨ diracInner (P x) (axial (D x)) = 0 := by
  have hh (x : Sites n) : axialSource (blochHiggs u) (join u P D x) =
      (diracInner (P x) (axial (P x))).re - (diracInner (D x) (axial (D x))).re := by
    rw [join,axial_mixed hu (axis_alg u),axis_self hu,inFrame_higgs hu]
    simp [diag₂]
  constructor
  · intro h x
    refine or_iff_not_imp_left.mpr fun hg => ?_
    apply (offdiag_zero_iff hu _).mp
    intro K hK
    have he := h x K hK
    rw [hh,join,axial_mixed hu hK] at he
    suffices hx : gY * (inFrame u K 0 1 * diracInner (P x) (axial (D x))).re = 0 from
      (mul_eq_zero.mp hx).resolve_left hg
    linear_combination he / 2
  · intro h x K hK
    rw [hh,join,axial_mixed hu hK]
    rcases h x with h₁ | h₂
    · simp [h₁]
    · rw [h₂,mul_zero,Complex.zero_re]
      ring

theorem radial_derivative_iff (hu : normSq u = 1) {z : ℝ → Radial n} {Y : Space n} {t : ℝ} :
    HasDerivAt (fun a => radialIn u (z a)) Y t ↔
      HasDerivAt z (radialOut u Y) t ∧ Y = radialIn u (radialOut u Y) := by
  constructor
  · intro h
    have hd := (radialOut u).hasFDerivAt.comp_hasDerivAt t h
    have hz : HasDerivAt z (radialOut u Y) t := by
      change HasDerivAt (fun a => radialOut u (radialIn u (z a))) (radialOut u Y) t at hd
      simp only [radial_inverse hu] at hd
      exact hd
    exact ⟨hz,h.unique ((radialIn u).hasFDerivAt.comp_hasDerivAt t hz)⟩
  · rintro ⟨h,hh⟩
    exact ((radialIn u).hasFDerivAt.comp_hasDerivAt t h).congr_deriv hh.symm

variable [∀ a, NeZero (n a)] {c : Couplings} {q : ℝ} {z : ℝ → Radial n}

theorem laplace_radial_test (hu : normSq u = 1) (q : ℝ) (A : LinkArray n)
    (φ : Sites n → ℝ) (x : Sites n) (K : Color) :
    trPair (adjointLaplacian (embed u q A) (paintSite u φ) x) K.val =
      latticeLap φ x * axis u K.val := by
  rw [trPair_laplacian,latticeLap,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hd (y : Sites n) (L : Mat2) :
      trPair (covariantDiff (embed u q A) (paintSite u φ) a y) L =
        (φ (after a y) - φ y) * trPair L (fromSeed u).val := by
    rw [covariantDiff,radial_transport hu,paintSite,Submodule.coe_smul,
      trPair_sub_left,trPair_smul_left,trPair_smul_left,trPair_comm L,sub_mul]
  have he (y : Sites n) : trPair (embed u q A a y * K.val * (embed u q A a y)ᴴ)
      (fromSeed u).val = axis u K.val := by
    have hh := trPair_conjugate (adjoint_unitary (embed_stabilizes hu q A a y).1)
      K.val (blochHiggs u)
    rw [(embed_stabilizes hu q A a y).2] at hh
    exact hh
  rw [hd,hd,after_before,he]
  exact (sub_mul (φ (after a x) - φ x) (φ x - φ (before a x)) (axis u K.val)).symm

theorem radial_acceleration_test (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (Ψ : DoubletField n) (A : LinkArray n) (φ : Sites n → ℝ) (x : Sites n) (K : Color) :
    trPair ((momentumRate c q (radialConfig u Ψ A φ)).2 x).val K.val =
      (latticeLap φ x - 4*c.lam*(φ x ^ 2 - c.v ^ 2)*φ x) * axis u K.val -
        c.gY * axialSource K.val (Ψ x) := by
  rw [higgs_formula,higgsRHS]
  simp only [bundled,radialConfig,links_paint hu,laplace_radial_test hu]
  have ha : trPair (fromSeed u).val K.val = axis u K.val := trPair_comm _ _
  simp only [paintSite,Submodule.coe_smul,trPair_smul,trPair_smul_left,seed_length hu,
    ha,yukawaSource,axialSource]
  ring

theorem radial_acceleration_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (Ψ : DoubletField n) (A : LinkArray n) (φ : Sites n → ℝ) :
    (momentumRate c q (radialConfig u Ψ A φ)).2 =
      paintSite u (scalarAcceleration c u Ψ φ) ↔ SourceAlong u c.gY Ψ := by
  have hp (x : Sites n) (K : Color) :
      trPair (paintSite u (scalarAcceleration c u Ψ φ) x).val K.val =
        scalarAcceleration c u Ψ φ x * axis u K.val := by
    rw [paintSite,Submodule.coe_smul,trPair_smul_left,trPair_comm]
    rfl
  constructor
  · intro h x K hK
    have hh := radial_acceleration_test hu c q Ψ A φ x (⟨K,hK⟩ : Color)
    rw [h,hp,scalarAcceleration] at hh
    dsimp only at hh
    linear_combination hh
  · intro h
    funext x
    apply color_ext
    intro K
    rw [radial_acceleration_test hu,hp,scalarAcceleration,h x _ K.property]
    ring

theorem radial_tangent_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ) (s : Radial n) :
    vector c q (radialIn u s) = radialIn u (radialVector c u q s) ↔
      (q = 0 ∨ RegularAligned u c.r q s.1.1 s.1.2.1) ∧ SourceAlong u c.gY s.1.1 := by
  let w := radialConfig u s.1.1 s.1.2.1 s.2.1
  have he : (momentumRate c q w).1 = -paint u (maxwellRate u c.r q s.1.1 s.1.2.1) ↔
      q = 0 ∨ RegularAligned u c.r q s.1.1 s.1.2.1 := by
    rw [← neg_eq_iff_eq_neg]
    change electricRate c q (radialConfig u _ _ _) = _ ↔ _
    rw [electric_radial hu,electric_axis_iff hu,pulled_iff_regular hu]
  rw [radialVector_formula hu]
  change (((-paint u s.1.2.2,paintSite u s.2.2),spinRate c q w),momentumRate c q w) =
    (((paint u (-s.1.2.2),paintSite u s.2.2),spinRate c q w),
      (-paint u (maxwellRate u c.r q s.1.1 s.1.2.1),
        paintSite u (scalarAcceleration c u s.1.1 s.2.1))) ↔ _
  rw [paint_neg]
  simp only [Prod.ext_iff, true_and, he]
  exact and_congr Iff.rfl (radial_acceleration_iff hu _ _ _ _ _)

/-- Bezwarunkowa równoważność, z kryterium w obu kierunkach. -/
theorem dynamics_radial_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (z : ℝ → Radial n) :
    Dynamics c q (fun t => radialLift u (z t)) ↔ RadialMotion c u q z ∧
      (∀ t, q = 0 ∨ RegularAligned u c.r q (z t).1.1 (z t).1.2.1) ∧
      ∀ t, SourceAlong u c.gY (z t).1.1 := by
  change (∀ t, HasDerivAt (fun a => radialIn u (z a)) (vector c q (radialIn u (z t))) t) ↔ _
  rw [radialMotion_iff hu]
  have hv (s : Radial n) : radialOut u (vector c q (radialIn u s)) = radialVector c u q s := rfl
  simp only [radial_derivative_iff hu, hv, radial_tangent_iff hu,forall_and]

theorem RadialMotion.orbit_iff (hd : RadialMotion c u q z) (hu : normSq u = 1) :
    orbit c q (radialLift u (z 0)) = (fun t => radialLift u (z t)) ↔
      (∀ t, q = 0 ∨ RegularAligned u c.r q (z t).1.1 (z t).1.2.1) ∧
      ∀ t, SourceAlong u c.gY (z t).1.1 := by
  constructor
  · intro he
    have h := (orbit_spec c q (radialLift u (z 0))).2
    rw [he] at h
    exact ((dynamics_radial_iff hu c q z).mp h).2
  · intro h
    exact (((dynamics_radial_iff hu c q z).mpr ⟨hd,h⟩).eq_orbit rfl).symm

end SeedCore.V5.LieA
