import SeedCore.V5.Unification.GrowthUCoercive
import SeedCore.V5.Unification.GrowthUVacuum

/-!
Sharp description of the unbounded directions on energy levels.
The real potential has a bounded representative modulo the kernel
of the lattice curl. This splitting is only a norm estimate. A flat
shift can change spinor transport, so it need not be a gauge symmetry.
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
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.GrowthU

open Metric

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem quartic_norm (c : Couplings) (Φ : Scalar n) :
    c.lam * ‖Φ‖ ^ 4 ≤ 8 * quartic c Φ + 8 * c.lam * c.v ^ 4 := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image (Finset.univ : Finset (Sites n)) (fun y => ‖Φ y‖)
    Finset.univ_nonempty
  have he : ‖Φ‖ = ‖Φ x‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun y => hx y (Finset.mem_univ _))
      (norm_le_pi_norm _ _)
  have hl : c.lam * (trPair (Φ x).val (Φ x).val - c.v ^ 2)^2 ≤ quartic c Φ := by
    unfold quartic
    exact Finset.single_le_sum (fun y _ => mul_nonneg c.lam_nonneg (sq_nonneg _)) (Finset.mem_univ x)
  rw [trPair_color] at hl
  rw [he]
  linarith only [hl,mul_nonneg c.lam_nonneg (sq_nonneg (‖Φ x‖ ^ 2 - 4*c.v^2))]

/-- Retain the natural fourth power in the confining term. -/
theorem quartic_coercive (d : Model ι) (hl : 0 < d.c.lam) (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : World n ι, valid s → particles d s ≤ N →
      ‖s.2‖^2 + 2 * ‖flux s.1.2.1‖^2 + d.c.lam/2 * ‖s.1.1.2‖^4 +
        4 * |d.weight * ∑ i, matterTerm d s.1 i| ≤ 8 * energy d s + C := by
  obtain ⟨C,hC,h⟩ := coercive (n := n) d hl N
  refine ⟨2*C + 4*d.c.lam*d.c.v^4,by positivity,?_⟩
  intro s hv hp
  linarith only [h s hv hp,positive_control d s hv,quartic_norm d.c s.1.1.2,
    mul_nonneg hl.le (sq_nonneg ‖s.1.1.2‖)]

def curlMap (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] :
    LinkArray n →ₗ[ℝ] (Fin 3 → LinkArray n) where
  toFun := flux
  map_add' A B := by
    funext a b x
    simp only [SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux,Pi.add_apply]
    ring
  map_smul' t A := by
    funext a b x
    simp only [SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul]
    ring

/-- One fixed continuous linear projection onto a complement of the
flat directions. Its norm estimate depends only on the grid. -/
theorem curl_projection (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] :
    ∃ P : LinkArray n →L[ℝ] LinkArray n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ A, flux (A - P A) = 0 ∧ ‖P A‖ ≤ C * ‖flux A‖ ∧ P (P A) = P A := by
  let F := curlMap n
  have hs : Function.Surjective F.rangeRestrict := by
    rintro ⟨_,A,rfl⟩
    exact ⟨A,rfl⟩
  obtain ⟨G,hG⟩ := LinearMap.exists_rightInverse_of_surjective F.rangeRestrict
    (LinearMap.range_eq_top.mpr hs)
  have hi (A : LinkArray n) : F.rangeRestrict (G (F.rangeRestrict A)) = F.rangeRestrict A :=
    DFunLike.congr_fun hG _
  let T := G.toContinuousLinearMap
  obtain ⟨C,hC,hT⟩ := T.bound
  refine ⟨T.comp F.rangeRestrict.toContinuousLinearMap,C,hC.le,fun A => ⟨?_,?_,?_⟩⟩
  · change F (A - G (F.rangeRestrict A)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val (hi A)).symm
  · exact hT (F.rangeRestrict A)
  · exact congrArg G (hi A)

/-- A pure displacement in A, regarded as a vector in phase space. -/
def connectionVector (A : LinkArray n) : World n ι := ((0,A,0),0)

theorem remove_flat_bound (s : World n ι) (d : Model ι) {R : ℝ} (h : FieldBounds d s R)
    (B : LinkArray n) :
    ‖s - connectionVector (s.1.2.1 - B)‖ ≤ max 2 (max R ‖B‖) := by
  have he : s - connectionVector (s.1.2.1 - B) = ((s.1.1,B,s.1.2.2),s.2) := by
    change ((s.1.1 - 0,s.1.2.1 - (s.1.2.1 - B),s.1.2.2 - 0),s.2 - 0) = _
    rw [sub_zero,sub_sub_cancel,sub_zero,sub_zero]
  rw [he,Prod.norm_def,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  have hr : R ≤ max 2 (max R ‖B‖) := (le_max_left _ _).trans (le_max_right _ _)
  have hb : ‖B‖ ≤ max 2 (max R ‖B‖) := (le_max_right _ _).trans (le_max_right _ _)
  exact max_le (max_le (max_le (h.links.trans (le_max_left _ _)) (h.higgs.trans hr))
    (max_le hb (h.spinors.trans hr))) (h.momenta.trans hr)

theorem bounded_mod_flat (d : Model ι) (hl : 0 < d.c.lam) (N H : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s : World n ι, valid s → particles d s ≤ N → energy d s ≤ H →
      ∃ A : LinkArray n, flux A = 0 ∧ ‖s - connectionVector A‖ ≤ R := by
  obtain ⟨P,C,hC,hP⟩ := curl_projection n
  obtain ⟨R,hR,h⟩ := bounded_sublevel (n := n) d hl N H
  refine ⟨max 2 (max R (C*R)),by positivity,?_⟩
  intro s hv hp he
  have hb := h s hv hp he
  obtain ⟨hf,hn,_⟩ := hP s.1.2.1
  refine ⟨s.1.2.1 - P s.1.2.1,hf,(remove_flat_bound s d hb (P s.1.2.1)).trans ?_⟩
  exact max_le_max le_rfl (max_le_max le_rfl (hn.trans (mul_le_mul_of_nonneg_left hb.fluxes hC)))

def flatVacuum (A : LinkArray n) : World n ι := ((((fun _ _ => 1),0),A,0),0)

theorem flat_vacuum_level (d : Model ι) (A : LinkArray n) (hA : flux A = 0) :
    valid (flatVacuum (ι := ι) A) ∧ Law d (flatVacuum A) ∧ particles d (flatVacuum A) = 0 ∧
    energy d (flatVacuum A) = energy d (flatVacuum (n := n) 0) := by
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro a x
    simp [flatVacuum,IsSU2Mat]
  · intro x
    simp [gaussSU,flatVacuum,covDivE,bracket,vacuum_charge]
  · intro x
    simp [gaussR,flatVacuum,divergence,diff,empty_density]
  · simp [particles,flatVacuum,number,empty_density]
  · simp only [energy,flatVacuum,empty_potential,emEnergy,hA,flux_zero,Pi.zero_apply]

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- At λ > 0 a linear observable is bounded on every joint level
with both Gauss laws exactly when it kills every pure flat displacement. -/
theorem linear_levels_iff (d : Model ι) (hl : 0 < d.c.lam) (L : World n ι →L[ℝ] W) :
    (∀ N H : ℝ, ∃ R : ℝ, ∀ s : World n ι, valid s → Law d s →
      particles d s = N → energy d s = H → ‖L s‖ ≤ R) ↔
      ∀ A : LinkArray n, flux A = 0 → L (connectionVector A) = 0 := by
  constructor
  · intro h A hA
    obtain ⟨R,hR⟩ := h 0 (energy d (flatVacuum (n := n) 0))
    have hb (B : LinkArray n) (hB : flux B = 0) : ‖L (flatVacuum B)‖ ≤ R := by
      obtain ⟨hv,hg,hp,he⟩ := flat_vacuum_level d B hB
      exact hR _ hv hg hp he
    by_contra hn
    let V := L (connectionVector A)
    let t := (2*R+1) / ‖V‖
    have ht : t * ‖V‖ = 2*R+1 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)
    have hF : flux (t • A) = 0 := by
      change curlMap n (t • A) = 0
      rw [map_smul,show curlMap n A = 0 from hA,smul_zero]
    have he : flatVacuum (ι := ι) (t • A) - flatVacuum 0 = t • connectionVector A := by
      simp [flatVacuum,connectionVector]
    have h1 := (norm_sub_le (L (flatVacuum (t • A))) (L (flatVacuum 0))).trans
      (add_le_add (hb _ hF) (hb _ (by funext a b x; exact flux_zero a b x)))
    rw [← map_sub,he,map_smul,norm_smul,Real.norm_eq_abs] at h1
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg V)
    change |t| * ‖V‖ ≤ R + R at h1
    linarith only [ht,h2,h1]
  · intro h N H
    obtain ⟨R,_,hb⟩ := bounded_mod_flat (n := n) d hl N H
    obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : World n ι) R).exists_bound_of_continuousOn
      L.continuous.continuousOn
    refine ⟨D,?_⟩
    intro s hv _ hp he
    obtain ⟨A,hA,hR⟩ := hb s hv hp.le he.le
    have hh : L (s - connectionVector A) = L s := by rw [map_sub,h A hA,sub_zero]
    rw [← hh]
    exact hD _ (mem_closedBall_zero_iff.mpr hR)

end SeedCore.V5.GrowthU
