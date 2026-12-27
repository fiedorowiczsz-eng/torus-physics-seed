import SeedCore.V5.Unification.GrowthUAcceleration

/-!
The accelerated orbit has both Gauss laws and strictly positive matter
population. Its total energy is zero. The kinetic contribution and the
signed Yukawa contribution have equal magnitude and opposite signs.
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

namespace Acceleration

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

omit [∀ a, NeZero (n a)] in
theorem state_valid (b : Mode) (c : ℂ) (q p : ℝ) : valid (state n b c q p) := by
  intro a x
  simp [state,withPair,IsSU2Mat]

theorem state_law (b : Mode) {c : ℂ} (h : star c * c = 1) (q p : ℝ) :
    Law (pairModel b) (state n b c q p) := by
  have hc := congrArg Subtype.val (pair_charge b)
  rw [Submodule.coe_add,Submodule.coe_zero] at hc
  have he : (q • axis).val * (p • axis).val = (p • axis).val * (q • axis).val := by
    rw [Submodule.coe_smul,Submodule.coe_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_smul,smul_comm q]
  constructor
  · intro x
    simp only [gaussSU,state,withPair,bracket,he]
    simp [covDivE,rotated_charge h,Fin.sum_univ_two,hc]
  · intro x
    have hd (i : Fin 2) := rotated_density b i h
    norm_num [gaussR,state,withPair,divergence,diff,hd,Fin.sum_univ_two,pairModel]

omit [∀ a, NeZero (n a)] in
theorem state_particles (b : Mode) {c : ℂ} (h : star c * c = 1) (q p : ℝ) :
    particles (pairModel b) (state n b c q p) = 8 * (Fintype.card (Sites n) : ℝ) := by
  have hd (i : Fin 2) := rotated_density b i h
  rw [particles,Fin.sum_univ_two]
  simp only [state,withPair,number,hd,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show (pairModel b).weight = 2 from rfl]
  ring

omit [∀ a, NeZero (n a)] in
theorem state_kinetic (p : ℝ) :
    kinetic (n := n) (0,fun _ => p • axis) = p^2 / 2 * (Fintype.card (Sites n) : ℝ) := by
  have hz : trPair 0 0 = 0 := by simp [trPair]
  simp only [kinetic,metric_apply,momentumForm,Pi.zero_apply,Submodule.coe_zero,hz,
    Finset.sum_const_zero,zero_add,Submodule.coe_smul,trPair_smul_left,trPair_smul,
    axis_unit,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem state_energy (b : Mode) {c : ℂ} (h : star c * c = 1) (q p : ℝ) :
    energy (pairModel b) (state n b c q p) =
      (p^2/2 - 24*q) * (Fintype.card (Sites n) : ℝ) := by
  have hw : wilsonActionMat (1 : Mat2) = 0 :=
    (wilsonActionMat_eq_zero_iff (isUnitaryMat_one 2)).mpr rfl
  have h0 : bosonic (pairModel b).c ((fun _ _ => 1),(fun _ => q • axis),(0 : DoubletField n)) =
      0 := by
    simp [bosonic,wilson,wilsonPlaquetteAction,plaquette,hw,spatial,covariantDiff,trPair,
      quartic,pairModel]
  have h1 : emEnergy (0 : LinkArray n) 0 = 0 := by simp [emEnergy,flux_zero]
  rw [energy,state,state_kinetic,charged_potential b h,empty_potential,h0]
  simp only [withPair,h1,projection,Submodule.coe_smul,trPair_smul,axis_unit,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  ring

theorem orbit_invariants (b : Mode) (t : ℝ) :
    valid (orbit n b t) ∧ Law (pairModel b) (orbit n b t) ∧
    energy (pairModel b) (orbit n b t) = 0 ∧
    particles (pairModel b) (orbit n b t) = 8 * (Fintype.card (Sites n) : ℝ) ∧
    0 < particles (pairModel b) (orbit n b t) := by
  unfold orbit
  have h := rot_star_mul_self (12*t^3)
  refine ⟨state_valid _ _ _ _,state_law b h _ _,?_,state_particles b h _ _,?_⟩
  · rw [state_energy b h]
    ring
  · rw [state_particles b h]
    have hs : 0 < (Fintype.card (Sites n) : ℝ) := by exact_mod_cast Fintype.card_pos
    positivity

private theorem constant_norm (K : Color) : ‖(fun _ : Sites n => K)‖ = ‖K‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl)
    (norm_le_pi_norm (fun _ : Sites n => K) 0)

theorem orbit_size (b : Mode) (t : ℝ) :
    ‖(orbit n b t).1.1.2‖ = 12*t^2*‖axis‖ ∧
    ‖(orbit n b t).2‖ = 24 * |t| * ‖axis‖ := by
  constructor
  · change ‖(fun _ : Sites n => (12*t^2) • axis)‖ = _
    rw [constant_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  · change ‖(((0 : Electric n),fun _ => (24*t) • axis),(0 : LinkArray n))‖ = _
    rw [Prod.norm_def,Prod.norm_def,norm_zero,norm_zero,max_eq_right (norm_nonneg _),
      max_eq_left (norm_nonneg _),constant_norm,norm_smul,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 24)]

/-- No affine bound on the Higgs norm, and no constant bound on the
momentum, even along this one fixed orbit for either mode. -/
theorem beyond_linear (b : Mode) (C D : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ C + D*t < ‖(orbit n b t).1.1.2‖ ∧ D < ‖(orbit n b t).2‖ := by
  let t := |C| + |D| + 1
  have h1 : 1 ≤ t := le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have ht : 0 < t := zero_lt_one.trans_le h1
  have hc : C < t := by unfold t; linarith [le_abs_self C,abs_nonneg D]
  have hd : D < t := by unfold t; linarith [le_abs_self D,abs_nonneg C]
  have ha : 1 ≤ ‖axis‖ := by
    have hu := axis_unit
    rw [trPair_color] at hu
    nlinarith [norm_nonneg axis]
  refine ⟨t,ht.le,?_⟩
  rw [(orbit_size b t).1,(orbit_size b t).2,abs_of_pos ht]
  constructor
  · have hh := le_mul_of_one_le_right (by positivity : 0 ≤ 12*t^2) ha
    nlinarith only [hh,hc,ht,mul_lt_mul_of_pos_right hd ht,mul_le_mul_of_nonneg_right h1 ht.le]
  · linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 24*t) ha]

end Acceleration
end SeedCore.V5.GrowthU
