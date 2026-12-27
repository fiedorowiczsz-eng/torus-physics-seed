import SeedCore.V5.Unification.GrowthUVacuum

/-!
A spatially constant electric field is a harmonic mode of the periodic
grid. In the zero-spinor sector its connection can drift at constant
velocity even with both Gauss laws and any positive quartic coupling.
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

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Embed the bosons, put every spinor to zero, and add two spatial constants. -/
def vacuumLift (s : Phase n) (a e : ℝ) : World n ι :=
  (((s.1.1,s.1.2.1),(fun _ _ => a),0),s.2,fun _ _ => e)

omit [Fintype ι] [∀ a, NeZero (n a)] in
theorem lift_valid {s : Phase n} (h : Physical s) (a e : ℝ) :
    valid (vacuumLift (ι := ι) s a e) := h

omit [∀ a, NeZero (n a)] in
theorem lift_particles (d : Model ι) (s : Phase n) (a e : ℝ) :
    particles d (vacuumLift s a e) = 0 := by
  simp [particles,vacuumLift,number,empty_density]

theorem lift_law (d : Model ι) {s : Phase n} (h : GaussLaw s) (h0 : s.1.2.2 = 0)
    (a e : ℝ) : Law d (vacuumLift s a e) := by
  constructor
  · intro x
    have hh := h x
    simp [gauss,h0,vacuum_charge] at hh
    simpa [gaussSU,vacuumLift,vacuum_charge] using hh
  · intro x
    simp [gaussR,vacuumLift,divergence,diff,empty_density]

theorem constant_flux (a : ℝ) : flux (n := n) (fun _ _ => a) = 0 := by
  funext i j x
  simp [SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux]

theorem lift_energy (d : Model ι) (s : Phase n) (a b e : ℝ) :
    energy d (vacuumLift s a e) = energy d (vacuumLift s b e) := by
  simp only [energy,vacuumLift,empty_potential,emEnergy,constant_flux]

/-- Every solution of the empty 36A sector extends by this harmonic mode. -/
theorem lift_motion (d : Model ι) {z : ℝ → Phase n} (hz : Evolves d.c z)
    (h0 : ∀ t, (z t).1.2.2 = 0) (a e : ℝ) :
    Motion d (fun t => vacuumLift (z t) (a - t*e) e) := by
  intro t
  let A : LinkArray n := fun _ _ => a - t*e
  have hm : magnetic A = 0 := by
    funext j x
    simp [magnetic,coDiv,A,constant_flux,diff]
  have hw : ((z t).1.1,(z t).1.2.1,(0 : DoubletField n)) = (z t).1 := by
    rw [← h0 t]
  have hf : forceU d (((z t).1.1,(z t).1.2.1),A,0) = force d.c (z t).1 := by
    rw [empty_force,hw]
  have hsp : speed d (vacuumLift (z t) (a - t*e) e) =
      ((((fieldsSpeed d.c (z t).1 (z t).2).1,(z t).2.2),(fun _ _ => -e),0),
        force d.c (z t).1,0) := by
    simp only [speed,vacuumLift,empty_spin,smul_zero,empty_current,sub_zero]
    rw [hf,hm]
    rfl
  have ha : HasDerivAt (fun r : ℝ => (fun _ _ => a - r*e : LinkArray n))
      (fun _ _ => -e) t := by
    refine hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mpr fun _ => ?_
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const e).const_sub a
  obtain ⟨hy,hp⟩ := (derivative_prod_iff _ _ _).mp (hz t)
  obtain ⟨hu,hg⟩ := (derivative_prod_iff _ _ _).mp hy
  have hΦ := ((derivative_prod_iff _ _ _).mp hg).1
  change HasDerivAt _ (speed d (vacuumLift (z t) (a - t*e) e)) t
  rw [hsp]
  exact ((hu.prodMk hΦ).prodMk (ha.prodMk (hasDerivAt_const _ _))).prodMk
    (hp.prodMk (hasDerivAt_const _ _))

/-- The sign E = -1 follows the convention A' = -E. -/
def drift (n : Fin 3 → ℕ) (ι : Type) (t : ℝ) : World n ι :=
  vacuumLift (Homogeneous.state n 0 0 0) t (-1)

theorem drift_motion (d : Model ι) : Motion d (drift n ι) := by
  have hz : Evolves d.c (fun _ : ℝ => Homogeneous.state n 0 0 0) := by
    refine Homogeneous.evolve d.c 0 (q := fun _ => 0) (p := fun _ => 0)
      (fun t => hasDerivAt_const t _) ?_
    intro t
    simp only [Homogeneous.acceleration, mul_zero, neg_zero]
    exact hasDerivAt_const _ _
  unfold drift
  simpa only [zero_sub,mul_neg_one,neg_neg] using lift_motion d hz (fun _ => rfl) 0 (-1)

omit [Fintype ι] in
theorem drift_size (t : ℝ) : ‖(drift n ι t).1.2.1‖ = |t| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun _ =>
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun _ => (Real.norm_eq_abs t).le) ?_
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm ((drift n ι t).1.2.1 0) (0 : Sites n)).trans (norm_le_pi_norm _ _)

theorem drift_invariants (d : Model ι) (t : ℝ) :
    valid (drift n ι t) ∧ Law d (drift n ι t) ∧ particles d (drift n ι t) = 0 ∧
    energy d (drift n ι t) = energy d (drift n ι 0) ∧ flux (drift n ι t).1.2.1 = 0 :=
  ⟨lift_valid (Homogeneous.physical n 0 0 0) t (-1),
    lift_law d (Homogeneous.law 0 0 0) rfl t (-1),
    lift_particles d (Homogeneous.state n 0 0 0) t (-1),
    lift_energy d (Homogeneous.state n 0 0 0) t 0 (-1),constant_flux t⟩

/-- A single complete, Gauss-constrained solution escapes every bound on A,
at a constant energy and zero particle number. -/
theorem connection_escape (d : Model ι) :
    ∃ z : ℝ → World n ι, Motion d z ∧
      (∀ t, valid (z t) ∧ Law d (z t) ∧ particles d (z t) = 0 ∧
        energy d (z t) = energy d (z 0) ∧ flux (z t).1.2.1 = 0) ∧
      (∀ t, ‖(z t).1.2.1‖ = |t|) ∧ ∀ R : ℝ, ∃ t, R < ‖z t‖ := by
  refine ⟨drift n ι,drift_motion d,drift_invariants d,drift_size,?_⟩
  intro R
  let t := R+1
  have ht : R < ‖(drift n ι t).1.2.1‖ := by
    rw [drift_size]
    exact (lt_add_one R).trans_le (le_abs_self t)
  exact ⟨t,ht.trans_le ((norm_fst_le _).trans ((norm_snd_le _).trans (norm_fst_le _)))⟩

theorem no_bounded_full_level (d : Model ι) :
    ¬ ∀ N H : ℝ, ∃ R : ℝ, ∀ s : World n ι, valid s → Law d s →
      particles d s = N → energy d s = H → ‖s‖ ≤ R := by
  intro h
  obtain ⟨z,_,hz,_,hu⟩ := connection_escape (n := n) d
  obtain ⟨R,hR⟩ := h 0 (energy d (z 0))
  obtain ⟨t,ht⟩ := hu R
  obtain ⟨hv,hl,hp,he,_⟩ := hz t
  exact ht.not_ge (hR _ hv hl hp he)

end SeedCore.V5.GrowthU
