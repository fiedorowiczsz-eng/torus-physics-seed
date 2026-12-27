import SeedCore.V5.YangMills.B1Charged

/-! Any chosen magnetic energy transforms as the square of the field scale.
This result needs neither C¹,¹ regularity nor gauge invariance. -/
set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1General

variable {n : Fin 3 → ℕ}


open B1Restrict (CanonicalFor MRate LeftPath edgePair sitePair fullEnergyWith changeHiggs)
open B1Bridge
variable {a q : ℝ} {W : Links n → ℝ}
variable [∀ b, NeZero (n b)] {c : Couplings} {z : ℝ → Phase n}

def rescale (a : ℝ) (W : Links n → ℝ) := fun U => a^2 * W U

theorem unit_full (ha : a ≠ 0) (W : Links n → ℝ) (c : Couplings) (U F : Links n)
    (Φ P : Sites n → Mat2) (Ψ : DoubletField n) :
    fullEnergyWith (rescale a W) (c.lam/a^2) (a*c.v) c.m c.r (c.gY/a)
        U (a • F) (a • Φ) (a • P) (a • Ψ) =
      a^2 * fullEnergyWith W c.lam c.v c.m c.r c.gY U F Φ P Ψ := by
  simp only [fullEnergyWith,rescale,B1Restrict.higgsMatter,
    unit_kinetic,unit_higgs ha,unit_gradient,unit_jr ha,mul_add]

omit [∀ b, NeZero (n b)] in
theorem rescale_inv (ha : a ≠ 0) (W : Links n → ℝ) : rescale a⁻¹ (rescale a W) = W := by
  funext U
  rw [rescale,rescale,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 ha)]

def motion (c : Couplings) (W : Links n → ℝ) (q : ℝ) (z : ℝ → Phase n) : Prop :=
  CanonicalFor W c.lam c.v c.m c.r c.gY q
    (fun t => (z t).1.1) (fun t => unpack (z t).2.1)
    (fun t => asMatrices (z t).1.2.1) (fun t => asMatrices (z t).2.2)
    (fun t => (z t).1.2.2)

abbrev H (c : Couplings) (W : Links n → ℝ) := fullEnergyWith W c.lam c.v c.m c.r c.gY

theorem scale_force (ha : a ≠ 0) (h : motion c W q z) (t : ℝ) (K : Links n)
    (hK : B1Restrict.AlgLinks K) (γ : ℝ → Links n) (hγ : LeftPath (z t).1.1 K γ) :
    ∃ d : ℝ, HasDerivAt (fun s => H (units a c) (rescale a W) (γ s)
        (a • unpack (z t).2.1) (a • asMatrices (z t).1.2.1)
        (a • asMatrices (z t).2.2) (a • (z t).1.2.2)) d 0 ∧
      HasDerivAt (fun s => edgePair K (a • unpack (z s).2.1)) (q/a*d) t := by
  obtain ⟨d,hd,hf⟩ := h.force t K hK γ hγ
  refine ⟨a^2*d,?_,?_⟩
  · simp only [H,units,unit_full ha]
    exact hd.const_mul _
  · simp only [edge_scale]
    exact (hf.const_mul a).congr_deriv (by field_simp)

theorem scale_source (ha : a ≠ 0) (h : motion c W q z) (t : ℝ) (D : Sites n → Mat2)
    (hD : B1Restrict.AlgSites D) :
    ∃ d : ℝ, HasDerivAt (fun s => H (units a c) (rescale a W) (z t).1.1
        (a • unpack (z t).2.1) (changeHiggs (a • asMatrices (z t).1.2.1) D s)
        (a • asMatrices (z t).2.2) (a • (z t).1.2.2)) d 0 ∧
      HasDerivAt (fun s => sitePair D (a • asMatrices (z s).2.2)) (-d) t := by
  let L := a⁻¹ • D
  have hL : B1Restrict.AlgSites L := fun x => colorSpace.smul_mem a⁻¹ (hD x)
  obtain ⟨d,hd,hf⟩ := h.source t L hL
  have he : D = a • L := (smul_inv_smul₀ ha D).symm
  rw [he]
  refine ⟨a^2*d,?_,?_⟩
  · simp only [change_scale,H,units,unit_full ha]
    exact hd.const_mul _
  · simp only [site_scale_left,site_scale,← mul_assoc,← sq]
    exact (hf.const_mul (a^2)).congr_deriv (by ring)

theorem scale_spin (ha : a ≠ 0) (h : motion c W q z) (t : ℝ) :
    ∃ w, HasDerivAt (fun u => a • (z u).1.2.2) w t ∧
      B1Restrict.spinHamilton (H (units a c) (rescale a W) (z t).1.1
        (a • unpack (z t).2.1) (a • asMatrices (z t).1.2.1)
        (a • asMatrices (z t).2.2)) (a • (z t).1.2.2) w := by
  obtain ⟨w,hw,hh⟩ := h.spin t
  have he := (B1Restrict.full_spin_iff _ _ _ _ _ _ _ _ _ _ (h.scalar t) _ _).mp hh
  have hΦ : B1Restrict.AlgSites (a • asMatrices (z t).1.2.1) :=
    scalar_alg (a • (z t).1.2.1)
  refine ⟨a • w,hw.const_smul a,(B1Restrict.full_spin_iff _ _ _ _ _ _ _ _ _ _ hΦ _ _).mpr ?_⟩
  change a • w = (-Complex.I) • jrDiracH c.m c.r (c.gY/a) (z t).1.1
    (a • asMatrices (z t).1.2.1) (a • (z t).1.2.2)
  rw [scale_JR ha,he,smul_comm a (-Complex.I)]

set_option maxHeartbeats 1000000 in
theorem scale_motion (ha : a ≠ 0) (h : motion c W q z) :
    motion (units a c) (rescale a W) (q/a) (fun t => dilate a (z t)) := by
  refine ⟨h.group,fun _ => unpack_alg _,fun _ => scalar_alg _,fun _ => scalar_alg _,
    ?_,?_,?_,?_,?_⟩
  · intro t b x
    change MRate _ ((((-(q/a) : ℝ) : ℂ) * Complex.I) •
      ((a • unpack (z t).2.1 b x) * (z t).1.1 b x)) t
    rw [transport_scaled ha]
    exact h.linkVelocity t b x
  · exact fun t x => rate_scale a (h.higgsVelocity t x)
  · simp only [dilate,Prod.smul_fst,Prod.smul_snd,unpack_scale,scalar_scale]
    exact scale_spin ha h
  · simp only [dilate,Prod.smul_fst,Prod.smul_snd,unpack_scale,scalar_scale]
    exact scale_force ha h
  · simp only [dilate,Prod.smul_fst,Prod.smul_snd,unpack_scale,scalar_scale]
    exact scale_source ha h

theorem scale_iff (ha : a ≠ 0) :
    motion c W q z ↔ motion (units a c) (rescale a W) (q/a) (fun t => dilate a (z t)) := by
  refine ⟨scale_motion ha, fun h => ?_⟩
  have he := scale_motion (inv_ne_zero ha) h
  simpa only [rescale_inv ha,units_inv ha,dilate_inv ha,div_inv_eq_mul,div_mul_cancel₀ _ ha] using he

end SeedCore.V5.B1General
