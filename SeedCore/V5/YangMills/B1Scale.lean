import SeedCore.V5.YangMills.B1Units
import SeedCore.V5.YangMills.B1Comparison

/-!
Covariance of the full variational system under a change of units.
The variation of the links has no scale. The scalar test is pulled
back with the inverse scale. This is the reason for the different
powers in the two momentum equations.
-/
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

namespace SeedCore.V5.B1Bridge

variable {n : Fin 3 → ℕ}


open B1Restrict (Canonical MRate LeftPath edgePair sitePair fullEnergy changeHiggs)

variable {a q : ℝ}

theorem scalar_scale (a : ℝ) (P : Scalar n) : asMatrices (a • P) = a • asMatrices P := rfl
theorem unpack_scale (a : ℝ) (E : Electric n) : unpack (a • E) = a • unpack E := rfl

theorem change_scale (a : ℝ) (Φ D : Sites n → Mat2) (t : ℝ) :
    changeHiggs (a • Φ) (a • D) t = a • changeHiggs Φ D t := by
  funext x
  simp only [changeHiggs,Pi.smul_apply,smul_add,smul_comm a (t:ℂ)]

theorem rate_scale {f : ℝ → Mat2} {V : Mat2} {t : ℝ} (a : ℝ) (h : MRate f V t) :
    MRate (fun s => a • f s) (a • V) t :=
  fun i j => (h i j).const_smul a

theorem transport_scaled (ha : a ≠ 0) (q : ℝ) (M U : Mat2) :
    (((-(q/a) : ℝ) : ℂ) * Complex.I) • ((a • M) * U) =
      (((-q : ℝ) : ℂ) * Complex.I) • (M * U) := by
  rw [← Complex.coe_smul,Matrix.smul_mul,← mul_smul,mul_right_comm,← Complex.ofReal_mul,
    neg_mul,div_mul_cancel₀ _ ha]

variable [∀ b, NeZero (n b)] {c : Couplings} {z : ℝ → Phase n}

def motion (c : Couplings) (q : ℝ) (z : ℝ → Phase n) : Prop :=
  Canonical c.lam c.v c.m c.r c.gY q
    (fun t => (z t).1.1) (fun t => unpack (z t).2.1)
    (fun t => asMatrices (z t).1.2.1) (fun t => asMatrices (z t).2.2)
    (fun t => (z t).1.2.2)

abbrev H (c : Couplings) (q : ℝ) := fullEnergy (n := n) c.lam c.v c.m c.r c.gY q

theorem scale_force (ha : a ≠ 0) (h : motion c q z) (t : ℝ) (K : Links n)
    (hK : B1Restrict.AlgLinks K) (γ : ℝ → Links n) (hγ : LeftPath (z t).1.1 K γ) :
    ∃ d : ℝ, HasDerivAt (fun s => H (units a c) (q/a) (γ s)
        (a • unpack (z t).2.1) (a • asMatrices (z t).1.2.1)
        (a • asMatrices (z t).2.2) (a • (z t).1.2.2)) d 0 ∧
      HasDerivAt (fun s => edgePair K (a • unpack (z s).2.1)) (q/a*d) t := by
  obtain ⟨d,hd,hf⟩ := h.force t K hK γ hγ
  refine ⟨a^2*d,?_,?_⟩
  · simp only [H,units,unit_full ha]
    exact hd.const_mul _
  · simp only [edge_scale]
    exact (hf.const_mul a).congr_deriv (by field_simp)

theorem scale_source (ha : a ≠ 0) (h : motion c q z) (t : ℝ) (D : Sites n → Mat2)
    (hD : B1Restrict.AlgSites D) :
    ∃ d : ℝ, HasDerivAt (fun s => H (units a c) (q/a) (z t).1.1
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

theorem scale_spin (ha : a ≠ 0) (h : motion c q z) (t : ℝ) :
    ∃ w, HasDerivAt (fun u => a • (z u).1.2.2) w t ∧
      B1Restrict.spinHamilton (H (units a c) (q/a) (z t).1.1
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
theorem scale_motion (ha : a ≠ 0) (h : motion c q z) :
    motion (units a c) (q/a) (fun t => dilate a (z t)) := by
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
    motion c q z ↔ motion (units a c) (q/a) (fun t => dilate a (z t)) := by
  refine ⟨scale_motion ha, fun h => ?_⟩
  have he := scale_motion (inv_ne_zero ha) h
  simpa only [units_inv ha,dilate_inv ha,div_inv_eq_mul,div_mul_cancel₀ _ ha] using he

end SeedCore.V5.B1Bridge
