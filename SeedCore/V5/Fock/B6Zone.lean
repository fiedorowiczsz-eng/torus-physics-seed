import SeedCore.V5.Fock.B6MeanZero

/-!
The integral against a character is independent of the spin.
Its second finite difference vanishes because K(2 − χ₁) = 1 off the
pole and nontrivial spin has mean zero. This also fixes the normalization
without any appeal to a formal expansion at the singular point.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin


def area : ℝ := 2 * π^2
def dim (k : ℕ) : ℝ := (k:ℝ) + 1
def value (k : ℕ) : ℝ := area / dim k

theorem area_pos : 0 < area := by unfold area; positivity
theorem dim_pos (k : ℕ) : 0 < dim k := by unfold dim; positivity
theorem value_pos (k : ℕ) : 0 < value k := div_pos area_pos (dim_pos k)

theorem integral_const_c (z : ℂ) : (∫ _ : S, z ∂surface) = (area : ℂ) * z := by
  rw [integral_const,surface_area,Complex.real_smul]
  rfl

theorem integral_kernel (u : S) : (∫ v, kernel u v ∂surface) = (area : ℂ) := by
  rw [show kernel u = (fun v => (chord u v : ℂ)) from rfl,integral_complex_ofReal,integral_chord]
  rfl

def moment (k : ℕ) := ∫ u, kernel base u * chi k u ∂surface

theorem moment_init : moment 0 = (area : ℂ) ∧ moment 1 = (area : ℂ) := by
  refine ⟨by simpa only [moment,chi_zero,mul_one] using integral_kernel base,?_⟩
  have he : (fun u => kernel base u * chi 1 u) =ᵐ[surface] fun u => 2 * kernel base u - 1 :=
    (ae_ne base).mono fun _ hv => kernel_chi hv
  rw [moment,integral_congr_ae he,
    integral_sub ((kernel_int _).const_mul _) (integrable_const _),
    integral_const_mul, integral_kernel, integral_const_c]
  ring

theorem moment_step (k : ℕ) : moment (k+2) = 2*moment (k+1) - moment k := by
  have he : (fun u => kernel base u * chi (k+2) u) =ᵐ[surface]
      fun u => 2 * (kernel base u * chi (k+1) u) - chi (k+1) u - kernel base u * chi k u := by
    filter_upwards [ae_ne base] with u hu
    rw [chi_step]
    linear_combination chi (k+1) u * kernel_chi hu
  have hi (n : ℕ) := bounded_integrable (kernel_int base) (chi_cont n)
  have hc := scalar_integrable (chi_cont (k+1))
  have ht : Integrable (fun u => 2 * (kernel base u * chi (k+1) u) - chi (k+1) u) surface :=
    ((hi (k+1)).const_mul 2).sub hc
  unfold moment
  rw [integral_congr_ae he,integral_sub ht (hi k),
    integral_sub ((hi (k+1)).const_mul 2) hc,integral_const_mul,
    chi_mean (Nat.succ_pos k),sub_zero]

theorem moment_all (k : ℕ) : moment k = (area : ℂ) := by
  suffices moment k = (area : ℂ) ∧ moment (k+1) = (area : ℂ) from this.1
  induction k with
  | zero => exact moment_init
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    rw [moment_step,ih.1,ih.2]
    ring

theorem central_mean (k : ℕ) :
    mean (fun u => kernel base u • weight k u) = (value k : ℂ) • (1 : Spin k) := by
  have hi := weights_integrable k (kernel_int base)
  obtain ⟨c,hc⟩ := mean_scalar hi (by
    intro g u
    dsimp only [kernel]
    rw [chord_central,weight_move,Matrix.mul_smul,Matrix.smul_mul])
  have ht := mean_trace hi
  rw [hc,trace_smul,trace_one,Fintype.card_fin] at ht
  simp only [trace_smul,smul_eq_mul] at ht
  change c * ((↑(k+1) : ℂ)) = moment k at ht
  rw [moment_all] at ht
  have hn : (dim k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dim_pos k).ne'
  have he : c = (value k : ℂ) := by
    rw [value,Complex.ofReal_div,eq_div_iff hn]
    simpa [dim] using ht
  rw [hc,he]

theorem all_entries (k : ℕ) (u : S) :
    mean (fun v => kernel u v • weight k v) = (value k : ℂ) • weight k u := by
  obtain ⟨g,rfl⟩ := pt.surjective u
  rw [← mean_move g 1]
  have he (v : S) : kernel (pt g) (move g 1 v) • weight k (move g 1 v) =
      rho k g * (kernel base v • weight k v) := by
    rw [kernel,chord_shift,weight_move,rho_one,conjTranspose_one,mul_one,Matrix.mul_smul]
    rfl
  simp_rw [he]
  rw [mean_left _ (weights_integrable k (kernel_int base)),central_mean,Matrix.mul_smul,mul_one,
    weight,pt.symm_apply_apply]

theorem entry_value (k : ℕ) (i j : Fin (k+1)) (u : S) :
    sphereIntegral (fun v => weight k v i j) u = value k • weight k u i j := by
  have he := congrArg (fun A : Spin k => A i j) (all_entries k u)
  simp only [mean,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,kernel] at he
  simpa only [sphereIntegral,sphereRow,Complex.real_smul] using he

end SeedCore.V5.B6Sphere
