import SeedCore.V5.Fock.B6MatrixMean

/-! No nonconstant shell contains an invariant vector for the left action. -/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin


def J : SU2 :=
  ⟨!![0,1;-1,0], by
    refine mem_specialUnitaryGroup_iff.mpr ⟨⟨?_,?_⟩,?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]⟩

theorem J_not_center : J ≠ 1 ∧ J ≠ B6Spin.centralNeg := by
  constructor <;> intro he
  · have hh := congrArg (fun g : SU2 => g.val 0 1) he
    change (1:ℂ) = (1:Spin 1) 0 1 at hh
    simp at hh
  have hh := congrArg (fun g : SU2 => g.val 0 1) he
  change (1:ℂ) = (-(1:Spin 1)) 0 1 at hh
  simp at hh

theorem weight_int (k : ℕ) : SummableEntries (weight k) :=
  fun i j => scalar_integrable (weight_entry k i j)

theorem mean_zero {k : ℕ} (hk : 0 < k) : mean (weight k) = 0 := by
  obtain ⟨c,hc⟩ := mean_scalar (weight_int k) (fun g u => weight_move _ _ _ _)
  have he := (mean_move J 1 (weight k)).symm
  simp_rw [weight_move, rho_one,conjTranspose_one,mul_one] at he
  rw [mean_left _ (weight_int k),hc,Matrix.mul_smul,mul_one] at he
  by_cases h : c = 0
  · rw [hc,h,zero_smul]
  have ha : rho k J = 1 := (smul_right_injective _ h he).symm
  have hn := B6Spin.spinRep_scalar_cases k hk J (z := 1) one_ne_zero
    (by rw [one_smul]; exact ha)
  exact (J_not_center.2 (hn.resolve_left J_not_center.1)).elim

def chi (k : ℕ) (u : S) := trace (weight k u)

theorem chi_cont (k : ℕ) : Continuous (chi k) := (weight_cont k).matrix_trace

theorem chi_mean {k : ℕ} (hk : 0 < k) : (∫ u, chi k u ∂surface) = 0 := by
  unfold chi
  rw [← mean_trace (weight_int k),mean_zero hk,trace_zero]

theorem chi_zero (u : S) : chi 0 u = 1 := char_zero _
theorem chi_one (u : S) : chi 1 u = ((2 * ⟪base.val,u.val⟫ : ℝ) : ℂ) := by
  change character 1 _ = _
  rw [char_one,← scalar_inner,pt.apply_symm_apply]

theorem chi_step (k : ℕ) (u : S) :
    chi (k+2) u = chi 1 u * chi (k+1) u - chi k u := char_rec _ _

def kernel (u v : S) := (chord u v : ℂ)

theorem kernel_int (u : S) : Integrable (kernel u) surface :=
  (integrable_chord u).ofReal

theorem kernel_chi {u : S} (hu : u ≠ base) :
    kernel base u * chi 1 u = 2 * kernel base u - 1 := by
  rw [kernel,chi_one,← Complex.ofReal_mul]
  have he : chord base u * (2 * ⟪base.val,u.val⟫) = 2*chord base u-1 := by
    linarith only [chord_inner hu]
  rw [he]
  push_cast
  rfl

end SeedCore.V5.B6Sphere
