import SeedCore.V5.Fock.B6Orthogonal

/-! Explicit analysis and synthesis on a single shell. -/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin

variable {k : ℕ}

def wave (A : Spin k) (u : S) : ℂ := trace ((weight k u)ᴴ * A)
def coeff (k : ℕ) (f : S → ℂ) : Spin k := mean (fun u => f u • weight k u)
def extract (k : ℕ) (f : S → ℂ) : Spin k := (value k : ℂ)⁻¹ • coeff k f

theorem wave_cont (A : Spin k) : Continuous (wave A) :=
  ((weight_cont k).matrix_conjTranspose.mul continuous_const).matrix_trace

theorem coeff_apply (k : ℕ) (f : S → ℂ) (i j : Fin (k+1)) :
    coeff k f i j = ∫ u, f u * weight k u i j ∂surface := rfl

theorem wave_sum (A : Spin k) (u : S) :
    wave A u = ∑ i, ∑ j, conj (weight k u i j) * A i j := by
  rw [wave,Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def]
  rw [Finset.sum_comm]

theorem wave_add (A B : Spin k) : wave (A+B) = wave A + wave B := by
  funext u
  rw [wave,mul_add,trace_add]
  rfl

theorem wave_smul (c : ℂ) (A : Spin k) : wave (c • A) = c • wave A := by
  funext u
  rw [wave,Matrix.mul_smul,trace_smul]; rfl

theorem coeff_wave (A : Spin k) : coeff k (wave A) = (value k : ℂ) • A := by
  ext p q
  rw [coeff_apply]
  have hi (i j) := scalar_integrable
    ((weight_entry k i j).star.mul (weight_entry k p q) |>.mul (continuous_const (y := A i j)))
  have he (u) : wave A u * weight k u p q =
      ∑ i, ∑ j, conj (weight k u i j) * weight k u p q * A i j := by
    rw [wave_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  have hi' (i j) : Integrable
      (fun u => conj (weight k u i j) * weight k u p q * A i j) surface := hi i j
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi' i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hi' _ j),integral_mul_const,conjugate_orthogonal]
  simp [ite_and, Matrix.smul_apply]

theorem extract_wave (A : Spin k) : extract k (wave A) = A := by
  rw [extract,coeff_wave,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (value_pos k).ne')]

theorem wave_injective (k : ℕ) : Function.Injective (wave (k := k)) :=
  Function.LeftInverse.injective (extract_wave (k := k))

theorem wave_zero (k : ℕ) : wave (0 : Spin k) = 0 := by
  funext u
  simp [wave]

theorem wave_eq_zero_iff (A : Spin k) : wave A = 0 ↔ A = 0 :=
  ⟨fun h => wave_injective k (h.trans (wave_zero k).symm),fun h => h ▸ wave_zero k⟩

theorem wave_pairing {f : S → ℂ} (hf : Integrable f surface) (A : Spin k) :
    (∫ u, conj (wave A u) * f u ∂surface) = trace (Aᴴ * coeff k f) := by
  rw [coeff,← mean_left Aᴴ (weights_integrable k hf),
    mean_trace ((weights_integrable k hf).left Aᴴ)]
  apply integral_congr_ae
  filter_upwards with u
  rw [wave,← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_smul,trace_smul,smul_eq_mul,mul_comm]

theorem parseval (A B : Spin k) :
    (∫ u, conj (wave A u) * wave B u ∂surface) = value k • trace (Aᴴ * B) := by
  rw [wave_pairing (scalar_integrable (wave_cont B)),coeff_wave,Matrix.mul_smul,trace_smul,
    smul_eq_mul,Complex.real_smul]

theorem wave_eigen (A : Spin k) (u : S) : sphereIntegral (wave A) u = value k • wave A u := by
  have he := wave_pairing (kernel_int u) A
  have hh : coeff k (kernel u) = (value k : ℂ) • weight k u := all_entries k u
  rw [hh,Matrix.mul_smul,trace_smul,smul_eq_mul] at he
  apply_fun conj at he
  rw [← integral_conj,map_mul] at he
  simp only [kernel, map_mul,Complex.conj_ofReal,starRingEnd_self_apply] at he
  rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose] at he
  simp only [sphereIntegral,sphereRow,Complex.real_smul,wave]
  simpa only [wave,mul_comm] using he

end SeedCore.V5.B6Sphere
