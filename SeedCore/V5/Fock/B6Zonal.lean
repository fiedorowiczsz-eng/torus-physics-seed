import SeedCore.V5.Fock.B6Peak
import SeedCore.V5.Fock.B6Packets

/-! Addition theorem and a finite expansion for each power of the peak. -/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin


def zone (k : ℕ) (u v : S) := wave (weight k v) u

theorem zone_formula (k : ℕ) (u v : S) :
    zone k u v = character k ((pt.symm u)⁻¹ * pt.symm v) := by
  rw [character, rho_mul,rho_inv]; rfl

theorem zone_zero (u v : S) : zone 0 u v = 1 := by rw [zone_formula,char_zero]

theorem zone_one (u v : S) : zone 1 u v = (4:ℂ) * peak u v - 2 := by
  rw [zone_formula,char_one,same_axis,peak_inner]
  push_cast
  ring

theorem zone_rec (k : ℕ) (u v : S) :
    zone (k+2) u v = (4 * peak u v - 2 : ℂ) * zone (k+1) u v - zone k u v := by
  rw [← zone_one]; simp only [zone_formula,char_rec]

theorem zone_cont (k : ℕ) (u : S) : Continuous (zone k u) :=
  (continuous_const.mul (weight_cont k)).matrix_trace

theorem integrate_zone {f : S → ℂ} (hf : Integrable f surface) (k : ℕ) (u : S) :
    (∫ v, zone k u v * f v ∂surface) = wave (coeff k f) u := by
  rw [wave,coeff,← mean_left _ (weights_integrable k hf),
    mean_trace ((weights_integrable k hf).left _)]
  apply integral_congr_ae
  filter_upwards with v
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,mul_comm]
  rfl

def weighted (n k : ℕ) (f : S → ℂ) (u v : S) :=
  ((peak u v : ℂ)^n) * (zone k u v * f v)

def sums (n k : ℕ) (f : S → ℂ) (u : S) := ∫ v, weighted n k f u v ∂surface

theorem weighted_int {f : S → ℂ} (hf : Continuous f) (n k : ℕ) (u : S) :
    Integrable (weighted n k f u) surface :=
  scalar_integrable (((Complex.continuous_ofReal.comp (peak_cont u)).pow n).mul
    ((zone_cont k u).mul hf))

theorem step_zero {f : S → ℂ} (hf : Continuous f) (n : ℕ) :
    sums (n+1) 0 f = (4:ℂ)⁻¹ • (sums n 1 f + (2:ℂ) • sums n 0 f) := by
  funext u
  have he (v) : weighted (n+1) 0 f u v = (4:ℂ)⁻¹ *
      (weighted n 1 f u v + 2 * weighted n 0 f u v) := by
    simp only [weighted,zone_one,zone_zero,pow_succ]
    ring
  unfold sums
  simp_rw [he]
  rw [integral_const_mul,integral_add (weighted_int hf _ _ _)
    ((weighted_int hf _ _ _).const_mul _),integral_const_mul]
  rfl

theorem step_succ {f : S → ℂ} (hf : Continuous f) (n k : ℕ) :
    sums (n+1) (k+1) f =
      (4:ℂ)⁻¹ • (sums n (k+2) f + (2:ℂ) • sums n (k+1) f + sums n k f) := by
  funext u
  have he (v) : weighted (n+1) (k+1) f u v = (4:ℂ)⁻¹ *
      (weighted n (k+2) f u v + 2 * weighted n (k+1) f u v + weighted n k f u v) := by
    simp only [weighted,zone_rec,pow_succ]
    ring
  have hi : Integrable (fun v => weighted n (k+2) f u v + 2 * weighted n (k+1) f u v)
      surface := (weighted_int hf _ _ _).add ((weighted_int hf _ _ _).const_mul _)
  unfold sums
  simp_rw [he]
  rw [integral_const_mul,integral_add hi (weighted_int hf _ _ _),
    integral_add (weighted_int hf _ _ _) ((weighted_int hf _ _ _).const_mul _),
    integral_const_mul]
  rfl

inductive Packet : (S → ℂ) → Prop
  | shell {k : ℕ} (A : Spin k) : Packet (wave A)
  | add {f g} : Packet f → Packet g → Packet (f+g)
  | scale {f} (c : ℂ) : Packet f → Packet (c • f)

theorem Packet.cont {f} (h : Packet f) : Continuous f := by
  induction h with
  | shell A => exact wave_cont A
  | add _ _ hf hg => exact hf.add hg
  | scale _ _ hf => exact continuous_const.smul hf

theorem finite_sum {f : S → ℂ} (hf : Continuous f) (n k : ℕ) : Packet (sums n k f) := by
  induction n generalizing k with
  | zero =>
    have he : sums 0 k f = wave (coeff k f) := by
      funext u
      simp only [sums,weighted,pow_zero,one_mul,integrate_zone (scalar_integrable hf)]
    rw [he]
    exact .shell _
  | succ n ih =>
    cases k with
    | zero => rw [step_zero hf]; exact .scale _ (.add (ih _) (.scale _ (ih _)))
    | succ k =>
      rw [step_succ hf]
      exact .scale _ (.add (.add (ih _) (.scale _ (ih _))) (ih _))

end SeedCore.V5.B6Sphere
