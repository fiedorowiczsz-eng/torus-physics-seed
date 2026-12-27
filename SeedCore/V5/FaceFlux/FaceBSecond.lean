import SeedCore.V5.FaceFlux.FaceBGauss
import SeedCore.V5.FaceFlux.FaceBRegular

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.FaceB

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Czy wystarcza zgodność komutatorów w chwili początkowej?
Dla zerowego B pochodna źródła jest źródłem obliczonym z B'.
Nie wymaga to żadnej stałości łączy ani relacji holonomii z B.
-/

theorem carry_rate_zero {U : ℝ → Mat2} {B : ℝ → Color} {t : ℝ} {D : Color}
    (hu : DifferentiableAt ℝ U t) (hd : HasDerivAt B D t) (hb : B t = 0) :
    HasDerivAt (fun v => carry (U v) (B v)) (carry (U t) D) t := by
  have ha := hu.hasDerivAt
  have ht : HasDerivAt (fun v => (U v)ᴴ) (deriv U t)ᴴ t := ha.star
  have hp := (ha.mul (color_deriv_iff.mp hd)).mul ht
  refine (project.hasFDerivAt.comp_hasDerivAt t hp).congr_deriv ?_
  simp only [Pi.mul_apply,hb,Submodule.coe_zero,Matrix.mul_zero,zero_add,Matrix.zero_mul,
    add_zero,carry_apply]
  rfl

theorem defect_rate_zero (s : Side) {P : ℝ → Mat2} {B : ℝ → Color} {t : ℝ} {D : Color}
    (hp : DifferentiableAt ℝ P t) (hd : HasDerivAt B D t) (hb : B t = 0) :
    HasDerivAt (fun v => defect s (P v) (B v)) (defect s (P t) D) t := by
  cases s with
  | right =>
    simp only [defect_right]
    have he : DifferentiableAt ℝ (fun v => (P v)ᴴ) t :=
      (daggerMap.differentiableAt.comp t hp)
    exact hd.sub (carry_rate_zero he hd hb)
  | left =>
    simp only [defect_left]
    exact (carry_rate_zero hp hd hb).sub hd

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {s : Side} {c : Couplings} {z : ℝ → Extended n}

theorem source_zero (s : Side) (U : Links n) (x : Sites n) : source s U 0 x = 0 := by
  simp [source,defect_zero]

theorem source_rate_zero (s : Side) {U : ℝ → Links n} {B : ℝ → Faces n}
    {t : ℝ} {D : Faces n} (hu : DifferentiableAt ℝ U t)
    (hd : HasDerivAt B D t) (hb : B t = 0) (x : Sites n) :
    HasDerivAt (fun v => source s (U v) (B v) x) (source s (U t) D x) t := by
  refine HasDerivAt.fun_sum (u := Finset.univ) fun a _ => ?_
  have h : ContDiff ℝ 1 (fun V : Links n => plaquette V a (a+1) x) :=
    loop_smooth (U := fun V : Links n => V) contDiff_id a (a+1) x
  have hp : DifferentiableAt ℝ (fun v => plaquette (U v) a (a+1) x) t :=
    (h.differentiable one_ne_zero (U t)).comp t hu
  exact defect_rate_zero s hp (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd a) x) (by rw [hb]; rfl)

theorem Solves.gauss_second_rate (hd : Solves s c z) (hu : Physical (z 0).1) {t : ℝ}
    (hb : (z t).2 = 0) (x : Sites n) :
    HasDerivAt (deriv (fun v => gauss (z v).1 x))
      (source s (z t).1.1.1 (-curl s (z t).1.1.1 (z t).1.2.1) x).val t := by
  have he : deriv (fun v => gauss (z v).1 x) =
      fun v => (source s (z v).1.1.1 (z v).2 x).val :=
    funext fun v => hd.gauss_deriv hu v x
  rw [he]
  obtain ⟨hp,hB⟩ := (derivative_prod_iff _ _ _).mp (hd t)
  have hw := ((derivative_prod_iff _ _ _).mp hp).1
  have hl := ((derivative_prod_iff _ _ _).mp hw).1
  exact color_deriv_iff.mp (source_rate_zero s hl.differentiableAt hB hb x)

end SeedCore.V5.FaceB
