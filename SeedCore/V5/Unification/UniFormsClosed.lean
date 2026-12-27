import SeedCore.V5.Unification.UniForm
import SeedCore.V5.YangMills.B1YMFrame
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
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

open SeedCore.V5.B1Restrict (linkPair)

variable {ι : Type} {n : Fin 3 → ℕ}

theorem embedDir_smul (s : World n ι) (V : Dir n ι) (c : ℝ) :
    embedDir s (c • V) = c • embedDir s V := by
  simp only [embedDir,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,linkSpeed_smul]
  rfl

theorem pair_scale (a b : LinkArray n) (c : ℝ) : linkPair (c • a) b = c * linkPair a b := by
  simp only [linkPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem pair_add (a b k : LinkArray n) : linkPair (a+b) k = linkPair a k + linkPair b k := by
  simp only [linkPair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Bracket of the moving basis. The U(1) velocity and fermions belong
to linear spaces, so only the SU(2) frame contributes. -/
def moving (X Y : Dir n ι) : Dir n ι := ((frameBracket X.1.1 Y.1.1,0),0,0)

def changeFrame (s : World n ι) (X Y : Dir n ι) : World n ι :=
  (((fun a x => linkSpeed (linkSpeed (s.1.1.1 a x) (X.1.1.1 a x)) (Y.1.1.1 a x), 0),0,0),0,0)

theorem frame_commutator (s : World n ι) (X Y : Dir n ι) :
    changeFrame s X Y - changeFrame s Y X = embedDir s (moving X Y) := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_
  · funext a x
    exact link_frame_bracket _ _ _
  · simp [changeFrame,embedDir,moving,frameBracket]
  · simp [changeFrame,embedDir,moving]
    rfl
  · simp [changeFrame,embedDir,moving]
    rfl

variable [Fintype ι]

theorem frame_velocity {z : ℝ → World n ι} {t : ℝ} {X : Dir n ι}
    (hd : HasDerivAt z (embedDir (z t) X) t) (Y : Dir n ι) :
    HasDerivAt (fun u => embedDir (z u) Y) (changeFrame (z t) X Y) t := by
  have hw := ((derivative_prod_iff _ _ _).mp hd).1
  have hg := ((derivative_prod_iff _ _ _).mp hw).1
  have hu := ((derivative_prod_iff _ _ _).mp hg).1
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,hasDerivAt_const _ _⟩
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,hasDerivAt_const _ _⟩
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,hasDerivAt_const _ _⟩
  refine hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => ?_
  have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp hu a) x
  exact (h.const_mul (Y.1.1.1 a x).val).const_smul (-Complex.I)

theorem form_add_right (d : Model ι) (s : World n ι) (X Y Z : Dir n ι) :
    form d s X (Y + Z) = form d s X Y + form d s X Z := by
  simp only [form,Prod.fst_add,Prod.snd_add,Pi.add_apply,frameBracket_add,
    pair_add,map_add,Finset.sum_add_distrib]
  ring

theorem form_scale_right (d : Model ι) (s : World n ι) (X Y : Dir n ι) (c : ℝ) :
    form d s X (c • Y) = c * form d s X Y := by
  simp only [form,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,frameBracket_smul,
    pair_scale,map_smul,smul_eq_mul,← Finset.mul_sum]
  ring

theorem self_work_zero (d : Model ι) (s : World n ι) (X : Dir n ι) (c : ℝ) :
    form d s X (c • X) = 0 := by
  have h := form_skew d s X X
  rw [form_scale_right,show form d s X X = 0 by linarith,mul_zero]

def changeForm (X Y Z : Dir n ι) : ℝ :=
  metric X.1.2 (frameBracket Y.1.1 Z.1.1)

theorem form_rate (d : Model ι) {z : ℝ → World n ι} {t : ℝ} {X : Dir n ι}
    (hd : HasDerivAt z (embedDir (z t) X) t) (Y Z : Dir n ι) :
    HasDerivAt (fun u => form d (z u) Y Z) (changeForm X Y Z) t := by
  have hp := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp hd).2).1
  have he : HasDerivAt (fun u => metric (z u).2.1 (frameBracket Y.1.1 Z.1.1))
      (metric X.1.2 (frameBracket Y.1.1 Z.1.1)) t := by
    simp only [metric_comm _ (frameBracket Y.1.1 Z.1.1)]
    exact (metric (frameBracket Y.1.1 Z.1.1)).hasFDerivAt.comp_hasDerivAt t hp
  exact ((((he.const_add (metric Y.1.1 Z.1.2 - metric Y.1.2 Z.1.1)).add_const
    (linkPair Z.2.1.1 Y.2.1.2)).sub_const (linkPair Z.2.1.2 Y.2.1.1)).add_const
    (d.weight * ∑ i, spinArea (Y.2.2 i) (Z.2.2 i)))

theorem form_on_bracket (d : Model ι) (s : World n ι) (X Y Z : Dir n ι) :
    form d s (moving X Y) Z = changeForm Z X Y +
      metric s.2.1 (frameBracket (frameBracket X.1.1 Y.1.1) Z.1.1) := by
  have hz (v : DoubletField n) : spinArea 0 v = 0 := by rw [spinArea_skew,map_zero,neg_zero]
  simp [form,changeForm,moving,linkPair,hz,metric_comm (frameBracket X.1.1 Y.1.1) Z.1.2]

theorem form_closed (d : Model ι) (s : World n ι) (X Y Z : Dir n ι) :
    changeForm X Y Z + changeForm Y Z X + changeForm Z X Y -
      form d s (moving X Y) Z - form d s (moving Y Z) X - form d s (moving Z X) Y = 0 := by
  have hj := congrArg (metric s.2.1) (frameBracket_jacobi X.1.1 Y.1.1 Z.1.1)
  rw [map_add,map_add,map_zero] at hj
  rw [form_on_bracket,form_on_bracket,form_on_bracket]
  linarith

end SeedCore.V5.Product
