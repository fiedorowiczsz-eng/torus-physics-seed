import SeedCore.V5.Unification.UniFormsClosed
import SeedCore.V5.Unification.UniFlavour
import SeedCore.V5.YangMills.B1YMProjection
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

open SeedCore.V5.B1Restrict (linkPair linkPair_separates)

variable {n : Fin 3 → ℕ}

abbrev RadialState (n : Fin 3 → ℕ) :=
  (DiracField n × DiracField n) × (LinkArray n × LinkArray n) ×
    (Sites n → ℝ) × (Sites n → ℝ)

def toWorld (z : RadialState n) :=
  lock z.1.1 z.1.2 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2

def toDir (z : RadialState n) : Dir n Four :=
  (((0,radialField z.2.2.1),(0,radialField z.2.2.2)),z.2.1,lockSpin z.1.1 z.1.2)

def signedArea (p q : DiracField n) := 2 * ∑ x, (diracInner (p x) (q x)).im

def realPair (f g : Sites n → ℝ) := ∑ x, f x * g x

def reducedForm (X Y : RadialState n) : ℝ :=
  realPair X.2.2.1 Y.2.2.2 - realPair X.2.2.2 Y.2.2.1 +
  linkPair Y.2.1.1 X.2.1.2 - linkPair Y.2.1.2 X.2.1.1 +
  (signedArea X.1.1 Y.1.1 + signedArea X.1.2 Y.1.2)

theorem scalar_inner (f g : Sites n → ℝ) :
    metric (0,radialField f) (0,radialField g) = realPair f g := by
  have hz : trPair 0 0 = 0 := by simp [trPair]
  simp [metric_apply,momentumForm,realPair,radialField,hz,trPair_smul_left,trPair_smul,
    seed_length pole_unit]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem copy_area (p d q e : DiracField n) :
    1 / 2 * ∑ i, spinArea (lockSpin p d i) (lockSpin q e i) =
      signedArea p q + signedArea d e := by
  have hz : diracInner 0 0 = 0 := by simp [diracInner,pairInner]
  simp [spinArea_apply,lockSpin,Fintype.sum_prod_type,Fin.sum_univ_two,jrInner,hz,signedArea]
  ring

/-- No rescaling of the Maxwell pair, no factor two in the reduced
fermion form, and a real canonical pair for the Higgs radius. -/
theorem pullback (c : Couplings) (b : Mode) (q : ℝ) (s : World n Four) (X Y : RadialState n) :
    form (quartet c b q) s (toDir X) (toDir Y) = reducedForm X Y := by
  have hb : frameBracket (0,radialField X.2.2.1) (0,radialField Y.2.2.1) = 0 := by
    refine Prod.ext ?_ rfl
    funext j x
    apply Subtype.ext
    simp [frameBracket,bracket]
  simp only [form,quartet,toDir,reducedForm,scalar_inner,hb,map_zero,add_zero,copy_area]

theorem subtract_state (X Y : RadialState n) :
    toWorld (X+Y) = toWorld X + embedDir (toWorld X) (toDir Y) := by
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · funext j x
        simp [toWorld,lock,embedDir,toDir,linkSpeed]
      · funext x
        simp [toWorld,lock,embedDir,toDir,radialField,add_smul]
    · refine Prod.ext rfl ?_
      funext i x j
      by_cases hj : j = i.2 <;> by_cases hi : i.1 = 0 <;>
        simp [toWorld,lock,embedDir,toDir,lockSpin,hj,hi]
  · refine Prod.ext (Prod.ext (by simp [toWorld,lock,embedDir,toDir]) ?_) rfl
    funext x
    simp [toWorld,lock,embedDir,toDir,radialField,add_smul]

theorem scale_dir (X : RadialState n) (t : ℝ) : toDir (t • X) = t • toDir X := by
  have hr (f : Sites n → ℝ) : radialField (t • f) = t • radialField f := by
    funext x
    simp [radialField,smul_smul]
  have hs (p d : DiracField n) :
      lockSpin (t • p) (t • d) = t • lockSpin p d := by
    funext i x j
    by_cases hj : j = i.2 <;> by_cases hi : i.1 = 0 <;> simp [lockSpin,hj,hi]
  simp [toDir,hr,hs]

theorem lifted_rate (X Y : RadialState n) :
    HasDerivAt (fun t : ℝ => toWorld (X + t • Y)) (embedDir (toWorld X) (toDir Y)) 0 := by
  simp only [subtract_state,scale_dir,embedDir_smul]
  exact affine_path_rate _ _

end SeedCore.V5.Product
