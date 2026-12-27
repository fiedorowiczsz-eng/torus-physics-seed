import SeedCore.V5.Unification.UniData
import SeedCore.V5.YangMills.B1RestrictFlux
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

/-- Left-trivialized colour and Higgs position/momentum, real A/E,
and the complex velocity of each irreducible flavour. -/
abbrev Dir (n : Fin 3 → ℕ) (ι : Type) :=
  (Mom n × Mom n) × (LinkArray n × LinkArray n) × (ι → DoubletField n)

variable {ι : Type} {n : Fin 3 → ℕ}

def embedDir (s : World n ι) (V : Dir n ι) : World n ι :=
  (((fun a x => linkSpeed (s.1.1.1 a x) (V.1.1.1 a x),V.1.1.2), V.2.1.1, V.2.2),
    V.1.2, V.2.1.2)

theorem embedDir_injective {s : World n ι} (hs : valid s) : Function.Injective (embedDir s) := by
  intro X Y he
  simp only [embedDir,Prod.mk.injEq] at he
  refine Prod.ext (Prod.ext (Prod.ext ?_ he.1.1.2) he.2.1)
    (Prod.ext (Prod.ext he.1.2.1 he.2.2) he.1.2.2)
  funext a x
  exact linkSpeed_injective (adjoint_unitary (hs a x)) (congrFun (congrFun he.1.1.1 a) x)

theorem pair_swap (P Q : LinkArray n) : linkPair P Q = linkPair Q P :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype ι]

theorem actual_tangent {z : ℝ → World n ι} {v : World n ι} {t : ℝ}
    (hu : ∀ s, valid (z s)) (hd : HasDerivAt z v t) :
    ∃! V : Dir n ι, embedDir (z t) V = v := by
  have hw := ((derivative_prod_iff _ _ _).mp hd).1
  have hb := ((derivative_prod_iff _ _ _).mp hw).1
  have hU := ((derivative_prod_iff _ _ _).mp hb).1
  choose K hk using fun a x =>
    (link_velocity (fun s => hu s a x) (hasDerivAt_pi.mp (hasDerivAt_pi.mp hU a) x)).exists
  let V : Dir n ι := (((K,v.1.1.2),v.2.1),(v.1.2.1,v.2.2),v.1.2.2)
  have he : embedDir (z t) V = v :=
    Prod.ext (Prod.ext (Prod.ext (funext fun a => funext (hk a)) rfl) rfl) rfl
  exact ⟨V,he,fun _ e => embedDir_injective (hu t) (e.trans he.symm)⟩

theorem admissible_curve {s : World n ι} (h : valid s) (V : Dir n ι) :
    ∃ z : ℝ → World n ι, z 0 = s ∧ (∀ t, valid (z t)) ∧ HasDerivAt z (embedDir s V) 0 := by
  choose Γ he hu hd using fun a x => link_curve (h a x) (V.1.1.1 a x)
  let z : ℝ → World n ι := fun t =>
    (((fun a x => Γ a x t,s.1.1.2 + t • V.1.1.2),s.1.2.1 + t • V.2.1.1,s.1.2.2 + t • V.2.2),
     s.2.1 + t • V.1.2,s.2.2 + t • V.2.1.2)
  refine ⟨z,by simp [z,he],fun t a x => hu a x t,?_⟩
  have hg : HasDerivAt (fun t a x => Γ a x t)
      (fun a x => linkSpeed (s.1.1.1 a x) (V.1.1.1 a x)) 0 :=
    hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr (hd a)
  exact ((hg.prodMk (affine_path_rate _ _)).prodMk
    ((affine_path_rate _ _).prodMk (affine_path_rate _ _))).prodMk
    ((affine_path_rate _ _).prodMk (affine_path_rate _ _))

/-- Momentum conjugate to the real potential is -E. -/
def form (d : Model ι) (s : World n ι) (X Y : Dir n ι) : ℝ :=
  metric X.1.1 Y.1.2 - metric X.1.2 Y.1.1 + metric s.2.1 (frameBracket X.1.1 Y.1.1) +
  linkPair Y.2.1.1 X.2.1.2 - linkPair Y.2.1.2 X.2.1.1 +
  d.weight * ∑ i, spinArea (X.2.2 i) (Y.2.2 i)

theorem form_skew (d : Model ι) (s : World n ι) (X Y : Dir n ι) :
    form d s X Y = -form d s Y X := by
  have he : (∑ i, spinArea (X.2.2 i) (Y.2.2 i)) =
      -(∑ i, spinArea (Y.2.2 i) (X.2.2 i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => spinArea_skew _ _
  rw [form, form, he, metric_comm X.1.1,metric_comm X.1.2,frameBracket_skew,map_neg,
    pair_swap Y.2.1.1, pair_swap Y.2.1.2]
  ring

theorem form_nondegenerate {d : Model ι} {s : World n ι} {X Y : Dir n ι}
    (h : ∀ V, form d s X V = form d s Y V) : X = Y := by
  have hx : X.1.1 = Y.1.1 := by
    apply metric_ext
    intro w
    simpa [form,frameBracket_zero,linkPair] using h ((0,w),0,0)
  have hp : X.1.2 = Y.1.2 := by
    apply metric_ext
    intro w
    simpa [form,hx,linkPair] using h ((w,0),0,0)
  have ha : X.2.1.1 = Y.2.1.1 := by
    apply linkPair_separates
    intro w
    have hh := h (0,(0,w),0)
    have hz (v : LinkArray n) : linkPair 0 v = 0 := by simp [linkPair]
    simpa [form,frameBracket_zero,hz] using hh
  have hb : X.2.1.2 = Y.2.1.2 := by
    apply linkPair_separates
    intro w
    have hz (v : LinkArray n) : linkPair 0 v = 0 := by simp [linkPair]
    simpa [form,frameBracket_zero,hz] using h (0,(w,0),0)
  refine Prod.ext (Prod.ext hx hp) (Prod.ext (Prod.ext ha hb) ?_)
  classical
  funext i
  apply spinArea_ext
  intro v
  let B : ι → DoubletField n := fun j => if j = i then v else 0
  have hs (Z : Dir n ι) : form d s Z (0,0,B) = d.weight * spinArea (Z.2.2 i) v := by
    simp only [form, Prod.fst_zero, Prod.snd_zero, frameBracket_zero, map_zero]
    have hz (a : LinkArray n) : linkPair 0 a = 0 := by simp [linkPair]
    simp only [hz,sub_zero,add_zero,zero_add]
    rw [Finset.sum_eq_single i]
    · simp [B]
    · intro j _ hj
      simp [B,hj]
    · simp
  have hh := h (0,0,B)
  rw [hs,hs] at hh
  exact mul_left_cancel₀ d.positive.ne' hh

end SeedCore.V5.Product
