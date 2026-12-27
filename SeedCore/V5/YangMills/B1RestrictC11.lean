import SeedCore.V5.YangMills.B1RestrictTraceSmooth
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Różniczka lokalnie lipschitzowska i jednoznaczność ODE

Do jednoznaczności wystarcza funkcja energii klasy C¹ z lokalnie
lipschitzowską różniczką. Nie trzeba zakładać istnienia drugich
pochodnych na całej przestrzeni.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L3_LatticeNonAbelian


open scoped Matrix.Norms.Elementwise Topology
open Filter

namespace Regular

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def C11 (f : X → ℝ) : Prop := ContDiff ℝ 1 f ∧ LocallyLipschitz (fderiv ℝ f)

theorem C11.of_two {f : X → ℝ} (h : ContDiff ℝ 2 f) : C11 f := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  exact ⟨h.of_le (by norm_num),hd.locallyLipschitz⟩

theorem C11.derivative {f : X → ℝ} (h : C11 f) (x : X) :
    HasFDerivAt f (fderiv ℝ f x) x :=
  (h.1.differentiable one_ne_zero x).hasFDerivAt

set_option maxHeartbeats 500000 in
theorem C11.add {f g : X → ℝ} (hf : C11 f) (hg : C11 g) : C11 (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1,?_⟩
  have he : fderiv ℝ (fun x => f x + g x) = fun x => fderiv ℝ f x + fderiv ℝ g x :=
    funext fun x => ((hf.derivative x).add (hg.derivative x)).fderiv
  rw [he]
  exact hf.2.add hg.2

theorem compose_clm_smooth :
    ContDiff ℝ 1 (fun p : (Y →L[ℝ] ℝ) × (X →L[ℝ] Y) => p.1.comp p.2) :=
  isBoundedBilinearMap_comp.contDiff

omit [NormedSpace ℝ X] in
theorem smooth_pair_lip {A B D : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {J : A × B → D} (hJ : ContDiff ℝ 1 J)
    {f : X → A} {g : X → B} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => J (f x,g x)) :=
  hJ.locallyLipschitz.comp (hf.prodMk hg)

set_option maxHeartbeats 600000 in
theorem compose_clm_lip {f : X → X →L[ℝ] Y} {g : X → Y →L[ℝ] ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => (g x).comp (f x)) :=
  smooth_pair_lip (compose_clm_smooth (X := X) (Y := Y)) hg hf

set_option maxHeartbeats 500000 in
theorem C11.comp {f : X → Y} {g : Y → ℝ} (hg : C11 g) (hf : ContDiff ℝ 2 f) :
    C11 (fun x => g (f x)) := by
  have hh : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  refine ⟨hg.1.comp hh,?_⟩
  have he : fderiv ℝ (fun x => g (f x)) =
      fun x => (fderiv ℝ g (f x)).comp (fderiv ℝ f x) :=
    funext fun x => fderiv_comp x (hg.1.differentiable one_ne_zero (f x))
      (hh.differentiable one_ne_zero x)
  rw [he]
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact compose_clm_lip (g := fderiv ℝ g ∘ f) hd.locallyLipschitz
    (hg.2.comp hh.locallyLipschitz)

theorem C11.scale {f : X → ℝ} (hf : C11 f) (c : ℝ) : C11 (fun x => c * f x) := by
  refine ⟨contDiff_const.mul hf.1,?_⟩
  have he : fderiv ℝ (fun x => c * f x) = fun x => c • fderiv ℝ f x :=
    funext fun x => ((hf.derivative x).const_smul c).fderiv
  rw [he]
  have hs : ContDiff ℝ 1 (fun a : X →L[ℝ] ℝ => c • a) := contDiff_id.const_smul c
  exact hs.locallyLipschitz.comp hf.2

theorem C11.sum {ι : Type*} {f : ι → X → ℝ} (s : Finset ι) (h : ∀ i, C11 (f i)) :
    C11 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (C11.of_two (contDiff_const : ContDiff ℝ 2 (fun _ : X => (0 : ℝ))))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem regular_action {f : ℝ → ℝ} (h : C11 f) (q : ℝ) :
    C11 (fun U : NonAbelianLinks n 2 =>
      faceSum (fun a b x => f (wilsonPlaquetteAction U a b x)) / (4 * q ^ 2)) := by
  simp only [faceSum, div_eq_inv_mul]
  refine C11.scale (C11.sum Finset.univ fun a => C11.sum Finset.univ fun b =>
    C11.sum Finset.univ fun x => ?_) _
  exact h.comp (face_smooth 2 a b x)

theorem wilson_c11 (q : ℝ) : C11 (wilsonEnergy (n := n) q) :=
  C11.of_two (wilson_smooth 2 q)

theorem unique {v : X → X} (hv : LocallyLipschitz v) {f g : ℝ → X}
    (hf : ∀ t, HasDerivAt f (v (f t)) t) (hg : ∀ t, HasDerivAt g (v (g t)) t)
    {t₀ : ℝ} (he : f t₀ = g t₀) : f = g := by
  have hc : IsClosed {t | f t = g t} :=
    isClosed_eq (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt)
      (continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt)
  have ho : IsOpen {t | f t = g t} := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    obtain ⟨K,s,hs,hK⟩ := hv (f t)
    have hs' : s ∈ 𝓝 (g t) := (show f t = g t from ht) ▸ hs
    exact ODE_solution_unique_of_eventually (v := fun _ => v) (s := fun _ => s)
      (Eventually.of_forall fun _ => hK)
      (((hf t).continuousAt.eventually (eventually_mem_set.mpr hs)).mono fun x hx => ⟨hf x,hx⟩)
      (((hg t).continuousAt.eventually (eventually_mem_set.mpr hs')).mono fun x hx => ⟨hg x,hx⟩)
      (show f t = g t from ht)
  have ha := IsClopen.eq_univ (s := {t | f t = g t}) ⟨hc,ho⟩ ⟨t₀,he⟩
  exact funext fun t => (show t ∈ {x | f x = g x} by rw [ha]; trivial)

end Regular

end SeedCore.V5.B1Restrict
