import SeedCore.V5.EYMH.B4StaticJet
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Curvature

open SeedCore.V5.B4Birk SeedCore.V5.B4EY
open B4Birk.Axis Set Filter Topology

variable {a b : ℝ} {p : Plane} {g k : ℝ → ℝ}

def vertical (g : ℝ → ℝ) : Plane → ℝ := g ∘ Prod.snd

theorem vertical_d (hg : DifferentiableAt ℝ g p.2) :
    fderiv ℝ (vertical g) p = deriv g p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hg.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_snd)).fderiv

theorem vertical_jet (hg : ContDiffAt ℝ 2 g p.2) :
    jetAt (vertical g) p =
      ⟨g p.2,0,deriv g p.2,0,0,deriv (deriv g) p.2⟩ := by
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  have he : fderiv ℝ (vertical g) =ᶠ[𝓝 p] (fun y : Plane => deriv g y.2 • L) := by
    have hh := hg.eventually (by simp)
    filter_upwards [continuousAt_snd.eventually hh] with y hy
    exact vertical_d (hy.differentiableAt (by norm_num))
  have hd : ContDiffAt ℝ 1 (deriv g) p.2 := hg.derivWithin (by norm_num)
  have hf := ((hd.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt p
    (hasFDerivAt_snd (𝕜 := ℝ))).smul_const L
  dsimp only [Function.comp_apply] at hf
  rw [jetAt,he.eq_of_nhds,he.fderiv_eq,hf.fderiv]
  simp [et,er,L,vertical]

theorem on_open (hg : C1 a b g) (hd : C1 a b (deriv g)) :
    ContDiffOn ℝ 2 g (Ioo a b) := by
  have ho : IsOpen (Ioo a b) := isOpen_Ioo
  change ContDiffOn ℝ (1+1) _ _
  refine (contDiffOn_succ_iff_deriv_of_isOpen ho).mpr ⟨fun x hx =>
    (hg.diff _ (mem_Icc_of_Ioo hx)).differentiableWithinAt,by simp,?_⟩
  change ContDiffOn ℝ (0+1) _ _
  refine (contDiffOn_succ_iff_deriv_of_isOpen ho).mpr ⟨fun x hx =>
    (hd.diff _ (mem_Icc_of_Ioo hx)).differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  exact hd.contDeriv.mono Ioo_subset_Icc_self

def strip (a b : ℝ) : Set Plane := univ ×ˢ Ioo a b

def chart (g x b : ℝ → ℝ) : Areal := ⟨vertical g,vertical x,vertical b⟩

theorem regular {x y : ℝ → ℝ} (ha : 0 < a) (hab : a < b)
    (hg : ContDiffOn ℝ 2 g (Ioo a b)) (hx : ContDiffOn ℝ 2 x (Ioo a b))
    (hy : ContDiffOn ℝ 2 y (Ioo a b)) (hd : ∀ r ∈ Ioo a b, 0 < g r * y r + x r ^ 2) :
    (chart g x y).RegularOn (strip a b) := by
  have lift (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f (Ioo a b)) :
      ContDiffOn ℝ 2 (vertical f) (strip a b) :=
    hf.comp contDiff_snd.contDiffOn fun _ hs => hs.2
  exact ⟨isOpen_univ.prod isOpen_Ioo,isConnected_univ.prod (isConnected_Ioo hab),
    lift _ hg,lift _ hx,lift _ hy,fun _ hp => ha.trans hp.2.1,fun p hp => hd _ hp.2⟩

end SeedCore.V5.B4Curvature
