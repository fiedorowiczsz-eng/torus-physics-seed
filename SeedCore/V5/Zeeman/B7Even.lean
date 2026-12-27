import SeedCore.V5.Zeeman.B7Reflection
import SeedCore.V5.Zeeman.B7Curved
import SeedCore.L5_JRCurrent

/-!
Scalar probe through all links at once, with arbitrary real link profile D.
The unperturbed SU(2) background may be fully inhomogeneous. Simplicity
is an explicit test at one field, not a regularity assumption on any state.
-/
set_option autoImplicit false
noncomputable section

open scoped InnerProductSpace ContDiff Topology Matrix
open Filter SID_Canonical.Act0_UnifiedPrimitives
open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_CurvedJRAndLandauG2
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)

namespace SeedCore.V5.B7Reversal
variable {n : Fin 3 → ℕ}

open B7Field
open SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent

theorem branch_even {H : ℝ → FieldOp n} {E : ℝ} {u : DoubletField n}
    {e : ℝ → ℝ} {v : ℝ → DoubletField n} {k : ℕ∞ω}
    (h : FieldBranch k H 0 E u e v) (hs : ∀ B w, reflect (H B w) = H (-B) (reflect w)) :
    ∀ᶠ B in 𝓝 (0:ℝ), e (-B) = e B := by
  have hc : Tendsto (fun B => (-B,(e B:ℂ))) (𝓝 (0:ℝ)) (𝓝 (0,(E:ℂ))) := by
    have hh := (Complex.continuous_ofReal.continuousAt.comp h.value_reg.continuousAt).tendsto
    have hi : Tendsto (fun B : ℝ => -B) (𝓝 0) (𝓝 0) := by
      have hh₀ : Tendsto (fun B : ℝ => -B) (𝓝 0) (𝓝 (-0)) := continuous_neg.continuousAt
      rwa [neg_zero] at hh₀
    rw [← h.value]
    exact hi.prodMk_nhds hh
  filter_upwards [h.eigen,h.overlap,hc.eventually h.isolated] with B he ho ha
  have hv : v B ≠ 0 := by
    intro hz
    rw [hz,← inner_eq,map_zero,inner_zero_right] at ho
    exact zero_ne_one ho
  have hf : H (-B) (reflect (v B)) = (e B : ℂ) • reflect (v B) := by
    rw [← hs,he,reflect_smul]
    simp
  exact Complex.ofReal_injective (ha _ (reflect_ne hv) hf).1.symm

theorem even_zero {e : ℝ → ℝ} {c : ℝ} (hd : HasDerivAt e c 0)
    (he : ∀ᶠ B in 𝓝 (0:ℝ), e (-B) = e B) : c = 0 := by
  have hx₀ : HasDerivAt (fun B : ℝ => -B) (-1) 0 := (hasDerivAt_id' 0).neg
  have hh : HasDerivAt (fun B => e (-B)) ((-1:ℝ) • c) 0 :=
    (show HasDerivAt e c (-(0:ℝ)) by simpa using hd).scomp (0:ℝ) hx₀
  have hx := (hh.congr_of_eventuallyEq (show e =ᶠ[𝓝 0] (fun B => e (-B)) from he.mono (fun _ h => h.symm))).unique hd
  rw [smul_eq_mul] at hx
  linarith

theorem rot_smooth (d : ℝ) : ContDiff ℝ ω (fun B => rot (B*d)) := by
  unfold rot
  have ho : ContDiff ℝ ω ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  exact (ho.comp (show ContDiff ℝ ω (fun B => Real.cos (B*d)) by fun_prop)).add
    (contDiff_const.mul (ho.comp (show ContDiff ℝ ω (fun B => Real.sin (B*d)) by fun_prop)))

theorem rot_bar (B d : ℝ) : star (rot (B*d)) = rot (B*(-d)) := by
  rw [SeedAlternatives.rot_reverse,mul_neg]

variable [∀ a, NeZero (n a)]

def family (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (D : LinkArray n) (B : ℝ) : FieldOp n := jrDiracH m r gY (phaseLinks U D B) Φ

theorem family_smooth (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (D : LinkArray n) (u : DoubletField n) : ContDiff ℝ ω (fun B => family m r gY U Φ D B u) := by
  apply contDiff_pi.mpr
  intro x
  simp only [family,jrDiracH_hopping,phaseLinks,Matrix.conjTranspose_smul,actSpinor_smul,rot_bar]
  apply contDiff_const.add
  refine ContDiff.const_smul ((2:ℂ)⁻¹) ?_
  apply ContDiff.sum
  intro a _
  exact ((rot_smooth _).smul_const _).add ((rot_smooth _).smul_const _)

theorem branch (m r gY E : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (hΦ : ∀ x, (Φ x)ᴴ = Φ x) (D : LinkArray n) (u : DoubletField n)
    (hs : SimpleAt (jrDiracH m r gY U Φ) E u) :
    ∃ e v, FieldBranch ω (family m r gY U Φ D) 0 E u e v ∧
      HasDerivAt e (pair u (deriv (fun B => family m r gY U Φ D B u) 0)).re 0 ∧
      ((deriv e 0 : ℝ) : ℂ) = pair u (deriv (fun B => family m r gY U Φ D B u) 0) := by
  have hz : family m r gY U Φ D 0 = jrDiracH m r gY U Φ := by
    rw [family,phaseLinks_zero]
  have hs' : SimpleAt (family m r gY U Φ D 0) E u := by rw [hz]; exact hs
  exact rellich (k := ω) (by decide)
    (fun w => (family_smooth m r gY U Φ D w).contDiffAt)
    (fun B => jrDiracH_hermitian _ _ _ _ _ hΦ) hs'.1 hs'.2.1 hs'.2.2

/-- The locally isolated level is even, without any chirality requirement.
An arbitrary chiral vector in a degenerate eigenspace is not covered. -/
theorem analytic_even (m r gY E : ℝ) {U : NonAbelianLinks n 2}
    (hU : ∀ a x, twist (U a x) = U a x) (Φ : Sites n → Mat2)
    (hΦ : ∀ x, (Φ x)ᴴ = Φ x) (ht : ∀ x, (Φ x).trace = 0)
    (D : LinkArray n) (u : DoubletField n) (hs : SimpleAt (jrDiracH m r gY U Φ) E u) :
    ∃ e v, FieldBranch ω (family m r gY U Φ D) 0 E u e v ∧
      (∀ᶠ B in 𝓝 (0:ℝ), e (-B) = e B) ∧ HasDerivAt e 0 0 ∧
      pair u (deriv (fun B => family m r gY U Φ D B u) 0) = 0 := by
  obtain ⟨e,v,hb,hf,hg⟩ := branch m r gY E U Φ hΦ D u hs
  have he := branch_even hb (phase_reflected m r gY hU hΦ ht D)
  rw [even_zero hf he] at hf
  exact ⟨e,v,hb,he,hf,by rw [← hg,hf.deriv,Complex.ofReal_zero]⟩

theorem su2_simple (m r gY E : ℝ) {U : NonAbelianLinks n 2}
    (hU : ∀ a x, IsSU2Mat (U a x)) (Z : Sites n → SeedPair)
    (D : LinkArray n) (u : DoubletField n)
    (hs : SimpleAt (jrDiracH m r gY U (fun x => blochHiggs (Z x))) E u) :
    ∃ e v, FieldBranch ω (family m r gY U (fun x => blochHiggs (Z x)) D) 0 E u e v ∧
      (∀ᶠ B in 𝓝 (0:ℝ), e (-B) = e B) ∧ HasDerivAt e 0 0 := by
  obtain ⟨e,v,hb,hf,hg,_⟩ := analytic_even m r gY E (fun a x => twist_unit (hU a x))
    _ (fun x => blochHiggs_hermitian (Z x)) (fun x => blochHiggs_traceless (Z x)) D u hs
  exact ⟨e,v,hb,hf,hg⟩

end SeedCore.V5.B7Reversal
