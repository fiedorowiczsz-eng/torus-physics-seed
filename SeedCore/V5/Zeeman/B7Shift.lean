import SeedCore.V5.Zeeman.B7Even
import SeedCore.V5.Zeeman.B7Bond

/-!
The energy derivative in a fixed state is a signed sum of oriented link
currents. The slope of a simple level agrees with it. For pure SU(2)
and traceless Hermitian Higgs, each such number current vanishes locally,
even when the full Wilson operator has a nonzero derivative.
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

open SeedCore.L5_SpinorLLLAndChiralHF
open SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
namespace SeedCore.V5.B7Zeeman
variable {n : Fin 3 → ℕ}

open B7Field B7Reversal

theorem scalar_variation (d : ℝ) (z : ℂ) :
    HasDerivAt (fun B => (rot (B*d) * z).re) (d * -z.im) 0 := by
  have he : (fun B => (rot (B*d) * z).re) =
      fun B => Real.cos (B*d) * z.re - Real.sin (B*d) * z.im := by
    funext B
    simp only [rot,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im]
    ring
  rw [he]
  have h := (hasDerivAt_id' (0:ℝ)).mul_const d
  exact ((h.cos.mul_const z.re).sub (h.sin.mul_const z.im)).congr_deriv (by simp)

theorem fixed_expectation {f : ℝ → DoubletField n} {v u : DoubletField n}
    (h : HasDerivAt f v 0) : HasDerivAt (fun B => (pair u (f B)).re) (pair u v).re 0 := by
  let L : DoubletField n →L[ℝ] B7Field.Space n :=
    encode.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  have hf : HasDerivAt (fun B => encode (f B)) (encode v) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 h
  have he := (hasDerivAt_const (0:ℝ) (encode u)).inner ℂ hf
  simp only [inner_zero_left,add_zero,inner_eq] at he
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 he

variable [∀ a, NeZero (n a)]

theorem full_variation (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (D : LinkArray n) (u : DoubletField n) :
    HasDerivAt (fun B => (pair u (family m r gY U Φ D B u)).re)
      (dotLinks D (jrNumberCurrent r U u)) 0 := by
  have he (B : ℝ) : (pair u (family m r gY U Φ D B u)).re =
      (∑ x, (jrInner (u x) (onsite m r gY (Φ x) (u x))).re) +
      ∑ a, ∑ x, (rot (B * D a x) * bondAt r U u a x).re := by
    rw [pair,Complex.re_sum]
    change jrEnergy m r gY (phaseLinks U D B) Φ u = _
    rw [jrEnergy_decomp]
    simp only [bondAt,jrBond,phaseLinks,actSpinor_smul,jrInner_smul]
  simp_rw [he,dotLinks,jrNumber_eval]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      scalar_variation (D a x) (bondAt r U u a x)).const_add _

theorem observed_slope (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (D : LinkArray n) (u : DoubletField n) :
    (pair u (deriv (fun B => family m r gY U Φ D B u) 0)).re =
      dotLinks D (jrNumberCurrent r U u) :=
  (fixed_expectation (u := u) (((family_smooth m r gY U Φ D u).differentiable
    (by decide)) 0).hasDerivAt).unique (full_variation m r gY U Φ D u)

theorem chiral_level (m r gY E : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (hΦ : ∀ x, (Φ x)ᴴ = Φ x) (D : LinkArray n) (u : DoubletField n)
    (hs : SimpleAt (jrDiracH m r gY U Φ) E u) {σ : ℝ} (hσ : σ^2 = 1) (hc : signState σ u) :
    ∃ e v, FieldBranch ω (family m r gY U Φ D) 0 E u e v ∧
      HasDerivAt e (r * σ * dotLinks D (orbital U u)) 0 ∧
      (deriv e 0 ≠ 0 ↔ r ≠ 0 ∧ dotLinks D (orbital U u) ≠ 0) := by
  obtain ⟨e,v,hb,hf,_⟩ := branch m r gY E U Φ hΦ D u hs
  rw [observed_slope] at hf
  refine ⟨e,v,hb,?_,by rw [hf.deriv,current_iff hσ hc]⟩
  rw [← slope_chiral hσ hc]
  exact hf

theorem no_local_current (m r gY E : ℝ) {U : NonAbelianLinks n 2}
    (hU : ∀ a x, twist (U a x) = U a x) (Φ : Sites n → Mat2)
    (hΦ : ∀ x, (Φ x)ᴴ = Φ x) (ht : ∀ x, (Φ x).trace = 0)
    (u : DoubletField n) (hs : SimpleAt (jrDiracH m r gY U Φ) E u) :
    jrNumberCurrent r U u = 0 := by
  funext a x
  let D : LinkArray n := fun i y => if i = a ∧ y = x then 1 else 0
  obtain ⟨_,_,_,_,_,hz⟩ := analytic_even m r gY E hU Φ hΦ ht D u hs
  have he := (observed_slope m r gY U Φ D u).symm
  rw [hz,Complex.zero_re] at he
  simpa [dotLinks,D,ite_and] using he

theorem no_local_orbit (m r gY E : ℝ) {U : NonAbelianLinks n 2}
    (hU : ∀ a x, IsSU2Mat (U a x)) (Z : Sites n → SeedPair) (u : DoubletField n)
    (hs : SimpleAt (jrDiracH m r gY U (fun x => blochHiggs (Z x))) E u)
    {σ : ℝ} (hσ : σ^2 = 1) (hc : signState σ u) (hr : r ≠ 0) :
    orbital U u = 0 := by
  have hi := no_local_current m r gY E (fun a x => twist_unit (hU a x)) _
    (fun x => blochHiggs_hermitian (Z x)) (fun x => blochHiggs_traceless (Z x)) u hs
  have hn : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  funext a x
  exact (mul_eq_zero.mp ((current_chiral hσ hc r U a x).symm.trans
    (congrFun (congrFun hi a) x))).resolve_left (mul_ne_zero hr hn)

end SeedCore.V5.B7Zeeman
