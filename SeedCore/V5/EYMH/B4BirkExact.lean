import SeedCore.V5.EYMH.B4BirkConverse
import SeedCore.V5.EYMH.B4BirkNormal

/-! Exact vacuum and electrovacuum solutions, checked through all tensor entries. -/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk.Areal

open Filter Topology

variable {m : Areal} {U : Set Plane} {p : Plane} {M k : ℝ}

/-- Covers both time-reparametrized diagonal metrics and regular null coordinates.
The assumptions describe the explicit entries of the metric, not its derivatives. -/
theorem explicit_solves (h : m.RegularOn U) (l b : ℝ → ℝ) (c : ℝ)
    (ha : m.A = fun q => l q.1 * rn M k q.2) (hx : m.X = fun _ => c)
    (hb : m.B = fun q => b q.2) (hd : ∀ q ∈ U, m.D q = l q.1)
    (hc : c = 0 ∨ l = fun _ => 1) : m.Solves k U := by
  have har (q : Plane) (hq : q ∈ U) :
      fderiv ℝ m.A q er = l q.1 * rnPrime M k q.2 := by
    apply radial_coordinate (h.smooth hq).da
    rw [ha]
    exact (rn_deriv M k (h.radius q hq).ne').const_mul (l q.1)
  have hbt (q : Plane) (hq : q ∈ U) : fderiv ℝ m.B q et = 0 := by
    apply time_coordinate (h.smooth hq).db
    rw [hb]
    exact hasDerivAt_const q.1 (b q.2)
  intro q hq θ hθ
  have hs := h.smooth hq
  have hev : ∀ᶠ s in 𝓝 q.2, (q.1, s) ∈ U :=
    (show ContinuousAt (fun s : ℝ => (q.1, s)) q.2 from
      continuousAt_const.prodMk continuousAt_id).eventually (h.isOpen.mem_nhds hq)
  have hew : ∀ᶠ s in 𝓝 q.1, (s, q.2) ∈ U :=
    (show ContinuousAt (fun s : ℝ => (s, q.2)) q.1 from
      continuousAt_id.prodMk continuousAt_const).eventually (h.isOpen.mem_nhds hq)
  have hdet : fderiv ℝ m.D q er = 0 := by
    apply radial_coordinate hs.dD
    apply (hasDerivAt_const q.2 (l q.1)).congr_of_eventuallyEq
    filter_upwards [hev] with s hss
    exact hd _ hss
  have hxr : fderiv ℝ m.X q er = 0 := by simp [hx]
  have hdt : fderiv ℝ m.A q er * m.B q + m.A q * fderiv ℝ m.B q er = 0 := by
    rw [hs.det_deriv, hxr, mul_zero, add_zero] at hdet
    exact hdet
  have hz : (m.data q θ).RNJet M k := by
    constructor
    · change m.F q = rn M k q.2
      have hl : l q.1 ≠ 0 := (hd q hq) ▸ (h.lorentz q hq).ne'
      rw [F, hd q hq, ha]
      exact mul_div_cancel_left₀ _ hl
    · change fderiv ℝ m.A q er = m.D q * _
      rw [hd q hq]
      exact har q hq
    · change fderiv ℝ (fderiv ℝ m.A) q er er = m.D q * rnDoublePrime M k q.2
      rw [hd q hq]
      apply second_radial_coordinate hs.a
      apply ((rn_second M k (h.radius q hq).ne').const_mul (l q.1)).congr_of_eventuallyEq
      filter_upwards [hev] with s hss
      exact har _ hss
    · change m.X q * fderiv ℝ m.A q et = 0
      rcases hc with rfl | rfl
      · simp [hx]
      · have hat : fderiv ℝ m.A q et = 0 := by
          apply time_coordinate hs.da
          rw [ha]
          exact hasDerivAt_const q.1 ((1 : ℝ) * rn M k q.2)
        rw [hat, mul_zero]
    · change fderiv ℝ m.X q et = 0
      simp [hx]
    · exact hxr
    · change fderiv ℝ (fderiv ℝ m.X) q et er = 0
      apply second_time_coordinate hs.x
      simp only [hx, fderiv_const_apply, zero_apply]
      exact hasDerivAt_const q.1 (0 : ℝ)
    · exact hbt q hq
    · change fderiv ℝ (fderiv ℝ m.B) q et et = 0
      apply second_time_coordinate hs.b
      apply (hasDerivAt_const q.1 (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [hew] with s hss
      exact hbt _ hss
    · exact hdt
  exact hz.equation (h.point hq hθ)

/-- The arbitrary positive time factor multiplies `-g_tt`. -/
def scaled (l : ℝ → ℝ) (M k : ℝ) : Areal :=
  ⟨fun q => l q.1 * rn M k q.2, fun _ => 0, fun q => 1 / rn M k q.2⟩

theorem scaled_D (l : ℝ → ℝ) (hf : rn M k p.2 ≠ 0) : (scaled l M k).D p = l p.1 := by
  simp only [D, scaled]
  field_simp
  ring

theorem scaled_regular {l : ℝ → ℝ} (hl : ContDiff ℝ 2 l) (hlp : ∀ q ∈ U, 0 < l q.1)
    (ho : IsOpen U) (hc : IsConnected U) (hr : ∀ q ∈ U, 0 < q.2)
    (hf : ∀ q ∈ U, rn M k q.2 ≠ 0) : (scaled l M k).RegularOn U := by
  have hs := RN_contDiff M k hr
  refine ⟨ho, hc, (hl.comp contDiff_fst).contDiffOn.mul hs, contDiffOn_const,
    contDiffOn_const.div hs hf, hr, fun q hq => ?_⟩
  rw [scaled_D l (hf q hq)]
  exact hlp q hq

theorem scaled_solves {l : ℝ → ℝ} (h : (scaled l M k).RegularOn U) :
    (scaled l M k).Solves k U := by
  apply explicit_solves (M := M) h l (fun s => 1 / rn M k s) 0 rfl rfl rfl _ (Or.inl rfl)
  intro q hq
  apply scaled_D
  intro hn
  have he := h.lorentz q hq
  simp [D, scaled, hn] at he

theorem canonical_scaled (M k : ℝ) : canonical M k = scaled (fun _ => 1) M k := by
  simp [canonical, scaled]

theorem canonical_regular (ho : IsOpen U) (hc : IsConnected U) (hr : ∀ q ∈ U, 0 < q.2)
    (hf : ∀ q ∈ U, rn M k q.2 ≠ 0) : (canonical M k).RegularOn U := by
  rw [canonical_scaled]
  exact scaled_regular contDiff_const (fun _ _ => one_pos) ho hc hr hf

theorem canonical_solves (h : (canonical M k).RegularOn U) : (canonical M k).Solves k U := by
  rw [canonical_scaled] at h ⊢
  exact scaled_solves h

@[simp] theorem null_D (M k : ℝ) (p : Plane) : (nullCanonical M k).D p = 1 := by
  simp [D, nullCanonical]

theorem null_regular (M k : ℝ) (ho : IsOpen U) (hc : IsConnected U) (hr : ∀ q ∈ U, 0 < q.2) :
    (nullCanonical M k).RegularOn U :=
  ⟨ho, hc, RN_contDiff M k hr, contDiffOn_const, contDiffOn_const, hr, by simp⟩

theorem null_solves (h : (nullCanonical M k).RegularOn U) : (nullCanonical M k).Solves k U := by
  refine explicit_solves (M := M) h (fun _ => 1) (fun _ => 0) 1 ?_ rfl rfl
    (fun q _ => null_D M k q) (Or.inr rfl)
  funext q
  simp [nullCanonical]

end SeedCore.V5.B4Birk.Areal
