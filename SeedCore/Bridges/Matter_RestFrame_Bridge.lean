import SeedCore.Bridges.Matter_InvariantMass_Bridge

/-!
The observer group consists of common complex linear changes preserving the full
wedge. It is not the time evolution of a single isolated SEED. A nonzero timelike
family has an explicit rest frame. In the null case zero is the infimum.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.Bridges.Matter_RestFrame_Bridge
open SeedCore L0_Seed
open SeedCore.Bridges.Matter_InvariantMass_Bridge
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

def Related (f g : ι → SeedPair) : Prop :=
  ∃ a b c d : ℂ, a * d - b * c = 1 ∧ ∀ i, g i = linearStep a b c d (f i)

def observed (f : ι → SeedPair) : Set ℝ :=
  {e | ∃ g, Related f g ∧ intensity g = e}

omit [Fintype ι] in
theorem related_self (f : ι → SeedPair) : Related f f :=
  ⟨1, 0, 0, 1, by norm_num, by intro i; simp [linearStep]⟩

omit [Fintype ι] in
theorem related_trans {f g h : ι → SeedPair} (hfg : Related f g) (hgh : Related g h) :
    Related f h := by
  obtain ⟨a,b,c,d,had,he⟩ := hfg
  obtain ⟨p,q,r,s,hps,hg⟩ := hgh
  refine ⟨p*a+q*c, p*b+q*d, r*a+s*c, r*b+s*d, ?_, ?_⟩
  · calc
      _ = (p*s-q*r)*(a*d-b*c) := by ring
      _ = 1 := by rw [had,hps,one_mul]
  · intro i
    rw [hg i, he i]
    apply Prod.ext <;> simp only [linearStep] <;> ring

theorem related_rest {f g : ι → SeedPair} (h : Related f g) : rest g = rest f := by
  obtain ⟨a,b,c,d,had,he⟩ := h
  rw [funext he]
  exact sl2c_invariant a b c d had f

theorem rest_lower_bound (f : ι → SeedPair) : rest f ∈ lowerBounds (observed f) := by
  rintro _ ⟨g,hg,rfl⟩
  rw [← related_rest hg]
  exact rest_le_intensity g

def shear (f : ι → SeedPair) (i : ι) : SeedPair :=
  ((f i).1 - coherence f / (downWeight f : ℂ) * (f i).2, (f i).2)

theorem shear_related (f : ι → SeedPair) : Related f (shear f) := by
  refine ⟨1, -(coherence f / (downWeight f : ℂ)), 0, 1, by simp, ?_⟩
  intro i
  simp [shear, linearStep, sub_eq_add_neg]

theorem shear_down (f : ι → SeedPair) : downWeight (shear f) = downWeight f := rfl

theorem shear_cross (f : ι → SeedPair) (h : 0 < downWeight f) : coherence (shear f) = 0 := by
  have hn : (downWeight f : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have hc : coherence (shear f) =
      coherence f - coherence f / (downWeight f : ℂ) * (downWeight f : ℂ) := by
    conv_lhs => unfold coherence
    rw [show (downWeight f : ℂ) = ∑ i, ((‖(f i).2‖ ^ 2 : ℝ) : ℂ) by
      simp only [downWeight, Complex.ofReal_sum]]
    conv_rhs => lhs; unfold coherence
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [shear]
    rw [sub_mul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [downWeight, Complex.ofReal_sum]
  rw [hc, div_mul_cancel₀ _ hn, sub_self]

def squeeze (t : ℝ) (f : ι → SeedPair) (i : ι) : SeedPair :=
  ((t : ℂ) * (f i).1, (t : ℂ)⁻¹ * (f i).2)

omit [Fintype ι] in
theorem squeeze_related (t : ℝ) (ht : 0 < t) (f : ι → SeedPair) : Related f (squeeze t f) := by
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨t, 0, 0, (t : ℂ)⁻¹, by simp [hn], ?_⟩
  intro i
  simp [squeeze, linearStep]

theorem squeeze_weights (t : ℝ) (f : ι → SeedPair) :
    upWeight (squeeze t f) = t ^ 2 * upWeight f ∧
    downWeight (squeeze t f) = (t ^ 2)⁻¹ * downWeight f := by
  simp only [upWeight, downWeight, squeeze, norm_mul, norm_inv, mul_pow, inv_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.mul_sum, and_self]

theorem squeeze_cross (t : ℝ) (ht : 0 < t) (f : ι → SeedPair) :
    coherence (squeeze t f) = coherence f := by
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [squeeze, map_mul, map_inv₀, Complex.conj_ofReal]
  field_simp

theorem can_choose_down (f : ι → SeedPair) (hf : 0 < intensity f)
    (b : ℝ) (hb : 0 < b) :
    ∃ g, Related f g ∧ coherence g = 0 ∧ downWeight g = b := by
  have : ∃ k, Related f k ∧ 0 < downWeight k := by
    by_cases h : 0 < downWeight f
    · exact ⟨f, related_self f, h⟩
    · let k := fun i => linearStep 0 (-1) 1 0 (f i)
      have hd : downWeight k = upWeight f := by simp [downWeight, k, linearStep, upWeight]
      refine ⟨k, ⟨0,-1,1,0,by norm_num, fun _ => rfl⟩, ?_⟩
      rw [hd]
      rw [intensity_components] at hf
      linarith
  obtain ⟨k,hk,hp⟩ := this
  let t := Real.sqrt (downWeight k / b)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hp hb)
  refine ⟨squeeze t (shear k), related_trans hk (related_trans (shear_related k)
    (squeeze_related t ht _)), ?_, ?_⟩
  · rw [squeeze_cross _ ht, shear_cross k hp]
  · rw [(squeeze_weights _ _).2, shear_down, show t ^ 2 = downWeight k / b from
        Real.sq_sqrt (div_pos hp hb).le, inv_div, div_mul_cancel₀ _ hp.ne']

/-- The diagonal entries become equal. The parameter is fixed by the determinant. -/
theorem rest_frame (f : ι → SeedPair) (h : 0 < rest f) :
    ∃ g, Related f g ∧ intensity g = rest f ∧ momentumSq g = 0 := by
  obtain ⟨g,hg,hc,hd⟩ := can_choose_down f (h.trans_le (rest_le_intensity f))
    (rest f / 2) (by linarith)
  have hdet := sq_rest g
  rw [invariantSq_gram, gramDet, related_rest hg, hd, hc, norm_zero] at hdet
  have hu : upWeight g = rest f / 2 := by
    apply mul_right_cancel₀ h.ne'
    nlinarith
  have he : intensity g = rest f := by rw [intensity_components, hu, hd]; ring
  exact ⟨g, hg, he, (rest_eq_intensity_iff g).mp ((related_rest hg).trans he.symm)⟩

theorem rest_minimum (f : ι → SeedPair) (h : 0 < rest f) : IsLeast (observed f) (rest f) := by
  obtain ⟨g,hg,he,_⟩ := rest_frame f h
  exact ⟨⟨g,hg,he⟩, rest_lower_bound f⟩

theorem frame_infimum (f : ι → SeedPair) : IsGLB (observed f) (rest f) := by
  rcases (rest_nn f).eq_or_lt with h | h
  · refine ⟨rest_lower_bound f, ?_⟩
    intro b hb
    by_contra! hlt
    have hb' : 0 < b := h.trans_lt hlt
    have hne : 0 < intensity f := hb'.trans_le (hb ⟨f,related_self f,rfl⟩)
    obtain ⟨g,hg,hc,hd⟩ := can_choose_down f hne (b / 2) (by linarith)
    have hdet := sq_rest g
    rw [invariantSq_gram, gramDet, related_rest hg, ← h, hd, hc, norm_zero] at hdet
    have hu : upWeight g = 0 := by
      apply mul_right_cancel₀ hb'.ne'
      nlinarith
    have hbg : b ≤ intensity g := hb ⟨g,hg,rfl⟩
    rw [intensity_components,hu,hd] at hbg
    linarith
  · exact (rest_minimum f h).isGLB

theorem rest_from_observers (f : ι → SeedPair) : sInf (observed f) = rest f :=
  (frame_infimum f).csInf_eq ⟨intensity f, f, related_self f, rfl⟩

/-- The nonzero null case admits no observer attaining the infimum. -/
theorem null_no_rest_frame (f : ι → SeedPair) (hp : 0 < intensity f) (hn : rest f = 0) :
    rest f ∉ observed f := by
  rintro ⟨g, ⟨a,b,c,d,hdet,he⟩, hg⟩
  have hz : ∀ i, g i = 0 := by
    intro i
    have hni := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => show 0 ≤ normSq (g j) from add_nonneg (sq_nonneg _) (sq_nonneg _))).mp
      (hg.trans hn) i (Finset.mem_univ _)
    unfold normSq at hni
    apply Prod.ext
    · change (g i).1 = 0
      exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(g i).2‖])
    · change (g i).2 = 0
      exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(g i).1‖])
  have hf (i : ι) : f i = 0 := by
    have hi : linearStep d (-b) (-c) a (g i) = f i := by
      rw [he i]
      apply Prod.ext <;> simp only [linearStep]
      · linear_combination (f i).1 * hdet
      · linear_combination (f i).2 * hdet
    rw [← hi, hz]
    simp [linearStep]
  simp [intensity, hf, normSq] at hp

end SeedCore.Bridges.Matter_RestFrame_Bridge
