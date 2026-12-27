import SeedCore.V5.LiePotential.LieAParity
import SeedCore.V5.LiePotential.LieAInitial
import SeedCore.V5.YangMills.B1RestrictDeparture

/-!
# Dokładny zakres stałego Higgsa dla naprzemiennej symetrii

Przy sprzężeniu chiralnym gY ≠ 0 dwa sąsiednie węzły miałyby dawać
przeciwny znak tej samej reszty potencjału. Stąd zerowanie całego
dubletu. Materia niezerowa z Π(0) = 0 powoduje natychmiastowy ruch
pędu Higgsa. Wniosek dotyczy tej symetrii, nie każdego dubletu.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.V5.B1Restrict (scalarBalanced speed_departure)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {c : Couplings}
variable {P D : DiracField n}

theorem stagger_split_iff (he : ∀ a, Even (n a)) (hm : c.m + 3*c.r = 0) :
    (staggered (c := c) he hm).Split P D ↔
      ∀ x, axial (P x) = (paritySign x : ℂ) • P x ∧
        axial (D x) = -(paritySign x : ℂ) • D x := by
  have hh (x : Sites n) (p : DiracSpinor) :
      (paritySign x : ℂ) • (paritySign x : ℂ) • p = p := by
    rw [smul_smul, ← Complex.ofReal_mul, parity_square, Complex.ofReal_one, one_smul]
  change (∀ x, (paritySign x : ℂ) • axial (P x) = P x ∧
    (paritySign x : ℂ) • axial (D x) = - D x) ↔ _
  constructor
  · intro h x
    have hp := congrArg (fun p : DiracSpinor => (paritySign x : ℂ) • p) (h x).1
    have hd := congrArg (fun p : DiracSpinor => (paritySign x : ℂ) • p) (h x).2
    simpa only [hh, smul_neg, neg_smul] using And.intro hp hd
  · intro h x
    rw [(h x).1, (h x).2, neg_smul, smul_neg, hh, hh]
    exact ⟨rfl,rfl⟩

theorem stagger_balance (hu : normSq u = 1) (he : ∀ a, Even (n a))
    (hm : c.m + 3*c.r = 0) (hs : (staggered (c := c) he hm).Split P D) :
    scalarBalanced u c.lam c.v c.gY (join u P D) ↔
      ∀ x, 4*c.lam*(1 - c.v ^ 2) =
        -(c.gY * paritySign x) * (diracDensity (P x) + diracDensity (D x)) := by
  have h := (stagger_split_iff he hm).mp hs
  rw [(staggered (c := c) he hm).split_balance_iff hu hs]
  refine forall_congr' fun x => ?_
  have hi (p : DiracSpinor) (z : ℂ) :
      diracInner p (z • p) = z * (diracDensity p : ℂ) := by
    rw [← diracInner_self]
    simp only [diracInner, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right, mul_add]
  rw [(h x).1, (h x).2, hi, hi]
  apply iff_of_eq
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem stagger_rigidity (hu : normSq u = 1) (he : ∀ a, Even (n a))
    (hm : c.m + 3*c.r = 0) (hg : c.gY ≠ 0) (hs : (staggered (c := c) he hm).Split P D) :
    scalarBalanced u c.lam c.v c.gY (join u P D) ↔
      P = 0 ∧ D = 0 ∧ (c.lam = 0 ∨ c.v ^ 2 = 1) := by
  rw [stagger_balance hu he hm hs]
  have hz (X : DiracField n) (hX : ∀ x, diracDensity (X x) = 0) : X = 0 := by
    have h := field_bound X
    simp only [hX, Finset.sum_const_zero, Real.sqrt_zero] at h
    exact norm_le_zero_iff.mp h
  have hn (p : DiracSpinor) : 0 ≤ diracDensity p := by unfold diracDensity normSq; positivity
  constructor
  · intro h
    have h0 (x : Sites n) : diracDensity (P x) = 0 ∧ diracDensity (D x) = 0 := by
      have hxy := (h x).symm.trans (h (after 0 x))
      rw [parity_after he, mul_neg, neg_neg, neg_mul] at hxy
      have hh := mul_left_cancel₀ (mul_ne_zero hg (parity_ne x))
        ((mul_neg _ _).trans hxy)
      constructor <;> linarith [hn (P x), hn (D x), hn (P (after 0 x)), hn (D (after 0 x))]
    have hr := h 0
    rw [(h0 0).1, (h0 0).2, zero_add, mul_zero] at hr
    refine ⟨hz P fun x => (h0 x).1,hz D fun x => (h0 x).2,?_⟩
    rcases mul_eq_zero.mp hr with hl | hv
    · exact Or.inl ((mul_eq_zero.mp hl).resolve_left (by norm_num))
    · exact Or.inr (sub_eq_zero.mp hv).symm
  · rintro ⟨rfl,rfl,h | h⟩ x <;> simp [h, diracDensity, normSq]

/-- Brak bilansu wymusza ruch Π w czasie dodatnim dowolnie blisko zera. -/
theorem higgs_departure (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (s : JRState n) (hs : ¬ scalarBalanced u c.lam c.v c.gY s.1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ (orbit c q (axisLift u s) t).2.2 ≠ 0 := by
  let z := orbit c q (axisLift u s)
  let d := (momentumRate c q (axisConfig u s.1 s.2.1)).2
  have hn : d ≠ 0 := mt (higgs_axis_iff hu c q s.1 s.2.1).mp hs
  have hp := ((derivative_prod_iff _ _ _).mp
    ((derivative_prod_iff _ _ _).mp ((orbit_spec c q (axisLift u s)).2 0)).2).2
  rw [orbit_zero] at hp
  have hd : HasDerivAt (fun t => (z t).2.2) d 0 := hp
  let p : Mom n := (0,d)
  have he := (metric p).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0 : ℝ) (0 : Electric n)).prodMk hd)
  have h₀ : metric p (0,(z 0).2.2) = 0 := by
    rw [show z 0 = axisLift u s from orbit_zero _ _ _]
    exact map_zero (metric p)
  have hne : metric p p ≠ 0 :=
    (metric_pos p (fun h => hn (congrArg Prod.snd h))).ne'
  obtain ⟨t,ht,hl,hh⟩ := speed_departure (f := fun t => metric p (0,(z t).2.2))
    h₀ he hne hε
  refine ⟨t,ht,hl,?_⟩
  intro h
  apply hh
  change (z t).2.2 = 0 at h
  rw [h]
  exact map_zero (metric p)

end SeedCore.V5.LieA
