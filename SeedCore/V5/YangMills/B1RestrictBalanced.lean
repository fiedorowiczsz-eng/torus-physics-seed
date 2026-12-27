import SeedCore.V5.YangMills.B1RestrictAxial
import SeedCore.V5.YangMills.B1RestrictComponents
import SeedCore.V5.YangMills.B1RestrictLift
import SeedCore.V5.YangMills.B1RestrictChiral

/-!
# Dokładny bilans przy niezerowej oryginalnej masie chiralnej

Rodzina przestrzennie jednorodna z m = 0, A = 0 i E = 0 obejmuje
przykład neutralny o dwu wirujących składowych i czystą linię +q.
Dopuszczalny promień v jest powiązany z nierównowagą gęstości.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


variable {n : Fin 3 → ℕ} {u : SeedPair} {q gY : ℝ}

theorem axialMode_inner (ω ν : ℝ) (p d : SeedPair) (t : ℝ) :
    diracInner (axialMode ω p t) (axialMode ν d t) =
      (star (rot (ω * t)) * rot (ν * t)) * (2 * pairInner p d) := by
  simp only [diracInner, axialMode, Prod.smul_fst, Prod.smul_snd, pairInner_smul_left,
    pairInner_smul_right]
  rw [show star Complex.I = -Complex.I from Complex.conj_I]
  linear_combination -(rot (ν * t) * star (rot (ω * t)) * pairInner p d) * Complex.I_sq

theorem axialMode_orthogonal (ω ν : ℝ) (p d : SeedPair) (t : ℝ) :
    diracInner (axialMode ω p t) (axialMode ν d t) = 0 ↔ pairInner p d = 0 := by
  have h (s : ℝ) : rot s ≠ 0 := by
    intro he
    have hh := rot_star_mul_self s
    rw [he, mul_zero] at hh
    exact zero_ne_one hh
  rw [axialMode_inner, mul_eq_zero, or_iff_right (mul_ne_zero (star_ne_zero.mpr (h _)) (h _)),
    mul_eq_zero, or_iff_right (by norm_num : (2 : ℂ) ≠ 0)]

def imbalance (p d : SeedPair) : ℝ := 2 * (normSq d - normSq p)

theorem axialFamily_density (hu : normSq u = 1) (gY : ℝ) (p d : SeedPair) (t : ℝ)
    (x : Sites n) :
    jrDensity (axialFamily u gY p d t x) = 2 * (normSq p + normSq d) := by
  rw [axialFamily, join, jrDensity_mix hu, axialMode_density, axialMode_density, mul_add]

variable [∀ a, NeZero (n a)]

theorem axialFamily_gauss_iff (hu : normSq u = 1) (hq : q ≠ 0) (gY : ℝ)
    (p d : SeedPair) (b : Sites n → ℝ) (t : ℝ) :
    gaussLaw q (axisSite u b) (embed u q 0) (axisLinks u 0) (constantHiggs u) 0
      (axialFamily u gY p d t) ↔
      (∀ x, b x = imbalance p d) ∧ pairInner p d = 0 := by
  rw [show constantHiggs (n := n) u = fun _ => blochHiggs u from rfl, gauss_axis_iff hu hq,
    axialFamily, densityAligned_iff hu]
  refine and_congr ?_ ?_
  · rw [funext_iff]
    refine forall_congr' fun x => ?_
    have he : divergence (0 : LinkArray n) x = 0 := by simp [divergence, diff]
    simp only [jrGauss, he, join, jrChargeDensity_mix hu, axialMode_density, Pi.zero_apply,
      zero_sub, neg_eq_zero, sub_eq_zero, mul_right_inj' hq]
    unfold imbalance
    constructor <;> intro h <;> linarith
  · exact ⟨fun h => (axialMode_orthogonal _ _ _ _ _).mp (h 0),
      fun h _ => (axialMode_orthogonal _ _ _ _ _).mpr h⟩

theorem axialFamily_balance_iff (hu : normSq u = 1) (lam v gY : ℝ)
    (p d : SeedPair) (t : ℝ) :
    scalarBalanced (n := n) u lam v gY (axialFamily u gY p d t) ↔
      4 * lam * (1 - v ^ 2) = gY * imbalance p d ∧ (gY = 0 ∨ pairInner p d = 0) := by
  rw [axialFamily, scalarBalanced_iff hu]
  simp only [axialMode_fixed, diracInner_self, Complex.ofReal_re, axialMode_density,
    axialMode_orthogonal, imbalance, mul_sub]
  exact ⟨fun h => h 0, fun h _ => h⟩

theorem axialFamily_full_iff (hu : normSq u = 1) (hq : q ≠ 0) (lam v r gY : ℝ)
    (p d : SeedPair) (b : Sites n → ℝ) :
    (axisCanonical (n := n) u lam v 0 r gY q (axialFamily u gY p d) 0 0 ∧
      ∀ t, gaussLaw q (axisSite u b) (embed u q 0) (axisLinks u 0) (constantHiggs u) 0
        (axialFamily u gY p d t)) ↔
      pairInner p d = 0 ∧ (∀ x, b x = imbalance p d) ∧
        4 * lam * (1 - v ^ 2) = gY * imbalance p d := by
  rw [lift_iff hu hq (axialFamily_solution hu r gY q p d)]
  constructor
  · rintro ⟨⟨_,_,hh⟩,hg⟩
    obtain ⟨hb,hp⟩ := (axialFamily_gauss_iff hu hq _ _ _ _ _).mp (hg 0)
    exact ⟨hp,hb, ((axialFamily_balance_iff hu _ _ _ _ _ _).mp (hh 0)).1⟩
  · rintro ⟨hp,hb,hh⟩
    refine ⟨⟨?_,?_,fun _ => (axialFamily_balance_iff hu _ _ _ _ _ _).mpr ⟨hh, Or.inr hp⟩⟩,
      fun _ => (axialFamily_gauss_iff hu hq _ _ _ _ _).mpr ⟨hb,hp⟩⟩
    · intro t
      funext a c x
      exact flux_zero a c x
    · intro t a x K _
      rw [axial_current_zero (axialFamily_fixed u gY p d t),
        axial_current_zero (axialFamily_fixed u gY p d t), Pi.zero_apply, Pi.zero_apply, mul_zero]

/-- Przykład bez tła ważny przy każdym gY. -/
theorem axial_neutral (hu : normSq u = 1) (hq : q ≠ 0) (lam r gY : ℝ) :
    axisCanonical (n := n) u lam 1 0 r gY q (axialFamily u gY pole (0,1)) 0 0 ∧
    (∀ t, gaussLaw (n := n) q 0 (embed u q 0) (axisLinks u 0) (constantHiggs u) 0
      (axialFamily u gY pole (0,1) t)) ∧
    ∀ t (x : Sites n), jrDensity (axialFamily u gY pole (0,1) t x) = 4 := by
  have h := (axialFamily_full_iff (n := n) hu hq lam 1 r gY pole (0,1) 0).mpr
    (by norm_num [pairInner, imbalance, normSq, pole])
  have hz : axisSite (n := n) u 0 = 0 := by funext x; simp [axisSite]
  rw [hz] at h
  refine ⟨h.1,h.2,fun t x => ?_⟩
  rw [axialFamily_density hu]
  norm_num [normSq, pole]

/-- Czysta linia +q z tłem kompensującym. Zachowanie całej dynamiki
wymaga przesunięcia minimum potencjału. Nie jest to trajektoria L4. -/
theorem axial_pure_balanced (hu : normSq u = 1) (hq : q ≠ 0) (hg : gY ≠ 0)
    (r lam v : ℝ) (hh : 4 * lam * (1 - v ^ 2) = 2 * gY) :
    axisCanonical (n := n) u lam v 0 r gY q (axialFamily u gY 0 pole) 0 0 ∧
    (∀ t, gaussLaw (n := n) q (axisSite u (fun _ => 2)) (embed u q 0) (axisLinks u 0)
      (constantHiggs u) 0 (axialFamily u gY 0 pole t)) ∧
    ¬DiracMaxwellDynamics (n := n) 0 r q (fun t _ => axialMode gY pole t) 0 0 := by
  have h := (axialFamily_full_iff (n := n) hu hq lam v r gY 0 pole (fun _ => 2)).mpr
    (by norm_num [pairInner, imbalance, normSq, pole]; linarith)
  refine ⟨h.1,h.2,fun hD => ?_⟩
  have hd := axialFamily_solution (n := n) hu r gY q 0 pole
  have he (t : ℝ) : (fun _ : Sites n => axialMode (-gY) 0 t) = 0 := by
    funext x
    simp [axialMode]
  change embeddedJRMaxwell (n := n) u 0 r gY q (fun t =>
    join u (fun _ => axialMode (-gY) 0 t) (fun _ => axialMode gY pole t)) 0 0 at hd
  simp only [he] at hd
  have hz := plus_chiral_obstruction hu hg hd hD
  have hc : axialMode gY pole 0 = 0 := congrFun (congrFun hz 0) 0
  have hh' := axialMode_density gY pole 0
  rw [hc,pole_unit] at hh'
  norm_num [diracDensity, normSq] at hh'

end SeedCore.V5.B1Restrict
