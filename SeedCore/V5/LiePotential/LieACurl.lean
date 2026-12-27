import SeedCore.V5.YangMills.B1YMSpatial
import SeedCore.V5.YangMills.B1RestrictFlux

/-!
# Liniowa rotacja w przestrzeni koloru

Pary uporządkowane liczą każdą ścianę dwukrotnie. Stąd czynnik 1/4 w
energii. Sumowanie przez części nie wymaga różnych końców krawędzi.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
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
open SeedCore.V5.B1Restrict (Faces faceSum faceSum_swap faceSum_nonneg faceSum_zero_iff)
open scoped ENat

variable {n : Fin 3 → ℕ}

def edgeForm (D A : Electric n) : ℝ := ∑ a, ∑ x, colorMetric (D a x) (A a x)

theorem colorMetric_comm (K L : Color) : colorMetric K L = colorMetric L K :=
  trPair_comm _ _

theorem colorMetric_apply (K L : Color) : colorMetric K L = trPair K.val L.val := rfl

variable [∀ a, NeZero (n a)]

/-- Rzeczywista 2-forma o wartościach w algebrze, bez brania kąta. -/
def fieldFlux (A : Electric n) (a b : Fin 3) (x : Sites n) : Color :=
  A a x + A b (after a x) - A a (after b x) - A b x

theorem fieldFlux_skew (A : Electric n) (a b : Fin 3) (x : Sites n) :
    fieldFlux A a b x = -fieldFlux A b a x := by
  unfold fieldFlux
  abel

/-- Operator CᵀC przy metryce półśladu, gdzie C = fieldFlux. -/
def curlForce (A : Electric n) : Electric n := fun a x =>
  ∑ b, (fieldFlux A a b x - fieldFlux A a b (before b x))

def magEnergy (A : Electric n) : ℝ :=
  faceSum (fun a b x => colorMetric (fieldFlux A a b x) (fieldFlux A a b x)) / 4

theorem magEnergy_nonneg (A : Electric n) : 0 ≤ magEnergy A :=
  div_nonneg (faceSum_nonneg fun _ _ _ => trPair_nonneg _) (by norm_num)

theorem magEnergy_zero_iff (A : Electric n) : magEnergy A = 0 ↔ fieldFlux A = 0 := by
  rw [magEnergy, div_eq_zero_iff, or_iff_left (by norm_num : (4 : ℝ) ≠ 0),
    faceSum_zero_iff (F := fun a b x => colorMetric (fieldFlux A a b x) (fieldFlux A a b x))
      (fun a b x => trPair_nonneg (fieldFlux A a b x))]
  constructor
  · intro h
    funext a b x
    by_contra hn
    exact (trPair_pos hn).ne' (h a b x)
  · intro h a b x
    rw [h]
    simp

theorem magEnergy_smooth {k : WithTop ℕ∞} :
    ContDiff ℝ k (magEnergy (n := n)) := by
  unfold magEnergy faceSum
  refine ContDiff.div_const (ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
    ContDiff.sum fun x _ => ?_) 4
  have h : ContDiff ℝ k (fun A : Electric n => fieldFlux A a b x) := by
    unfold fieldFlux
    fun_prop
  exact (colorMetric.contDiff.comp h).clm_apply h

theorem curlForce_pair (D A : Electric n) :
    2 * edgeForm D (curlForce A) =
      faceSum (fun a b x => colorMetric (fieldFlux D a b x) (fieldFlux A a b x)) := by
  let G : Faces n := fun a b x =>
    colorMetric (D a x - D a (after b x)) (fieldFlux A a b x)
  have he : edgeForm D (curlForce A) = faceSum G := by
    unfold edgeForm faceSum curlForce
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have ht : (∑ x, colorMetric (D a x) (fieldFlux A a b (before b x))) =
        ∑ x, colorMetric (D a (after b x)) (fieldFlux A a b x) := by
      rw [← Equiv.sum_comp (translation (n := n) b)]
      refine Finset.sum_congr rfl fun x _ => ?_
      change colorMetric (D a (after b x)) (fieldFlux A a b (before b (after b x))) = _
      rw [before_after]
    simp only [G, map_sub, _root_.sub_apply, Finset.sum_sub_distrib, ht]
  rw [two_mul, he]
  calc
    faceSum G + faceSum G = faceSum G + faceSum (fun a b x => G b a x) := by
      rw [faceSum_swap]
    _ = _ := by
      simp only [faceSum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun x _ => ?_
      dsimp only [G]
      rw [fieldFlux_skew A b a x, map_neg]
      have hD : fieldFlux D a b x =
          (D a x - D a (after b x)) - (D b x - D b (after a x)) := by
        unfold fieldFlux
        abel
      rw [hD, ← sub_eq_add_neg, map_sub colorMetric (D a x - D a (after b x))
        (D b x - D b (after a x))]
      rfl

theorem fieldFlux_rate {A : ℝ → Electric n} {D : Electric n} {t : ℝ}
    (hd : HasDerivAt A D t) (a b : Fin 3) (x : Sites n) :
    HasDerivAt (fun s => fieldFlux (A s) a b x) (fieldFlux D a b x) t := by
  have h (i : Fin 3) (y : Sites n) := hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) y
  exact (((h a x).add (h b (after a x))).sub (h a (after b x))).sub (h b x)

theorem magEnergy_rate {A : ℝ → Electric n} {D : Electric n} {t : ℝ}
    (hd : HasDerivAt A D t) :
    HasDerivAt (fun s => magEnergy (A s)) (edgeForm D (curlForce (A t))) t := by
  have h (a b : Fin 3) (x : Sites n) :
      HasDerivAt (fun s => colorMetric (fieldFlux (A s) a b x) (fieldFlux (A s) a b x))
        (2 * colorMetric (fieldFlux D a b x) (fieldFlux (A t) a b x)) t := by
    have hF := color_deriv_iff.mp (fieldFlux_rate hd a b x)
    refine (trPair_rate hF hF).congr_deriv ?_
    rw [trPair_comm (fieldFlux (A t) a b x).val, two_mul, colorMetric_apply]
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun x _ => h a b x).div_const 4).congr_deriv ?_
  simp only [← Finset.mul_sum]
  have hp := curlForce_pair D (A t)
  unfold faceSum at hp
  rw [← hp]
  ring

end SeedCore.V5.LieA
