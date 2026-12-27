import SeedCore.V5.Charge.ChargeCShiftedPair
import SeedCore.V5.Charge.ChargeCMinimum

/-!
# Normalizacja liczby i prądu na każdej z dwóch kopii

Wybrany spinor otrzymuje po jednej linii koloru w dwóch smakach
tego samego ładunku. Dla dowolnego potencjału t odtwarzamy dokładnie
współczynnik prądu przy dodatniej wadze w.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {ι : Type} [Fintype ι] {q : ℝ} {d : Model ι} {i j : ι} {u : SeedPair}

theorem copies_number (hu : normSq u = 1) (hij : i ≠ j) (p : DiracSpinor) :
    d.weight * ∑ k, jrDensity (pairCopies d u i j p k) = diracDensity p := by
  rw [copies_sum (d := d) (u := u) hij p (fun _ X => jrDensity X)
    (fun _ => (density_zero_iff _).mpr rfl),jrDensity_mix hu,jrDensity_mix hu,
    (spin_zero_iff _).mpr rfl,scaled_spin_density,add_zero,zero_add]
  linear_combination diracDensity p * copy_normalization d

theorem signal_scale (q t c : ℝ) (p v : DiracSpinor) :
    linkSignal q (diracInner ((c : ℂ) • p) ((c : ℂ) • v)) t =
      c^2 * linkSignal q (diracInner p v) t := by
  rw [spin_scale_left,spin_scale_right,Complex.star_def,Complex.conj_ofReal,linkSignal,linkSignal]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem signal_left_zero (a t : ℝ) (Y : IsoSpinor) :
    linkSignal a (jrInner 0 Y) t = 0 := by
  simp [linkSignal,jrInner,diracInner,pairInner]

theorem copies_signal (hu : normSq u = 1) (hij : i ≠ j) (hi : d.Q i = q) (hj : d.Q j = q)
    (r s : ℝ) (a : Fin 3) (p v : DiracSpinor) (t : ℝ) :
    d.weight * ∑ k, linkSignal (d.Q k) (jrInner (pairCopies d u i j p k)
      (onSpin (hop r s a) (pairCopies d u i j v k))) t =
    linkSignal q (diracInner p (hop r s a v)) t := by
  have hz : hop r s a 0 = 0 := by
    simpa only [zero_smul,add_zero] using hop_linear r s a 0 0 0 0
  have he : diracInner 0 0 = 0 := by simp [diracInner,pairInner]
  have hx : pairCopies d u i j v i = mix u ((copyScale d : ℂ) • v) 0 := by simp [pairCopies]
  have hy : pairCopies d u i j v j = mix u 0 ((copyScale d : ℂ) • v) := by
    simp [pairCopies,hij.symm]
  rw [copies_sum (d := d) (u := u) hij p
    (fun k X => linkSignal (d.Q k) (jrInner X (onSpin (hop r s a) (pairCopies d u i j v k))) t)
    (fun k => signal_left_zero _ _ _),hi,hj,hx,hy]
  simp only [onSpin_mix (hop_linear _ _ _),hz,jrInner_mix hu,he,zero_add,add_zero,
    hop_spin_scale,signal_scale]
  linear_combination linkSignal q (diracInner p (hop r s a v)) t * copy_normalization d

theorem sum_disjoint_link {L R : Branch ι} (hq : q ≠ 0)
    (hl : Carries d (-q) L) (hr : Carries d q R)
    (f : ι → IsoSpinor → IsoSpinor → ℝ) (hf : ∀ i, f i 0 0 = 0) (p v p' v' : DiracSpinor) :
    (∑ k, f k (L p k + R v k) (L p' k + R v' k)) =
    (∑ k, f k (L p k) (L p' k)) + ∑ k, f k (R v k) (R v' k) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : d.Q k = q
  · have he (P : DiracSpinor) : L P k = 0 := by
      by_contra hn
      have hh := Carries.support hl hn
      exact hq (by linarith)
    rw [he,he,zero_add,zero_add,hf,zero_add]
  · have he (P : DiracSpinor) : R P k = 0 :=
      Classical.byContradiction fun hn => hk (Carries.support hr hn)
    rw [he,he,add_zero,add_zero,hf,add_zero]

end SeedCore.V5.ChargeC
