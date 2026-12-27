import SeedCore.V5.Charge.ChargeCBackground
import SeedCore.V5.YangMills.B1RestrictSpin

/-!
# Test różnic energii dla przeciwnych łączy

Trzy różnice rzeczywistych energii usuwają wszystkie składniki niezależne
od łączy. Wystarczą do wymuszenia przemienności z kolorem. Nie jest
potrzebna niezmienniczość masy, Yukawy lub innego potencjału z osobna.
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
open SeedCore.V5.B1Restrict (spinPair spinPair_separates jrEnergy_spin_derivative)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {T : Sites n → Internal}

omit [∀ a, NeZero (n a)] in
theorem jr_sub (X Y Z : IsoSpinor) :
    jrInner X (Y-Z) = jrInner X Y - jrInner X Z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Z, jrInner_add, jrInner_smul, neg_one_mul,
    sub_eq_add_neg]

omit [∀ a, NeZero (n a)] in
theorem spin_pair_sub (V W Z : DoubletField n) :
    spinPair V (W-Z) = spinPair V W - spinPair V Z := by
  simp only [spinPair,Pi.sub_apply,jr_sub,Complex.sub_re,Finset.sum_sub_distrib]

/-- Wartość zmiany energii przy zastąpieniu −M przez M na osi a. -/
def bondEnergy (r : ℝ) (a : Fin 3) (M : Mat2) (Ψ : DoubletField n) : ℝ :=
  spinPair Ψ (twoEnds r a M Ψ)

theorem operator_gap (m r g : ℝ) (a : Fin 3) (M : Mat2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) :
    jrDiracH m r g (probeLink n a M) Φ Ψ -
      jrDiracH m r g (probeLink n a (-M)) Φ Ψ = twoEnds r a M Ψ := by
  funext x
  simpa only [full_axial,Pi.sub_apply] using probe_at_background axial m r g a M Φ Ψ x

theorem energy_gap (m r g : ℝ) (a : Fin 3) (M : Mat2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) :
    jrEnergy m r g (probeLink n a M) Φ Ψ - jrEnergy m r g (probeLink n a (-M)) Φ Ψ =
      bondEnergy r a M Ψ := by
  rw [bondEnergy,← operator_gap m r g a M Φ,spin_pair_sub]
  rfl

theorem bond_rate (r : ℝ) (a : Fin 3) (M : Mat2) (Ψ W : DoubletField n) :
    HasDerivAt (fun s : ℝ => bondEnergy r a M (Ψ + s • W))
      (2 * spinPair W (twoEnds r a M Ψ)) 0 := by
  have he (N : Mat2) := jrEnergy_spin_derivative 0 r 0 (probeLink n a N) 0
    (fun _ => conjTranspose_zero) Ψ W
  have hd := (he M).sub (he (-M))
  change HasDerivAt (fun s : ℝ => jrEnergy 0 r 0 (probeLink n a M) 0 (Ψ + s • W) -
    jrEnergy 0 r 0 (probeLink n a (-M)) 0 (Ψ + s • W)) _ 0 at hd
  simp only [energy_gap, ← mul_sub, ← spin_pair_sub, operator_gap] at hd
  exact hd

omit [∀ a, NeZero (n a)] in
/-- Niezmienniczość rzeczywistej energii implikuje kowariancję jej
gradientu w metryce spinPair, także dla przekształcenia zależnego od węzła. -/
theorem fibre_gradient (ho : ∀ x, Function.Surjective (T x))
    (hu : ∀ x X Z, jrInner (T x X) (T x Z) = jrInner X Z)
    {F : DoubletField n → ℝ} {H : DoubletField n → DoubletField n}
    (hd : ∀ Ψ W : DoubletField n, HasDerivAt (fun s : ℝ => F (Ψ + s • W))
      (2 * spinPair W (H Ψ)) 0)
    (he : ∀ Ψ, F (fun x => T x (Ψ x)) = F Ψ) (Ψ : DoubletField n) :
    (fun x => T x (H Ψ x)) = H (fun x => T x (Ψ x)) := by
  let act (W : DoubletField n) := fun x => T x (W x)
  have heq (V W : DoubletField n) : spinPair (act V) (act W) = spinPair V W := by
    simp only [spinPair,act,hu]
  apply spinPair_separates
  intro V
  choose W hw using fun x => ho x (V x)
  rw [show V = act W from (funext hw).symm]
  change spinPair (act W) (act (H Ψ)) = spinPair (act W) (H (act Ψ))
  rw [heq]
  have h₂ := hd (act Ψ) (act W)
  have hp : (fun s : ℝ => F (act Ψ + s • act W)) = fun s : ℝ => F (Ψ + s • W) := by
    funext s
    have ha : act Ψ + s • act W = act (Ψ + s • W) := by
      funext x
      simp only [act,Pi.add_apply,Pi.smul_apply,map_add,← Complex.coe_smul,map_smul]
    rw [ha]
    exact he _
  rw [hp] at h₂
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) ((hd Ψ W).unique h₂)

end SeedCore.V5.ChargeC
