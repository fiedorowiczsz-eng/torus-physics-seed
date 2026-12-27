import SeedCore.V5.Charge.ChargeCKramers
import SeedCore.V5.Charge.ChargeCVacuumLift

/-!
# Dwa smaki wystarczają dla samych więzów po usunięciu regularności

Kodowanie jest injektywne, zachowuje cechowanie i dokładnie przenosi
oba więzy. Jest ciągłe w próżni, ale nie jest tam różniczkowalne.
Nie zgłaszamy go jako rozwiązania dynamiki ani jako ciągłego na całej
przestrzeni. To świadek ograniczeń twierdzenia o czterech smakach.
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

theorem packed_at_zero : ContinuousAt packed 0 := by
  have hb (p : DiracSpinor) : ‖packed p‖ ≤ Real.sqrt (2 * diracDensity p) := by
    rw [← packed_number]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    have he : diracDensity (packed p i) ≤ jrDensity (packed p) :=
      Finset.single_le_sum (fun j _ => spin_nonneg (packed p j)) (Finset.mem_univ _)
    have h := Real.sqrt_le_sqrt he
    apply le_trans _ h
    generalize packed p i = v
    unfold diracDensity normSq
    rw [Prod.norm_def,Prod.norm_def,Prod.norm_def]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    all_goals
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg ‖v.1.1‖,sq_nonneg ‖v.1.2‖,sq_nonneg ‖v.2.1‖,sq_nonneg ‖v.2.2‖]
  have hc : Continuous (fun p : DiracSpinor => Real.sqrt (2 * diracDensity p)) := by
    unfold diracDensity normSq
    fun_prop
  rw [ContinuousAt,packed_zero]
  apply squeeze_zero_norm (fun p => hb p)
  simpa only [(spin_zero_iff _).mpr rfl,mul_zero,Real.sqrt_zero] using hc.tendsto 0

theorem packed_not_differentiable : ¬ DifferentiableAt ℝ packed 0 := by
  intro hd
  have he (p : DiracSpinor) : fderiv ℝ packed 0 p = packed p := by
    have hp (v : DiracSpinor) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
    have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hp p) (zero_smul ℝ p).symm
    have heq : packed ∘ (fun t : ℝ => t • p) = (fun t : ℝ => t • packed p) := by
      funext t
      simp only [Function.comp_apply,← Complex.coe_smul,packed_smul]
    rw [heq] at h
    exact h.unique (by simpa only [one_smul] using
      (hasDerivAt_id' (0 : ℝ)).smul_const (packed p))
  let L : DiracSpinor →ₗ[ℂ] IsoSpinor := {
    toFun := packed
    map_add' := by intro p v; rw [← he, map_add, he, he]
    map_smul' := packed_smul }
  exact no_colourless_injection L packed_charge packed_injective

def twoModel (c : Couplings) (b : Mode) (q : ℝ) : Model Bool :=
  ⟨c,b,(fun i => if i then q else -q),(fun _ => 1),1/2,by norm_num⟩

def packBoth (p v : DiracSpinor) : Bool → IsoSpinor :=
  fun i => if i then packed v else packed p

theorem pack_both_phase (c : Couplings) (b : Mode) (q t : ℝ) (p v : DiracSpinor) (i : Bool) :
    packBoth (phase (-q) t • p) (phase q t • v) i =
      phase ((twoModel c b q).Q i) t • packBoth p v i := by
  cases i <;> simp [packBoth,twoModel,packed_smul]

theorem pack_both_number (p v : DiracSpinor) :
    (1/2 : ℝ) * (∑ i, jrDensity (packBoth p v i)) = diracDensity p + diracDensity v := by
  simp [packBoth,packed_number]
  ring

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem pack_both_law (c : Couplings) (b : Mode) (q : ℝ) (U : Links n) (Φ : Scalar n)
    (A E : LinkArray n) (P D : DiracField n) :
    Law (twoModel c b q) (((U,Φ),A,fun i x => packBoth (P x) (D x) i),0,E) ↔
      twoSpeciesGauss q D P E = 0 := by
  have hc : ∀ x, gaussSU (twoModel c b q)
      (((U,Φ),A,fun i x => packBoth (P x) (D x) i),0,E) x = 0 := by
    intro x
    simp [gaussSU,covDivE,bracket,packBoth,packed_charge]
  have he : gaussR (twoModel c b q)
      (((U,Φ),A,fun i x => packBoth (P x) (D x) i),0,E) = twoSpeciesGauss q D P E := by
    funext x
    simp [gaussR,packBoth,twoModel,packed_number,twoSpeciesGauss]
    ring
  rw [Law,and_iff_right hc,he]
  exact ⟨fun h => funext h,fun h x => congrFun h x⟩

end SeedCore.V5.ChargeC
