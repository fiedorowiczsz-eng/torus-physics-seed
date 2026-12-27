import SeedCore.V5.Charge.ChargeCSinglePair
import SeedCore.V5.Charge.ChargeCLineModel

/-!
# Dwie linie w wybranych smakach dowolnego modelu

Stosujemy skalę 1/√w dla pojedynczej kopii. Włożenie na liniach
zachowuje liczbę i prąd elektryczny na wszystkich polach, natomiast
do prawa Gaussa koloru potrzebuje równości gęstości w każdym węźle.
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

variable {ι : Type} [Fintype ι] {d : Model ι} {q : ℝ} {i j : ι}

def lineScale (d : Model ι) := Real.sqrt d.weight⁻¹

omit [Fintype ι] in
theorem line_normalization (d : Model ι) : d.weight * (lineScale d)^2 = 1 := by
  rw [lineScale,Real.sq_sqrt (inv_nonneg.mpr d.positive.le),mul_inv_cancel₀ d.positive.ne']

def scaleLine (d : Model ι) (p : DiracSpinor) := (lineScale d : ℂ) • p

open scoped Classical in
def placeLines (d : Model ι) (i j : ι) (X : IsoSpinor) (k : ι) : IsoSpinor :=
  if k = i then mix pole (scaleLine d (X 0)) 0 else
    if k = j then mix pole 0 (scaleLine d (X 1)) else 0

theorem lines_sum {B : Type} [AddCommMonoid B] (d : Model ι) (hij : i ≠ j)
    (X Y : IsoSpinor) (f : ι → IsoSpinor → IsoSpinor → B) (hf : ∀ k, f k 0 0 = 0) :
    (∑ k, f k (placeLines d i j X k) (placeLines d i j Y k)) =
    f i (mix pole (scaleLine d (X 0)) 0) (mix pole (scaleLine d (Y 0)) 0) +
    f j (mix pole 0 (scaleLine d (X 1))) (mix pole 0 (scaleLine d (Y 1))) := by
  classical
  have he (k : ι) : f k (placeLines d i j X k) (placeLines d i j Y k) =
      (if k = i then f i (mix pole (scaleLine d (X 0)) 0) (mix pole (scaleLine d (Y 0)) 0)
        else 0) +
      (if k = j then f j (mix pole 0 (scaleLine d (X 1))) (mix pole 0 (scaleLine d (Y 1)))
        else 0) := by
    by_cases h : k = i
    · simp [placeLines,h,hij]
    by_cases e : k = j
    · simp [placeLines,e,hij.symm]
    · simp [placeLines,h,e,hf]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem lines_weighted (d : Model ι) (hij : i ≠ j) (X : IsoSpinor) (c : ι → ℝ) :
    d.weight * ∑ k, c k * jrDensity (placeLines d i j X k) =
    c i * diracDensity (X 0) + c j * diracDensity (X 1) := by
  rw [lines_sum d hij X X (fun k U _ => c k * jrDensity U)
      (by intro k; rw [(density_zero_iff _).mpr rfl,mul_zero]),
    jrDensity_mix pole_unit,jrDensity_mix pole_unit,(spin_zero_iff _).mpr rfl,
    add_zero,zero_add,scaleLine,scaleLine,scaled_spin_density,scaled_spin_density]
  linear_combination (c i * diracDensity (X 0) + c j * diracDensity (X 1)) * line_normalization d

theorem lines_colour (d : Model ι) (hij : i ≠ j) (X : IsoSpinor)
    (hx : diracDensity (X 0) = diracDensity (X 1)) :
    (∑ k, (charge (placeLines d i j X k)).val) = 0 := by
  rw [lines_sum d hij X X (fun _ U _ => (charge U).val)
    (by intro k; rw [empty_charge]; rfl),add_comm,line_charge_iff pole_unit]
  rw [scaleLine,scaleLine,scaled_spin_density,scaled_spin_density,hx]

theorem lines_match (hij : i ≠ j) (hi : d.Q i = -q) (hj : d.Q j = q)
    (a : Fin 3) (X Y : IsoSpinor) :
    MatchesLink d q 1 a (placeLines d i j X) (placeLines d i j Y) X Y := by
  intro t
  rw [lines_sum d hij X Y (fun k U V =>
    linkSignal (d.Q k) (jrInner U (onSpin (hop d.c.r 1 a) V)) t)
    (fun k => signal_left_zero _ _ _),hi,hj]
  have hz : hop d.c.r 1 a 0 = 0 := by
    simpa only [zero_smul,add_zero] using hop_linear d.c.r 1 a 0 0 0 0
  have he : diracInner 0 0 = 0 := by simp [diracInner,pairInner]
  simp only [onSpin_mix (hop_linear _ _ _),hz,jrInner_mix pole_unit,he,zero_add,add_zero,
    scaleLine,hop_spin_scale,signal_scale,← mul_add,← mul_assoc,line_normalization,one_mul]

end SeedCore.V5.ChargeC
