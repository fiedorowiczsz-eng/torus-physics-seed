import SeedCore.V5.Charge.ChargeCUniversal
import SeedCore.V5.Charge.ChargeCTrace

/-!
# Dwie kopie tego samego ładunku i rzeczywista normalizacja modelu

Zależność od wagi ma znaczenie, ponieważ nie możemy zmieniać pola
elektrycznego przy podniesieniu. W każdej z dwóch kopii amplituda
wynosi 1 / √(2w) razy amplituda Diraca. Dla w = 1/2 jest to jeden.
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
open SeedCore.V5.B1Restrict (colourDensity)

variable {ι : Type} {q : ℝ} {d : Model ι} {i j : ι} {u : SeedPair}

def copyScale (d : Model ι) : ℝ := Real.sqrt (2*d.weight)⁻¹

theorem copy_normalization (d : Model ι) : d.weight * (2*(copyScale d)^2) = 1 := by
  have hw := d.positive
  rw [copyScale,Real.sq_sqrt (by positivity)]
  field_simp

theorem copy_half (h : d.weight = 1/2) : copyScale d = 1 := by
  norm_num [copyScale,h]

theorem scaled_spin_density (c : ℝ) (p : DiracSpinor) :
    diracDensity ((c : ℂ) • p) = c^2 * diracDensity p := by
  apply Complex.ofReal_injective
  rw [← diracInner_self,spin_scale_left,spin_scale_right,diracInner_self,
    Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

open scoped Classical in
def pairCopies (d : Model ι) (u : SeedPair) (i j : ι) : Branch ι where
  toFun p k :=
    let v := (copyScale d : ℂ) • p
    if k = i then mix u v 0 else if k = j then mix u 0 v else 0
  map_add' p v := by
    funext k
    by_cases h : k = i
    · simp [h,mix_add,smul_add]
    · by_cases e : k = j
      · subst k
        simp [h,mix_add,smul_add]
      · simp [h,e]
  map_smul' c p := by
    funext k
    by_cases h : k = i
    · simp [h,mix_smul,smul_comm c]
    · by_cases e : k = j <;> simp [h,e,mix_smul,smul_comm c]

theorem copies_carry (hi : d.Q i = q) (hj : d.Q j = q) :
    Carries d q (pairCopies d u i j) := by
  intro t p k
  rw [map_smul,Pi.smul_apply]
  by_cases h : k = i
  · rw [h,hi]
  · by_cases e : k = j
    · rw [e,hj]
    · simp [pairCopies,h,e]

variable [Fintype ι]

theorem copies_sum {B : Type} [AddCommMonoid B] (hij : i ≠ j) (p : DiracSpinor)
    (f : ι → IsoSpinor → B) (hf : ∀ k, f k 0 = 0) :
    (∑ k, f k (pairCopies d u i j p k)) =
    f i (mix u ((copyScale d : ℂ) • p) 0) + f j (mix u 0 ((copyScale d : ℂ) • p)) := by
  classical
  have h (k : ι) : f k (pairCopies d u i j p k) =
      (if k = i then f i (mix u ((copyScale d : ℂ) • p) 0) else 0) +
      (if k = j then f j (mix u 0 ((copyScale d : ℂ) • p)) else 0) := by
    by_cases hi : k = i
    · subst k
      simp [pairCopies,hij]
    · by_cases hj : k = j
      · subst k
        simp [pairCopies,hij.symm]
      · simp [pairCopies,hi,hj,hf]
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem copies_no_colour (hu : normSq u = 1) (hij : i ≠ j) (p : DiracSpinor) :
    (∑ k, (charge (pairCopies d u i j p k)).val) = 0 := by
  have he (v : DiracSpinor) : charge (mix u v 0) + charge (mix u 0 v) = 0 := by
    apply color_ext
    intro K
    have hc := trace_charge_zero hu K.property v
    unfold colourDensity at hc
    rw [Submodule.coe_add,trPair_add_left,charge_pair,charge_pair,← neg_add,hc,neg_zero]
    simp [trPair]
  rw [copies_sum (d := d) (u := u) hij p (fun _ X => (charge X).val)
    (by intro k; rw [empty_charge]; rfl)]
  exact congrArg Subtype.val (he ((copyScale d : ℂ) • p))

theorem copies_density (hu : normSq u = 1) (hij : i ≠ j) (hi : d.Q i = q) (hj : d.Q j = q)
    (p : DiracSpinor) :
    d.weight * ∑ k, d.Q k * jrDensity (pairCopies d u i j p k) = q * diracDensity p := by
  rw [copies_sum (d := d) (u := u) hij p (fun k X => d.Q k * jrDensity X)
    (by intro k; rw [(density_zero_iff _).mpr rfl,mul_zero]),hi,hj,
    jrDensity_mix hu,jrDensity_mix hu,(spin_zero_iff _).mpr rfl,
    scaled_spin_density,add_zero,zero_add]
  linear_combination q * diracDensity p * copy_normalization d

end SeedCore.V5.ChargeC
