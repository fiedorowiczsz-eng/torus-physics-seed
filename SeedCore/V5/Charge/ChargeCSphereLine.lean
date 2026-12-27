import SeedCore.V5.Charge.ChargeCSpherePhase
import SeedCore.V5.Charge.ChargeCCurrentBound

/-!
# Przedłużenie ze sfery do rzeczywistej mapy liniowej

Stosujemy osobno do każdej osi gatunkowej. Nie wnioskujemy, że
włożenie na innych promieniach jest równe temu przedłużeniu.
Do minimalności wystarczają wartości na pojedynczej sferze.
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

def spinLength (p : DiracSpinor) := Real.sqrt (diracDensity p)

def unitDirection (p : DiracSpinor) : DiracSpinor :=
  if p = 0 then ((1,0),0) else (spinLength p)⁻¹ • p

theorem length_sq (p : DiracSpinor) : spinLength p ^ 2 = diracDensity p :=
  Real.sq_sqrt (spin_nonneg p)

theorem length_ne {p : DiracSpinor} (hp : p ≠ 0) : spinLength p ≠ 0 := by
  intro h
  have he := length_sq p
  rw [h,zero_pow (by decide)] at he
  exact hp ((spin_zero_iff p).mp he.symm)

theorem direction_unit (p : DiracSpinor) : diracDensity (unitDirection p) = 1 := by
  by_cases hp : p = 0
  · simp [unitDirection,hp,diracDensity,normSq]
  rw [unitDirection,ite_eq_right hp,scaled_real_density,inv_pow,← length_sq,
    inv_mul_cancel₀ (pow_ne_zero _ (length_ne hp))]

theorem direction_scale (p : DiracSpinor) : spinLength p • unitDirection p = p := by
  by_cases hp : p = 0
  · rw [hp,spinLength,(spin_zero_iff _).mpr rfl,Real.sqrt_zero,zero_smul]
  rw [unitDirection,ite_eq_right hp,smul_inv_smul₀ (length_ne hp)]

variable {ι : Type} [Fintype ι] {w : ℝ} {F G : PairMap ι}

def extendUnit (F : PairMap ι) (p : DiracSpinor) : Multiplet ι :=
  spinLength p • F (unitDirection p) 0

theorem SphereTest.extended (h : SphereTest w F G) (hw : 0 < w) (p v : DiracSpinor) :
    pairing w (extendUnit F p) (extendUnit F v) = (diracInner p v).re := by
  rw [extendUnit,extendUnit,pairing_mul,pairing_symm,pairing_mul,pairing_symm,
    h.isometry hw (direction_unit p) (direction_unit v),← mul_assoc,← scaled_real_inner,
    direction_scale,direction_scale]

theorem SphereTest.line (h : SphereTest w F G) (hw : 0 < w) :
    ∃ B : DiracSpinor →ₗ[ℝ] Multiplet ι, ∀ p, B p = extendUnit F p := by
  let T (X : IsoSpinor) : Multiplet (Fin 2 × ι) := fun i => extendUnit F (X i.1) i.2
  have he (X Y : IsoSpinor) : w * fibrePair (T X) (T Y) = (jrInner X Y).re := by
    rw [fibrePair,Fintype.sum_prod_type,Finset.mul_sum]
    conv => rhs; rw [jrInner,Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => h.extended hw (X j) (Y j)
  obtain ⟨L,hL⟩ := isometry_linear hw he
  let K := L.comp (inputAxis 0)
  refine ⟨{ toFun := fun p i => K p (0,i)
            map_add' := fun p v => by rw [map_add]; rfl
            map_smul' := fun t p => by rw [map_smul]; rfl },fun p => ?_⟩
  funext i
  have hk := congrFun (hL (inputAxis 0 p)) (0,i)
  change K p (0,i) = _
  rw [show K p (0,i) = _ from hk]
  simp [T,input_left]

omit [Fintype ι] in
theorem extendUnit_phase {d : Model ι} {s : ℝ}
    (h : ∀ p, diracDensity p = 1 → ∀ t,
      F (phase s t • p) 0 = turnFamily d.Q t (F p 0)) (t : ℝ) (p : DiracSpinor) (i : ι) :
    extendUnit F (phase s t • p) i = phase (d.Q i) t • extendUnit F p i := by
  by_cases hp : p = 0
  · simp [hp,extendUnit,spinLength,(spin_zero_iff _).mpr rfl]
  have hn := (phase_character s).unitary t
  have hv := smul_ne_zero (right_ne_zero_of_mul_eq_one hn) hp
  have he : spinLength (phase s t • p) = spinLength p := by
    rw [spinLength,spinLength,unit_spin_density hn]
  have hg : unitDirection (phase s t • p) = phase s t • unitDirection p := by
    rw [unitDirection,ite_eq_right hv,unitDirection,ite_eq_right hp,he,smul_comm]
  rw [extendUnit,extendUnit,he,hg,h _ (direction_unit p),Pi.smul_apply,Pi.smul_apply,
    turnFamily,smul_comm]

end SeedCore.V5.ChargeC
