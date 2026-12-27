import SeedCore.V5.Charge.ChargeCOrbitBase
import SeedCore.V5.Charge.ChargeCVacuumLift

/-!
# Regularny dipol DW w pełnej przestrzeni stanów

Jedno rozwiązanie prawa Gaussa dla jednostkowego dipola generuje
całą rodzinę parametryzowaną spinorem p. Na drugim końcu kładziemy
antyliniowy obraz Kramersa, aby stałe cechowanie zamykało rodzinę.
Nie wymagamy lokalności badanego dalej włożenia stanu.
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

open SeedCore.L4_DiracKramersAndWilsonSelection.Kramers (T)

variable {n : Fin 3 → ℕ} {x y : Sites n} {q : ℝ} {E : LinkArray n}

theorem conjugate_smul (c : ℂ) (p : DiracSpinor) : T (c • p) = star c • T p := by
  apply Prod.ext <;> simp only [T,Prod.smul_fst,Prod.smul_snd,kramers_smul]

theorem conjugate_density (p : DiracSpinor) : diracDensity (T p) = diracDensity p := by
  simp [T,diracDensity,kramers_normSq]

def conjugateSpin : DiracSpinor →ₗ[ℝ] DiracSpinor where
  toFun := T
  map_add' p v := by simp [T,kramers_add]
  map_smul' t p := by
    change T (t • p) = t • T p
    rw [← Complex.coe_smul,conjugate_smul,Complex.star_def,Complex.conj_ofReal,Complex.coe_smul]

def pointMap (x : Sites n) : DiracSpinor →ₗ[ℝ] DiracField n where
  toFun := pointSpin x
  map_add' p v := by
    funext z
    by_cases h : z = x <;> simp [pointSpin,h]
  map_smul' t p := by
    funext z
    by_cases h : z = x <;> simp [pointSpin,h]

theorem point_density (x z : Sites n) (p : DiracSpinor) :
    diracDensity (pointSpin x p z) = diracDensity p * (if z = x then 1 else 0) := by
  by_cases h : z = x <;> simp [pointSpin,h,(spin_zero_iff _).mpr rfl]

theorem phase_point (x : Sites n) (q t : ℝ) (p : DiracSpinor) :
    pointSpin x (phase q t • p) = gaugeSpinor q (fun _ => t) (pointSpin x p) := by
  funext z
  change pointSpin x (phase q t • p) z = phase q t • pointSpin x p z
  by_cases h : z = x <;> simp [pointSpin,h]

theorem spin_density_regular : Differentiable ℝ diracDensity := by
  have he : diracDensity = fun p => (diracInner p p).re := by
    funext p
    rw [diracInner_self,Complex.ofReal_re]
  rw [he]
  simp only [diracInner,pairInner]
  fun_prop

/-- D i P niosą przeciwne fazy przy jednym parametrze stałym.
Pole E ma rząd drugi w amplitudzie, co pozwala różniczkować na
zbiorze danych dopuszczalnych. Dozwolony jest także x = y. -/
def dipoleState (x y : Sites n) (E : LinkArray n) (p : DiracSpinor) : State2 n :=
  ((pointSpin x p,pointSpin y (T p)),0,diracDensity p • E)

theorem dipole_zero (x y : Sites n) (E : LinkArray n) : dipoleState x y E 0 = 0 := by
  have ht : T 0 = 0 := map_zero conjugateSpin
  have hz (z : Sites n) : pointSpin z 0 = 0 := map_zero (pointMap z)
  rw [dipoleState,ht,hz,hz,(spin_zero_iff _).mpr rfl,zero_smul]
  rfl

theorem dipole_regular (x y : Sites n) (E : LinkArray n) :
    Differentiable ℝ (dipoleState x y E) := by
  exact ((pointMap x).toContinuousLinearMap.differentiable.prodMk
    ((pointMap y).comp conjugateSpin).toContinuousLinearMap.differentiable).prodMk
    (differentiable_const _ |>.prodMk (spin_density_regular.smul_const E))

variable [∀ a, NeZero (n a)]

def DipoleSeed (q : ℝ) (x y : Sites n) (E : LinkArray n) : Prop :=
  ∀ z, divergence E z = q * ((if z = x then 1 else 0) - (if z = y then 1 else 0))

theorem dipole_exists (q : ℝ) (x y : Sites n) : ∃ E, DipoleSeed q x y E := by
  let p : DiracSpinor := ((1,0),0)
  obtain ⟨E,⟨he,_⟩,_⟩ := twoSpecies_neutral_gauss_solvable q (pointSpin x p) (pointSpin y p)
    (by rw [point_number,point_number])
  refine ⟨E,fun z => ?_⟩
  have hn : diracDensity p = 1 := by norm_num [p,diracDensity,normSq]
  have hh : divergence E z = q * (diracDensity (pointSpin x p z) -
      diracDensity (pointSpin y p z)) := sub_eq_zero.mp (congrFun he z)
  rwa [point_density,point_density,hn,one_mul,one_mul] at hh

theorem divergence_scale (E : LinkArray n) (z : Sites n) (r : ℝ) :
    divergence (r • E) z = r * divergence E z := by
  simp only [divergence,diff,Pi.smul_apply,smul_eq_mul,← mul_sub,Finset.mul_sum]

theorem DipoleSeed.gauss (h : DipoleSeed q x y E) (p : DiracSpinor) :
    let s := dipoleState x y E p
    twoSpeciesGauss q s.1.1 s.1.2 s.2.2 = 0 := by
  funext z
  simp only [twoSpeciesGauss,dipoleState,divergence_scale,h z,point_density,conjugate_density,
    Pi.zero_apply]
  ring

theorem dipole_phase (q t : ℝ) (x y : Sites n) (E : LinkArray n) (p : DiracSpinor) :
    dipoleState x y E (phase q t • p) =
      phaseState q (fun _ => t) (dipoleState x y E p) := by
  rw [dipoleState,conjugate_smul,← phase_negate,phase_point,phase_point,
    unit_spin_density ((phase_character _).unitary _),phaseState,dipoleState,constant_links]

end SeedCore.V5.ChargeC
