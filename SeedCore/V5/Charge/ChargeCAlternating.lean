import SeedCore.V5.Charge.ChargeCStagger
import SeedCore.V5.Charge.ChargeCSharp

/-!
# Parzysty torus jako test konieczności hipotezy o jednym gatunku

Na kracie 2×2×2 operator o naprzemiennych znakach i działaniu axial
jest hermitowski i komutuje z całym chiralnym JR dla m = −3r.
Nie działa jednakowo w każdym węźle. Nie jest też przeciwstawnym
ładunkiem obu linii izospinu. Jest to test komutantu i danych, bez
postulatu lokalnego sprzężenia takiego wariantu na wszystkich kratach.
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

abbrev evenCube : Fin 3 → ℕ := fun _ => 2

def alternatingSign (x : Sites evenCube) : ℂ :=
  (-1 : ℂ)^(x 0).val * (-1 : ℂ)^(x 1).val * (-1 : ℂ)^(x 2).val

theorem alternating_step (x : Sites evenCube) (a : Fin 3) :
    alternatingSign (after a x) = -alternatingSign x := by
  have he (z : Fin 2) : (-1 : ℂ)^(z+1).val = -(-1 : ℂ)^z.val := by
    fin_cases z <;> norm_num
  fin_cases a <;> simp [alternatingSign,after,Function.update,evenCube,he]

theorem alternating_origin : alternatingSign 0 = 1 := by simp [alternatingSign]

theorem alternating_real (x : Sites evenCube) : star (alternatingSign x) = alternatingSign x := by
  simp [alternatingSign]

def alternatingAxial (x : Sites evenCube) : Internal where
  toFun X := alternatingSign x • onSpin axial X
  map_add' X Z := by
    have e : onSpin axial (X+Z) = onSpin axial X + onSpin axial Z := by
      simpa only [one_smul] using spin_combination axial_linear 1 1 X Z
    rw [e, smul_add]
  map_smul' c X := by
    rw [onSpin_scale axial_linear,smul_comm (alternatingSign x), RingHom.id_apply]

theorem alternate_apply (x : Sites evenCube) (X : IsoSpinor) :
    alternatingAxial x X = alternatingSign x • onSpin axial X := rfl

theorem alternate_hermitian (x : Sites evenCube) : HermitianCharge (alternatingAxial x) := by
  intro X Z
  have he := jrInner_tensor_adj axial_linear axial_hermitian (1 : Mat2) X Z
  rw [actSpinor_one,conjTranspose_one,actSpinor_one] at he
  rw [alternate_apply,alternate_apply,jrInner_smul,jrInner_smul,star_mul',alternating_real,he]

theorem alternate_wilson (r g : ℝ) :
    SiteSymmetry axial (-3*r) r g alternatingAxial := by
  apply SiteBlocks.symmetry
  apply WilsonForm.blocks
  exact ⟨0,alternatingSign,fun x X => by rw [zero_smul,zero_add,alternate_apply],
    alternating_step,Or.inl (by ring)⟩

theorem alternate_distinct :
    alternatingAxial 0 ≠ alternatingAxial (after 0 0) := by
  intro h
  have e := congrArg (fun T : Internal => (T leftProbe 0).2.1.im) h
  norm_num [alternate_apply,alternating_step,alternating_origin,onSpin,axial,leftProbe] at e

theorem alternate_data :
    let Ψ : DoubletField evenCube := fun _ => balancedWeyl 1 0
    Ψ ≠ 0 ∧ (∀ x, divergence (0 : LinkArray evenCube) x =
      chargeDensity (alternatingAxial x) (Ψ x)) ∧
    SeedCore.V5.B1Restrict.gaussLaw 1 0 (fun _ _ => 1) 0 (fun _ => blochHiggs pole) 0 Ψ := by
  dsimp only
  refine ⟨fun h => balanced_ne (Or.inl one_ne_zero) (congrFun h 0),?_,
    balanced_gauss _ _ _ _⟩
  intro x
  simp [divergence,diff,chargeDensity,alternate_apply,jrInner,balancedWeyl,
    Fin.sum_univ_two,diracInner,pairInner,onSpin,axial]

end SeedCore.V5.ChargeC
