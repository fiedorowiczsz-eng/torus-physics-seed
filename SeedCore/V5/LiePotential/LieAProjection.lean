import SeedCore.V5.LiePotential.LieADifferential
import SeedCore.V5.YangMills.B1RestrictRigidity

/-!
# Rzut d exp na oś Higgsa

Sprzężenie przez H jest półobrotem w przestrzeni koloru. Jego średnia
z identycznością rzutuje na H. Różniczka wykładnika przeplata półobrót
i na osi działa przez czynnik q. Dowód obejmuje punkty osobliwe.
-/

set_option autoImplicit false
set_option maxHeartbeats 420000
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
open SeedCore.V5.B1Restrict (axis axis_self axis_square algebra_centralizer)

variable {u : SeedPair}

theorem axis_add (u : SeedPair) (K L : Color) :
    axis u (K + L : Color).val = axis u K.val + axis u L.val :=
  trPair_add_left _ _ _

theorem axis_scale (u : SeedPair) (a : ℝ) (K : Color) :
    axis u (a • K : Color).val = a * axis u K.val :=
  trPair_smul_left _ _ _

theorem seed_unitary (hu : normSq u = 1) : IsUnitaryMat (blochHiggs u) := by
  constructor <;> rw [blochHiggs_hermitian, axis_square hu]

theorem halfTurn_axis (hu : normSq u = 1) (D : Color) :
    axis u (adj (seed_unitary hu) D).val = axis u D.val := by
  change trPair (blochHiggs u * D.val * (blochHiggs u)ᴴ) (blochHiggs u) = _
  rw [trPair_adjoint, blochHiggs_hermitian, axis_square hu, Matrix.one_mul]
  rfl

theorem halfTurn_fixed (hu : normSq u = 1) (a : ℝ) :
    adj (seed_unitary hu) (a • fromSeed u) = a • fromSeed u := by
  apply Subtype.ext
  change blochHiggs u * (a • blochHiggs u) * (blochHiggs u)ᴴ = a • blochHiggs u
  rw [Matrix.mul_smul, Matrix.smul_mul, blochHiggs_hermitian, axis_square hu, Matrix.one_mul]

theorem halfTurn_sum (hu : normSq u = 1) (D : Color) :
    D + adj (seed_unitary hu) D = (2 * axis u D.val) • fromSeed u := by
  let L := D + adj (seed_unitary hu) D
  have hc : L.val * blochHiggs u = blochHiggs u * L.val := by
    change (D.val + blochHiggs u * D.val * (blochHiggs u)ᴴ) * blochHiggs u =
      blochHiggs u * (D.val + blochHiggs u * D.val * (blochHiggs u)ᴴ)
    rw [blochHiggs_hermitian, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc (blochHiggs u * D.val), axis_square hu, Matrix.mul_one,
      ← Matrix.mul_assoc (blochHiggs u) (blochHiggs u * D.val),
      ← Matrix.mul_assoc (blochHiggs u) (blochHiggs u), axis_square hu, Matrix.one_mul, add_comm]
  have ha : axis u L.val = 2 * axis u D.val := by
    rw [show L = D + adj (seed_unitary hu) D from rfl, axis_add, halfTurn_axis hu, two_mul]
  have he := (algebra_centralizer hu L.property).mp hc
  rw [ha, Complex.coe_smul] at he
  exact Subtype.ext he

/-- Szczególnie istotny znak i współczynnik q. Nawet przy |q a| = π
składowa podłużna nie zanika, jeśli q ≠ 0. -/
theorem dexp_axis (hu : normSq u = 1) (q a : ℝ) (D : Color) :
    axis u (dexp q (a • fromSeed u) D).val = q * axis u D.val := by
  have h := congrArg (dexp q (a • fromSeed u)) (halfTurn_sum hu D)
  have he := dexp_adj (seed_unitary hu) q (a • fromSeed u) D
  rw [halfTurn_fixed hu] at he
  rw [map_add, map_smul, he, dexp_radial] at h
  have hh := congrArg (fun K : Color => axis u K.val) h
  change axis u (dexp q (a • fromSeed u) D +
    adj (seed_unitary hu) (dexp q (a • fromSeed u) D) : Color).val =
    axis u ((2 * axis u D.val) • q • fromSeed u : Color).val at hh
  have hl : axis u (fromSeed u).val = 1 := axis_self hu
  rw [axis_add, halfTurn_axis hu, axis_scale, axis_scale, hl] at hh
  linarith

end SeedCore.V5.LieA
