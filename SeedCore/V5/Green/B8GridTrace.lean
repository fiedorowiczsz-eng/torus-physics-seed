import SeedCore.V5.Green.B8Operators

/-!
Meaning of the projected operator at the SEED API. It suffices to
sample the finite Fourier projection of the source. Its real part and
its imaginary part (choose z=1 and z=−i) obey the actual finite equations.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Multiplier

open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell (radiusSq cube)
open B8Green MeasureTheory UnitAddTorus Filter Topology Real

local instance measure_B8GridTrace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8GridTrace : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open SeedCore.L3_LatticeHodge SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_CoulombAndGreen

def read (N : ℕ) (z : ℂ) (u : KernelSpace) : ScalarField (cube (N+1)) :=
  sample N (balanced N) (fun m => z * F u (balanced N m))

theorem projected_read (N : ℕ) (z : ℂ) (u : KernelSpace) (x : Grid N) :
    read N z (projected N u) x =
      spacing N ^ 2 * lapGreen (centre (read N z u)) x := by
  change _ = scaledGreen (spacing N) (centre (read N z u)) x
  rw [read,read,scaledGreen_sample_centre]
  simp only [sample,source,interpolant,packet,one_mul,tone]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : listed N (balanced N m) := by rw [listed,balanced_residue]
  rw [projected_spec N u,latticeCoeff,ite_eq_left h,← Complex.re_ofReal_mul]
  congr 1
  ring

theorem projected_equation (N : ℕ) (z : ℂ) (u : KernelSpace) (x : Grid N) :
    lap (read N z (projected N u)) x / spacing N ^ 2 = centre (read N z u) x := by
  have he : read N z (projected N u) = scaledGreen (spacing N) (centre (read N z u)) :=
    funext (projected_read N z u)
  rw [he]
  exact scaledGreen_solves (spacing_pos N) _ (centre_neutral _) x

theorem onsite (N : ℕ) (z : ℂ) (u : KernelSpace) :
    (∑ x, read N z (projected N u) x) = 0 := by
  simp_rw [projected_read,← Finset.mul_sum,sum_lapGreen,mul_zero]

theorem projected_unique (N : ℕ) (z : ℂ) (u : KernelSpace) :
    ∃! v : ScalarField (cube (N+1)), (∑ x, v x) = 0 ∧
      ∀ x, lap v x / spacing N ^ 2 = centre (read N z u) x := by
  refine ⟨_,⟨onsite N z u,projected_equation N z u⟩,?_⟩
  rintro v ⟨hv,he⟩
  have hh : lap v = lap (read N z (projected N u)) := by
    funext x
    exact (div_left_inj₀ (pow_ne_zero 2 (spacing_pos N).ne')).mp
      ((he x).trans (projected_equation N z u x).symm)
  exact (lapGreen_unique hv hh).trans (lapGreen_unique (onsite N z u) rfl).symm

end SeedCore.V5.B8Multiplier
