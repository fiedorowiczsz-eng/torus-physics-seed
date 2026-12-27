import SeedCore.V5.Zeeman.B7WilsonNorm
import SeedCore.V5.Zeeman.B7WilsonModes

/-!
# B7.2. Ostrość stałej w normie operatorowej

Każde łącze ma fazę i, a kierunek D ma wartość 1. Na stałym spinorze
osiąga się uniwersalne oszacowanie 3 |r| przy q = 1. Nie jest to stan
własny hamiltonianu Diraca z Wilsonem.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B7Wilson

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open scoped BigOperators Topology

namespace Sharp

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def background (n : Fin 3 → ℕ) : LinkArray n := fun _ _ => Real.pi / 2

def up (n : Fin 3 → ℕ) : WeylField n := fun _ => (1,0)

def state (n : Fin 3 → ℕ) : DiracField n := pack 1 (up n)

theorem nonzero : state n ≠ 0 := by
  intro h
  have hh : (1 : ℂ) = 0 := congrArg (fun z : DiracSpinor => z.1.1) (congrFun h 0)
  exact one_ne_zero hh

omit [∀ a, NeZero (n a)] in
theorem phase (a : Fin 3) (x : Sites n) : gridLink 1 (background n) a x = Complex.I := by
  simp [gridLink, background, fourierPhase_eq, rot]

theorem not_eigen (m r E : ℝ) : ¬ Eigen m r 1 (background n) E (state n) := by
  intro he
  have hk := ((pack_eigen_iff m r 1 _ E (by norm_num : (1 : ℝ)^2 = 1) (up n)).mp he).1
  have hh := congrArg Prod.fst (congrFun hk 0)
  simp [weylKin, Fin.sum_univ_three, covDiff, phase, up, pauli, linearStep] at hh
  have hi := congrArg Complex.im hh
  norm_num at hi

theorem action (r : ℝ) :
    dWilson r 1 (background n) 1 (state n) = ((3*r : ℝ) : ℂ) • state n := by
  have h : right (state n) = up n := by
    funext x
    simp [right, state, pack]
  have hl : left (state n) = up n := rfl
  have hw (x : Sites n) : dLap 1 (background n) 1 (up n) x = (6 : ℂ) • up n x := by
    rw [dLap_explicit]
    norm_num [Fin.sum_univ_three, phase, up, Complex.I_mul_I]
  funext x
  rw [dWilson, h, hl, hw, smul_smul]
  have he : ((r/2 : ℝ) : ℂ) * 6 = ((3*r : ℝ) : ℂ) := by push_cast; ring
  rw [he]
  simp [state, pack]

theorem norm_exact (r : ℝ) : ‖dWHam r 1 (background n) 1‖ = 3 * |r| := by
  apply le_antisymm
  · simpa using dWHam_bound r 1 (background n) 1
  · have hh := (dWHam r 1 (background n) 1).rayleighQuotient_le_norm
      (toHilbert n (state n))
    rw [dWHam_rayleigh, action, innerD_smul, innerD_self, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_div_cancel_right₀ _ (normD2_pos nonzero).ne', abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hh
    exact hh

end Sharp

end SeedCore.V5.B7Wilson
