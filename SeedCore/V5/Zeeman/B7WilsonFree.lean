import SeedCore.V5.Zeeman.B7WilsonModes
import SeedCore.L3_LatticeHodge

/-!
# B7.2. Jądro kinetyki w tle A = 0

Dowód pozycyjny. Komutujące różnice centralne i antykomutujące macierze
Pauliego redukują kwadrat operatora do sumy kwadratów różnic. Nie wybieramy
pojedynczej fali płaskiej w wielowymiarowej przestrzeni własnej.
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

open SeedCore.L3_LatticeHodge
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def central (a : Fin 3) (u : WeylField n) : WeylField n :=
  fun x => u (after a x) - u (before a x)

def axisK (a : Fin 3) (u : WeylField n) : WeylField n :=
  fun x => pauli a (central a u x)

def freeK (u : WeylField n) : WeylField n :=
  axisK 0 u + axisK 1 u + axisK 2 u

theorem central_comm (a b : Fin 3) (u : WeylField n) :
    central a (central b u) = central b (central a u) := by
  funext x
  simp only [central]
  rw [after_comm b a, before_comm a b, after_before_comm a b, after_before_comm b a]
  abel

theorem axisK_add (a : Fin 3) (u v : WeylField n) :
    axisK a (u + v) = axisK a u + axisK a v := by
  funext x
  simp only [axisK, central, Pi.add_apply, ← pauli_add]
  congr 1
  abel

theorem axisK_mul (a b : Fin 3) (u : WeylField n) (x : Sites n) :
    axisK a (axisK b u) x = pauli a (pauli b (central a (central b u) x)) := by
  simp only [axisK, central, pauli_sub]

theorem axisK_sq (a : Fin 3) (u : WeylField n) :
    axisK a (axisK a u) = central a (central a u) := by
  funext x
  rw [axisK_mul, pauli_sq]

theorem axisK_anticomm {a b : Fin 3} (hab : a ≠ b) (u : WeylField n) :
    axisK a (axisK b u) = -axisK b (axisK a u) := by
  funext x
  rw [Pi.neg_apply, axisK_mul, axisK_mul, central_comm a b, eq_neg_iff_add_eq_zero]
  exact pauli_anticomm hab _

theorem freeK_sq (u : WeylField n) :
    freeK (freeK u) = ∑ a : Fin 3, central a (central a u) := by
  simp only [freeK, axisK_add, axisK_sq, Fin.sum_univ_three]
  rw [axisK_anticomm (show (0 : Fin 3) ≠ 1 by decide),
      axisK_anticomm (show (0 : Fin 3) ≠ 2 by decide),
      axisK_anticomm (show (1 : Fin 3) ≠ 2 by decide)]
  abel

theorem weylKin_free (q : ℝ) (u : WeylField n) :
    weylKin 1 q 0 u = ((-Complex.I) * (2 : ℂ)⁻¹) • freeK u := by
  funext x
  have ha (a : Fin 3) :
      (-((1 : ℝ) : ℂ) * Complex.I) • pauli a (covDiff q 0 a u x) =
        ((-Complex.I) * (2 : ℂ)⁻¹) • axisK a u x := by
    rw [covDiff, gridLink_zero, gridLink_zero, star_one, one_smul, one_smul,
      pauli_smul, smul_smul, Complex.ofReal_one, neg_one_mul]
    rfl
  simp only [weylKin, ha, Fin.sum_univ_three, Pi.smul_apply, freeK, Pi.add_apply, smul_add]

private theorem pair_sub (u v w : SeedPair) :
    pairInner (u - v) w = pairInner u w - pairInner v w := by
  rw [← pairInner_conj, pairInner_sub_right, star_sub, pairInner_conj, pairInner_conj]

theorem central_skew (a : Fin 3) (u v : WeylField n) :
    (∑ x, pairInner (u x) (central a v x)) =
      -(∑ x, pairInner (central a u x) (v x)) := by
  have hf : (∑ x, pairInner (u x) (v (after a x))) =
      ∑ x, pairInner (u (before a x)) (v x) := by
    rw [← Equiv.sum_comp (translation (n := n) a).symm]
    refine Finset.sum_congr rfl fun x _ => ?_
    change pairInner (u (before a x)) (v (after a (before a x))) = _
    rw [after_before]
  have hb : (∑ x, pairInner (u x) (v (before a x))) =
      ∑ x, pairInner (u (after a x)) (v x) := by
    rw [← Equiv.sum_comp (translation (n := n) a)]
    refine Finset.sum_congr rfl fun x _ => ?_
    change pairInner (u (after a x)) (v (before a (after a x))) = _
    rw [before_after]
  simp only [central, pairInner_sub_right, pair_sub, Finset.sum_sub_distrib]
  rw [hf, hb, neg_sub]

theorem freeK_energy (u : WeylField n) :
    (∑ x, pairInner (u x) (freeK (freeK u) x)) =
      -((∑ a : Fin 3, ∑ x, normSq (central a u x) : ℝ) : ℂ) := by
  have hs : (∑ x, pairInner (u x) (freeK (freeK u) x)) =
      ∑ a : Fin 3, ∑ x, pairInner (u x) (central a (central a u) x) := by
    rw [freeK_sq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Fin.sum_univ_three, Pi.add_apply, pairInner_add_right]
  rw [hs]
  simp_rw [fun a => central_skew a u (central a u), pairInner_self]
  rw [Finset.sum_neg_distrib, Complex.ofReal_sum]
  simp only [Complex.ofReal_sum]

/-- Równoważność dla dowolnej kraty i dowolnej superpozycji. -/
theorem weylKin_free_zero_iff (q : ℝ) (u : WeylField n) :
    weylKin 1 q 0 u = 0 ↔ ∀ (a : Fin 3) (x : Sites n), u (after a x) = u (before a x) := by
  have hne : (-Complex.I) * (2 : ℂ)⁻¹ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (inv_ne_zero (by norm_num))
  rw [weylKin_free, smul_eq_zero_iff_right hne]
  have hp (a : Fin 3) : pauli a 0 = 0 := by simpa using pauli_smul a 0 0
  constructor
  · intro h
    have hz : freeK 0 = (0 : WeylField n) := by
      funext x
      simp [freeK, axisK, central, hp]
    have hsum : (∑ a : Fin 3, ∑ x, normSq (central a u x)) = 0 := by
      have hh := freeK_energy u
      rw [h, hz] at hh
      apply Complex.ofReal_injective
      simpa [pairInner] using hh.symm
    intro a x
    have ha := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => Finset.sum_nonneg fun y _ => seed_spin_density_nonneg (central b u y))).mp
      hsum a (Finset.mem_univ _)
    have hx := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ => seed_spin_density_nonneg (central a u y))).mp ha x (Finset.mem_univ _)
    exact sub_eq_zero.mp (pair_norm_zero hx)
  · intro h
    funext x
    simp [freeK, axisK, central, h, hp]

theorem free_chiral_eigen_iff (m r q E : ℝ) {s : ℝ} (hs : s ^ 2 = 1)
    {Ψ : DiracField n} (hc : Chiral s Ψ) :
    Eigen m r q 0 E Ψ ↔
      (∀ a x, left Ψ (after a x) = left Ψ (before a x)) ∧
        massWilsonOp m r q 0 (left Ψ) = ((s * E : ℝ) : ℂ) • left Ψ := by
  rw [chiral_eigen_iff m r q 0 E hs hc, weylKin_free_zero_iff]

theorem free_chiral_neighbors {m r q E s : ℝ} (hs : s ^ 2 = 1)
    {Ψ : DiracField n} (hc : Chiral s Ψ) (he : Eigen m r q 0 E Ψ)
    (a : Fin 3) (x : Sites n) : Ψ (after a x) = Ψ (before a x) := by
  have hu := ((free_chiral_eigen_iff m r q E hs hc).mp he).1 a x
  rw [hc.eq_pack]
  simp only [pack, hu]

end SeedCore.V5.B7Wilson
