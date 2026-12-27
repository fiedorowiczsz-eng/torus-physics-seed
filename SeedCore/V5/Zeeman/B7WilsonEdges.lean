import SeedCore.V5.Zeeman.B7WilsonModes
import SeedCore.V5.Zeeman.B7WilsonMatrix
import SeedCore.L4_ClockDiracWilson
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# B7.2. Krawędzie pasma masy i energia zerowa

Tożsamość kosztu z v4 i prawo równoległoboku dają obie granice widma
laplasjanu. Na krawędzi zeruje się prąd na każdym pojedynczym łączu.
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

open SeedCore.L3_LinkTransport SeedCore.L4_ClockDiracWilson

variable {n : Fin 3 → ℕ}

def weight (u : WeylField n) : ℝ := ∑ x, normSq (u x)

theorem weight_pos {u : WeylField n} (hu : u ≠ 0) : 0 < weight u := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun x _ => seed_spin_density_nonneg (u x)) ?_
  intro h
  apply hu
  funext x
  exact pair_norm_zero ((Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => seed_spin_density_nonneg (u y))).mp h.symm x (Finset.mem_univ _))

theorem left_ne {Ψ : DiracField n} {s : ℝ} (hc : Chiral s Ψ) (hne : Ψ ≠ 0) :
    left Ψ ≠ 0 :=
  (pack_ne_zero_iff s _).mp fun h => hne (hc.eq_pack.trans h)

theorem normSq_sum_sub (u v : SeedPair) :
    normSq (u + v) + normSq (u - v) = 2 * (normSq u + normSq v) := by
  simp only [normSq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  linear_combination parallelogram_law_with_norm ℂ u.1 v.1 +
    parallelogram_law_with_norm ℂ u.2 v.2

variable [∀ a, NeZero (n a)]

def linkCost (q : ℝ) (A : LinkArray n) (u : WeylField n) (c : ℂ) : ℝ :=
  ∑ a, ∑ x, normSq (u (after a x) - c • (gridLink q A a x • u x))

theorem linkCost_nonneg (q : ℝ) (A : LinkArray n) (u : WeylField n) (c : ℂ) :
    0 ≤ linkCost q A u c :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => seed_spin_density_nonneg _

theorem linkCost_zero (q : ℝ) (A : LinkArray n) (u : WeylField n) (c : ℂ) :
    linkCost q A u c = 0 ↔
      ∀ a x, u (after a x) = c • (gridLink q A a x • u x) := by
  let f (a : Fin 3) (x : Sites n) := u (after a x) - c • (gridLink q A a x • u x)
  constructor
  · intro h a x
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      Finset.sum_nonneg fun y _ => seed_spin_density_nonneg (f b y))).mp h a (Finset.mem_univ _)
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
      seed_spin_density_nonneg (f a y))).mp ha x (Finset.mem_univ _)
    exact sub_eq_zero.mp (pair_norm_zero hx)
  · intro h
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ =>
      by rw [h a x, sub_self]; simp [normSq]

theorem linkCost_one (q : ℝ) (A : LinkArray n) (u : WeylField n) :
    linkCost q A u 1 = wilsonLinkCost q A u := by
  simp only [linkCost, wilsonLinkCost, one_smul, normSq, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, linkMismatchCost, one_mul]

theorem linkCost_sum (q : ℝ) (A : LinkArray n) (u : WeylField n) :
    linkCost q A u (-1) + linkCost q A u 1 = 12 * weight u := by
  have ha (a : Fin 3) :
      (∑ x, (normSq (u (after a x) + gridLink q A a x • u x) +
        normSq (u (after a x) - gridLink q A a x • u x))) = 4 * weight u := by
    have hshift : (∑ x, normSq (u (after a x))) = weight u :=
      Equiv.sum_comp (translation (n := n) a) (fun x => normSq (u x))
    have hu (x : Sites n) : normSq (gridLink q A a x • u x) = normSq (u x) := by
      rw [gridLink, fourierPhase_eq, normSq_rot_smul]
    simp_rw [normSq_sum_sub, hu]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift]
    unfold weight
    ring
  simp only [linkCost, neg_one_smul, one_smul, sub_neg_eq_add, ← Finset.sum_add_distrib]
  simp_rw [ha, Fin.sum_univ_three]
  ring

theorem lap_cost {q L : ℝ} {A : LinkArray n} {u : WeylField n}
    (hu : wilsonLap q A u = (L : ℂ) • u) :
    linkCost q A u 1 = L * weight u := by
  rw [linkCost_one, ← wilsonLap_energy_re, hu]
  simp only [Pi.smul_apply, pairInner_smul_right, pairInner_self, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, weight,
    Finset.mul_sum]

theorem lap_band {q L : ℝ} {A : LinkArray n} {u : WeylField n}
    (hn : u ≠ 0) (hu : wilsonLap q A u = (L : ℂ) • u) :
    0 ≤ L ∧ L ≤ 12 := by
  have hh := linkCost_sum q A u
  have hl := linkCost_nonneg q A u 1
  have hr := linkCost_nonneg q A u (-1)
  rw [lap_cost hu] at hh hl
  have hw := weight_pos hn
  exact ⟨nonneg_of_mul_nonneg_left hl hw, (mul_le_mul_iff_left₀ hw).mp (by linarith)⟩

theorem chiral_band {m r q E s : ℝ} {A : LinkArray n} {Ψ : DiracField n}
    (hr : r ≠ 0) (hs : s ^ 2 = 1) (hn : Ψ ≠ 0) (hc : Chiral s Ψ)
    (he : Eigen m r q A E Ψ) :
    0 ≤ 2 * (s * E - m) / r ∧ 2 * (s * E - m) / r ≤ 12 :=
  lap_band (left_ne hc hn) ((mass_eigen_iff_lap hr m q A (s*E) (left Ψ)).mp
    (((chiral_eigen_iff m r q A E hs hc).mp he).2))

theorem orbital_pack (q : ℝ) (A : LinkArray n) {s : ℝ} (hs : s ^ 2 = 1)
    (u : WeylField n) (a : Fin 3) (x : Sites n) :
    orbital q A (pack s u) a x =
      2 * (star (gridLink q A a x) * pairInner (u x) (u (after a x))).im := by
  simp only [orbital, pack, diracInner, pairInner_smul_left, pairInner_smul_right,
    show star (s : ℂ) = s by simp, ← mul_assoc, sign_sq hs, one_mul, mul_add, Complex.add_im,
    two_mul]

theorem orbital_edge {q L s : ℝ} {A : LinkArray n} {u : WeylField n}
    (hs : s ^ 2 = 1) (hu : wilsonLap q A u = (L : ℂ) • u)
    (hl : L = 0 ∨ L = 12) : orbital q A (pack s u) = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, linkCost q A u (c : ℂ) = 0 := by
    rcases hl with rfl | rfl
    · exact ⟨1, by rw [Complex.ofReal_one, lap_cost hu, zero_mul]⟩
    · have h := linkCost_sum q A u
      rw [lap_cost hu] at h
      exact ⟨-1, by rw [Complex.ofReal_neg, Complex.ofReal_one]; linarith⟩
  funext a x
  rw [orbital_pack q A hs, (linkCost_zero _ _ _ _).mp hc a x, pairInner_smul_right,
    pairInner_smul_right, pairInner_self, mul_left_comm _ (c : ℂ), ← mul_assoc (star _),
    gridLink_unit, one_mul]
  simp

/-- Wkład znika na obu końcach pasma dla każdego kierunku D i każdego A. -/
theorem chiral_edge_zero {m r q E s : ℝ} {A : LinkArray n} {Ψ : DiracField n}
    (hs : s ^ 2 = 1) (hc : Chiral s Ψ) (he : Eigen m r q A E Ψ)
    (hE : s * E = m ∨ s * E = m + 6*r) (D : LinkArray n) :
    innerD Ψ (dH r q A D Ψ) = 0 := by
  apply (chiral_dH_zero_iff r q A D hs hc).mpr
  by_cases hr : r = 0
  · exact Or.inl hr
  have hu := (mass_eigen_iff_lap hr m q A (s*E) (left Ψ)).mp
    (((chiral_eigen_iff m r q A E hs hc).mp he).2)
  have hl : 2 * (s*E-m) / r = 0 ∨ 2 * (s*E-m) / r = 12 := by
    rcases hE with h | h
    · left
      rw [h, sub_self, mul_zero, zero_div]
    · right
      rw [h, div_eq_iff hr]
      ring
  have ho : orbital q A Ψ = 0 := by
    rw [hc.eq_pack]
    exact orbital_edge hs hu hl
  exact Or.inr (Or.inr (by simp [ho, linkSum]))

/-- W fizycznym zakresie m ≥ 0, r ≥ 0 niezerowy wkład w chiralnym
stanie o energii zero jest wykluczony także w niezerowym tle. -/
theorem chiral_zero_energy_no_go {m r q s : ℝ} {A : LinkArray n} {Ψ : DiracField n}
    (hm : 0 ≤ m) (hr : 0 ≤ r) (hs : s ^ 2 = 1) (hn : Ψ ≠ 0) (hc : Chiral s Ψ)
    (he : Eigen m r q A 0 Ψ) (D : LinkArray n) :
    innerD Ψ (dH r q A D Ψ) = 0 := by
  rcases hr.eq_or_lt with h | h
  · exact (chiral_dH_zero_iff r q A D hs hc).mpr (Or.inl h.symm)
  have hb := (chiral_band h.ne' hs hn hc he).1
  have h0 := (le_div_iff₀ h).mp hb
  exact chiral_edge_zero hs hc he (Or.inl (by linarith)) D

end SeedCore.V5.B7Wilson
