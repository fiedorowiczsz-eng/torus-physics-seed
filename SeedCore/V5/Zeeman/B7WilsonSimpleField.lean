import SeedCore.V5.Zeeman.B7WilsonModes

/-!
# B7.2. Tło o niezerowym wkładzie dla chiralnego stanu własnego

Torus 3 × 2 × 2 nie ma łączy z węzła do niego samego. Kąty U(1) dobrano
tak, że część kinetyczna anihiluje stały spinor o spinie w górę, a część
Wilsona przesuwa masę o 2r. Kierunek Landaua D_y(x) = x₀ jest zapisany
na reprezentantach okresowych. Na zamknięciu torusa występuje skok.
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

namespace SimpleExample

abbrev box : Fin 3 → ℕ := ![3, 2, 2]

instance box_pos (a : Fin 3) : NeZero (box a) := by
  fin_cases a <;> exact ⟨by decide⟩

def site (i : Fin 3) (j k : Fin 2) : Sites box
  | 0 => i
  | 1 => j
  | 2 => k

theorem site_eta (x : Sites box) : site (x 0) (x 1) (x 2) = x := by
  funext a
  fin_cases a <;> rfl

theorem site_right (i : Fin 3) (j k : Fin 2) :
    after 0 (site i j k) = site (i+1) j k := by
  funext a
  fin_cases a <;> rfl

theorem site_left (i : Fin 3) (j k : Fin 2) :
    before 0 (site i j k) = site (i-1) j k := by
  funext a
  fin_cases a <;> rfl

theorem site_y (i : Fin 3) (j k : Fin 2) :
    after 1 (site i j k) = site i (j+1) k := by
  funext a
  fin_cases a <;> rfl

theorem site_z (i : Fin 3) (j k : Fin 2) :
    after 2 (site i j k) = site i j (k+1) := by
  funext a
  fin_cases a <;> rfl

def angle : Fin 3 → Fin 3 → ℝ
  | 0 => ![0, Real.pi, 0]
  | 1 => ![0, Real.pi / 2, -(Real.pi / 2)]
  | 2 => ![Real.pi, 0, 0]

def link : Fin 3 → Fin 3 → ℂ
  | 0 => ![1, -1, 1]
  | 1 => ![1, Complex.I, -Complex.I]
  | 2 => ![-1, 1, 1]

def background : LinkArray box := fun a x => angle a (x 0)

def landau : LinkArray box := fun a x => if a = 1 then ((x 0).val : ℝ) else 0

def up : WeylField box := fun _ => (1, 0)

def mode (s : ℝ) : DiracField box := pack s up

theorem background_ne : background ≠ 0 := by
  intro h
  have he : Real.pi = 0 := congrFun (congrFun h 2) (site 0 0 0)
  exact Real.pi_ne_zero he

theorem link_value (a : Fin 3) (x : Sites box) :
    gridLink 1 background a x = link a (x 0) := by
  have ht (a i : Fin 3) : fourierPhase (angle a i) = link a i := by
    fin_cases a <;> fin_cases i <;>
      simp [angle, link, fourierPhase_eq, rot, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [gridLink, background, one_mul]
  exact ht a (x 0)

theorem mode_ne (s : ℝ) : mode s ≠ 0 := by
  intro h
  have hz : (1 : ℂ) = 0 :=
    congrArg (fun z : DiracSpinor => z.1.1) (congrFun h (site 0 0 0))
  exact one_ne_zero hz

theorem mode_chiral {s : ℝ} (hs : s ^ 2 = 1) : Chiral s (mode s) := chiral_pack hs _

theorem before_x (a : Fin 3) (x : Sites box) :
    (before a x 0 : Fin 3) = if a = 0 then x 0 - 1 else x 0 := by
  fin_cases a <;> rfl

theorem kin_up : weylKin 1 1 background up = 0 := by
  funext x
  simp only [weylKin, Fin.sum_univ_three, covDiff, up, link_value, before_x]
  have h3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases h3 (x 0) with h | h | h <;> rw [h] <;> apply Prod.ext <;>
    norm_num [link, pauli, linearStep, show (0 : Fin 3) - 1 = 2 by rfl,
      show (2 : Fin 3) - 1 = 1 by rfl, Complex.I_mul_I] <;>
      ring_nf <;> norm_num [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul],
        Complex.I_sq]

theorem lap_up (x : Sites box) :
    wilsonLap 1 background up x = (4 : ℂ) • up x := by
  simp only [wilsonLap, Fin.sum_univ_three, up, link_value, before_x]
  have h3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases h3 (x 0) with h | h | h <;> rw [h] <;> apply Prod.ext <;>
    norm_num [link, show (0 : Fin 3) - 1 = 2 by rfl, show (2 : Fin 3) - 1 = 1 by rfl]

theorem mode_eigen (m r : ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    Eigen m r 1 background (s * (m + 2*r)) (mode s) := by
  refine (pack_eigen_iff m r 1 background _ hs up).mpr ⟨kin_up, ?_⟩
  funext x
  rw [massWilsonOp, lap_up, Pi.smul_apply, smul_smul, ← add_smul]
  apply congrArg (fun c : ℂ => c • up x)
  rw [← mul_assoc s s, ← sq, hs]
  push_cast
  ring

theorem orbital_up {s : ℝ} (hs : s ^ 2 = 1) (a : Fin 3) (x : Sites box) :
    orbital 1 background (mode s) a x = 2 * (star (link a (x 0))).im := by
  have hi : diracInner (mode s x) (mode s (after a x)) = 2 := by
    simp only [mode, pack, diracInner, pairInner_smul_left, pairInner_smul_right,
      show star (s : ℂ) = s by simp, ← mul_assoc, sign_sq hs, up]
    norm_num [pairInner]
  rw [orbital, link_value, hi, Complex.mul_im]
  norm_num
  ring

theorem mode_density {s : ℝ} (hs : s ^ 2 = 1) (x : Sites box) :
    diracDensity (mode s x) = 2 := by
  apply Complex.ofReal_injective
  rw [← diracInner_self]
  simp only [mode, pack, diracInner, pairInner_smul_left, pairInner_smul_right,
    show star (s : ℂ) = s by simp, ← mul_assoc, sign_sq hs]
  norm_num [up, pairInner]

/-- Trzy sąsiednie węzły wystarczają do policzenia średniej po całym torusie. -/
theorem landau_moment {s : ℝ} (hs : s ^ 2 = 1) :
    3 * linkSum landau (orbital 1 background (mode s)) = normD2 (mode s) := by
  let f : Sites box → ℝ := fun x => ((x 0).val : ℝ) * (2 * (star (link 1 (x 0))).im)
  have he : linkSum landau (orbital 1 background (mode s)) = ∑ x, f x := by
    simp [linkSum, landau, orbital_up hs, f]
  have ha (x : Sites box) : f x + f (after 0 x) + f (before 0 x) = diracDensity (mode s x) := by
    rw [mode_density hs]
    have hpt (i : Fin 3) :
        (i.val : ℝ) * (2 * (star (link 1 i)).im) +
        ((i+1).val : ℝ) * (2 * (star (link 1 (i+1))).im) +
        ((i-1).val : ℝ) * (2 * (star (link 1 (i-1))).im) = 2 := by
      fin_cases i <;> norm_num [link, show (0 : Fin 3) - 1 = 2 by rfl,
        show (2 : Fin 3) - 1 = 1 by rfl, show (2 : Fin 3) + 1 = 0 by rfl,
        show (1 : Fin 3) + 1 = 2 by rfl]
    simp only [f, after, before, Function.update_self]
    exact hpt (x 0)
  have h1 : (∑ x, f (after 0 x)) = ∑ x, f x :=
    Equiv.sum_comp (translation (n := box) 0) f
  have h2 : (∑ x, f (before 0 x)) = ∑ x, f x :=
    Equiv.sum_comp (translation (n := box) 0).symm f
  rw [he, normD2]
  simp_rw [← ha]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
  ring

theorem slope {s : ℝ} (hs : s ^ 2 = 1) (r : ℝ) :
    shift s r 1 background landau (mode s) / normD2 (mode s) = -s*r/3 := by
  rw [div_eq_iff (normD2_pos (mode_ne s)).ne', shift]
  linear_combination (s*r/3) * (landau_moment hs).symm

end SimpleExample

end SeedCore.V5.B7Wilson
