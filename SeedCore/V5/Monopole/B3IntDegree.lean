import SeedCore.V5.Monopole.B3IntEdge
import SeedCore.V5.Monopole.B3IntGrid

/-!
# Całkowitość stopnia sferycznego

Miejscowy wzór Greena przechodzi w równość w grupie kątów. Wspólne
krawędzie występują w sumie dwa razy z przeciwnymi znakami. Szew
parametryzacji znosi się, a na obu biegunach krawędzie są stałe.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Int

open Set Real

variable {n : Plane → Space}

/-- Odpowiednik wzoru Greena dla faz krawędzi niezależnych od łaty. -/
theorem phase_area_cell {a b c d : ℝ} {z : Zone}
    (h : ContDiff ℝ 2 n) (hn : ∀ p, ‖n p‖ = 1)
    (hz : ∀ p ∈ cell a b c d, n p ∈ z.patch) :
    phase (area n a b c d) =
      edge (fun t => n (t, c)) a b - edge (fun t => n (t, d)) a b +
      (edge (fun t => n (b, t)) c d - edge (fun t => n (a, t)) c d) := by
  have he := area_eq_lines (a := a) (b := b) (c := c) (d := d) h hn z.sign_sq
    (fun p hp => Zone.denom_ne (hn p) (hz p hp))
  have hθ (y) (hy : y ∈ uIcc c d) :=
    Zone.edge_eq (a := a) (b := b) (z := z) (theta_smooth h y)
      (fun t => hn (t, y)) (fun t ht => hz (t, y) ⟨ht, hy⟩)
  have hφ (x) (hx : x ∈ uIcc a b) :=
    Zone.edge_eq (a := c) (b := d) (z := z) (phi_smooth h x)
      (fun t => hn (x, t)) (fun t ht => hz (x, t) ⟨hx, ht⟩)
  rw [he, map_add, map_sub, map_sub, hθ c left_mem_uIcc, hθ d right_mem_uIcc,
    hφ b right_mem_uIcc, hφ a left_mem_uIcc]
  abel

/-- Sferyczny warunek brzegowy na prostokącie dowolnych rozmiarów.
Dwa stałe brzegi mogą mieć dwa różne obrazy. -/
theorem phase_area_zero {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ContDiff ℝ 2 n) (hn : ∀ p, ‖n p‖ = 1)
    (hseam : ∀ x, n (x, c) = n (x, d))
    (ha : ∀ y, n (a, y) = n (a, c)) (hb : ∀ y, n (b, y) = n (b, c)) :
    phase (area n a b c d) = 0 := by
  let U : Zone → Set Plane := fun z => n ⁻¹' z.patch
  have hopen (z : Zone) : IsOpen (U z) := z.isOpen_patch.preimage h.continuous
  have hcover : Icc a b ×ˢ Icc c d ⊆ ⋃ z, U z := by
    intro p _
    obtain ⟨z, hz⟩ := Zone.cover (hn p)
    exact mem_iUnion.mpr ⟨z, hz⟩
  obtain ⟨X, Y, M, N, hx0, hxm, hy0, hyn, hmesh⟩ :=
    rectangle_mesh hab hcd hopen hcover
  let H := fun i j => edge (fun t => n (t, Y j)) (X i) (X (i + 1))
  let V := fun i j => edge (fun t => n (X i, t)) (Y j) (Y (j + 1))
  have hh (i : ℕ) : H i 0 = H i N := by
    unfold H
    rw [hy0, hyn, funext hseam]
  have hv (j : ℕ) : V 0 j = V M j := by
    unfold V
    rw [hx0, hxm, funext ha, funext hb, edge_const, edge_const]
  rw [← hx0, ← hxm, ← hy0, ← hyn, area_grid (density_continuous h) X Y M N, map_sum]
  refine Eq.trans ?_ (grid_cancel H V M N hh hv)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨z, hz⟩ := hmesh i j
  exact phase_area_cell (z := z) h hn (fun _ hp => hz hp)

/-- Całkowitość dla dowolnej parametryzacji klasy C² o wartościach
jednostkowych ze szwem i dwoma zdegenerowanymi brzegami. -/
theorem angularDegree_integer (n : Plane → Space) (h : ContDiff ℝ 2 n)
    (hn : ∀ p, ‖n p‖ = 1) (hseam : ∀ θ, n (θ, 0) = n (θ, 2 * π))
    (hnorth : ∀ φ, n (0, φ) = n (0, 0)) (hsouth : ∀ φ, n (π, φ) = n (π, 0)) :
    ∃ z : ℤ, angularDegree n = z := by
  obtain ⟨z, hz⟩ := (phase_eq_zero_iff _).mp
    (phase_area_zero pi_pos.le two_pi_pos.le h hn hseam hnorth hsouth)
  refine ⟨z, ?_⟩
  have hp : 4 * π ≠ 0 := (mul_pos (by norm_num : (0 : ℝ) < 4) pi_pos).ne'
  rw [angularDegree, hz, ← mul_assoc, one_div, inv_mul_cancel₀ hp, one_mul]

/-- Jawna postać całki dla mapy dwuargumentowej, przydatna przy
podstawieniu pola na ustalonej sferze promienia R. -/
theorem iterated_integral_integer (n : ℝ → ℝ → Space)
    (h : ContDiff ℝ 2 (Function.uncurry n)) (hn : ∀ θ φ, ‖n θ φ‖ = 1)
    (hseam : ∀ θ, n θ 0 = n θ (2 * π))
    (hnorth : ∀ φ, n 0 φ = n 0 0) (hsouth : ∀ φ, n π φ = n π 0) :
    ∃ z : ℤ, (1 / (4 * π)) * (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      det3 (n θ φ) (deriv (fun t => n t φ) θ) (deriv (n θ) φ)) = z :=
  angularDegree_integer (Function.uncurry n) h (fun p => hn p.1 p.2) hseam hnorth hsouth

/-- Stopień ograniczenia do S² jest całkowity. Założenia obejmują
wyłącznie regularność i normę na samej sferze. -/
theorem degree_integer (f : Space → Space)
    (h : ContDiffOn ℝ 2 f (Metric.sphere (0 : Space) 1))
    (hn : ∀ x, ‖x‖ = 1 → ‖f x‖ = 1) : ∃ z : ℤ, degree f = z := by
  have hs (p : Plane) : spherical p.1 p.2 ∈ Metric.sphere (0 : Space) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, spherical_norm]
  exact angularDegree_integer (fun p => f (spherical p.1 p.2))
    (h.comp_contDiff spherical_smooth hs) (fun p => hn _ (spherical_norm p.1 p.2))
    (fun θ => congrArg f (spherical_seam θ)) (fun φ => congrArg f (spherical_north φ))
    (fun φ => congrArg f (spherical_south φ))

end SeedCore.V5.B3Int
