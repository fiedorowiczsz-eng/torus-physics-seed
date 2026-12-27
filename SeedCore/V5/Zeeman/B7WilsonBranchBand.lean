import SeedCore.V5.Zeeman.B7WilsonFreeSplit

/-!
# B7.2. Dwie przesunięte rodziny dokładnych chiralnych stanów własnych

Rodzina podstawowa ma sE w pasmie od m do m+4r. Zmiana znaku na przemian
na trzeciej osi dodaje 2r do sE. Oba pasma łącznie realizują cały
przedział dozwolony przez koszt laplasjanu Wilsona, dla każdego znaku r.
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

namespace FreeSplit

def vertical (x : Sites cube) : ℂ := if x 2 = 0 then 1 else -1

def flipped (u : WeylField cube) : WeylField cube := fun x => vertical x • u x

theorem vertical_shift (x : Sites cube) : vertical (after 2 x) = -vertical x := by
  have hh (i : Fin 2) :
      (if i+1 = 0 then (1 : ℂ) else -1) = -(if i = 0 then (1 : ℂ) else -1) := by
    fin_cases i <;> norm_num [show (1 : Fin 2) + 1 = 0 by rfl]
  simp only [vertical, after, Function.update_self]
  exact hh (x 2)

theorem flipped_lap (q B : ℝ) (x : Sites cube) :
    wilsonLap q (field B) (flipped (mode 1)) x =
      vertical x • (wilsonLap q (field B) (mode 1) x + (4 : ℂ) • mode 1 x) := by
  let R (a : Fin 3) (u : WeylField cube) :=
    (2 : ℂ) • u x - star (gridLink q (field B) a x) • u (after a x) -
      gridLink q (field B) a (before a x) • u (before a x)
  have ha (a : Fin 3) (h : a ≠ 2) : R a (flipped (mode 1)) = vertical x • R a (mode 1) := by
    have hv : vertical (after a x) = vertical x := by
      simp only [vertical, after, Function.update_of_ne (Ne.symm h)]
    simp only [R, flipped, before_eq_after, hv, smul_sub]
    rw [smul_comm (2 : ℂ) (vertical x), smul_comm (star _) (vertical x),
      smul_comm (gridLink _ _ _ _) (vertical x)]
  have hz : R 2 (flipped (mode 1)) = vertical x • (R 2 (mode 1) + (4 : ℂ) • mode 1 x) := by
    have he (y : Sites cube) : gridLink q (field B) 2 y = 1 := by
      simp [gridLink, field, direction, fourierPhase_eq, rot]
    have hm := (mode_shift (τ := 1) (Or.inl rfl) x).2.2
    simp only [R, flipped, before_eq_after, vertical_shift, hm, he, star_one, one_smul,
      neg_smul, show (4 : ℂ) = 2+2 by norm_num, add_smul, two_smul, smul_add, smul_sub]
    abel
  change (∑ a, R a (flipped (mode 1))) = vertical x • ((∑ a, R a (mode 1)) + _)
  rw [Fin.sum_univ_three, Fin.sum_univ_three, ha 0 (by decide), ha 1 (by decide), hz,
    ← smul_add, ← smul_add, ← add_assoc]

theorem flipped_mass (m r q B : ℝ) (x : Sites cube) :
    massWilsonOp m r q (field B) (flipped (mode 1)) x =
      vertical x • massWilsonOp (m+2*r) r q (field B) (mode 1) x := by
  rw [massWilsonOp, flipped_lap, massWilsonOp]
  change (m : ℂ) • (vertical x • mode 1 x) + _ = _
  rw [smul_comm (m : ℂ) (vertical x), smul_comm (((r/2 : ℝ) : ℂ)) (vertical x),
    ← smul_add, smul_add (((r/2 : ℝ) : ℂ)), smul_smul (((r/2 : ℝ) : ℂ)) (4 : ℂ),
    add_comm _ ((((r/2 : ℝ) : ℂ) * 4) • mode 1 x), ← add_assoc, ← add_smul]
  have hc : (m : ℂ) + ((r/2 : ℝ) : ℂ) * 4 = ((m+2*r : ℝ) : ℂ) := by push_cast; ring
  rw [hc]

theorem flipped_branch {s : ℝ} (hs : s^2 = 1) (m r q B : ℝ) :
    Eigen m r q (field B) (energy s 1 (m+2*r) r q B) (pack s (flipped (mode 1))) := by
  have hh := branch hs (τ := 1) (Or.inl rfl) (m+2*r) r q B
  have hw := ((pack_eigen_iff (m+2*r) r q _ _ hs (mode 1)).mp hh).2
  refine (pack_eigen_iff m r q _ _ hs _).mpr ⟨kin_zero q B _,?_⟩
  funext x
  rw [flipped_mass, hw, Pi.smul_apply, Pi.smul_apply, flipped, smul_comm]

theorem flipped_ne (s : ℝ) : pack s (flipped (mode 1)) ≠ 0 := by
  rw [pack_ne_zero_iff]
  intro h
  have hh := congrArg Prod.fst (congrFun h 0)
  norm_num [flipped, vertical, mode, phases] at hh

theorem energy_hasDerivAt (s τ m r q B : ℝ) :
    HasDerivAt (energy s τ m r q) (-2*s*r*τ*q*Real.cos (q*B)) B := by
  have h := (Real.hasDerivAt_sin (q*B)).comp B ((hasDerivAt_id' B).const_mul q)
  have hh := ((((hasDerivAt_const B (1 : ℝ)).sub (h.const_mul τ)).const_mul
    (2*r)).const_add m).const_mul s
  exact hh.congr_deriv (by ring)

theorem field_hasDerivAt (B : ℝ) : HasDerivAt field direction B :=
  ((hasDerivAt_id' B).smul_const direction).congr_deriv (one_smul ℝ _)

end FreeSplit

end SeedCore.V5.B7Wilson
