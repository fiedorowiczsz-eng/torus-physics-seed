import SeedCore.V5.Green.B8SingleGrid

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



/-- Closed box, so both representatives of each seam are included. -/
def Centered (N : ℕ) (h : ℝ) (x : X) :=
  ∀ i, |x i| ≤ ((N+1:ℕ):ℝ)*h/2

def reduce (N : ℕ) (z : Site) : Site := fun i => (z i : ZMod (N+1)).valMinAbs

theorem reduced (N : ℕ) (z : Site) : reduce N z ∈ box (N+1) := by
  intro i
  have ht := ZMod.natAbs_valMinAbs_le (z i : ZMod (N+1))
  have hs : 2 * (reduce N z i).natAbs ≤ N+1 := by
    change 2 * (z i : ZMod (N+1)).valMinAbs.natAbs ≤ N+1
    omega
  have he := (Nat.cast_le (α := ℝ)).mpr hs
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs] at he
  linarith

theorem same_site (N : ℕ) (z : Site) : wrap (N+1) (reduce N z) = wrap (N+1) z := by
  funext i
  apply (ZMod.finEquiv _).injective
  rw [wrap_apply,wrap_apply,reduce,ZMod.coe_valMinAbs]

theorem period_shift (N : ℕ) (z : Site) (i : Fin 3) :
    ∃ k : ℤ, (z i:ℝ) = (reduce N z i:ℝ) + ((N+1:ℕ):ℝ) * (k:ℝ) := by
  have hd : ((N+1:ℕ):ℤ) ∣ z i - reduce N z i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,reduce,ZMod.coe_valMinAbs,sub_self]
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,?_⟩
  have he : z i = reduce N z i + (↑(N+1:ℕ) : ℤ)*k := by linarith
  exact_mod_cast he

theorem nearest {x L : ℝ} (hx : |x| ≤ L/2) (k : ℤ) : |x| ≤ |x-L*k| := by
  by_cases hk : k = 0
  · simp [hk]
  have hu : (1:ℝ) ≤ |(k:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |k| from Int.add_one_le_of_lt (abs_pos.mpr hk))
  have hl : 0 ≤ L := by linarith [abs_nonneg x]
  have ht := abs_sub_le (L*(k:ℝ)) x 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg hl,abs_sub_comm] at ht
  linarith [mul_le_mul_of_nonneg_left hu hl]

theorem local_coordinate {N : ℕ} {h : ℝ} {x : X} (hh : 0 < h) (hx : Centered N h x)
    (y : X) (i : Fin 3) :
    |x i| ≤ h * (1+radius (reduce N (siteAt h (fun a => (x-y) a)))) + ‖y‖ := by
  let z := siteAt h (fun a => (x-y) a)
  obtain ⟨k,hk⟩ := period_shift N z i
  have he := siteAt_error (fun a => (x-y) a) hh i
  change |h*(z i:ℝ) - (x i - y i)| ≤ h at he
  have hv := radius_coordinate (reduce N z) i
  have hy : |y i| ≤ ‖y‖ := PiLp.norm_apply_le _ _
  refine (nearest (hx i) k).trans ?_
  rw [abs_le]
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 hh.le
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 hh.le
  rw [hk,abs_le] at he
  change - (h * (1+radius (reduce N z)) + ‖y‖) ≤ _ ∧ _ ≤ h * (1+radius (reduce N z)) + ‖y‖
  constructor <;> linarith [(abs_le.mp hy).1,(abs_le.mp hy).2]

end SeedCore.V5.B8PhysicalGreen
