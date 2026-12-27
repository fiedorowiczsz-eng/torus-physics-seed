import SeedCore.V5.LiePotential.BchADisplacement
import SeedCore.V5.LiePotential.BchAFlip
import SeedCore.V5.LiePotential.BchAResonance
import SeedCore.V5.LiePotential.BchAScope

/-!
# Dwa gradienty o jednostkowych łączach

Na każdym okręgu używamy etykiet 0,1 naprzemiennie, a ostatniemu
węzłowi nadajemy etykietę 2. Różnica na każdym łączu między różnymi
węzłami ma moduł 1 lub 2. Po pomnożeniu przez 2π/q i ustaloną macierz
Pauliego dostajemy gradient ograniczony niezależnie od rozmiaru kraty.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace Displacement

open Mirror (X Y X_spec Y_spec)
open SeedCore.V5.B1Restrict (axis_self)
variable {u v w : SeedPair} {q : ℝ}

variable {n : Fin 3 → ℕ}

def digit {m : ℕ} (a : Fin m) : ℕ := if a.val + 1 = m then 2 else a.val % 2

theorem digit_bound {m : ℕ} (a : Fin m) : digit a ≤ 2 := by
  unfold digit
  split <;> omega

theorem digit_step {m : ℕ} [NeZero m] (hm : 1 < m) (a : Fin m) :
    digit (a+1) ≠ digit a := by
  have he : (a+1).val = (a.val+1) % m := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt hm]
  by_cases h : a.val+1 < m
  · rw [Nat.mod_eq_of_lt h] at he
    unfold digit
    split_ifs <;> omega
  · rw [show a.val + 1 = m by omega,Nat.mod_self] at he
    unfold digit
    split_ifs <;> omega

def code (x : Sites n) : ℤ := ∑ i, (digit (x i) : ℤ)

variable [∀ i, NeZero (n i)]

def step (i : Fin 3) (x : Sites n) : ℤ := code (after i x) - code x

theorem step_eq (i : Fin 3) (x : Sites n) :
    step i x = (digit (x i + 1) : ℤ) - digit (x i) := by
  rw [step,code,code,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp [after]
  · intro j _ hj
    simp [after,hj]
  · simp

theorem step_ne {i : Fin 3} {x : Sites n} (hx : x ≠ after i x) : step i x ≠ 0 := by
  have hm : 1 < n i := by
    have := NeZero.ne (n i)
    by_contra h
    exact hx (collapsed (show n i = 1 by omega) x).symm
  have ht := digit_step hm (x i)
  rw [step_eq]
  omega

theorem step_limit (i : Fin 3) (x : Sites n) : ((step i x) : ℝ)^2 ≤ 4 := by
  have ht := digit_bound (x i)
  have ht' := digit_bound (x i + 1)
  have hh : (-2 : ℤ) ≤ step i x ∧ step i x ≤ 2 := by rw [step_eq]; omega
  have hl : (-2 : ℝ) ≤ step i x := by exact_mod_cast hh.1
  have hu : (step i x : ℝ) ≤ 2 := by exact_mod_cast hh.2
  nlinarith

def probe (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (q : ℝ) (u : SeedPair) : Potential n :=
  gradient fun x => ((code x : ℝ) * (2 * Real.pi) / q) • fromSeed u

def radius (q : ℝ) (i : Fin 3) (x : Sites n) : ℝ := (step i x : ℝ) * (2 * Real.pi) / q

theorem probe_at (q : ℝ) (u : SeedPair) (i : Fin 3) (x : Sites n) :
    probe n q u i x = radius q i x • fromSeed u := by
  rw [radius,step,Int.cast_sub,sub_mul,sub_div]
  exact (color_sub_smul _ _ (fromSeed u)).symm

theorem probe_zero (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (q : ℝ) (u : SeedPair) :
    energy (probe n q u) = 0 := gradient_zero _

theorem probe_link (hu : normSq u = 1) (hq : q ≠ 0) (i : Fin 3) (x : Sites n) :
    link q (probe n q u i x) = 1 := by
  rw [probe_at,link_axis hu,radius,mul_div_cancel₀ _ hq]
  have h := full_rotation hu (step i x)
  rwa [link_axis hu,one_mul] at h

theorem radius_sq (hq : q ≠ 0) (i : Fin 3) (x : Sites n) :
    q^2 * (radius q i x)^2 = (step i x : ℝ)^2 * (4 * Real.pi^2) := by
  rw [← mul_pow,radius,mul_div_cancel₀ _ hq]
  ring

theorem probe_bound (hu : normSq u = 1) (hq : q ≠ 0) (i : Fin 3) (x : Sites n) :
    q^2 * lengthSq (probe n q u i x) ≤ 16 * Real.pi^2 := by
  rw [probe_at,lengthSq,axial_length hu,radius_sq hq]
  linarith only [mul_le_mul_of_nonneg_right (step_limit i x) (sq_nonneg Real.pi)]

end Displacement

end SeedCore.V5.BchA
