import SeedCore.V5.Green.B8Transport

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Energy

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_LinearGauss.Fourier SeedCore.V5.B8Time
open Filter Topology
open scoped RealInnerProductSpace

/-!
Propagation of a degree-three defect along a norm-bounded numerical
trajectory. The bound is polynomial in the wave number and involves
no restriction on the product of frequency and time step.
-/
open NormedSpace

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def StableGen (G : E →L[ℂ] E) : Prop := ∀ s : ℝ, ‖exp (s • G)‖ ≤ 3

omit [CompleteSpace E] in
theorem StableGen.bound {G : E →L[ℂ] E} (h : StableGen G) (s : ℝ) (x : E) :
    ‖flow G s x‖ ≤ 3 * ‖x‖ :=
  ((exp (s • G)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h s) (norm_nonneg _))

theorem StableGen.local_error {G : E →L[ℂ] E} (h : StableGen G) {g t M : ℝ} (hg : ‖G‖ ≤ g)
    {x y : E} (hx : ‖x‖ ≤ M) (hr : ‖y - quadratic G t x‖ ≤ g^3 * |t|^3 * M) :
    ‖y - flow G t x‖ ≤ 4 * g^3 * |t|^3 * M := by
  have hn := (norm_nonneg _).trans hg
  have hs : Speed G x (g*(3*M)) := fun s => (G.le_opNorm _).trans
    (mul_le_mul hg ((h.bound s x).trans (by gcongr)) (norm_nonneg _) hn)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (quadratic G t x) _).trans ?_
  rw [norm_sub_rev (quadratic G t x)]
  exact (add_le_add hr (stable_quadratic G _ hs hg t)).trans_eq (by ring)

theorem StableGen.steps {G : E →L[ℂ] E} (h : StableGen G) {g t M : ℝ} (hg : ‖G‖ ≤ g)
    (y : ℕ → E) (hy : ∀ i, ‖y i‖ ≤ M)
    (hr : ∀ i, ‖y (i+1) - quadratic G t (y i)‖ ≤ g^3 * |t|^3 * M) (n : ℕ) (s : ℝ) :
    ‖flow G s (y n) - flow G (s+n*t) (y 0)‖ ≤ n * (12*g^3*|t|^3*M) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul (n:ℝ),one_mul,show s + ((n:ℝ)*t+t) = s+t+n*t by ring]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (flow G (s+t) (y n)) _).trans ?_
    have hb : ‖flow G s (y (n+1)) - flow G (s+t) (y n)‖ ≤ 12*g^3*|t|^3*M := by
      rw [← flow_shift,← flow_diff]
      exact ((h.bound _ _).trans (mul_le_mul_of_nonneg_left (h.local_error hg (hy n)
        (hr n)) (by norm_num : (0:ℝ) ≤ 3))).trans_eq (by ring)
    exact (add_le_add hb (ih (s+t))).trans_eq (by ring)

theorem StableGen.compare {G H : E →L[ℂ] E} (hG : StableGen G) (hH : StableGen H)
    {g t T M δ : ℝ} (hh : ‖H‖ ≤ g) (ho : ‖H - G‖ ≤ δ)
    (x : E) (y : ℕ → E) (hx : ‖x‖ ≤ M) (hy : ∀ i, ‖y i‖ ≤ M)
    (hi : ‖y 0 - x‖ ≤ δ * M)
    (hr : ∀ i, ‖y (i+1) - quadratic H t (y i)‖ ≤ g^3 * |t|^3 * M)
    (n : ℕ) (hn : n * |t| ≤ T) :
    ‖y n - flow G (n*t) x‖ ≤ (12*T*g^3*t^2 + (3+9*T)*δ) * M := by
  have hg := (norm_nonneg _).trans hh
  have hm := (norm_nonneg _).trans hx
  have hd := (norm_nonneg _).trans ho
  have ht := (abs_nonneg _).trans (clock hn)
  have he := hH.steps hh y hy hr n 0
  rw [flow_zero, zero_add] at he
  have hs := stability_energy G H x (y 0) (clock hn)
    (fun s _ => hH s) (fun s _ => hG s) (C := 1) (D := M) (δ := δ)
    (by simpa only [one_mul] using ho) (by rwa [mul_comm])
  refine (norm_sub_le_norm_sub_add_norm_sub _ (flow H (n*t) (y 0)) _).trans
    ((add_le_add he hs).trans ?_)
  rw [show |t|^3 = |t| * t^2 by rw [← sq_abs t]; ring]
  nlinarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ g^3*t^2*M by positivity),
    mul_le_mul_of_nonneg_right hx (show 0 ≤ T*δ by positivity)]

end

end SeedCore.V5.B8Energy
