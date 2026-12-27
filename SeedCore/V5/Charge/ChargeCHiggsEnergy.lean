import SeedCore.V5.Charge.ChargeCFiniteOrbit
import SeedCore.V5.Charge.ChargeCHiggsProbe

/-!
# Neutralność jednego rzeczywistego Higgsa bez założenia długości

Wystarczają dwie konfiguracje łączy SU(2) i pola skalarne wsparte
w jednym węźle. Działania w różnych węzłach mogą się różnić.
Test dotyczy rzeczywistej energii bosonic z SeedCore.V5.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM

theorem unit_axis_trace {L : Color} (hL : L.val * L.val = 1) :
    trPair L.val L.val = 1 := by
  rw [trPair,hL,trace_fin_two]
  norm_num

variable {n : Fin 3 → ℕ}

theorem spike_quartic (c : Couplings) (z : Sites n) {L : Color}
    (hL : L.val * L.val = 1) (a : ℝ) :
    quartic c (higgsSpike z (a • L)) - quartic c (0 : Scalar n) =
      c.lam * (a^2 - c.v^2)^2 - c.lam * (0 - c.v^2)^2 := by
  rw [quartic,quartic,← Finset.sum_sub_distrib,Finset.sum_eq_single z]
  · simp only [higgsSpike,ite_true,Pi.zero_apply,Submodule.coe_smul,
      trPair_smul_left,trPair_smul,unit_axis_trace hL,mul_one,← pow_two]
    simp [trPair]
  · intro y _ hy
    simp [higgsSpike,hy]
  · simp

variable [∀ b, NeZero (n b)]

theorem spike_bosonic (c : Couplings) (U : Links n) (z : Sites n) {L : Color}
    (hL : L.val * L.val = 1) (a : ℝ) :
    bosonic c (U,higgsSpike z (a • L),0) =
      (wilson U + quartic c (0 : Scalar n) - c.lam * (0 - c.v^2)^2) +
      (spatial U (higgsSpike z L) * a^2 + c.lam * (a^2 - c.v^2)^2) := by
  have he := spike_quartic c z hL a
  rw [bosonic]
  simp only [spike_scale,spatial_scale] at he ⊢
  linarith only [he]

variable {B : Sites n → ℝ → Color → Color}

/-- Drugi czynnik zachowuje łącza U. Próbujemy tylko stałego parametru
cechowania i dwóch stałych pól łączy, z zerową materią. -/
def BosonicProbe (c : Couplings) (B : Sites n → ℝ → Color → Color) : Prop :=
  ∀ (G : Mat2), TwoProbes G → ∀ (z : Sites n) (A : Color) (t : ℝ),
    bosonic c ((fun _ _ => G),fun x => B x t (higgsSpike z A x),0) =
    bosonic c ((fun _ _ => G),higgsSpike z A,0)

omit [∀ b, NeZero (n b)] in
theorem spike_transform (he : ∀ x t, AdjointEquivariant (B x t))
    (t : ℝ) (z : Sites n) (A : Color) :
    (fun x => B x t (higgsSpike z A x)) = higgsSpike z (B z t A) := by
  funext x
  by_cases hx : x = z
  · subst x
    simp [higgsSpike]
  · simp [higgsSpike,hx,adjoint_zero (he x t)]

theorem bosonic_higgs_neutral {c : Couplings}
    (h0 : ∀ x A, B x 0 A = A) (ha : ∀ x s t A, B x (s+t) A = B x s (B x t A))
    (he : ∀ x t, AdjointEquivariant (B x t)) (hp : BosonicProbe c B)
    (z : Sites n) (t : ℝ) (A : Color) : B z t A = A := by
  obtain ⟨a,M,hM,hs,hA⟩ := generator_unit_axis (K := A.val) A.property
  let L : Color := ⟨M,hM⟩
  have hl : L.val * L.val = 1 := hs
  have hL : L ≠ 0 := by
    intro hn
    have e := unit_axis_trace hl
    rw [hn] at e
    simp [trPair] at e
  have hx : A = a • L := Subtype.ext (hA.trans (Complex.coe_smul a L.val))
  obtain ⟨G,hg,hd⟩ := spike_spatial_pos z hL
  rw [hx]
  refine adjoint_energy_fixed (h0 z) (ha z) (he z) L hl a (lam := c.lam) (v := c.v) hd ?_ t
  intro s
  have e := hp G hg z (a • L) s
  rw [spike_transform he,adjoint_parallel (he z s) L hl,spike_bosonic c _ z hl,
    spike_bosonic c _ z hl] at e
  exact add_left_cancel e

theorem bosonic_probe_iff {c : Couplings}
    (h0 : ∀ x A, B x 0 A = A) (ha : ∀ x s t A, B x (s+t) A = B x s (B x t A))
    (he : ∀ x t, AdjointEquivariant (B x t)) :
    BosonicProbe c B ↔ ∀ z t A, B z t A = A := by
  refine ⟨bosonic_higgs_neutral h0 ha he,fun h G _ z A t => ?_⟩
  simp only [h]

end SeedCore.V5.ChargeC
