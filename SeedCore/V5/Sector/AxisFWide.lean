import SeedCore.V5.Sector.AxisFNeutral
import SeedCore.V5.YangMills.B1RestrictNoGo

/-!
# Duży strumień i rzeczywista przeszkoda gałęzi

Warunek na ślad plaquette jest niezmiennikiem cechowania. Wyklucza
każde podniesienie do gałęzi |qB| ≤ π/2, nawet po zmianie osi Hopfa.
W szczególności nie wystarczy zastąpić dużego kąta innym reprezentantem.
-/

set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open SeedCore.V5 SeedCore.V5.B1YM SeedCore.V5.B1Restrict
open SeedCore.V5.B1Bridge (unpack scalar_alg unpack_alg axisState axisPath axis_physical)
open SeedCore.V5.B1General (motion total)
open SeedCore.V5.B1Restrict.Regular (C11)
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

open Real (pi)

variable [∀ a, NeZero (n a)] {u : SeedPair} {hu : normSq u = 1}
variable {c : Couplings} {q : ℝ} {U : Links n} {s : Phase n}
variable {z : ℝ → Phase n} {P D : DiracField n}

def Outside (U : Links n) : Prop :=
  ∃ a b x, 2 < wilsonPlaquetteAction U a b x

theorem Outside.gauge (h : Outside U) (g : B1YM.Gauge n) :
    Outside (nonAbelianGaugeTransform g.val U) := by
  obtain ⟨a,b,x,hx⟩ := h
  refine ⟨a,b,x,?_⟩
  rw [wilsonPlaquetteAction_gauge_invariant g.val g.unitary]
  exact hx

theorem Outside.no_branch (h : Outside U) (hu : normSq u = 1)
    {A : LinkArray n} (he : embed u q A = U) : ¬halfBranch q A := by
  obtain ⟨a,b,x,hx⟩ := h
  rw [← he,wilsonAction_embed hu,abelian_wilsonAction_eq_one_sub_cos] at hx
  intro hb
  linarith [half_cos (hb a b x)]

theorem Outside.no_flat (h : Outside U) (hu : normSq u = 1)
    {A : LinkArray n} (he : embed u q A = U) : flux A ≠ 0 := by
  intro hf
  apply h.no_branch hu he
  intro a b x
  rw [hf]
  simp only [Pi.zero_apply,mul_zero,abs_zero]
  positivity

theorem outside_arbitrary (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0) (R : ℝ) :
    ∃ A : LinkArray n, R < |q * flux A 2 0 0| ∧ 2*pi < |q * flux A 2 0 0| ∧
      Outside (embed u q A) := by
  obtain ⟨k,hk⟩ := exists_int_gt ((|R| + 2*pi) / (2*pi))
  let θ := pi + (k : ℝ) * (2*pi)
  have hc : Real.cos θ = -1 := by
    unfold θ
    rw [Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have hθ : |R| + 2*pi < θ := by
    have hh := (div_lt_iff₀ (by positivity : 0 < 2*pi)).mp hk
    unfold θ
    linarith [Real.pi_pos]
  let A : LinkArray n := spike 2 0 (θ/q)
  have he : q * flux A 2 0 0 = θ := by
    unfold A
    rw [spike_flux (by decide : (0 : Fin 3) ≠ 2) hn]
    field_simp
  refine ⟨A,?_,?_,2,0,0,?_⟩
  · rw [he]
    linarith [le_abs_self R, le_abs_self θ, Real.pi_pos]
  · rw [he]
    linarith [abs_nonneg R, le_abs_self θ]
  · rw [wilsonAction_embed hu, abelian_wilsonAction_eq_one_sub_cos, he, hc]
    norm_num

def NoMaxwellLift (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (z : ℝ → Phase n) : Prop :=
  ∀ B, embed u q B = (z 0).1.1 → ¬MaxwellPair hu c q B z

theorem FullSector.wilson_blocked (h : FullSector hu c (wilsonEnergy q) q s z)
    (hq : q ≠ 0) (hy : c.gY = 0) (hout : Outside s.1.1) :
    NoMaxwellLift hu c q z := by
  intro B hB hm
  rw [h.start] at hB
  have he := (h.wilson_maxwell_iff hq hy hB).mp hm 0
  rw [readA_start] at he
  exact hout.no_flat hu hB he

theorem FullSector.cap_blocked (h : FullSector hu c (capEnergy q) q s z)
    (hq : q ≠ 0) (hy : c.gY = 0) (hout : Outside s.1.1) :
    NoMaxwellLift hu c q z := by
  intro B hB hm
  rw [h.start] at hB
  have he := (h.cap_maxwell_iff hq hy hB).mp hm 0
  rw [readA_start] at he
  exact hout.no_branch hu hB he

/-- Dwa pełne przepływy z identycznego stanu początkowego. -/
theorem wide_neutral (hu : normSq u = 1) (hq : q ≠ 0)
    (hc : Chiral c) (hv : c.lam = 0 ∨ c.v ^ 2 = 1)
    (hn : 1 < n 0) (hp : NeutralPair P D) (R : ℝ) :
    ∃ (A : LinkArray n) (y z : ℝ → Phase n),
      R < |q * flux A 2 0 0| ∧ 2*pi < |q * flux A 2 0 0| ∧ Outside (embed u q A) ∧
      NeutralMotion hu c (wilsonEnergy q) q P D A y ∧
      NeutralMotion hu c (capEnergy q) q P D A z ∧
      y 0 = z 0 ∧ NoMaxwellLift hu c q y ∧ NoMaxwellLift hu c q z := by
  obtain ⟨A,hR,hπ,ho⟩ := outside_arbitrary hu hq hn R
  obtain ⟨y,hy⟩ := neutral_initial hu (B1General.regular_wilson q)
    (B1Restrict.Gauge.wilson_invariant q) hq hc hv hp A
  obtain ⟨z,hz⟩ := neutral_initial hu (B1General.regular_cap q)
    (B1Restrict.Gauge.cap_invariant q) hq hc hv hp A
  exact ⟨A,y,z,hR,hπ,ho,hy,hz,hy.start.trans hz.start.symm,
    hy.wilson_blocked hq hc.yukawa ho, hz.cap_blocked hq hc.yukawa ho⟩


end SeedCore.V5.AxisF
