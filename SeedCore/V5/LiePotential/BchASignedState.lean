import SeedCore.V5.LiePotential.BchAReflection
import SeedCore.V5.LiePotential.BchAAction

/-!
# Znak osi na przestrzeni fazowej

Pełny Higgs, pęd Higgsa i dublet obracają się jak w 36A.
Rzeczywiste pole elektryczne, strumień i ładunek mają jeden wspólny
znak. Zerowe tło i zerowanie więzu są niezmiennicze dla obu znaków.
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

namespace Axis

open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
variable {n : Fin 3 → ℕ} {u : SeedPair} {g : Gauge n} {s q : ℝ}

theorem signed_component (hs : s^2 = 1) (hg : AxisSign u g s)
    (x : Sites n) (K : Color) :
    trPair (adj (g.unitary x) K).val (fromSeed u).val = s * trPair K.val (fromSeed u).val := by
  have he : (g.val x)ᴴ * (fromSeed u).val * g.val x = (s • fromSeed u).val := by
    simpa only [backAxis,adj,conjTranspose_conjTranspose] using
      congrArg Subtype.val ((axis_sign_iff hs u g).mp hg x)
  rw [adj,trPair_adjoint,he,Submodule.coe_smul,trPair_smul]

theorem signed_density (hs : s^2 = 1) (hg : AxisSign u g s) (q : ℝ)
    (Ψ : DoubletField n) (x : Sites n) :
    jrChargeDensity u q (moveSpin g Ψ x) = s * jrChargeDensity u q (Ψ x) := by
  rw [← charge_seed,← charge_seed,moveSpin,charge_gauge (g.unitary x),signed_component hs hg]
  ring

theorem signed_torque (hs : s^2 = 1) (hg : AxisSign u g s)
    (Φ P : Scalar n) (x : Sites n) :
    torque u (moveHiggs g Φ) (moveHiggs g P) x = s * torque u Φ P x := by
  rw [torque,torque,moveHiggs,moveHiggs,bracket_gauge,signed_component hs hg]

theorem signed_mom (hg : AxisSign u g s) (E : LinkArray n) (P : Scalar n) :
    gaugeMom g (axialField u E,P) = (axialField u (s • E),moveHiggs g P) := by
  refine Prod.ext ?_ rfl
  funext i x
  have he : adjMap (g.unitary x) (fromSeed u) = s • fromSeed u := hg x
  change adjMap (g.unitary x) (E i x • fromSeed u) = (s * E i x) • fromSeed u
  rw [map_smul,he,smul_smul,mul_comm]

variable [∀ i, NeZero (n i)]

def signedAct (g : Gauge n) (s : ℝ) (h : Sites n → ℝ) (z : State n) : State n :=
  ((gaugeLinks h (s • z.1.1),moveHiggs g z.1.2),moveSpin g z.2.1,s • z.2.2.1,moveHiggs g z.2.2.2)

theorem signed_constraint (hs : s^2 = 1) (hg : AxisSign u g s) (q : ℝ)
    (h b : Sites n → ℝ) (z : State n) :
    constraint u q (s • b) (signedAct g s h z) = s • constraint u q b z := by
  have he (E : LinkArray n) (x : Sites n) : divergence (s • E) x = s * divergence E x := by
    simp only [divergence,diff,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_sub]
  funext x
  simp only [constraint,signedAct,axialGauss,jrGauss,he,signed_density hs hg,signed_torque hs hg,
    Pi.smul_apply,smul_eq_mul]
  ring

theorem signed_symmetry (hu : normSq u = 1) (hq : q ≠ 0) (hs : s^2 = 1) (hg : AxisSign u g s) :
    ∃ h : Sites n → ℝ, ∀ z : State n,
      Lifts q g (axialField u z.1.1) (axialField u (signedAct g s h z).1.1) ∧
      flux (signedAct g s h z).1.1 = s • flux z.1.1 ∧
      (∀ c, hamiltonian u q c (signedAct g s h z) = hamiltonian u q c z) ∧
      (∀ b, constraint u q (s • b) (signedAct g s h z) = s • constraint u q b z) := by
  obtain ⟨h,hh⟩ := normalizer_lift hu hq hs hg
  refine ⟨h,fun z => ?_⟩
  obtain ⟨hl,hf,he⟩ := hh z.1.1
  refine ⟨hl,hf,?_,fun b => signed_constraint hs hg q h b z⟩
  intro c
  have H := canonical_momentum_change hl c z.1.2 z.2.1 (axialField u z.2.2.1,z.2.2.2)
  rw [he,sub_self,signed_mom hg] at H
  exact sub_eq_zero.mp H

end Axis

end SeedCore.V5.BchA
