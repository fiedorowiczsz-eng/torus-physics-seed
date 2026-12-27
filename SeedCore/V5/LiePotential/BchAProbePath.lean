import SeedCore.V5.LiePotential.BchAProbeLocal
import SeedCore.V5.LiePotential.BchAInfinitesimal
import SeedCore.V5.LiePotential.BchAClosed

/-!
# Dowolna jednoparametrowa podgrupa lokalnych zmian ram

Funkcja K przypisuje każdemu węzłowi niezależny bezśladowy generator
hermitowski. Dla g(t,x) = exp(itK(x)) zbieżność podniesień do danych
początkowych jest równoważna przestrzennej stałości K.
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

open Mirror (X Y)
open Filter
open scoped Topology
variable {n : Fin 3 → ℕ} {q : ℝ}

open SeedCore.L5_JRCurrent (turn turn_hopf)

theorem link_rate (K : Color) :
    HasDerivAt (fun t : ℝ => link t K) (Complex.I • K.val) 0 := by
  obtain ⟨v,hv,r,rfl⟩ := axis_of_color K
  have he : (fun t : ℝ => link t (r • fromSeed v)) =
      (fun t : ℝ => turn (fromSeed v).val (r*t)) := by
    funext t
    rw [link_axis hv,mul_comm]
    exact (turn_hopf hv _).symm
  rw [he]
  exact Axis.turn_scaled _ _

def expFrame (K : Sites n → Color) (t : ℝ) : Gauge n :=
  ⟨fun y => link t (K y),fun y => link_su2 t (K y)⟩

theorem expFrame_zero (K : Sites n → Color) : expFrame K 0 = identityGauge n := by
  apply Subtype.ext
  exact funext fun _ => link_neutral _

theorem expFrame_limit (K : Sites n → Color) :
    Tendsto (expFrame K) (𝓝 0) (𝓝 (identityGauge n)) := by
  rw [← expFrame_zero K,tendsto_subtype_rng]
  exact tendsto_pi_nhds.mpr fun y => (link_rate (K y)).continuousAt

theorem expFrame_add (K : Sites n → Color) (s t : ℝ) (x : Sites n) :
    (expFrame K (s+t)).val x = (expFrame K s).val x * (expFrame K t).val x := by
  obtain ⟨u,hu,r,h⟩ := axis_of_color (K x)
  simp only [expFrame,h,link_axis hu,add_mul,hopf_add hu]

variable [∀ i, NeZero (n i)]

theorem expFrame_global (K : Sites n → Color) :
    (∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, (expFrame K t).val x = (expFrame K t).val 0) ↔
      ∀ x, K x = K 0 := by
  constructor
  · intro h x
    have he : (fun t : ℝ => link t (K x)) =ᶠ[𝓝 0] (fun t => link t (K 0)) :=
      h.mono (fun _ ht => ht x)
    have hd := (link_rate (K x)).unique ((link_rate (K 0)).congr_of_eventuallyEq he)
    exact Subtype.ext ((smul_right_inj Complex.I_ne_zero).mp hd)
  · intro h
    exact Eventually.of_forall fun t x => congrArg (link t) (h x)

theorem generator_iff (hq : q ≠ 0) (K : Sites n → Color) :
    (∃ F : ℝ → Potential n → Potential n, ∀ A,
      Tendsto (fun t => F t A) (𝓝 0) (𝓝 A) ∧
        ∀ᶠ t in 𝓝 (0 : ℝ), Lifts q (expFrame K t) A (F t A)) ↔ ∀ x, K x = K 0 :=
  (family_iff hq (expFrame_limit K)).trans (expFrame_global K)

theorem two_generator_iff (hq : q ≠ 0) (K : Sites n → Color) :
    (∃ P Q : ℝ → Potential n, Tendsto P (𝓝 0) (𝓝 (probe n q X)) ∧
      Tendsto Q (𝓝 0) (𝓝 (probe n q Y)) ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      Lifts q (expFrame K t) (probe n q X) (P t) ∧
      Lifts q (expFrame K t) (probe n q Y) (Q t)) ↔ ∀ x, K x = K 0 :=
  (two_iff hq _ _).trans (expFrame_global K)

def velocity (K : Sites n → Color) (U : Links n) (i : Fin 3) (x : Sites n) : Mat2 :=
  (Complex.I • (K x).val) * U i x - U i x * (Complex.I • (K (after i x)).val)

theorem endpoint_rate (K : Sites n → Color) (U : Links n) (i : Fin 3) (x : Sites n) :
    HasDerivAt (fun t : ℝ => nonAbelianGaugeTransform (expFrame K t).val U i x)
      (velocity K U i x) 0 := by
  have hd := ((link_rate (K x)).mul_const (U i x)).mul (link_rate (-K (after i x)))
  simp only [nonAbelianGaugeTransform,expFrame,velocity,← link_neg_eq,link_neutral,
    Submodule.coe_neg,smul_neg,Matrix.mul_one,Matrix.one_mul,Matrix.mul_neg,sub_eq_add_neg] at hd ⊢
  exact hd

end Displacement

end SeedCore.V5.BchA
