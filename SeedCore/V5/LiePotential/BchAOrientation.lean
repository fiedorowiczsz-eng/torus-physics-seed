import SeedCore.V5.LiePotential.BchANormalizer
import SeedCore.V5.LiePotential.BchARigidity

/-!
# Dokładny zakres symetrii rzeczywistego strumienia na osi

Jeśli choć jeden okres przekracza jeden, wystarczy pole zerowe i jedna
próba o niecentralnej plakietce. Zachowanie strumienia ze zwrotem
wymusza lokalny stabilizator osi. Na jednowęzłowym torusie wszystkie
strumienie znikają i ten test nie rozróżnia znaków.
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

open SeedCore.V5.B1Restrict (spike spike_flux other_axis)
open SeedCore.L4_DiracWilsonConservation
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]
variable {u : SeedPair} {g : Gauge n} {q : ℝ} {a b : Fin 3}

theorem oriented_two_tests (hu : normSq u = 1) {A B C : LinkArray n}
    (hz : Lifts q g (axialField u 0) (axialField u B))
    (hl : Lifts q g (axialField u A) (axialField u C))
    (hf : flux C a b 0 = flux A a b 0)
    (hn : Real.sin (q * flux A a b 0) ≠ 0) : AxisSign u g 1 := by
  rw [Lifts,project_axis hu,project_axis hu] at hl
  have he := congrArg (fun U => plaquette U a b 0) hl
  rw [plaquette_embed hu,plaquette_gauge_covariant g.val g.unitary,plaquette_embed hu,hf] at he
  let M := hopfRot (q * flux A a b 0) u
  have hc : Commute (g.val 0) M := by
    change g.val 0 * M = M * g.val 0
    rw [← Matrix.mul_one (g.val 0 * M),← (g.unitary 0).1,← Matrix.mul_assoc,
      show g.val 0 * M * (g.val 0)ᴴ = M from he.symm]
  have h₀ : adj (g.unitary 0) (fromSeed u) = fromSeed u :=
    (adj_fixed_iff _ _).mpr ((commute_hopf_iff hu hn _).mp hc).symm
  have hb := adj_inverse (g.unitary 0) (fromSeed u)
  rw [h₀] at hb
  apply (axis_sign_iff (by norm_num : (1 : ℝ)^2 = 1) u g).mpr
  intro x
  rw [one_smul,axis_from_zero hz]
  exact hb

theorem oriented_iff (hu : normSq u = 1) (hq : q ≠ 0) (hb : 1 < n b) (g : Gauge n) :
    (∀ A : LinkArray n, ∃ B, Lifts q g (axialField u A) (axialField u B) ∧ flux B = flux A) ↔
      ∃ h : Sites n → ℝ, axialGauge hu q h = g := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := other_axis b
    obtain ⟨B,hB,_⟩ := h 0
    obtain ⟨C,hC,hf⟩ := h (spike a 0 ((Real.pi/2)/q))
    apply (axis_plus_iff hu hq g).mp
    apply oriented_two_tests hu hB hC (a := a) (b := b) (by rw [hf])
    rw [spike_flux ha hb,mul_div_cancel₀ _ hq,Real.sin_pi_div_two]
    exact one_ne_zero
  · rintro ⟨h,rfl⟩ A
    exact ⟨gaugeLinks h A,(axial_symmetry hu q h A).1,
      funext fun i => funext fun j => funext fun x => flux_gauge_invariant h A i j x⟩

end SeedCore.V5.BchA
