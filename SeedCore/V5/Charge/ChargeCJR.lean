import SeedCore.V5.Charge.ChargeCProbes

/-!
# Klasyfikacja dla operatorów SEED

Twierdzenia zapisane wprost z użyciem jrDiracH oraz scalarYukawaH.
Dla m, r lub g różnych od zera wykluczają przeciwne ładunki także po
zmianie bazy mieszającej spin i izospin, o ile zachowano zadane działanie
SU(2) oraz komutowanie z całą rodziną hamiltonianów.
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

variable {m r g : ℝ} {T : Internal}

theorem jr_centralizer (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (m r g : ℝ) (T : Internal) :
    (ColourEquivariant T ∧ ∀ (U : NonAbelianLinks n 2), (∀ a x, IsSU2Mat (U a x)) →
      ∀ Φ : Sites n → Mat2, (∀ x, IsSu2Alg (Φ x)) →
      ∀ (Ψ : DoubletField n) (x : Sites n),
        T (jrDiracH m r g U Φ Ψ x) = jrDiracH m r g U Φ (fun y => T (Ψ y)) x) ↔
      NormalForm m r g T := by
  simpa only [InternalSymmetry, full_axial] using
    (symmetry_iff_normal (n := n) (T := T) (m := m) (r := r) (g := g) axial_linear axial_mixes)

theorem scalar_yukawa_centralizer (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (m r g : ℝ)
    (T : Internal) :
    (ColourEquivariant T ∧ ∀ (U : NonAbelianLinks n 2), (∀ a x, IsSU2Mat (U a x)) →
      ∀ Φ : Sites n → Mat2, (∀ x, IsSu2Alg (Φ x)) →
      ∀ (Ψ : DoubletField n) (x : Sites n),
        T (scalarYukawaH m r g U Φ Ψ x) = scalarYukawaH m r g U Φ (fun y => T (Ψ y)) x) ↔
      NormalForm m r g T := by
  simpa only [InternalSymmetry, full_beta] using
    (symmetry_iff_normal (n := n) (T := T) (m := m) (r := r) (g := g) betaSpin_linear beta_mixes)

/-- Nie zakładamy położenia podprzestrzeni ani szczególnej bazy
po wyznaczeniu komutantu. Wystarczą dwa niezerowe wektory własne. -/
theorem NormalForm.weights_eq (h : NormalForm m r g T) (hnd : m ≠ 0 ∨ r ≠ 0 ∨ g ≠ 0)
    {X Z : IsoSpinor} (hX : X ≠ 0) (hZ : Z ≠ 0) {z w : ℂ}
    (hx : T X = z • X) (hz : T Z = w • Z) : z = w := by
  obtain ⟨c,hc⟩ := h.scalar hnd
  rw [hc, smul_left_inj hX] at hx
  rw [hc, smul_left_inj hZ] at hz
  exact hx.symm.trans hz

theorem NormalForm.no_split (h : NormalForm m r g T) (hnd : m ≠ 0 ∨ r ≠ 0 ∨ g ≠ 0)
    {q : ℝ} {X Z : IsoSpinor} (hX : X ≠ 0) (hZ : Z ≠ 0)
    (hx : T X = (-(q : ℂ)) • X) (hz : T Z = (q : ℂ) • Z) : q = 0 := by
  have he := congrArg Complex.re (h.weights_eq hnd hX hZ hx hz)
  simp only [Complex.neg_re, Complex.ofReal_re] at he
  linarith

end SeedCore.V5.ChargeC
