import SeedCore.V5.Charge.ChargeCAxial
import SeedCore.V5.Charge.ChargeCRigidity

/-!
# Pełny komutant punktowy chiralnego JR z r ≠ 0

Dodatkowy składnik jest zawsze wielokrotnością axial, ze znakiem
przeciwnym u każdego sąsiada. Wymaga m+3r = 0, parzystych okresów
oraz modelu, w którym dozwolone jest różne działanie w różnych
węzłach. Nie jest ładunkiem między dwiema liniami izospinu.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m r g : ℝ} {T : Sites n → Internal}

def WilsonForm (m r : ℝ) (T : Sites n → Internal) : Prop :=
  ∃ (c : ℂ) (d : Sites n → ℂ),
    (∀ x X, T x X = c • X + d x • onSpin axial X) ∧
    (∀ x a, d (after a x) = -d x) ∧ (m + 3*r = 0 ∨ d = 0)

theorem SiteBlocks.axial_form (h : SiteBlocks axial m r g T) (hr : r ≠ 0)
    (x : Sites n) : ∃ c d : ℂ, ∀ p, firstBlock (T x) p = c • p + d • axial p := by
  apply intertwined_form (G := firstBlock (T (after 0 x)))
  · intro a p
    rw [h.transport_alpha hr,h.flip hr,h.flip hr]
  · exact h.transport_beta hr x 0

theorem SiteSymmetry.wilson_form (h : SiteSymmetry axial m r g T) (hr : r ≠ 0) :
    WilsonForm m r T := by
  choose c d he using h.blocks.axial_form hr
  have step (x : Sites n) (a : Fin 3) : c (after a x) = c x ∧ d (after a x) = -d x := by
    apply axial_coefficients
    intro p
    rw [← he,h.blocks.flip hr,he,axial_beta]
    apply Prod.ext <;> simp [betaSpin]
  have hc := constant_on_torus c (fun x a => (step x a).1)
  refine ⟨c 0,d,?_,fun x a => (step x a).2,or_iff_not_imp_left.mpr fun hm => ?_⟩
  · intro x X
    rw [equivariant_spin (h.1 x)]
    funext i
    exact (he x (X i)).trans (by rw [hc x]; rfl)
  · funext x
    have e : c (after 0 x) = c x ∧ d (after 0 x) = d x := by
      apply axial_coefficients
      intro p
      rw [← he, ← he, h.blocks.same_if_mass hr hm]
    have heq : d x = -d x := e.2.symm.trans (step x 0).2
    exact (mul_eq_zero.mp (show (2 : ℂ)*d x = 0 by linear_combination heq)).resolve_left
      two_ne_zero

omit [∀ a, NeZero (n a)] in
theorem spin_combination {f : DiracSpinor → DiracSpinor} (hf : SpinLinear f)
    (c d : ℂ) (X Z : IsoSpinor) :
    onSpin f (c • X + d • Z) = c • onSpin f X + d • onSpin f Z :=
  funext fun i => hf c d (X i) (Z i)

omit [∀ a, NeZero (n a)] in
theorem colour_combination (M : Mat2) (c d : ℂ) (X Z : IsoSpinor) :
    isoActSpinor M (c • X + d • Z) = c • isoActSpinor M X + d • isoActSpinor M Z := by
  funext i
  simp only [actSpinor_apply,Pi.add_apply,Pi.smul_apply,smul_add,smul_comm c,smul_comm d]
  abel

omit [∀ a, NeZero (n a)] in
theorem axial_hop_combination (r s : ℝ) (a : Fin 3) (c d : ℂ) (X : IsoSpinor) :
    c • onSpin (hop r s a) X + d • onSpin axial (onSpin (hop r s a) X) =
      onSpin (hop r s a) (c • X + (-d) • onSpin axial X) := by
  rw [spin_combination (hop_linear _ _ _),_root_.neg_smul]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,onSpin,axial_hop,smul_neg]

theorem WilsonForm.blocks (h : WilsonForm m r T) : SiteBlocks axial m r g T := by
  obtain ⟨c,d,he,hd,hm⟩ := h
  have hc (x : Sites n) : ColourEquivariant (T x) := by
    intro G _ X
    rw [he, he, onSpin_comm axial_linear, colour_combination]
  have ha (x : Sites n) (X : IsoSpinor) :
      T x (onSpin axial X) = onSpin axial (T x X) := by
    rw [he, he, spin_combination axial_linear]
  refine ⟨hc,fun x a X => ?_,fun x a X => ?_,fun x Φ _ X => ?_⟩
  · rw [he,he,hd,axial_hop_combination]
  · have hb : d (before a x) = -d x := by
      have hh := hd (before a x) a
      rw [after_before] at hh
      rw [hh,neg_neg]
    rw [he,he,hb,axial_hop_combination]
  · rw [siteBlock, siteBlock, map_add, map_smul, map_smul, equivariant_matrix (hc x), ha]
    rcases hm with hm | hz
    · simp [hm]
    · simp only [he,hz,Pi.zero_apply,zero_smul,add_zero,onSpin_scale betaSpin_linear]

/-- Klasyfikacja bez założenia jednakowej reprezentacji we wszystkich węzłach. -/
theorem site_wilson_iff (hr : r ≠ 0) :
    SiteSymmetry axial m r g T ↔ WilsonForm m r T :=
  ⟨fun h => h.wilson_form hr, fun h => h.blocks.symmetry⟩

end SeedCore.V5.ChargeC
