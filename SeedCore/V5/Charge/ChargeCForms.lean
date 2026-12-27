import SeedCore.V5.Charge.ChargeCBlocks

/-!
# Wystarczalność postaci normalnej

Każdy skalar jest symetrią wewnętrzną w sensie komutowania.
Dwa różne skalary pozostają możliwe przy m = r = g = 0. Unitarność
i zależność od parametru grupy wprowadza się w kolejnym kroku.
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

/-- Wygodny endomorfizm generujący cały komutant. -/
def chiral (l d : ℂ) : Internal where
  toFun := onSpin (weylScale l d)
  map_add' X Z := by
    funext i
    simpa [onSpin] using weyl_linear l d 1 1 (X i) (Z i)
  map_smul' c X := by
    funext i
    simpa [onSpin] using weyl_linear l d c 0 (X i) 0

theorem chiral_apply (l d : ℂ) (X : IsoSpinor) :
    chiral l d X = onSpin (weylScale l d) X := rfl

theorem chiral_same (c : ℂ) (X : IsoSpinor) : chiral c c X = c • X := rfl

theorem chiral_colour (l d : ℂ) : ColourEquivariant (chiral l d) :=
  fun G _ X => onSpin_comm (weyl_linear l d) G X

theorem weyl_hop_zero (l d : ℂ) (s : ℝ) (a : Fin 3) (p : DiracSpinor) :
    weylScale l d (hop 0 s a p) = hop 0 s a (weylScale l d p) := by
  apply Prod.ext <;> simp [weylScale, hop, pauli_smul, smul_comm l, smul_comm d]

theorem onSpin_scale {f : DiracSpinor → DiracSpinor} (hf : SpinLinear f)
    (c : ℂ) (X : IsoSpinor) : onSpin f (c • X) = c • onSpin f X := by
  funext i
  simpa [onSpin] using hf c 0 (X i) 0

theorem act_scale (M : Mat2) (c : ℂ) (X : IsoSpinor) :
    isoActSpinor M (c • X) = c • isoActSpinor M X := by
  funext i
  simp only [actSpinor_apply, Pi.smul_apply, smul_add, smul_comm c]

theorem scalar_blocks {Y : DiracSpinor → DiracSpinor} (hY : SpinLinear Y)
    (m r g : ℝ) (c : ℂ) : Blocks Y m r g (chiral c c) := by
  refine ⟨chiral_colour _ _,fun a X => ?_,fun a X => ?_,fun Φ _ X => ?_⟩
  · exact (onSpin_scale (hop_linear _ _ _) c X).symm
  · exact (onSpin_scale (hop_linear _ _ _) c X).symm
  · rw [chiral_same, chiral_same, siteBlock, siteBlock, smul_add, onSpin_scale betaSpin_linear,
      onSpin_scale hY, act_scale, smul_comm c, smul_comm c]

theorem chiral_blocks (Y : DiracSpinor → DiracSpinor) (l d : ℂ) :
    Blocks Y 0 0 0 (chiral l d) := by
  refine ⟨chiral_colour _ _,fun a X => ?_,fun a X => ?_,fun Φ _ X => ?_⟩
  · exact funext fun i => weyl_hop_zero l d _ _ (X i)
  · exact funext fun i => weyl_hop_zero l d _ _ (X i)
  · simp [siteBlock]

variable {Y : DiracSpinor → DiracSpinor} {m r g : ℝ} {T : Internal}

theorem NormalForm.blocks (h : NormalForm m r g T) (hY : SpinLinear Y) :
    Blocks Y m r g T := by
  obtain ⟨l,d,he,hs⟩ := h
  have ht : T = chiral l d := LinearMap.ext he
  rw [ht]
  rcases hs with rfl | ⟨rfl,rfl,rfl⟩
  · exact scalar_blocks hY _ _ _ _
  · exact chiral_blocks _ _ _

theorem blocks_iff_normal (hY : SpinLinear Y) (hy : MixesWeyl Y) :
    Blocks Y m r g T ↔ NormalForm m r g T :=
  ⟨fun h => h.normal hy, fun h => h.blocks hY⟩

/-- Poza granicą chiralną komutuje tylko jednolity skalar na ośmiu
zespolonych stopniach swobody jednego dubletu. -/
theorem NormalForm.scalar (h : NormalForm m r g T)
    (hnd : m ≠ 0 ∨ r ≠ 0 ∨ g ≠ 0) : ∃ c : ℂ, ∀ X, T X = c • X := by
  obtain ⟨l,d,he,hs⟩ := h
  have hd : l = d := hs.resolve_right (by
    rintro ⟨rfl,rfl,rfl⟩
    simp at hnd)
  subst d
  exact ⟨l,he⟩

end SeedCore.V5.ChargeC
