import SeedCore.V5.Sector.CPTestFull
import SeedCore.V5.Sector.CPTestYMShift
import SeedCore.V5.Sector.CPTestYMParityCost
import SeedCore.V5.Sector.CPTestYMTurn
import SeedCore.V5.YangMills.B1RestrictColour

/-!
# Symetrie na przestrzeni fizycznych danych 36A

Każdy wynik dotyczy pełnej dynamiki, z dowolnymi początkowymi pędami
i dubletem. W szczególności obejmuje Wilsona oraz capEnergy, w ich
własnych modelach i przy dowolnym q ≠ 0. Nie postulujemy równości sił
tych dwóch modeli z Maxwellem poza ich sektorami redukcji.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open SeedCore.V5.B1Change (delta delta_pair vel Solves vector energy)
open SeedCore.V5.B1Restrict.Regular (C11)
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1General (motion total regular_cap regular_wilson regular_correction
  rescale correction conjugacy scale_total global_zero)
open SeedCore.V5.B1Bridge (units dilate)
open SeedCore.V5.B1Restrict (wilsonEnergy capEnergy faceSum)

open SeedCore.V5.B1Restrict (axis_square)
open scoped Fin.CommRing

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {c : Couplings} {W : Links n → ℝ} {q : ℝ}

theorem YMShift.scales (d : Sites n) : (YMShift.pull d).Scales := fun _ _ => rfl

theorem YMParity.scales {σ : ℝ} (hσ : σ*σ = 1) :
    (YMParity.pull (n := n) hσ).Scales := by
  intro a s
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · funext x
    exact smul_comm a σ _
  · funext x
    exact ((spinMap betaSpin_linear).map_smul a _).symm
  · funext i x
    apply Subtype.ext
    simp only [Pull.onData,Pull.act,YMParity.pull,YMParity.mom,YMParity.backward_val,dilate,
      Prod.smul_fst,Pi.smul_apply,Submodule.coe_smul,Matrix.mul_smul,Matrix.smul_mul,smul_neg]
  · funext x
    exact smul_comm a σ _

omit [∀ a, NeZero (n a)] in
theorem YMTurn.scales {K : Mat2} (h : IsUnitaryMat K) (hk : Kᴴ = K) :
    (YMTurn.pull (n := n) h hk).Scales := by
  intro a s
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · funext x
    exact ((adjMap h).map_smul a _).symm
  · funext x
    exact ((isoTensor K).map_smul a _).symm
  · funext i x
    exact ((adjMap h).map_smul a _).symm
  · funext x
    exact ((adjMap h).map_smul a _).symm

theorem full_translation (hq : q ≠ 0) (hW : C11 W) (hF : FacesOnly W)
    (c : Couplings) (d : Sites n) : Symmetry c W q (YMShift.pull d).onData := by
  apply Pull.symmetry hq hW (YMShift.scales d)
  apply YMShift.preserves
  intro U _
  exact hF.correct q _ _ fun a b => ⟨Equiv.addRight d,YMShift.plaquette_eq d U a b⟩

theorem full_parity (hq : q ≠ 0) (hW : C11 W) (hF : FacesOnly W)
    {σ : ℝ} (hσ : σ*σ = 1) (hg : c.gY * σ = -c.gY) :
    Symmetry c W q (YMParity.pull hσ).onData := by
  apply Pull.symmetry hq hW (YMParity.scales hσ)
  apply YMParity.preserves
  · change c.gY / q * σ = -(c.gY / q)
    rw [div_mul_eq_mul_div,hg,neg_div]
  · intro U _
    exact hF.correct q _ _ fun a b => ⟨YMParity.faces n a b,YMParity.plaquette_eq U a b⟩

theorem full_colour (hq : q ≠ 0) (hW : C11 W) (hF : FacesOnly W)
    (c : Couplings) {K : Mat2} (h : IsUnitaryMat K) (hk : Kᴴ = K) :
    Symmetry c W q (YMTurn.pull h hk).onData := by
  apply Pull.symmetry hq hW (YMTurn.scales h hk)
  apply YMTurn.preserves
  intro U _
  exact hF.correct q _ _ fun a b => ⟨Equiv.refl _,YMTurn.plaquette_eq h U a b⟩

omit [∀ a, NeZero (n a)] in
theorem axis_unitary (hu : normSq u = 1) : IsUnitaryMat (blochHiggs u) := by
  constructor <;> rw [blochHiggs_hermitian,axis_square hu]

def turnH (hu : normSq u = 1) : Data n → Data n :=
  (YMTurn.pull (axis_unitary hu) (blochHiggs_hermitian u)).onData

def spaceH (hu : normSq u = 1) : Data n → Data n :=
  turnH hu ∘ (YMParity.pull (show (1 : ℝ)*1 = 1 by norm_num)).onData

def shiftH (hu : normSq u = 1) (d : Sites n) : Data n → Data n :=
  turnH hu ∘ (YMShift.pull d).onData

theorem full_spaceH (hq : q ≠ 0) (hW : C11 W) (hF : FacesOnly W)
    (hu : normSq u = 1) (hg : c.gY = 0) : Symmetry c W q (spaceH hu) :=
  (full_colour hq hW hF c (axis_unitary hu) (blochHiggs_hermitian u)).comp
    (full_parity hq hW hF (show (1 : ℝ)*1 = 1 by norm_num) (by simp [hg]))

theorem full_shiftH (hq : q ≠ 0) (hW : C11 W) (hF : FacesOnly W)
    (c : Couplings) (hu : normSq u = 1) (d : Sites n) : Symmetry c W q (shiftH hu d) :=
  (full_colour hq hW hF c (axis_unitary hu) (blochHiggs_hermitian u)).comp
    (full_translation hq hW hF c d)

theorem half_involution (i : Fin 3) (he : Even (n i)) :
    Function.Involutive (YMShift.pull (half n i)).onData :=
  fun s => Subtype.ext (YMShift.half_twice i he s.val s.property)

omit [∀ a, NeZero (n a)] in
theorem turnH_twice (hu : normSq u = 1) : Function.Involutive (turnH (n := n) hu) :=
  fun s => Subtype.ext (YMTurn.twice (axis_unitary hu) (blochHiggs_hermitian u) s.val s.property)

theorem shiftH_twice (hu : normSq u = 1) (i : Fin 3) (he : Even (n i)) :
    Function.Involutive (shiftH hu (half n i)) := by
  intro s
  have hc (z : Data n) : (YMShift.pull (half n i)).onData (turnH hu z) =
      turnH hu ((YMShift.pull (half n i)).onData z) := rfl
  simp only [shiftH,Function.comp_apply,hc,half_involution i he s,turnH_twice hu s]

theorem spaceH_commutes (hu : normSq u = 1) (s : Data n) :
    let P := (YMParity.pull (show (1 : ℝ)*1 = 1 by norm_num)).onData
    P (turnH hu s) = turnH hu (P s) := by
  intro P
  apply Subtype.ext
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · funext a x
    exact conjugate_dagger _ _ _
  · funext x
    change (1 : ℝ) • adj (axis_unitary hu) _ = adj (axis_unitary hu) ((1 : ℝ) • _)
    rw [one_smul,one_smul]
  · funext x
    exact YMParity.beta_act _ _
  · funext a x
    apply Subtype.ext
    simp only [P,turnH,Pull.onData,Pull.act,YMTurn.pull,YMParity.pull,YMParity.mom,
      YMParity.backward_val,YMTurn.mom,YMTurn.cfg,YMTurn.links,adj,conjugate_dagger,
      conjugate_product (axis_unitary hu),Matrix.mul_neg,Matrix.neg_mul]
  · funext x
    change (1 : ℝ) • adj (axis_unitary hu) _ = adj (axis_unitary hu) ((1 : ℝ) • _)
    rw [one_smul,one_smul]

theorem spaceH_twice (hu : normSq u = 1) : Function.Involutive (spaceH (n := n) hu) := by
  intro s
  let P := (YMParity.pull (n := n) (show (1 : ℝ)*1 = 1 by norm_num)).onData
  have hc : P (turnH hu (P s)) = turnH hu (P (P s)) := spaceH_commutes hu (P s)
  have he : P (P s) = s :=
    Subtype.ext (YMParity.twice (show (1 : ℝ)*1 = 1 by norm_num) s.val s.property)
  change turnH hu (P (turnH hu (P s))) = s
  rw [hc,he,turnH_twice hu s]

end SeedCore.V5.CPTest
