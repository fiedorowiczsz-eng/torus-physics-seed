import SeedCore.V5.Unification.UniFrozen
import SeedCore.V5.Unification.UniOperator
import SeedCore.V5.Charge.UniRankSharp
import SeedCore.V5.Unification.UniPullback
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ}

def yukawaDensity (b : Mode) (p : DiracSpinor) := (diracInner p (massOp b p)).re

def onsiteSum (b : Mode) (φ : Sites n → ℝ) (P : DiracField n) :=
  ∑ x, φ x * yukawaDensity b (P x)

/-- A site calculation before any field equations. The signed orientation
in the coupling cancels the colour sign and retains the charge-label sign. -/
theorem source_copy (b : Mode) (k : Fin 2) (p : DiracSpinor) (φ y : ℝ) :
    (jrInner (copyColour p k)
      (onsiteY b (y * pol k) (φ • fromSeed pole) (copyColour p k))).re =
      y * (φ * yukawaDensity b p) := by
  have hz : massOp b 0 = 0 := by
    simpa using massOp_linear b 0 0 0 0
  have hi : jrInner (copyColour p k)
      (isoActSpinor (φ • fromSeed pole).val (onSpin (massOp b) (copyColour p k))) =
        (φ : ℂ) * (pol k : ℂ) * diracInner p (massOp b p) := by
    rw [Submodule.coe_smul,← Complex.coe_smul,actSpinor_smul,jrInner_smul]
    fin_cases k <;>
      simp [jrInner,Fin.sum_univ_two,copyColour,onSpin,actSpinor_apply,
        fromSeed,blochHiggs_explicit,pole,pol,hz,diracInner,pairInner]
    ring
  rw [onsiteY,jrInner_smul,hi]
  fin_cases k <;> simp [yukawaDensity,pol]

variable [∀ a, NeZero (n a)]

def oneSpeciesEnergy (c : Couplings) (b : Mode) (q : ℝ) (k : Fin 2)
    (A : LinkArray n) (φ : Sites n → ℝ) (P : DiracField n) :=
  matterEnergy c.m c.r (-(pol k) * q) A P + c.gY * pol k * onsiteSum b φ P

theorem free_copy_block (b : Mode) (m r q : ℝ) (A : LinkArray n)
    (Φ : Scalar n) (V : DiracField n) (j : Fin 2) :
    (∑ x, (jrInner (copyColour (V x) j)
      (jrDiracH m r 0 (parallelLink q (fun _ _ => 1) A) (asMatrices Φ)
        (fun y => copyColour (V y) j) x)).re) =
      matterEnergy m r q A V := by
  have hh := single_energy b m r q A Φ (fun y => copyColour (V y) j)
  simp only [op,onsiteY,Complex.ofReal_zero,zero_smul,Pi.add_apply,add_zero] at hh
  refine hh.trans ?_
  rw [Finset.sum_eq_single j]
  · simp [copyColour]
  · intro l _ hl
    simp [copyColour,hl,matterEnergy,diracInner,pairInner]
  · simp

theorem locked_one (c : Couplings) (b : Mode) (q : ℝ) (P D : DiracField n)
    (A E : LinkArray n) (φ πh : Sites n → ℝ) (i : Four) :
    matterTerm (quartet c b q) (lock P D A E φ πh).1 i =
    oneSpeciesEnergy c b q i.1 A φ (if i.1 = 0 then P else D) := by
  let V := if i.1 = 0 then P else D
  let w := (lock P D A E φ πh).1
  let d := quartet c b q
  have hs (x : Sites n) : w.2.2 i x = copyColour (V x) i.2 := by
    funext j
    by_cases h : i.1 = 0 <;> simp [w,lock,lockSpin,V,copyColour,h]
  have hu : d.y i = c.gY * pol i.1 * pol i.2 := by simp [d,quartet,Model.y,mul_assoc]
  have hx : ∀ x, (jrInner (w.2.2 i x) (onsiteY b (d.y i) (w.1.2 x) (w.2.2 i x))).re =
      c.gY * pol i.1 * (φ x * yukawaDensity b (V x)) := by
    intro x
    rw [hs,hu]
    exact source_copy b i.2 (V x) (φ x) (c.gY * pol i.1)
  have he : (∑ x, (jrInner (w.2.2 i x)
      (jrDiracH c.m c.r 0 (linksAt d w i) (asMatrices w.1.2) (w.2.2 i) x)).re) =
      matterEnergy c.m c.r (-(pol i.1) * q) A V := by
    have hfld : w.2.2 i = fun x => copyColour (V x) i.2 := funext hs
    have hln : linksAt d w i = parallelLink (-(pol i.1)*q) (fun _ _ => 1) A := rfl
    rw [hfld,hln]
    exact free_copy_block b c.m c.r (-(pol i.1)*q) A w.1.2 V i.2
  change (∑ x, (jrInner (w.2.2 i x) (op b c.m c.r (d.y i)
    (linksAt d w i) w.1.2 (w.2.2 i) x)).re) = _
  simp only [op,Pi.add_apply,jrInner_add,Complex.add_re,Finset.sum_add_distrib,he,
    hx,← Finset.mul_sum]
  rfl

end SeedCore.V5.Product
