import SeedCore.V5.Sector.CPTestCanonical
import SeedCore.V5.YangMills.B1GeneralFlow

/-!
# Symetria pełnego układu przy dowolnym niezerowym q

Korzystamy z dokładnego przeliczenia jednostek z 36A. Kryterium dotyczy
przestrzeni wszystkich fizycznych stanów, bez warunków osiowości, próżni
Higgsa ani więzów na trajektorię. Dopuszczamy obie energie 36A.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def FacesOnly (W : Links n → ℝ) : Prop :=
  ∀ U V : Links n, (∀ a b, ∃ e : Sites n ≃ Sites n,
    ∀ x, wilsonPlaquetteAction U a b x = wilsonPlaquetteAction V a b (e x)) → W U = W V

theorem faces_sum (f : ℝ → ℝ) :
    FacesOnly (n := n) (fun U => faceSum (fun a b x => f (wilsonPlaquetteAction U a b x))) := by
  intro U V h
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨e,he⟩ := h a b
  simp only [he]
  exact Equiv.sum_comp e (fun x => f (wilsonPlaquetteAction V a b x))

theorem faces_wilson (q : ℝ) : FacesOnly (n := n) (wilsonEnergy q) :=
  fun U V h => congrArg (· / (4*q^2)) (faces_sum id U V h)

theorem faces_cap (q : ℝ) : FacesOnly (n := n) (capEnergy q) :=
  fun U V h => congrArg (· / (4*q^2)) (faces_sum SeedCore.V5.B1Restrict.capAngle U V h)

variable {c : Couplings} {W : Links n → ℝ} {q : ℝ}

theorem FacesOnly.correct (h : FacesOnly W) (q : ℝ) :
    FacesOnly (correction (rescale q W)) := by
  intro U V hp
  rw [correction,correction,rescale,rescale,h U V hp,faces_wilson 1 U V hp]

/-- Symetria Hamiltonianu i jego pełnych krzywych całkowych. -/
structure Symmetry (c : Couplings) (W : Links n → ℝ) (q : ℝ) (S : Data n → Data n) : Prop where
  energy : ∀ s, total c W (S s).val = total c W s.val
  dynamics : ∀ z : ℝ → Data n, motion c W q (fun t => (z t).val) →
    motion c W q (fun t => (S (z t)).val)

variable {S T : Data n → Data n}

theorem Symmetry.comp (hS : Symmetry c W q S) (hT : Symmetry c W q T) :
    Symmetry c W q (S ∘ T) :=
  ⟨fun s => (hS.energy (T s)).trans (hT.energy s),
    fun z hz => hS.dynamics (fun t => T (z t)) (hT.dynamics z hz)⟩

theorem Symmetry.fixed (h : Symmetry c W q S) (hW : C11 W) (hq : q ≠ 0)
    {z : ℝ → Data n} (hz : motion c W q (fun t => (z t).val)) (h₀ : S (z 0) = z 0) :
    ∀ t, S (z t) = z t := by
  have he : (fun t => (S (z t)).val) = fun t => (z t).val :=
    (global_zero hW hq c (z 0).val (z 0).property).unique
      ⟨congrArg Subtype.val h₀,h.dynamics z hz⟩ ⟨rfl,hz⟩
  exact fun t => Subtype.ext (congrFun he t)

namespace Pull

omit [∀ a, NeZero (n a)] in
def onData (R : Pull n) (s : Data n) : Data n := ⟨R.act s.val s.property,R.physical s.property⟩

omit [∀ a, NeZero (n a)] in
def Scales (R : Pull n) : Prop :=
  ∀ (a : ℝ) (s : Data n),
    dilate a (R.onData s).val = R.act (dilate a s.val) s.property

theorem symmetry {R : Pull n} (hq : q ≠ 0) (hW : C11 W) (hR : R.Scales)
    (h : R.Preserves (units q c) (correction (rescale q W))) :
    Symmetry c W q R.onData := by
  constructor
  · intro s
    apply mul_left_cancel₀ (pow_ne_zero 2 hq)
    rw [← scale_total hq c W (R.onData s).property,← scale_total hq c W s.property,hR q s]
    exact h.energy_eq (dilate q s.val) s.property
  · intro z hz
    have hr := regular_correction hW q
    obtain ⟨_,hd⟩ := (conjugacy hq hr).mp hz
    apply (conjugacy hq hr).mpr
    refine ⟨fun t => (R.onData (z t)).property,?_⟩
    simp only [hR q]
    exact h.transform hr hd (fun t => (z t).property)

end Pull
end SeedCore.V5.CPTest
