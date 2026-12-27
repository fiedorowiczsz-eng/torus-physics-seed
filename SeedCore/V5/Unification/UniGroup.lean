import SeedCore.V5.Unification.UniExistence
import SeedCore.V5.YangMills.B1YMHomeomorph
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

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem continuous_solution (d : Model ι) (s : Physical n ι) : Continuous (solution d s) :=
  continuous_iff_continuousAt.mpr fun t => ((solution_spec d s).evolves t).continuousAt

theorem continuous_advance (d : Model ι) :
    Continuous (fun p : ℝ × Physical n ι => advance d p.1 p.2) := by
  refine continuous_family (advance d) (fun s =>
    (continuous_solution d s).subtype_mk (fun t => (solution_spec d s).valid_all t)) ?_
  intro s T hT
  obtain ⟨C,hC,h⟩ := (solution_spec d s).stable T hT
  refine ⟨C,hC,?_⟩
  intro u hu t ht
  have he := h (solution d u) (solution_spec d u).evolves
  rw [(solution_spec d u).start,(solution_spec d s).start,← dist_eq_norm] at he
  change dist (solution d u t) (solution d s t) ≤ dist u.val s.val * C
  rw [dist_eq_norm]
  exact he hu t ht

theorem advance_map (d : Model ι) (t : ℝ) :
    Continuous (advance d t : Physical n ι → Physical n ι) :=
  (continuous_advance (n := n) d).comp
    (show Continuous (fun s : Physical n ι => (t,s)) from continuous_const.prodMk continuous_id)

def timeMap (d : Model ι) (t : ℝ) : Physical n ι ≃ₜ Physical n ι where
  toFun := advance d t
  invFun := advance d (-t)
  left_inv := advance_cancel d t
  right_inv := fun s => by simpa only [neg_neg] using advance_cancel d (-t) s
  continuous_toFun := advance_map d t
  continuous_invFun := advance_map d (-t)

abbrev GaussSpace (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (d : Model ι) :=
  {s : Physical n ι // Law d s.val}

def constrainedMap (d : Model ι) (t : ℝ) : GaussSpace n d ≃ₜ GaussSpace n d where
  toFun := fun s => ⟨advance d t s.val,(law_transport d t s.val).mpr s.property⟩
  invFun := fun s => ⟨advance d (-t) s.val,(law_transport d (-t) s.val).mpr s.property⟩
  left_inv := fun s => Subtype.ext (advance_cancel d t s.val)
  right_inv := fun s => Subtype.ext (by simpa only [neg_neg] using advance_cancel d (-t) s.val)
  continuous_toFun := ((advance_map d t).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((advance_map d (-t)).comp continuous_subtypeVal).subtype_mk _

end SeedCore.V5.Product
