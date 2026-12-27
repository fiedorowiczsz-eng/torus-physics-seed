import SeedCore.V5.Charge.UniRank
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

def reproduceSpin (k : Fin 2) (i : Four) (j : Fin 2) : DiracSpinor →ₗ[ℂ] DiracSpinor :=
  if i.1 = k ∧ j = i.2 then LinearMap.id else 0

def copyColour (p : DiracSpinor) (j : Fin 2) : IsoSpinor := fun t => if t = j then p else 0

theorem two_complementary (p : DiracSpinor) :
    charge (copyColour p 0) + charge (copyColour p 1) = 0 := by
  apply color_ext
  intro K
  rw [Submodule.coe_add,trPair_add_left,charge_pair,charge_pair]
  have ht : K.val 0 0 + K.val 1 1 = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using traceless K
  have he : jrInner (copyColour p 0) (isoActSpinor K.val (copyColour p 0)) +
      jrInner (copyColour p 1) (isoActSpinor K.val (copyColour p 1)) =
      (K.val 0 0 + K.val 1 1) * diracInner p p := by
    simp [jrInner,Fin.sum_univ_two,actSpinor_apply,copyColour,diracInner,pairInner]
    ring
  rw [← neg_add,← Complex.add_re,he,ht]
  simp [trPair]

theorem charge_empty : charge 0 = 0 := by
  apply color_ext
  intro K
  rw [charge_pair]
  simp [jrInner,diracInner,pairInner,trPair]

theorem copy_equality (k : Fin 2) (i : Four) (p : DiracSpinor) :
    (fun j => reproduceSpin k i j p) = if i.1 = k then copyColour p i.2 else 0 := by
  funext j
  by_cases h : i.1 = k <;> by_cases hj : j = i.2 <;> simp [reproduceSpin,h,hj,copyColour]

def copyEmbedding (c : Couplings) (b : Mode) (q : ℝ) (k : Fin 2) :
    FibreEmbedding (quartet c b q).Q (-(pol k) * q) c.r where
  T := reproduceSpin k
  charged := by
    intro i j p
    by_cases h : i.1 = k
    · simp [quartet,h]
    · simp [reproduceSpin,h]
  hopping := by
    intro i j a s p
    by_cases h : i.1 = k ∧ j = i.2
    · simp [reproduceSpin,h]
    · have hz : hop c.r s a 0 = 0 := by
        simpa using hop_linear c.r s a 0 0 (0 : DiracSpinor) (0 : DiracSpinor)
      simp [reproduceSpin,h,hz]
  nontrivial := by
    refine ⟨(k,0),?_⟩
    rw [copy_equality]
    intro he
    have hh := congrFun he 0
    simp [copyColour,poleUp,pole] at hh
  neutral := by
    intro p
    fin_cases k <;>
      simp [Fintype.sum_prod_type,Fin.sum_univ_two,copy_equality,charge_empty,two_complementary]

theorem exact_multiplicity (c : Couplings) (b : Mode) (q : ℝ) (hq : q ≠ 0) :
    IsLeast {k : ℕ | ∃ Q : Fin k → ℝ, Nonempty (FibreEmbedding Q (-q) c.r) ∧
      Nonempty (FibreEmbedding Q q c.r)} 4 := by
  let e : Fin 4 ≃ Four := Fintype.equivOfCardEq (by simp [Four])
  let Q := (quartet c b q).Q
  have transport (k : ℝ) (L : FibreEmbedding Q k c.r) :
      Nonempty (FibreEmbedding (Q ∘ e) k c.r) := by
    refine ⟨⟨fun i => L.T (e i),fun i => L.charged (e i),fun i => L.hopping (e i),?_,?_⟩⟩
    · obtain ⟨i,hi⟩ := L.nontrivial
      exact ⟨e.symm i,by simpa only [e.apply_symm_apply] using hi⟩
    · intro p
      exact (e.sum_comp (fun i => charge (fun j => L.T i j p))).trans (L.neutral p)
  constructor
  · refine ⟨Q ∘ e,transport _ ?_,transport _ ?_⟩
    · simpa [pol] using copyEmbedding c b q 0
    · simpa [pol] using copyEmbedding c b q 1
  · rintro k ⟨Q',⟨P⟩,⟨D⟩⟩
    simpa using four_required hq P D

end SeedCore.V5.Product
