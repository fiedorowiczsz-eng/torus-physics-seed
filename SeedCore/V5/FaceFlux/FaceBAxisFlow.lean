import SeedCore.V5.FaceFlux.FaceBReduction
import SeedCore.V5.FaceFlux.FaceBGauss

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.FaceB

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Warunek wyłącznie na danych początkowych dla rzeczywistego sektora
Maxwella bez materii. Pole Higgsa jest pełną zmienną dynamiczną i
startuje w równowadze. Jedyność pochodzi z układu nieograniczonego.
-/

open SeedCore.V5

variable {n : Fin 3 → ℕ} {u : SeedPair}

theorem defect_axis (s : Side) (hu : normSq u = 1) (θ r : ℝ) :
    defect s (hopfRot θ u) (r • fromSeed u) = 0 := by
  cases s
  · rw [defect_right,hopf_adj hu,map_smul,carry_axis hu,sub_self]
  · rw [defect_left,map_smul,carry_axis hu,sub_self]

variable [∀ a, NeZero (n a)]

theorem source_axis (s : Side) (hu : normSq u = 1) (q : ℝ) (A F : LinkArray n)
    (x : Sites n) : source s (embed u q A) (axial u F) x = 0 := by
  simp only [source,axial,plaquette_embed hu,defect_axis s hu,Finset.sum_const_zero]

theorem divergence_axis (hu : normSq u = 1) (q : ℝ) (A E : LinkArray n) (x : Sites n) :
    covDivE (embed u q A) (axial u E) x = divergence E x • (fromSeed u).val := by
  rw [covDivE,divergence,Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrArg Subtype.val (incoming_axis hu q A E a a x)
  have he := adjoint_unitary (embed_stabilizes hu q A a (before a x)).1
  rw [incoming,carry_val (isUnitaryMat_conjTranspose he),conjTranspose_conjTranspose] at h
  rw [h,diff]
  exact (congrArg Subtype.val (axis_sub u (E a x) (E a (before a x)))).symm

theorem gauss_axis (hu : normSq u = 1) (ψ : DoubletField n) (A E F : LinkArray n)
    (x : Sites n) :
    gauss (axialState u ψ A E F).1 x =
      divergence E x • (fromSeed u).val - (charge (ψ x)).val := by
  have hb : (bracket (fromSeed u) 0).val = 0 := by simp [bracket]
  simp only [gauss,axialState,divergence_axis hu,hb,Pi.zero_apply,sub_zero]

theorem axial_gauss_constant (s : Side) (hu : normSq u = 1) {c : Couplings}
    {ψ : ℝ → DoubletField n} {A E F : ℝ → LinkArray n}
    (hd : Solves s c (axialPath u ψ A E F)) :
    ∀ t x, gauss (axialPath u ψ A E F t).1 x = gauss (axialPath u ψ A E F 0).1 x :=
  (hd.gauss_constant_iff (axial_physical hu _ _ _ _)).mpr fun t x =>
    source_axis s hu 1 (A t) (F t) x

theorem vacuum_current_axis (u : SeedPair) (r : ℝ) (A : LinkArray n) :
    B1Restrict.currentAligned u r (embed u 1 A) 0 := by
  intro a x M hM
  have hz : jrCurrent M r (embed u 1 A) 0 a x = 0 := vacuum_current r _ ⟨M,hM⟩ _ _
  have hx : jrCurrent (blochHiggs u) r (embed u 1 A) 0 a x = 0 :=
    vacuum_current r _ (fromSeed u) _ _
  rw [hz,hx,mul_zero]

omit [∀ a, NeZero (n a)] in
theorem vacuum_higgs_axis (u : SeedPair) (c : Couplings) (hc : c.lam = 0 ∨ c.v^2 = 1) :
    B1Restrict.scalarBalanced (n := n) u c.lam c.v c.gY 0 := by
  intro x M _
  rcases hc with h | h <;> simp [B1Restrict.scalarResidual,B1Restrict.axialSource,h,vacuum_inner]

theorem MaxwellPath.motion (hu : normSq u = 1) (c : Couplings)
    {y : ℝ → RealState n} (hd : MaxwellPath y) :
    AxialMotion u c 0 (fun t => (y t).1) (fun t => (y t).2.1) (fun t => (y t).2.2) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t x
    apply iso_deriv_iff.mpr
    change HasDerivAt (fun _ : ℝ => (0 : IsoSpinor))
      ((-Complex.I) • dirac c (embed u 1 (y t).1,(fun _ => fromSeed u),0) x) t
    rw [vacuum_dirac,Pi.zero_apply,smul_zero]
    exact hasDerivAt_const _ _
  · intro t a x
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd.parts t).1 a) x
  · intro t a x
    have hr := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd.parts t).2.1 a) x
    refine hr.congr_deriv ?_
    have hj := vacuum_current c.r (embed u 1 (y t).1) (fromSeed u) a x
    change jrCurrent (blochHiggs u) _ _ _ _ _ = _ at hj
    simp only [realForce,Pi.zero_apply,Pi.sub_apply,jrCharge_eq_axis hu,Pi.smul_apply,hj,
      smul_zero,sub_zero]
  · intro t a x
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd.parts t).2.2 a) x

def vacuumState (u : SeedPair) (y : RealState n) : Extended n :=
  axialState u 0 y.1 y.2.1 y.2.2

theorem MaxwellPath.vacuum_solves (s : Side) (hu : normSq u = 1) (c : Couplings)
    (hc : c.lam = 0 ∨ c.v^2 = 1) {y : ℝ → RealState n} (hd : MaxwellPath y) :
    Solves s c (fun t => vacuumState u (y t)) :=
  ((hd.motion hu c).lift_iff s hu).mpr
    ⟨fun t => vacuum_current_axis u c.r (y t).1,fun _ => vacuum_higgs_axis u c hc⟩

theorem vacuum_reduction (s : Side) (hu : normSq u = 1) (c : Couplings)
    (hc : c.lam = 0 ∨ c.v^2 = 1) (y₀ : RealState n) :
    ∃! y : ℝ → RealState n, y 0 = y₀ ∧ MaxwellPath y ∧
      (∀ z : ℝ → Extended n, (z 0 = vacuumState u y₀ ∧ Solves s c z) ↔
        z = fun t => vacuumState u (y t)) ∧
      (∀ t x, gauss (vacuumState u (y t)).1 x = divergence y₀.2.1 x • (fromSeed u).val) := by
  obtain ⟨y,⟨hy,hd⟩,huniq⟩ := maxwell_global y₀
  have he := hd.vacuum_solves s hu c hc
  have h0 : vacuumState u (y 0) = vacuumState u y₀ := congrArg (vacuumState u) hy
  refine ⟨y,⟨hy,hd,?_,?_⟩,fun w hw => huniq w ⟨hw.1,hw.2.1⟩⟩
  · intro z
    constructor
    · intro hz
      have hp : Physical (vacuumState u y₀).1 := axial_physical hu _ _ _ _
      exact (global_Cauchy s c (vacuumState u y₀) hp).unique hz ⟨h0,he⟩
    · rintro rfl
      exact ⟨h0,he⟩
  · intro t x
    have hg : gauss (vacuumState u (y t)).1 x = gauss (vacuumState u (y 0)).1 x :=
      (he.gauss_constant_iff (axial_physical hu _ _ _ _)).mpr
        (fun v i => source_axis s hu 1 (y v).1 (y v).2.2 i) t x
    rw [hg,hy,vacuumState,gauss_axis hu,Pi.zero_apply,vacuum_charge,Submodule.coe_zero,sub_zero]

end SeedCore.V5.FaceB
