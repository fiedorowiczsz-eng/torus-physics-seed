import SeedCore.V5.FaceFlux.FaceBAxisForces
import SeedCore.V5.FaceFlux.FaceBMaxwell
import SeedCore.V5.FaceFlux.FaceBFlow
import SeedCore.V5.YangMills.B1Comparison
import SeedCore.V5.YangMills.B1RestrictVelocity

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
Rzeczywista redukcja w jednostkach kratowych 36A. Stan zawiera
niezależne F. Dla F = dA otrzymujemy dokładnie układ embeddedJRMaxwell
z v4. Kryterium dotyczy całej trajektorii i nie zakłada, że ogólna
materia spełnia warunki osiowe z samych danych początkowych.
-/

open SeedCore.V5

variable {n : Fin 3 → ℕ} {u : SeedPair}

def axialPath (u : SeedPair) (ψ : ℝ → DoubletField n) (A E F : ℝ → LinkArray n) :
    ℝ → Extended n := fun t => axialState u (ψ t) (A t) (E t) (F t)

theorem axial_rate (u : SeedPair) {A : ℝ → LinkArray n} {V : LinkArray n} {t : ℝ}
    (h : ∀ a x, HasDerivAt (fun v => A v a x) (V a x) t) :
    HasDerivAt (fun v => axial u (A v)) (axial u V) t :=
  hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => (h a x).smul_const (fromSeed u)

theorem axial_neg (u : SeedPair) (E : LinkArray n) : axial u (-E) = -axial u E := by
  funext a x
  exact _root_.neg_smul (E a x) (fromSeed u)

variable [∀ a, NeZero (n a)]
variable {ψ : ℝ → DoubletField n} {A E F : ℝ → LinkArray n} {c : Couplings}

def AxialMotion (u : SeedPair) (c : Couplings) (ψ : ℝ → DoubletField n)
    (A E F : ℝ → LinkArray n) : Prop :=
  jrEvolution c.m c.r c.gY (fun t => embed u 1 (A t)) (fun _ _ => blochHiggs u) ψ ∧
  (∀ t a x, HasDerivAt (fun v => A v a x) (-E t a x) t) ∧
  (∀ t a x, HasDerivAt (fun v => E v a x) (realForce u c (ψ t) (A t) (F t) a x) t) ∧
  (∀ t a x, HasDerivAt (fun v => F v a x) (-cyclicFlux (E t) a x) t)

theorem AxialMotion.link_rate (hd : AxialMotion u c ψ A E F)
    (hu : normSq u = 1) (t : ℝ) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun v => embed u 1 (A v) a x)
      (linkSpeed (embed u 1 (A t) a x) (axial u (E t) a x)) t := by
  have hm := B1Restrict.motion_of_velocity (A := A) (E := E) hu 1 hd.2.1
  refine (B1Bridge.mrate.mpr (hm t a x)).congr_deriv ?_
  simp only [B1Restrict.axisLinks,B1Restrict.axisSite,Complex.ofReal_neg,Complex.ofReal_one,
    neg_one_mul,axial,linkSpeed,Submodule.coe_smul,fromSeed,Complex.coe_smul]

theorem AxialMotion.lift_rate (s : Side) (hd : AxialMotion u c ψ A E F)
    (hu : normSq u = 1) (t : ℝ) :
    HasDerivAt (axialPath u ψ A E F)
      ((fieldsSpeed c (axialFields u (ψ t) (A t)) (axial u (E t),0),
        axial u (realForce u c (ψ t) (A t) (F t)),0),-curl s (embed u 1 (A t)) (axial u (E t))) t := by
  rw [curl_axis s hu,← axial_neg]
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,axial_rate u (V := -cyclicFlux (E t)) (hd.2.2.2 t)⟩
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
  · refine (derivative_prod_iff _ _ _).mpr
      ⟨hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr (hd.link_rate hu t a),?_⟩
    exact (derivative_prod_iff _ _ _).mpr ⟨hasDerivAt_const _ _,
      hasDerivAt_pi.mpr fun x => iso_deriv_iff.mp (hd.1 t x)⟩
  · exact (derivative_prod_iff _ _ _).mpr ⟨axial_rate u (hd.2.2.1 t),hasDerivAt_const _ _⟩

theorem AxialMotion.lift_iff (s : Side) (hd : AxialMotion u c ψ A E F)
    (hu : normSq u = 1) :
    Solves s c (axialPath u ψ A E F) ↔
      (∀ t, B1Restrict.currentAligned u c.r (embed u 1 (A t)) (ψ t)) ∧
      ∀ t, B1Restrict.scalarBalanced u c.lam c.v c.gY (ψ t) := by
  rw [← forall_and]
  constructor
  · intro h t
    apply (axial_acceleration_iff s hu c (ψ t) (A t) (F t)).mp
    exact congrArg (fun z : Extended n => z.1.2) ((h t).unique (hd.lift_rate s hu t))
  · intro h t
    refine (hd.lift_rate s hu t).congr_deriv (Prod.ext (Prod.ext rfl ?_) rfl)
    exact ((axial_acceleration_iff s hu c (ψ t) (A t) (F t)).mpr (h t)).symm

theorem AxialMotion.global_iff (s : Side) (hd : AxialMotion u c ψ A E F)
    (hu : normSq u = 1) {z : ℝ → Extended n} (hz : Solves s c z)
    (h0 : z 0 = axialState u (ψ 0) (A 0) (E 0) (F 0)) :
    z = axialPath u ψ A E F ↔
      (∀ t, B1Restrict.currentAligned u c.r (embed u 1 (A t)) (ψ t)) ∧
      ∀ t, B1Restrict.scalarBalanced u c.lam c.v c.gY (ψ t) := by
  rw [← hd.lift_iff s hu]
  constructor
  · rintro rfl
    exact hz
  · intro h
    exact (global_Cauchy s c _ (axial_physical hu _ _ _ _)).unique ⟨h0,hz⟩ ⟨rfl,h⟩

theorem jr_motion (hd : embeddedJRMaxwell u c.m c.r c.gY 1 ψ A E) :
    AxialMotion u c ψ A E (fun t => cyclicFlux (A t)) := by
  refine ⟨hd.1,hd.2.1,?_,?_⟩
  · intro t a x
    rw [realForce,cyclicForce_flux]
    exact hd.2.2 t a x
  · intro t a x
    have ha : HasDerivAt A (-E t) t :=
      hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hd.2.1 t i)
    have hf := hasDerivAt_pi.mp (hasDerivAt_pi.mp (cyclicFlux_rate ha) a) x
    refine hf.congr_deriv ?_
    simp only [cyclicFlux,SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux,Pi.neg_apply]
    ring

theorem jr_lift_iff (s : Side) (hu : normSq u = 1)
    (hd : embeddedJRMaxwell u c.m c.r c.gY 1 ψ A E) :
    Solves s c (axialPath u ψ A E (fun t => cyclicFlux (A t))) ↔
      (∀ t, B1Restrict.currentAligned u c.r (embed u 1 (A t)) (ψ t)) ∧
      ∀ t, B1Restrict.scalarBalanced u c.lam c.v c.gY (ψ t) :=
  (jr_motion (c := c) hd).lift_iff s hu

end SeedCore.V5.FaceB
