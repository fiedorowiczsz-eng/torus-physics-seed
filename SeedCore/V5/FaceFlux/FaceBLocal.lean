import SeedCore.V5.FaceFlux.FaceBModel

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
Równoważny zapis sześciu równań z lokalnymi siłami. Tożsamość
remove_electric sprawdza znak usuwanego wyrazu poprzez różniczkowanie
na rzeczywistej krzywej próbnej linkCurve z 36A.
-/

open SeedCore.V5

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem remove_electric (w : Fields n) (a : Fin 3) (x : Sites n) (K : Color) :
    trPair ((B1Change.delta removeWilson w).1 a x).val K.val = -magneticForce w.1 a x K := by
  rw [← electricTest_pair,B1Change.delta_pair]
  have hu := ((derivative_prod_iff _ _ _).mp (linkCurve_rate w a x K)).1
  have ht := ((removeWilson_c11 (n := n)).derivative (linkCurve w a x K 0).1).comp_hasDerivAt 0 hu
  have hh : HasDerivAt (fun v => removeWilson (linkCurve w a x K v).1)
      (-magneticForce w.1 a x K) 0 := (magnetic_force_rate w a x K).neg
  have he := ht.unique hh
  rw [linkCurve_zero,Prod.fst_neg,map_neg] at he
  exact he

theorem remove_scalar (w : Fields n) :
    (B1Change.delta removeWilson w).2 = 0 := by
  funext x
  apply color_ext
  intro K
  rw [← scalarTest_pair,B1Change.delta_pair]
  have hz : B1Change.vel w (scalarTest x K) = 0 := by
    change (tangent w (scalarTest x K)).1 = 0
    funext a y
    simp [tangent_apply,scalarTest,linkSpeed]
  rw [hz,map_zero,neg_zero]
  simp [trPair]

def electricLocal (s : Side) (c : Couplings) (w : Fields n) (B : Faces n)
    (a : Fin 3) (x : Sites n) (K : Color) : ℝ :=
  trPair (curlAdj s w.1 B a x).val K.val + linkResponse w.1 w.2.1 a x K +
    jrCurrent K.val c.r w.1 w.2.2 a x

theorem electricLocal_eq (s : Side) (c : Couplings) (w : Fields n) (B : Faces n)
    (a : Fin 3) (x : Sites n) (K : Color) :
    electricLocal s c w B a x K = trPair ((acceleration s c w B).1 a x).val K.val := by
  simp only [acceleration,Prod.fst_add,Pi.add_apply,Submodule.coe_add,trPair_add_left,
    remove_electric,← electricRHS_eq,electricRHS,electricLocal]
  ring

theorem scalarLocal_eq (s : Side) (c : Couplings) (w : Fields n) (B : Faces n) (x : Sites n)
    (K : Color) : higgsRHS c w x K = trPair ((acceleration s c w B).2 x).val K.val := by
  rw [higgsRHS_eq,acceleration,Prod.snd_add,Prod.snd_add,remove_scalar,add_zero,add_zero]

def Equations (s : Side) (c : Couplings) (z : ℝ → Extended n) : Prop :=
  jrEvolution c.m c.r c.gY (fun t => (z t).1.1.1)
    (fun t => asMatrices (z t).1.1.2.1) (fun t => (z t).1.1.2.2) ∧
  ∀ t,
    (∀ a x, HasDerivAt (fun u => (z u).1.1.1 a x)
      (linkSpeed ((z t).1.1.1 a x) ((z t).1.2.1 a x)) t) ∧
    (∀ x, HasDerivAt (fun u => (z u).1.1.2.1 x) ((z t).1.2.2 x) t) ∧
    (∀ a x (K : Color), HasDerivAt (fun u => trPair ((z u).1.2.1 a x).val K.val)
      (electricLocal s c (z t).1.1 (z t).2 a x K) t) ∧
    (∀ x (K : Color), HasDerivAt (fun u => trPair ((z u).1.2.2 x).val K.val)
      (higgsRHS c (z t).1.1 x K) t) ∧
    (∀ a x, HasDerivAt (fun u => (z u).2 a x)
      (-faceCurl s (z t).1.1.1 (z t).1.2.1 a (a+1) x) t)

theorem equations_iff (s : Side) (c : Couplings) (z : ℝ → Extended n) :
    Equations s c z ↔ Solves s c z := by
  unfold Equations
  have hs (t : ℝ) (x : Sites n) (K : Color) :=
    scalarLocal_eq s c (z t).1.1 (z t).2 x K
  simp only [electricLocal_eq,hs,← trPair_deriv_iff]
  constructor
  · rintro ⟨hψ,h⟩ t
    obtain ⟨hU,hΦ,hE,hP,hB⟩ := h t
    refine (derivative_prod_iff _ _ _).mpr ⟨?_,hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr (hB a)⟩
    refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
    · refine (derivative_prod_iff _ _ _).mpr ⟨hasDerivAt_pi.mpr (fun a =>
        hasDerivAt_pi.mpr (hU a)),?_⟩
      exact (derivative_prod_iff _ _ _).mpr ⟨hasDerivAt_pi.mpr hΦ,
        hasDerivAt_pi.mpr fun x => iso_deriv_iff.mp (hψ t x)⟩
    · exact (derivative_prod_iff _ _ _).mpr ⟨hasDerivAt_pi.mpr (fun a =>
        hasDerivAt_pi.mpr (hE a)),hasDerivAt_pi.mpr hP⟩
  · intro hd
    have parts (t : ℝ) := (derivative_prod_iff _ _ _).mp (hd t)
    refine ⟨?_,fun t => ?_⟩
    · intro t x
      have hw := ((derivative_prod_iff _ _ _).mp (parts t).1).1
      have hψ := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp hw).2).2
      exact iso_deriv_iff.mpr (hasDerivAt_pi.mp hψ x)
    · obtain ⟨hw,hp⟩ := (derivative_prod_iff _ _ _).mp (parts t).1
      obtain ⟨hU,hr⟩ := (derivative_prod_iff _ _ _).mp hw
      obtain ⟨hE,hP⟩ := (derivative_prod_iff _ _ _).mp hp
      exact ⟨fun a => hasDerivAt_pi.mp (hasDerivAt_pi.mp hU a),
        hasDerivAt_pi.mp ((derivative_prod_iff _ _ _).mp hr).1,
        fun a => hasDerivAt_pi.mp (hasDerivAt_pi.mp hE a),hasDerivAt_pi.mp hP,
        fun a => hasDerivAt_pi.mp (hasDerivAt_pi.mp (parts t).2 a)⟩

end SeedCore.V5.FaceB
