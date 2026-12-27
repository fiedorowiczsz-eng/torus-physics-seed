import SeedCore.V5.Charge.ChargeCJointLaw

/-!
# Próżnia materii i neutralność Higgsa także na torusie jednopunktowym

Centralne −I wykrywa dokładnie zerowe fermiony. Każde działanie
komutujące z SU(2) zachowuje ten zbiór, nawet gdy zależność między
działaniem na spinory i na Higgsa jest nieliniowa. W próżni pozostaje
test bozonowy. Dla tej części nie potrzeba dwóch różnych węzłów.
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
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)

variable {ι : Type} {n : Fin 3 → ℕ} {R : JointAction n ι}

def jointColour {G : Mat2} (hg : IsSU2Mat G) (X : Fibre ι) : Fibre ι :=
  (adj (adjoint_unitary hg) X.1,fun i => isoActSpinor G (X.2 i))

def JointCommutes (R : JointAction n ι) : Prop :=
  ∀ z t {G : Mat2} (hg : IsSU2Mat G) (X : Fibre ι),
    R z t (jointColour hg X) = jointColour hg (R z t X)

def vacuumPart (R : JointAction n ι) (z : Sites n) (t : ℝ) (A : Color) : Color :=
  (R z t (A,0)).1

theorem centre_act (X : Fibre ι) :
    jointColour (negative_su2 identity_su2) X = (X.1,-X.2) := by
  refine Prod.ext (Subtype.ext ?_) (funext fun i => ?_)
  · change (-1 : Mat2) * X.1.val * (-1 : Mat2)ᴴ = X.1.val
    simp
  · exact (act_negative 1 (X.2 i)).trans (congrArg Neg.neg (actSpinor_one _))

theorem JointCommutes.vacuum (h : JointCommutes R) (z : Sites n) (t : ℝ) (A : Color) :
    R z t (A,0) = (vacuumPart R z t A,0) := by
  have he := h z t (negative_su2 identity_su2) (A,0)
  rw [centre_act,centre_act,neg_zero] at he
  have e : (R z t (A,0)).2 = -(R z t (A,0)).2 := congrArg Prod.snd he
  refine Prod.ext rfl ?_
  apply (smul_eq_zero_iff_right (two_ne_zero : (2 : ℂ) ≠ 0)).mp
  rw [two_smul]
  exact add_eq_zero_iff_eq_neg.mpr e

theorem JointCommutes.adjoint (h : JointCommutes R) (z : Sites n) (t : ℝ) :
    AdjointEquivariant (vacuumPart R z t) := by
  intro G hg A
  have he := h z t hg (A,0)
  have hc : jointColour hg (A,(0 : Multiplet ι)) = (adj (adjoint_unitary hg) A,0) := by
    refine Prod.ext rfl (funext fun _ => ?_)
    exact map_zero (colourLinear G)
  rw [hc] at he
  exact congrArg Prod.fst he

variable [Fintype ι] [∀ a, NeZero (n a)] {d : Model ι}

theorem joint_pure_higgs (d : Model ι) (U : Links n) (A : LinkArray n) (Φ : Scalar n) :
    jointEnergy d U A (fun x => (Φ x,0)) = bosonic d.c (U,Φ,0) := by
  simp [jointEnergy,vEnergy,bare,matterTerm,jrInner,diracInner,pairInner]

theorem JointGauge.probe (h : JointGauge d R) (hc : JointCommutes R) :
    BosonicProbe d.c (vacuumPart R) := by
  intro G hg z A t
  have he := h.energy (fun _ _ => G) (fun _ _ => hg.physical) 0 (fun _ => t)
    (fun x => (higgsSpike z A x,0))
  simp only [hc.vacuum,joint_pure_higgs] at he
  exact he

theorem JointGauge.vacuum (h : JointGauge d R) (hc : JointCommutes R)
    (ha : ∀ z s t W, R z (s+t) W = R z s (R z t W)) (z : Sites n) (t : ℝ) (A : Color) :
    R z t (A,0) = (A,0) := by
  have h0 (x : Sites n) (V : Color) : vacuumPart R x 0 V = V :=
    congrArg Prod.fst (h.start x (V,0))
  have hadd (x : Sites n) (u v : ℝ) (V : Color) :
      vacuumPart R x (u+v) V = vacuumPart R x u (vacuumPart R x v V) := by
    have e := ha x u v (V,0)
    rw [hc.vacuum x v] at e
    exact congrArg Prod.fst e
  rw [hc.vacuum,bosonic_higgs_neutral h0 hadd hc.adjoint (h.probe hc)]

/-- Jeśli działanie na Higgsa jest niezależne od fermionów, wniosek
dla próżni staje się wnioskiem o wszystkich stanach. -/
theorem JointGauge.scalar_fixed (h : JointGauge d R) (hc : JointCommutes R)
    (ha : ∀ z s t W, R z (s+t) W = R z s (R z t W))
    (hind : ∀ z t V X, (R z t (V,X)).1 = (R z t (V,0)).1)
    (z : Sites n) (t : ℝ) (W : Fibre ι) : (R z t W).1 = W.1 := by
  obtain ⟨V,X⟩ := W
  rw [hind,h.vacuum hc ha]

end SeedCore.V5.ChargeC
