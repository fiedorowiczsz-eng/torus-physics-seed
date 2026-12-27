import SeedCore.V5.YangMills.B1RestrictCapShape
import SeedCore.V5.YangMills.B1RestrictCanonical

/-!
# Działanie zwarte regularne we wszystkich kierunkach

Skalarna funkcja śladu jest klasy C¹. Zróżniczkowanie pełnej energii
na krzywych nieabelowych daje kodywergencję periodycznego profilu siły,
bez zastrzeżenia dotyczącego osobliwych plakietek.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


open Real (pi)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q : ℝ}

def capEnergy (q : ℝ) (U : NonAbelianLinks n 2) : ℝ :=
  faceSum (fun a b x => capAngle (wilsonPlaquetteAction U a b x)) / (4 * q ^ 2)

def capFaces (q : ℝ) (A : LinkArray n) : Faces n :=
  fun i j x => capSlope (q * flux A i j x) / q

def capMagnetic (q : ℝ) (A : LinkArray n) : LinkArray n := coDiv (capFaces q A)

def halfBranch (q : ℝ) (A : LinkArray n) : Prop :=
  ∀ i j x, |q * flux A i j x| ≤ pi / 2

theorem capEnergy_gauge (q : ℝ) (G : GaugeField n 2) (hG : ∀ x, IsUnitaryMat (G x))
    (U : NonAbelianLinks n 2) :
    capEnergy q (nonAbelianGaugeTransform G U) = capEnergy q U := by
  simp only [capEnergy, wilsonPlaquetteAction_gauge_invariant G hG]

theorem capFaces_skew (q : ℝ) (A : LinkArray n) (i j : Fin 3) (x : Sites n) :
    capFaces q A i j x = -capFaces q A j i x := by
  rw [capFaces, capFaces, flux_skew A i j, mul_neg, capSlope_neg, neg_div]

theorem divergence_capMagnetic (q : ℝ) (A : LinkArray n) (x : Sites n) :
    divergence (capMagnetic q A) x = 0 :=
  divergence_coDiv _ (capFaces_skew q A) x

theorem cap_gradient (hu : normSq u = 1) (hq : q ≠ 0) (A : LinkArray n) :
    ActionGradient u q (capEnergy q) A (capMagnetic q A) := by
  intro K hK γ hγ
  let D := axisField u K
  have hw (a b x) : HasDerivAt (fun s => capAngle (wilsonPlaquetteAction (γ s) a b x))
      (2 * capSlope (q * flux A a b x) * flux D a b x) 0 := by
    have hh := plaquette_left_rate hu hK hγ a b x
    refine ((capAngle_rate _).comp 0 hh).congr_deriv ?_
    rw [hγ.1, wilsonAction_embed hu, abelian_wilsonAction_eq_one_sub_cos, capSlope]
    unfold D
    ring
  have h := faceSum_derivative
    (F := fun t a b x => capAngle (wilsonPlaquetteAction (γ t) a b x))
    (V := fun a b x => 2 * capSlope (q * flux A a b x) * flux D a b x) hw
  refine (h.div_const (4 * q ^ 2)).congr_deriv ?_
  have he : linkPair D (capMagnetic q A) / q =
      faceSum (fun a b x => flux D a b x * capFaces q A a b x) / (2 * q) := by
    rw [← coDiv_pair D _ (capFaces_skew q A), capMagnetic]
    field_simp
  rw [he]
  simp only [faceSum, Finset.sum_div, capFaces]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun x _ => ?_
  field_simp
  ring

theorem capMagnetic_iff (hq : q ≠ 0) (A : LinkArray n) :
    capMagnetic q A = magnetic A ↔ halfBranch q A := by
  constructor
  · intro hm
    have h := coDiv_pair A (capFaces q A) (capFaces_skew q A)
    rw [← capMagnetic,hm,magnetic,coDiv_pair A _ (flux_skew A)] at h
    let F : Faces n := fun i j x => q * flux A i j x
    have hz : faceSum (fun i j x => F i j x * F i j x - F i j x * capSlope (F i j x)) = 0 := by
      have hh := congrArg (fun z => q ^ 2 * z) h
      rw [← sub_eq_zero] at hh
      refine Eq.trans ?_ hh
      simp only [F, capFaces, faceSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun x _ => ?_
      field_simp
    exact fun i j x => (capSlope_gap_iff _).mp
      ((faceSum_zero_iff (fun a b y => capSlope_gap (F a b y))).mp hz i j x)
  · intro h
    have he : capFaces q A = flux A := by
      funext i j x
      rw [capFaces, capSlope_exact (h i j x), mul_div_cancel_left₀ _ hq]
    rw [capMagnetic, he]
    rfl

theorem capEnergy_iff (hu : normSq u = 1) (hq : q ≠ 0) (A : LinkArray n) :
    capEnergy q (embed u q A) = emEnergy A 0 ↔ halfBranch q A := by
  let G : Faces n := fun a b x => (q * flux A a b x) ^ 2
  let F : Faces n := fun a b x => capAngle (2 * (1 - Real.cos (q * flux A a b x)))
  have he : emEnergy A 0 = faceSum G / (4 * q ^ 2) := by
    rw [emEnergy_faces]
    simp only [linkPair, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_div, zero_add,
      G, mul_pow, faceSum, ← Finset.mul_sum]
    field_simp
  simp only [capEnergy, wilsonAction_embed hu, abelian_wilsonAction_eq_one_sub_cos,he]
  rw [div_left_inj₀ (show 4 * q ^ 2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ hq))]
  change faceSum F = faceSum G ↔ _
  rw [eq_comm, ← sub_eq_zero, ← faceSum_sub G F, faceSum_zero_iff
    (fun a b x => capAngle_gap (q * flux A a b x))]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => capAngle_gap_iff _

end SeedCore.V5.B1Restrict
