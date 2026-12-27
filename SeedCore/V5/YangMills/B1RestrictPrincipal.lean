import SeedCore.V5.YangMills.B1RestrictAngle
import SeedCore.V5.YangMills.B1RestrictPlaquette

/-!
# Alternatywna zwarta energia magnetyczna

Funkcjonał kwadratu głównego kąta jest niezmienniczy względem lokalnego
cechowania. W otwartej gałęzi odtwarza siłę liniową, także przy zerowych
plakietkach i dla wariacji wychodzących poza stabilizator.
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


variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

/-- Zakres argumentu arccos dla prawdziwej macierzy unitarnej. -/
theorem wilson_argument_bound {P : Mat2} (hP : IsUnitaryMat P) :
    |1 - wilsonActionMat P / 2| ≤ 1 := by
  have hn : IsUnitaryMat (-P) := by
    constructor <;> simp only [Matrix.conjTranspose_neg, neg_mul_neg, hP.1, hP.2]
  have ha := wilsonActionMat_nonneg hP
  have hb := wilsonActionMat_nonneg hn
  simp only [wilsonActionMat, Nat.cast_ofNat, Matrix.trace_neg, Complex.neg_re] at ha hb ⊢
  rw [abs_le]
  constructor <;> linarith

theorem squareAngle_gap (θ : ℝ) :
    0 ≤ θ ^ 2 - squareAngle (2 * (1 - Real.cos θ)) := by
  by_cases h : |θ| ≤ Real.pi
  · rw [squareAngle_eval h, sub_self]
  · have h' := lt_of_not_ge h
    unfold squareAngle
    rw [sub_nonneg, ← sq_abs θ]
    exact (sq_le_sq₀ (Real.arccos_nonneg _) (abs_nonneg _)).mpr
      ((Real.arccos_le_pi _).trans h'.le)

theorem squareAngle_exact_iff (θ : ℝ) :
    squareAngle (2 * (1 - Real.cos θ)) = θ ^ 2 ↔ |θ| ≤ Real.pi := by
  refine ⟨fun h => ?_, squareAngle_eval⟩
  unfold squareAngle at h
  rw [← sq_abs θ] at h
  exact ((sq_le_sq₀ (abs_nonneg θ) (Real.arccos_nonneg _)).mp h.ge).trans
    (Real.arccos_le_pi _)

variable [∀ a, NeZero (n a)]

def principalEnergy (q : ℝ) (U : NonAbelianLinks n 2) : ℝ :=
  faceSum (fun a b x => squareAngle (wilsonPlaquetteAction U a b x)) / (4 * q ^ 2)

def openBranch (q : ℝ) (A : LinkArray n) : Prop :=
  ∀ a b x, |q * flux A a b x| < Real.pi

theorem principal_gauge (q : ℝ) (G : GaugeField n 2)
    (hG : ∀ x, IsUnitaryMat (G x)) (U : NonAbelianLinks n 2) :
    principalEnergy q (nonAbelianGaugeTransform G U) = principalEnergy q U := by
  simp only [principalEnergy, wilsonPlaquetteAction_gauge_invariant G hG]

theorem principal_embed (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) :
    principalEnergy q (embed u q A) =
      faceSum (fun a b x => squareAngle (2 * (1 - Real.cos (q * flux A a b x)))) /
        (4 * q ^ 2) := by
  simp only [principalEnergy, wilsonAction_embed hu, abelian_wilsonAction_eq_one_sub_cos]

/-- Zgodność energii obejmuje domkniętą gałąź. -/
theorem principal_energy_iff (hu : normSq u = 1) (hq : q ≠ 0) (A : LinkArray n) :
    principalEnergy q (embed u q A) = emEnergy A 0 ↔
      ∀ a b x, |q * flux A a b x| ≤ Real.pi := by
  let G : Faces n := fun a b x => (q * flux A a b x) ^ 2
  let F : Faces n := fun a b x => squareAngle (2 * (1 - Real.cos (q * flux A a b x)))
  have he : emEnergy A 0 = faceSum G / (4 * q ^ 2) := by
    rw [emEnergy_faces]
    simp only [linkPair, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_div, zero_add,
      G, mul_pow, faceSum, ← Finset.mul_sum]
    field_simp
  rw [he, principal_embed hu, div_left_inj₀ (show 4 * q ^ 2 ≠ 0 from
    mul_ne_zero (by norm_num) (pow_ne_zero _ hq))]
  change faceSum F = faceSum G ↔ _
  rw [eq_comm, ← sub_eq_zero, ← faceSum_sub G F, faceSum_zero_iff
    (fun a b x => squareAngle_gap (q * flux A a b x))]
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun x => ?_
  rw [sub_eq_zero, eq_comm]
  exact squareAngle_exact_iff _

theorem principal_left_rate (hu : normSq u = 1) (hq : q ≠ 0) {A : LinkArray n}
    (hc : openBranch q A) {K : NonAbelianLinks n 2} (hK : AlgLinks K)
    {γ : ℝ → NonAbelianLinks n 2} (hγ : LeftPath (embed u q A) K γ) :
    HasDerivAt (fun t => principalEnergy q (γ t))
      (linkPair (axisField u K) (magnetic A) / q) 0 := by
  let D := axisField u K
  have hw (a b x) : HasDerivAt (fun s => squareAngle (wilsonPlaquetteAction (γ s) a b x))
      (2 * (q * flux A a b x) * flux D a b x) 0 := by
    refine squareAngle_rate (hc a b x) (fun s => ?_) ?_ (plaquette_left_rate hu hK hγ a b x)
    · exact wilson_argument_bound (plaquette_unitary (U := γ s)
        (fun i y => ⟨(hγ.2.1 s i y).1,(hγ.2.1 s i y).2.1⟩) a b x)
    · rw [hγ.1, wilsonAction_embed hu, abelian_wilsonAction_eq_one_sub_cos]
  have h := faceSum_derivative
    (F := fun t a b x => squareAngle (wilsonPlaquetteAction (γ t) a b x))
    (V := fun a b x => 2 * (q * flux A a b x) * flux D a b x) hw
  refine (h.div_const (4 * q ^ 2)).congr_deriv ?_
  have he : linkPair D (magnetic A) / q =
      faceSum (fun a b x => flux D a b x * flux A a b x) / (2 * q) := by
    rw [← coDiv_pair D _ (flux_skew A), magnetic]
    field_simp
  rw [he]
  simp only [faceSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun x _ => ?_
  field_simp
  ring

end SeedCore.V5.B1Restrict
