import SeedCore.V5.YangMills.B1RestrictReconstruction
import SeedCore.V5.YangMills.B1RestrictSharp

/-!
# Równania siły głównego kąta bez wyboru gałęzi potencjału

Brak plakietki na cięciu jest wymuszony przez różniczkowalność energii,
także dla pól o niezerowych globalnych strumieniach. Na tym zbiorze
siłą magnetyczną jest kodywergencja rzeczywistych kątów głównych.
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

variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

/-- Przy cięciu wystarczy zmienić jeden wybrany składnik górnego
ograniczenia. To wyklucza kasowanie osobliwości w sumie. -/
theorem angular_no_cut {F : Faces n} (hd : DifferentiableAt ℝ (angularSum F) 0)
    (a b : Fin 3) (x : Sites n) : |(F a b x : Real.Angle).toReal| < pi := by
  let R : Faces n := fun i j y => (F i j y : Real.Angle).toReal
  have hr (i j y) : angleRep (F i j y) (R i j y) :=
    ⟨Real.Angle.abs_toReal_le_pi _,Real.Angle.coe_toReal _⟩
  apply abs_lt.mpr
  refine ⟨Real.Angle.neg_pi_lt_toReal _,?_⟩
  by_contra! h
  have hp : R a b x = pi := le_antisymm (Real.Angle.toReal_le_pi _) h
  have hn : F a b x ≠ 0 := by
    intro he
    simp only [R, he, Real.Angle.coe_zero, Real.Angle.toReal_zero] at hp
    exact Real.pi_ne_zero hp.symm
  let T : Faces n := fun i j y => if i = a ∧ j = b ∧ y = x then -pi else R i j y
  have ht (i j y) : angleRep (F i j y) (T i j y) := by
    by_cases he : i = a ∧ j = b ∧ y = x
    · obtain ⟨rfl,rfl,rfl⟩ := he
      simp only [T, and_self, ite_true]
      refine ⟨by rw [abs_neg, abs_of_pos Real.pi_pos], ?_⟩
      rw [Real.Angle.coe_neg, Real.Angle.neg_coe_pi, ← hp]
      exact (hr _ _ _).2
    · rw [show T i j y = R i j y from ite_eq_right he]
      exact hr _ _ _
  have hs := sub_eq_zero.mpr ((angular_rate_unique hr hd.hasDerivAt).trans
    (angular_rate_unique ht hd.hasDerivAt).symm)
  rw [majorantSlope, majorantSlope, ← faceSum_sub] at hs
  have he (i j y) : 2 * R i j y * F i j y - 2 * T i j y * F i j y =
      if i = a ∧ j = b ∧ y = x then 4 * pi * F a b x else 0 := by
    unfold T
    split_ifs with h'
    · obtain ⟨rfl,rfl,rfl⟩ := h'
      rw [hp]
      ring
    · exact sub_self _
  simp [faceSum, he, ite_and] at hs
  exact hn hs

variable [∀ a, NeZero (n a)] {A : LinkArray n}

theorem chartFlux_formula (hu : normSq u = 1) (q : ℝ) (A : LinkArray n)
    (a b : Fin 3) (x : Sites n) :
    chartFlux u q (embed u q A) a b x = ((q * flux A a b x : ℝ) : Real.Angle).toReal / q := by
  rw [chartFlux, plaquette_embed hu, axisAngle_all hu]

theorem chartFlux_skew (hu : normSq u = 1) (h : awayFromCut u (embed u q A))
    (a b : Fin 3) (x : Sites n) :
    chartFlux u q (embed u q A) a b x = -chartFlux u q (embed u q A) b a x := by
  have ht := h b a x
  rw [plaquette_embed hu, axisAngle_all hu] at ht
  have hm := abs_lt.mp (show |-((q * flux A b a x : ℝ) : Real.Angle).toReal| < pi by rwa [abs_neg])
  rw [chartFlux_formula hu, chartFlux_formula hu, flux_skew A a b, mul_neg,
    Real.Angle.coe_neg, ← neg_div]
  have hh := Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hm.1,hm.2.le⟩
  rw [Real.Angle.coe_neg, Real.Angle.coe_toReal] at hh
  rw [hh]

theorem principal_chart_gradient (hu : normSq u = 1) (hq : q ≠ 0)
    (h : awayFromCut u (embed u q A)) :
    ActionGradient u q (principalEnergy q) A (coDiv (chartFlux u q (embed u q A))) := by
  intro K hK γ hγ
  let D := axisField u K
  let R := chartFlux u q (embed u q A)
  have he (a b x) : q * R a b x = ((q * flux A a b x : ℝ) : Real.Angle).toReal := by
    rw [show R = chartFlux u q (embed u q A) from rfl, chartFlux_formula hu, mul_div_cancel₀ _ hq]
  have hw (a b x) : HasDerivAt (fun s => squareAngle (wilsonPlaquetteAction (γ s) a b x))
      (2 * (q * R a b x) * flux D a b x) 0 := by
    have ht := h a b x
    rw [plaquette_embed hu, axisAngle_all hu] at ht
    rw [he]
    refine squareAngle_rate ht (fun s => ?_) ?_ ?_
    · exact wilson_argument_bound (plaquette_unitary (U := γ s)
        (fun i y => ⟨(hγ.2.1 s i y).1,(hγ.2.1 s i y).2.1⟩) a b x)
    · rw [hγ.1, wilsonAction_embed hu, abelian_wilsonAction_eq_one_sub_cos,
        Real.Angle.cos_toReal]
      rfl
    · rw [Real.Angle.sin_toReal]
      exact plaquette_left_rate hu hK hγ a b x
  have hh := faceSum_derivative
    (F := fun t a b x => squareAngle (wilsonPlaquetteAction (γ t) a b x))
    (V := fun a b x => 2 * (q * R a b x) * flux D a b x) hw
  refine (hh.div_const (4 * q ^ 2)).congr_deriv ?_
  have hp : linkPair D (coDiv R) / q =
      faceSum (fun a b x => flux D a b x * R a b x) / (2 * q) := by
    rw [← coDiv_pair D R (chartFlux_skew hu h)]
    field_simp
  rw [hp]
  simp only [faceSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun x _ => ?_
  field_simp
  ring

theorem principal_differentiable_iff (hu : normSq u = 1) (hq : q ≠ 0) (A : LinkArray n) :
    DifferentiableAt ℝ (radialEnergy (principalEnergy q) u q A) 0 ↔
      awayFromCut u (embed u q A) := by
  constructor
  · intro hd a b x
    have hh := hd.hasDerivAt.mul_const (4 * q ^ 2)
    rw [radial_principal hu hq] at hh
    rw [plaquette_embed hu, axisAngle_all hu]
    exact angular_no_cut hh.differentiableAt a b x
  · intro h
    exact (principal_chart_gradient hu hq h _ (fun a => axisSite_alg u ((q • A) a)) _
      (cut_left_path hu q A)).differentiableAt

theorem principal_avoids_cut (hu : normSq u = 1) (hq : q ≠ 0) {lam v m r gY : ℝ}
    {Ψ : ℝ → DoubletField n} {P E : ℝ → LinkArray n}
    (h : principalCanonical u lam v m r gY q Ψ P E) (t : ℝ) :
    awayFromCut u (embed u q (P t)) := by
  obtain ⟨_,hv⟩ := canonical_E_rate hu h t
  exact (principal_differentiable_iff hu hq _).mp (canonical_radial hu hq h hv).differentiableAt

end SeedCore.V5.B1Restrict
