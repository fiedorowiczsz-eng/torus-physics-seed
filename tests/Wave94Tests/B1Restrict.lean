import SeedCore.V5.YangMills.B1RestrictBalanced
import SeedCore.V5.YangMills.B1RestrictCoherent
import SeedCore.V5.YangMills.B1RestrictCubeFlow
import SeedCore.V5.YangMills.B1RestrictDelay
import SeedCore.V5.YangMills.B1RestrictEstimate
import SeedCore.V5.YangMills.B1RestrictFieldCauchy
import SeedCore.V5.YangMills.B1RestrictFramed
import SeedCore.V5.YangMills.B1RestrictPrincipalFlow
import SeedCore.V5.YangMills.B1RestrictTopological
import SeedCore.V5.YangMills.B1RestrictUnbounded

/-!
# Niezależne testy obliczeniowe i przekrojowe B1

Sprawdzamy współczynniki w sytuacjach, w których małe kraty zmieniają
krotność sąsiadów. W szczególności nie rozróżniamy sztucznie krawędzi
przy dwóch węzłach okresowych.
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

namespace Tests

abbrev two : Fin 3 → ℕ := fun _ => 2
abbrev one : Fin 3 → ℕ := fun _ => 1

def bump (c : ℝ) : LinkArray two := spike 0 0 c

theorem bump_slices (c : ℝ) (i : Fin 3) (hi : i ≠ 0) :
    flux (bump c) 0 i 0 = c ∧ flux (bump c) 0 i (before i 0) = -c := by
  have he : after i (before i (0 : Sites two)) = 0 := (translation i).apply_symm_apply _
  have hn : before i (0 : Sites two) ≠ 0 := by
    intro h
    have hh := congrFun h i
    simp [before] at hh
  have hp := after_ne_origin (n := two) (b := i) (show 1 < 2 by decide)
  simp [flux,bump,spike,hi,he,hn,hp]

theorem bump_forces (q c : ℝ) :
    magnetic (bump c) 0 0 = 4 * c ∧
    wilsonMagnetic q (bump c) 0 0 = 4 * Real.sin (q * c) / q := by
  obtain ⟨h₁,h₁'⟩ := bump_slices c 1 (by decide)
  obtain ⟨h₂,h₂'⟩ := bump_slices c 2 (by decide)
  have hz (x : Sites two) : flux (bump c) 0 0 x = 0 := by simp [flux]
  constructor <;> simp only [magnetic,wilsonMagnetic,coDiv,Fin.sum_univ_three,diff,sineFlux,
    wilsonSlope,hz,h₁,h₁',h₂,h₂',mul_neg,Real.sin_neg] <;> ring

theorem bump_energy (c : ℝ) : emEnergy (bump c) 0 = 2 * c ^ 2 := by
  have hp : (∑ a, ∑ x, bump c a x * magnetic (bump c) a x) = 4 * c ^ 2 := by
    rw [Finset.sum_eq_single (0 : Fin 3)]
    · rw [Finset.sum_eq_single (0 : Sites two)]
      · rw [(bump_forces 1 c).1]
        simp [bump,spike]
        ring
      · intro x _ hx
        simp [bump,spike,hx]
      · simp
    · intro a _ ha
      simp [bump,spike,ha]
    · simp
  rw [magnetic_variation_identity] at hp
  simp only [← sq] at hp
  simp [emEnergy,hp]
  ring

theorem negative_charge :
    embed pole (-2) (bump pi) = embed pole (-2) 0 ∧
      magnetic (bump pi) 0 0 = 4 * pi ∧ wilsonMagnetic (-2) (bump pi) 0 0 = 0 ∧
      wilsonEnergy (-2) (embed pole (-2) (bump pi)) = 0 ∧
      emEnergy (bump pi) 0 = 2 * pi ^ 2 := by
  have he : embed pole (-2) (bump pi) = embed pole (-2) 0 :=
    spike_invisible pole_unit (k := -1) (by push_cast; ring) _ _
  refine ⟨he,(bump_forces (-2) pi).1,?_,?_,bump_energy _⟩
  · rw [wilsonMagnetic_descends pole_unit he]
    simp [wilsonMagnetic,coDiv,diff,sineFlux,wilsonSlope,flux]
  · rw [he,wilsonEnergy_embed pole_unit (by norm_num)]
    simp [faceSum,wilsonFace,flux]

theorem neutral_charge :
    embed pole 0 (bump 2) = embed pole 0 0 ∧ magnetic (bump 2) 0 0 = 8 ∧
    observe pole 0 (0,bump 2,0) ≠ observe pole 0 (0,0,0) := by
  refine ⟨?_,by norm_num [(bump_forces 0 2).1],?_⟩
  · funext i x
    simp [embed]
  · intro h
    have hh := congrArg (fun z : FieldState two => z.field 0 1 0) h
    change flux (bump 2) 0 1 0 = flux 0 0 1 0 at hh
    rw [(bump_slices 2 1 (by decide)).1] at hh
    norm_num [flux] at hh

theorem singleton_sharp :
    (∃ f : NonAbelianLinks one 2 → LinkArray one, ∀ A, f (embed pole 3 A) = magnetic A) ∧
      ¬Function.Injective (embed (n := one) pole 3) ∧
      ¬∃ f : NonAbelianLinks two 2 → LinkArray two, ∀ A, f (embed pole 3 A) = magnetic A := by
  rw [magnetic_descends_iff pole_unit,magnetic_descends_iff pole_unit]
  exact ⟨fun _ => rfl,embed_not_injective pole_unit 3,fun h => (by decide : 2 ≠ 1) (h 0)⟩

theorem wrong_background :
    gaussDW (n := two) (-3) (fun _ => -2) (fun _ => axialSpin) 0 0 = 12 ∧
    gaussLaw (n := two) (-3) (axisSite pole (fun _ => 2)) (embed pole (-3) 0)
      (axisLinks pole 0) (constantHiggs pole) 0 (join pole 0 (fun _ => axialSpin)) ∧
    ¬gaussLaw (n := two) (-3) (axisSite pole (fun _ => -2)) (embed pole (-3) 0)
      (axisLinks pole 0) (constantHiggs pole) 0 (join pole 0 (fun _ => axialSpin)) := by
  have hh (b : ℝ) (x : Sites two) :
      gaussDW (-3) (fun _ => b) (fun _ => axialSpin) 0 x = 3 * (2 - b) := by
    norm_num [gaussDW, divergence, diff, diracDensity, normSq, axialSpin]
  refine ⟨by rw [hh]; norm_num, (gauss_pure_iff pole_unit (by norm_num) _ _ _ _).mpr ?_,?_⟩
  · funext x
    rw [hh]
    simp
  · intro h
    have h₀ := congrFun ((gauss_pure_iff pole_unit (by norm_num) _ _ _ _).mp h) 0
    rw [hh] at h₀
    norm_num at h₀

theorem jr_signs :
    (-3 : ℝ) * jrCurrent (n := two) transverse 0 (embed pole (-3) 0)
        (fun _ => crossed) 0 0 = -6 ∧
    -(scalarResidual pole 7 3 (-5) (n := two) (fun _ => twisted) 0 transverse) = 10 ∧
    colourDensity transverse coherent = 4 := by
  rw [transverse_current,scalarResidual,transverse_axis,twisted_axial,coherent_density.2]
  norm_num

theorem fifth_turn :
    principalEnergy 1 (embed pole 1 (winding (thin 0) 1)) = 2 * pi ^ 2 / 5 ∧
    ¬∃ A : LinkArray (thin 0), embed pole 1 A = embed pole 1 (winding (thin 0) 1) ∧
      openBranch 1 A := by
  refine ⟨?_,winding_not_openable pole_unit one_ne_zero (by decide)⟩
  rw [winding_energy pole_unit one_ne_zero (by decide), thin_card]
  norm_num [stepAngle,thin]
  ring

theorem cube_defect :
    let a := chartFlux pole 1 (embed pole 1 (Cube.potential 1))
    a 0 2 0 + a 1 2 (after 0 0) - a 0 2 (after 1 0) - a 1 2 0 +
      (a 0 1 (after 2 0) - a 0 1 0) = -2 * pi := by
  dsimp only
  rw [Cube.chart_field pole_unit one_ne_zero]
  norm_num [Cube.field,Cube.coeff,Cube.sign,after]
  ring

theorem finite_tag :
    ∃ B C : LinkArray two, embed pole (-2) B = embed pole (-2) 0 ∧
      embed pole (-2) C = embed pole (-2) 0 ∧
      (decide (emEnergy B 0 ≤ 7) = decide (emEnergy C 0 ≤ 7)) ∧ magnetic B ≠ magnetic C :=
  no_finite_repair pole_unit (-2) (n := two) (b := 1) (by decide)
    (fun A => decide (emEnergy A 0 ≤ 7)) 0

theorem tangent_threshold :
    capSlope (pi / 2) = pi / 2 ∧ capSlope (-pi / 2) = -pi / 2 ∧
      capSlope pi = 0 ∧ capAngle 2 = pi ^ 2 / 4 ∧ capAngle 4 < pi ^ 2 := by
  have hh : |pi / 2| ≤ pi / 2 := (abs_of_pos (by positivity : 0 < pi / 2)).le
  have hp := capAngle_exact hh
  have hg := capAngle_strict (θ := pi) (by rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])
  rw [Real.cos_pi_div_two] at hp
  rw [Real.cos_pi] at hg
  norm_num at hp hg
  exact ⟨capSlope_exact hh,by rw [neg_div,capSlope_neg,capSlope_exact hh],
    by simp [capSlope],by rw [hp]; ring,hg⟩

theorem zero_charge_release :
    ∃! z : ℝ → FieldState two, z 0 = observe pole 0 (0,bump 2,0) ∧
      fieldMotion pole 0 0 0 0 z :=
  field_global pole_unit 0 0 0 (valid_observe pole_unit _ _)

theorem pure_unique_source :
    requiredBackground (n := two) pole (-3) (join pole 0 (fun _ => axialSpin)) 0 =
      axisSite pole (fun _ => 2) := by
  rw [pure_background pole_unit (by norm_num)]
  congr 1
  funext x
  norm_num [divergence,diff,diracDensity,normSq,axialSpin]

theorem layer_chiral :
    ∃ s : ℝ → State two, oneFlowFields 0 1 (-2) layerBackground (chargeLayer,0,0) s ∧
      (∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ flux (s t).2.1 2 0 0 ≠ 0) ∧
      ¬hamiltonPath (coverEnergy pole 0 1 1 (-2))
        (fun t => join pole 0 (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2) := by
  obtain ⟨s,⟨hs,_⟩,_⟩ := plus_global pole_unit 0 1 (-2) layerBackground
    ((chargeLayer,0,0) : State two) (layerBackground_start _)
  have hn : (chargeLayer : DiracField two) ≠ 0 := by
    intro h
    have hh := congrArg (fun d : DiracSpinor => d.1.1) (congrFun h 0)
    norm_num [chargeLayer,SeedCore.L4_DiracWilsonWellPosed.coupledInitPsi] at hh
  exact ⟨s,hs,fun _ hε => layer_immediate (by norm_num) (by decide) hs hε,
    fun h => one_ne_zero ((oneFlow_chiral_iff pole_unit hs hn).mp h)⟩

def localFlip : GaugeField two 2 :=
  fun x => hopfRot (if x = 0 then pi / 2 else 0) pole

theorem flip_group : Gauge.group localFlip := fun _ => hopf_su2 pole_unit _

theorem flip_source :
    (Gauge.sites localFlip transverseBackground 0) 0 1 = 4 ∧
    ¬gaussLaw 3 transverseBackground (nonAbelianGaugeTransform localFlip (embed pole 3 0))
      (Gauge.edges localFlip (axisLinks pole 0)) (Gauge.sites localFlip (constantHiggs pole))
      (Gauge.sites localFlip 0) (Gauge.spin localFlip (equalRest 1 0)) := by
  have he : (Gauge.sites localFlip transverseBackground 0) 0 1 = 4 := by
    norm_num [Gauge.sites,Gauge.ad,localFlip,hopfRot,pole_unit,pole_matrix,diag₂,transverse,
      transverseBackground,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,
      Complex.star_def]
    linear_combination (-4 : ℂ) * Complex.I_sq
  refine ⟨he,?_⟩
  intro h
  have hh := (rotated_source_iff (by norm_num : (3 : ℝ) ≠ 0) 1 0 flip_group.unitary
    transverseBackground_alg).mp h
  rw [← hh] at he
  norm_num [transverseBackground,transverse] at he

theorem unbounded_boolean :
    ∃ a x, ∀ R : ℝ, ∃ B : LinkArray two, embed pole (-2) B = embed pole (-2) 0 ∧
      ∀ j : Bool, R < |magnetic B a x - (if j then (1 : LinkArray two) else 0) a x| :=
  finite_force_error pole_unit (-2) (n := two) (b := 2) (by decide)
    (fun _ (j : Bool) => if j then 1 else 0) 0

/-- Te same dane i ta sama trajektoria. Dwa różne działania na łączach. -/
theorem full_nonflat :
    ∃ (q : ℝ) (s : ℝ → State two), 0 < q ∧
      oneFlowFields 0 1 q layerBackground (chargeLayer,0,0) s ∧
      (∀ t, plusConstraint pole q layerBackground (s t)) ∧
      realizes (capEnergy q) pole 1 1 0 1 0 q (liftState pole (chargeLayer,0,0))
        (fun t => liftState pole (s t)) ∧
      ¬realizes (wilsonEnergy q) pole 1 1 0 1 0 q (liftState pole (chargeLayer,0,0))
        (fun t => liftState pole (s t)) := by
  obtain ⟨q,s,hq,hf,hc,hg,_,hw⟩ := cap_nonflat_example (n := two) pole_unit (by decide) 1 0 1
  refine ⟨q,s,hq,hf,hg,?_,?_⟩
  · exact (cap_oneFlow_exact_iff pole_unit hq.ne' hf 1 1).mpr
      ((cap_oneFlow_iff pole_unit hq.ne' hf 1 1).mp hc)
  · intro h
    exact hw ((oneFlow_canonical_iff pole_unit hq.ne' hf 1 1).mpr
      ((wilson_oneFlow_exact_iff pole_unit hq.ne' hf 1 1).mp h))

/-- Częstość 5 i dokładnie policzony moment złamania obu bilansów. -/
theorem opposite_spins :
    let Y := Oscillation.state (n := one) pole 3 4 5
    embeddedJRMaxwell pole 3 1 4 (-2) Y 0 0 ∧
      (∀ t, gaussLaw (-2) (axisSite pole 0) (embed pole (-2) 0) (axisLinks pole 0)
        (constantHiggs pole) 0 (Y t)) ∧
      currentAligned pole 1 (embed pole (-2) 0) (Y 0) ∧ scalarBalanced pole 1 1 4 (Y 0) ∧
      ¬currentAligned pole 1 (embed pole (-2) 0) (Y (pi / 20)) ∧
      ¬scalarBalanced pole 1 1 4 (Y (pi / 20)) := by
  intro Y
  have hc : 5 * (pi / 20) = pi / 4 := by ring
  have hp : 0 < Real.cos (pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hs : 0 < Real.sin (pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  refine ⟨Oscillation.solution pole_unit (by norm_num) (by norm_num) 1 (-2),
    fun _ => Oscillation.gauss pole_unit (by norm_num) _ _,?_,?_,?_,?_⟩
  · simp [Y,Oscillation.state,Oscillation.aligned_iff pole_unit,Oscillation.amplitude_im]
  · simp [Y,Oscillation.state,Oscillation.balanced_iff pole_unit,Oscillation.amplitude_im]
  · unfold Y
    rw [Oscillation.state,Oscillation.aligned_iff pole_unit,
      Oscillation.amplitude_im,hc]
    exact mul_ne_zero hp.ne' (mul_ne_zero (by norm_num) (div_ne_zero hs.ne' (by norm_num)))
  · unfold Y
    rw [Oscillation.state,Oscillation.balanced_iff pole_unit,
      Oscillation.amplitude_im,hc]
    exact mul_ne_zero (by norm_num)
      (mul_ne_zero hp.ne' (mul_ne_zero (by norm_num) (div_ne_zero hs.ne' (by norm_num))))

end Tests

end SeedCore.V5.B1Restrict
