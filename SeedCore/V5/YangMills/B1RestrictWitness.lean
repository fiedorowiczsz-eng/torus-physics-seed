import SeedCore.V5.YangMills.B1RestrictSources
import SeedCore.V5.YangMills.B1RestrictGauss
import SeedCore.V5.YangMills.B1RestrictHiggs
import SeedCore.V5.YangMills.B1RestrictForces
import SeedCore.V5.YangMills.B1RestrictFlat
import SeedCore.V5.YangMills.B1RestrictProjection

/-!
# Niezależne przeszkody w dynamice osiowej

Wszystkie podane dane są polami na rzeczywistej kracie okresowej.
Dwa pierwsze przykłady spełniają cały więz Gaussa bez tła. Trzeci
oddziela osiowy więz L5 od jego pełnej wersji nieabelowej.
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


variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {lam v m r gY q : ℝ}

/-- Przy zerowym pędzie Higgsa i E, zerowy izospin wystarcza do pełnego Gaussa. -/
theorem neutral_initial (u : SeedPair) (q : ℝ) (P : DoubletField n)
    (hp : ∀ x K, IsSu2Alg K → colourDensity K (P x) = 0) :
    gaussLaw q 0 (embed u q 0) (axisLinks u 0) (constantHiggs u) 0 P := by
  intro x K hK
  simp [colourDivergence, axisLinks, axisSite, hp x K hK, colourPair]

theorem axial_initial (u : SeedPair) (q : ℝ) (P : DoubletField n)
    (hp : ∀ x, colourDensity (blochHiggs u) (P x) = 0) :
    jrGauss u q 0 (P,0,0) = 0 := by
  funext x
  have hh : jrChargeDensity u q (P x) = 0 := by
    change -q * colourDensity (blochHiggs u) (P x) = 0
    rw [hp x, mul_zero]
  simp [jrGauss, hh, divergence, diff]

theorem crossed_obstruction (lam r gY q : ℝ) :
    gaussLaw (n := n) q 0 (embed pole q 0) (axisLinks pole 0)
      (constantHiggs pole) 0 (fun _ => crossed) ∧
    scalarBalanced (n := n) pole lam 1 gY (fun _ => crossed) ∧
    ¬currentAligned (n := n) pole r (embed pole q 0) (fun _ => crossed) := by
  refine ⟨neutral_initial pole q _ (fun _ _ hK => crossed_density hK),?_,?_⟩
  · intro x K _
    simp [scalarResidual, crossed_axial]
  · intro hj
    have hh := hj 0 0 transverse transverse_alg
    rw [transverse_current, transverse_axis, zero_mul] at hh
    norm_num at hh

omit [∀ a, NeZero (n a)] in
theorem pole_axis_formula (K : Mat2) :
    axis pole K = ((K 0 0).re - (K 1 1).re) / 2 := by
  simp [axis, colourPair, pole_matrix, diag₂, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, sub_eq_add_neg]

set_option maxHeartbeats 600000 in
/-- W drugim przykładzie prąd jest na osi, a źródło Higgsa z niej wychodzi. -/
theorem twisted_aligned (r q : ℝ) :
    currentAligned (n := n) pole r (embed pole q 0) (fun _ => twisted) := by
  intro a x K hK
  have he : (K 1 0).re = (K 0 1).re := by
    have h := congrArg Complex.re (congrFun (congrFun hK.1 0) 1)
    simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re] using h
  simp only [jrCurrent_eval, embed_zero_link, Matrix.mul_one, pole_axis_formula, pole_matrix]
  fin_cases a <;> simp [jrBond, jrInner, Fin.sum_univ_two, actSpinor_apply, twisted, onSpin,
    hop, pauli, linearStep, diracInner, pairInner, diag₂, Complex.mul_re, Complex.mul_im, he]
  ring

theorem twisted_obstruction (hg : gY ≠ 0) (lam v r q : ℝ) :
    gaussLaw (n := n) q 0 (embed pole q 0) (axisLinks pole 0)
      (constantHiggs pole) 0 (fun _ => twisted) ∧
    currentAligned (n := n) pole r (embed pole q 0) (fun _ => twisted) ∧
    ¬scalarBalanced (n := n) pole lam v gY (fun _ => twisted) := by
  refine ⟨neutral_initial pole q _ (fun _ _ hK => twisted_density hK),twisted_aligned r q,?_⟩
  intro hs
  have h := hs 0 transverse transverse_alg
  rw [scalarResidual, transverse_axis, mul_zero, zero_add, twisted_axial] at h
  exact hg ((mul_eq_zero.mp h).resolve_right (by norm_num))

/-- Czysta linia kasuje część poprzeczną, lecz nawet przy v=1 może
pozostać siła radialna. Pełne więzy z tłem b=2 są tu spełnione. -/
theorem radial_obstruction (hu : normSq u = 1) (hq : q ≠ 0) (hg : gY ≠ 0) (lam r : ℝ) :
    gaussLaw (n := n) q (axisSite u (fun _ => 2)) (embed u q 0) (axisLinks u 0)
      (constantHiggs u) 0 (join u 0 (fun _ => axialSpin)) ∧
    currentAligned (n := n) u r (embed u q 0) (join u 0 (fun _ => axialSpin)) ∧
    ¬scalarBalanced (n := n) u lam 1 gY (join u 0 (fun _ => axialSpin)) := by
  refine ⟨(gauss_pure_iff hu hq _ _ _ _).mpr ?_, currentAligned_pure hu _ _ _ _,?_⟩
  · funext x
    norm_num [gaussDW, divergence, diff, diracDensity, normSq, axialSpin]
  · intro hs
    have hh := (scalarBalanced_pure hu lam 1 gY _).mp hs 0
    rw [axialSpin_expectation] at hh
    apply hg
    linarith

theorem coherent_obstruction (hq : q ≠ 0) :
    jrGauss (n := n) pole q 0 ((fun _ => coherent),0,0) = 0 ∧
    ∀ b : Sites n → ℝ, ¬gaussLaw q (axisSite pole b) (embed pole q 0) (axisLinks pole 0)
      (constantHiggs pole) 0 (fun _ => coherent) := by
  refine ⟨axial_initial pole q _ (fun _ => coherent_density.1),fun b hg => ?_⟩
  have hd := ((gauss_axis_iff pole_unit hq b _ _ _).mp hg).2
  have he := hd 0 transverse transverse_alg
  rw [coherent_density.2, transverse_axis, zero_mul] at he
  norm_num at he

/-- Dwugałęziowa wersja wzbudzenia strumienia bez ładunku tła. -/
theorem layer_unconstrained_flux (hq : q ≠ 0) (h : 1 < n 0) (m r gY : ℝ) :
    ∃ s : ℝ → JRState n, s 0 = (layerSpin,0,0) ∧ follows pole m r gY q s ∧
      (∀ t, jrGauss pole q 0 (s t) = 0) ∧
      gaussLaw q 0 (embed pole q (s 0).2.1) (axisLinks pole (s 0).2.2)
        (constantHiggs pole) 0 (s 0).1 ∧
      ¬hamiltonPath (compactEnergy pole m r gY q) (fun t => (s t).1)
        (fun t => (s t).2.1) (fun t => (s t).2.2) := by
  have hg := axial_initial pole q (layerSpin (n := n)) (fun x => layer_density x (axis_alg pole))
  obtain ⟨s,⟨hs,hd,hg',_⟩,_⟩ := embeddedJRMaxwell_Cauchy pole_unit m r gY q 0 _ hg
  refine ⟨s,hs,hd,hg',?_,?_⟩
  · rw [hs]
    exact neutral_initial pole q layerSpin (fun x _ hK => layer_density x hK)
  · intro hw
    have hh := ((common_path_iff_initial_and_current pole_unit hq hd).mp hw).2.2 0
    rw [hs] at hh
    change flux (jrChargeCurrent pole r q (embed pole q 0) (layerSpin (n := n))) = 0 at hh
    have he := layer_curl h r q
    rw [hh] at he
    exact hq ((mul_eq_zero.mp he.symm).resolve_left (by norm_num))

end SeedCore.V5.B1Restrict
