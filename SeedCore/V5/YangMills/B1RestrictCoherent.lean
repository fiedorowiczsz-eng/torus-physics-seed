import SeedCore.V5.YangMills.B1RestrictBackground
import SeedCore.V5.YangMills.B1RestrictExamples
import SeedCore.V5.YangMills.B1RestrictGauge

/-!
# Dwie równe linie i rzeczywiste statyczne źródło poprzeczne

Na spoczynkowym rozwiązaniu obu linii gęstość osiowa i wszystkie prądy
znikają. Pełny ładunek jest poprzeczny i dokładnie kompensuje go jedno
tło. W lokalnie zmienionej ramie tło musi transformować się razem z polami.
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


open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} {q : ℝ} {K : Mat2}

def equalPair (z : ℂ) : IsoSpinor := ![((z,0),(z,0)), ((z,0),(z,0))]

def equalRest (m t : ℝ) : DoubletField n :=
  join pole (restPosPsi m pole t) (restPosPsi m pole t)

def transverseBackground : Sites n → Mat2 := fun _ => ((-4 : ℝ) : ℂ) • transverse

theorem transverseBackground_alg : AlgSites (transverseBackground (n := n)) := by
  intro x
  constructor
  · rw [transverseBackground,Matrix.conjTranspose_smul,transverse_alg.1,Complex.star_def,
      Complex.conj_ofReal]
  · rw [transverseBackground,Matrix.trace_smul,transverse_alg.2,smul_zero]

theorem equal_at (m t : ℝ) (x : Sites n) : equalRest m t x = equalPair (rot (-m * t)) := by
  rw [equalRest, join, mix_as_iso, frame_pole, actSpinor_one]
  simp [restPosPsi,pole,equalPair]

theorem equal_start (m : ℝ) : equalRest (n := n) m 0 = fun _ => coherent := by
  funext x
  rw [equal_at]
  simp [equalPair,coherent,rot]

theorem entry_sum (hK : IsSu2Alg K) :
    K 0 0 + K 0 1 + K 1 0 + K 1 1 = ((2 * colourPair K transverse : ℝ) : ℂ) := by
  have hh : K 1 0 = star (K 0 1) := (congrFun (congrFun hK.1 1) 0).symm
  have ht := hK.2
  rw [Matrix.trace_fin_two] at ht
  rw [show K 1 1 = - K 0 0 by linear_combination ht]
  simp only [colourPair,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  apply Complex.ext <;> simp [transverse,hh]
  ring

theorem equal_density (θ : ℝ) (hK : IsSu2Alg K) :
    colourDensity K (equalPair (rot θ)) = 4 * colourPair K transverse := by
  have he (z : ℂ) : jrInner (equalPair z) (isoActSpinor K (equalPair z)) =
      2 * (star z * z) * (K 0 0 + K 0 1 + K 1 0 + K 1 1) := by
    simp [jrInner, Fin.sum_univ_two, diracInner, pairInner, equalPair, actSpinor_apply]
    ring
  rw [colourDensity,he,rot_star_mul_self,entry_sum hK]
  simp
  ring

theorem equal_bond (r θ : ℝ) (a : Fin 3) (hK : IsSu2Alg K) :
    jrBond r a K (equalPair (rot θ)) (equalPair (rot θ)) =
      ((-4 * r * colourPair K transverse : ℝ) : ℂ) := by
  have he (z : ℂ) : jrBond r a K (equalPair z) (equalPair z) =
      -2 * (r : ℂ) * (star z * z) * (K 0 0 + K 0 1 + K 1 0 + K 1 1) := by
    simp [jrBond,jrInner, Fin.sum_univ_two, diracInner, pairInner, equalPair, actSpinor_apply,
      onSpin,hop]
    ring
  rw [he,rot_star_mul_self,entry_sum hK]
  push_cast
  ring

variable [∀ a, NeZero (n a)]

theorem equal_current (m r q t : ℝ) (hK : IsSu2Alg K) (a : Fin 3) (x : Sites n) :
    jrCurrent K r (embed pole q 0) (equalRest m t) a x = 0 := by
  rw [jrCurrent_eval, embed_zero_link, Matrix.mul_one, equal_at, equal_at, equal_bond _ _ _ hK]
  simp

theorem equal_solution (m r q : ℝ) :
    embeddedJRMaxwell (n := n) pole m r 0 q (equalRest m) 0 0 := by
  have hp := restFrame_positive_witness (n := n) m r (-q) pole
  have hd := restFrame_positive_witness (n := n) m r q pole
  apply (embeddedJRMaxwell_iff_twoSpecies pole_unit m r q _ _
    (restPosPsi m pole) (restPosPsi m pole)).mpr
  refine ⟨hd.1.1,hp.1.1,hd.1.2.1,?_⟩
  intro t a x
  simp only [twoSpeciesCurrent,hd.2.1 t,hp.2.1 t,sub_self,mul_zero,magnetic_zero,Pi.zero_apply]
  exact hasDerivAt_const _ _

theorem equal_gauss (m q t : ℝ) :
    gaussLaw (n := n) q transverseBackground (embed pole q 0) (axisLinks pole 0)
      (constantHiggs pole) 0 (equalRest m t) := by
  intro x K hK
  rw [equal_at,equal_density _ hK,transverseBackground,colourPair_smul_right]
  simp [colourDivergence,axisLinks,axisSite,colourPair]

theorem equal_background_iff (hq : q ≠ 0) (m t : ℝ) {B : Sites n → Mat2} (hB : AlgSites B) :
    gaussLaw q B (embed pole q 0) (axisLinks pole 0) (constantHiggs pole) 0
      (equalRest m t) ↔ B = transverseBackground :=
  ⟨fun h => colour_background_unique hq hB transverseBackground_alg h (equal_gauss m q t),
   fun he => he.symm ▸ equal_gauss m q t⟩

theorem equal_exact (hq : q ≠ 0) (lam m r : ℝ) :
    embeddedJRMaxwell (n := n) pole m r 0 q (equalRest m) 0 0 ∧
    axisCanonical (n := n) pole lam 1 m r 0 q (equalRest m) 0 0 ∧
    (∀ t, gaussLaw (n := n) q transverseBackground (embed pole q 0) (axisLinks pole 0)
      (constantHiggs pole) 0 (equalRest m t)) ∧
    (∀ t, jrGauss (n := n) pole q 0 (equalRest m t,0,0) = 0) ∧
    ∀ t (b : Sites n → ℝ), ¬gaussLaw q (axisSite pole b) (embed pole q 0)
      (axisLinks pole 0) (constantHiggs pole) 0 (equalRest m t) := by
  have hd := equal_solution (n := n) m r q
  refine ⟨hd,(lift_iff pole_unit hq hd).mpr ⟨?_,?_,?_⟩,equal_gauss m q,?_,?_⟩
  · intro t
    funext a b x
    exact flux_zero a b x
  · intro t a x L hL
    simp only [Pi.zero_apply]
    rw [equal_current m r q t hL,equal_current m r q t (axis_alg pole),mul_zero]
  · intro t
    exact (scalarBalanced_zero pole_unit lam 1 _).mpr (Or.inr (one_pow _))
  · intro t
    have hh := jrGauss_conserved pole_unit hd 0 t 0
    simp only [Pi.zero_apply,equal_start] at hh
    rw [hh]
    exact (coherent_obstruction hq).1
  · intro t b h
    have hh := congrFun ((equal_background_iff hq m t (axisSite_alg pole b)).mp h) 0
    have he := congrArg (colourPair transverse) hh
    rw [pair_axisSite,transverse_axis,transverseBackground,colourPair_smul_right] at he
    have hs : colourPair transverse transverse = 1 := by
      rw [colourPair,transverse_sq,Matrix.trace_fin_two]
      norm_num
    rw [hs] at he
    norm_num at he

theorem rotated_source_iff (hq : q ≠ 0) (m t : ℝ) {G : GaugeField n 2}
    (hG : ∀ x, IsUnitaryMat (G x)) {B : Sites n → Mat2} (hB : AlgSites B) :
    gaussLaw q B (nonAbelianGaugeTransform G (embed pole q 0))
      (Gauge.edges G (axisLinks pole 0)) (Gauge.sites G (constantHiggs pole))
      (Gauge.sites G 0) (Gauge.spin G (equalRest m t)) ↔
      B = Gauge.sites G transverseBackground := by
  have hh := (Gauge.gauss_gauge_iff hG _ _ _ _ _ _ _).mpr (equal_gauss m q t)
  have hc : AlgSites (Gauge.sites G transverseBackground) :=
    fun x => conjugate_alg (hG x) (transverseBackground_alg x)
  exact ⟨fun h => colour_background_unique hq hB hc h hh,fun he => he.symm ▸ hh⟩

end SeedCore.V5.B1Restrict
