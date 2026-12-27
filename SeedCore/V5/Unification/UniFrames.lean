import SeedCore.V5.Unification.UniNoether
import SeedCore.V5.Unification.UniGauge
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

open SeedCore.V5.GaugeU

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Rates of the two factors, with the colour rate in the frame obtained
after the transformation. No choice of a matrix logarithm is involved. -/
structure Rates (g : ℝ → Gauge n) (h : ℝ → Sites n → ℝ)
    (K : ℝ → Scalar n) (p : ℝ → Sites n → ℝ) : Prop where
  su : ∀ t x, HasDerivAt (fun u => (g u).val x)
    (Complex.I • ((K t x).val * (g t).val x)) t
  abelian : ∀ t, HasDerivAt h (p t) t

variable {g : ℝ → Gauge n} {h : ℝ → Sites n → ℝ}
  {K : ℝ → Scalar n} {p : ℝ → Sites n → ℝ}

omit [∀ a, NeZero (n a)] in
theorem rates_exists (hg : ∀ x, Differentiable ℝ (fun u => (g u).val x))
    (hh : Differentiable ℝ h) : ∃ K p, Rates g h K p := by
  choose L hl using fun t x => (link_velocity
    (fun u => (g u).property x) ((hg x t).hasDerivAt)).exists
  refine ⟨-L,deriv h,?_,fun t => (hh t).hasDerivAt⟩
  intro t x
  refine (hg x t).hasDerivAt.congr_deriv ?_
  rw [← hl t x]
  simp [linkSpeed,neg_smul]

omit [∀ a, NeZero (n a)] in
theorem Rates.unique (r : Rates g h K p) {L : ℝ → Scalar n} {a : ℝ → Sites n → ℝ}
    (s : Rates g h L a) : K = L ∧ p = a := by
  refine ⟨?_,funext fun t => (r.abelian t).unique (s.abelian t)⟩
  funext t x
  apply linkSpeed_injective ((g t).unitary x)
  simp only [linkSpeed,neg_smul,(r.su t x).unique (s.su t x)]

omit [∀ a, NeZero (n a)] in
theorem adj_continuous (hg : ∀ x, Continuous (fun t => (g t).val x)) (x : Sites n) (a : Color) :
    Continuous (fun t => adj ((g t).unitary x) a) := by
  refine Continuous.subtype_mk ?_ _
  exact ((hg x).mul continuous_const).mul (hg x).star

theorem linear_continuous (d : Model ι)
    (hg : ∀ x, Continuous (fun t => (g t).val x)) (hh : Continuous h) :
    Continuous (fun t => linearWorld d (g t) (h t)) := by
  apply continuous_clm_apply.mpr
  intro s
  refine Continuous.prodMk (Continuous.prodMk (Continuous.prodMk ?_ ?_)
    (Continuous.prodMk continuous_const ?_))
    (Continuous.prodMk (Continuous.prodMk ?_ ?_) continuous_const)
  · exact continuous_pi fun a => continuous_pi fun x =>
      ((hg x).mul continuous_const).mul (hg (after a x)).star
  · exact continuous_pi fun x => adj_continuous hg x (s.1.1.2 x)
  · refine continuous_pi fun i => continuous_pi fun x => ?_
    have he : Continuous (fun t => fourierPhase (d.Q i * h t x)) := by
      unfold fourierPhase
      fun_prop
    exact (isoTensor.continuous.comp (he.smul (hg x))).clm_apply
      (continuous_const (y := s.1.2.2 i x))
  · exact continuous_pi fun a => continuous_pi fun x => adj_continuous hg x (s.2.1.1 a x)
  · exact continuous_pi fun x => adj_continuous hg x (s.2.1.2 x)

theorem Rates.continuous (r : Rates g h K p) (d : Model ι) :
    Continuous (fun t => linearWorld d (g t) (h t)) ∧
    Continuous (fun t => linearWorld d (g t).dagger (-h t)) := by
  have hg (x : Sites n) : Continuous (fun t => (g t).val x) :=
    continuous_iff_continuousAt.mpr fun t => (r.su t x).continuousAt
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun t => (r.abelian t).continuousAt
  exact ⟨linear_continuous d hg hh,
    linear_continuous d (g := fun t => (g t).dagger) (h := -h)
      (fun x => (hg x).star) hh.neg⟩

theorem transform_sub (d : Model ι) (G : Gauge n) (H : Sites n → ℝ) (s y : World n ι) :
    transform d G H s - transform d G H y = linearWorld d G H (s-y) := by
  simp [transform_affine,map_sub]

theorem linear_inverse (d : Model ι) (G : Gauge n) (H : Sites n → ℝ) (w : World n ι) :
    linearWorld d G.dagger (-H) (linearWorld d G H w) = w := by
  calc
    _ = linearWorld d G.dagger (-H) (transform d G H w - transform d G H 0) := by
      rw [transform_sub,sub_zero]
    _ = w := by rw [← transform_sub,transform_inverse,transform_inverse,sub_zero]

end SeedCore.V5.Product
