import SeedCore.V5.Unification.UniFramePath
import SeedCore.V5.Unification.UniParallel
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

variable {g f : ℝ → Gauge n} {h l : ℝ → Sites n → ℝ}
  {K L : ℝ → Scalar n} {p a : ℝ → Sites n → ℝ}

/-- The inhomogeneous transformation law for both temporal potentials.
K' = i⁻¹ ḟ f† + Ad(f) K. -/
def temporalGauge (f : ℝ → Gauge n) (L K : ℝ → Scalar n) (t : ℝ) (x : Sites n) :=
  L t x + adj ((f t).unitary x) (K t x)

omit [∀ a, NeZero (n a)] in
theorem Rates.compose (r : Rates g h K p) (rf : Rates f l L a) :
    Rates (fun t => gComp (f t) (g t)) (l+h) (temporalGauge f L K) (a+p) := by
  refine ⟨?_,fun t => (rf.abelian t).add (r.abelian t)⟩
  intro t x
  refine ((rf.su t x).mul (r.su t x)).congr_deriv ?_
  simp only [temporalGauge,gComp,Submodule.coe_add,adj,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.add_mul,smul_add,Matrix.mul_assoc,← Matrix.mul_assoc ((f t).val x)ᴴ ((f t).val x),
    ((f t).unitary x).1,Matrix.one_mul]

theorem Rates.transition (r : Rates g h K p) (rf : Rates f l L a) (d : Model ι)
    (z : ℝ → World n ι) :
    FramePath d (temporalGauge f L K) (a+p) (change d f l z) ↔ FramePath d K p z := by
  have he : change d (fun t => gComp (f t) (g t)) (l+h) (unchange d g h z) =
      change d f l z := by
    conv => rhs; rw [← unchange_cancel (g := g) (h := h) d z]
    funext t
    simp only [change,Pi.add_apply,transform_comp]
  calc
    _ ↔ HamiltonPath d (unchange d g h z) := by rw [← he,(r.compose rf).path_iff]
    _ ↔ _ := by rw [← r.path_iff d _,unchange_cancel]

/-- Every space-dependent field of continuous temporal potentials, with
no commutativity restriction. The transforming frame may even be merely
differentiable. -/
theorem moving_gauge (hk : Continuous K) (hp : Continuous p) (rf : Rates f l L a)
    (d : Model ι) (z : ℝ → World n ι) :
    FramePath d (temporalGauge f L K) (a+p) (change d f l z) ↔ FramePath d K p z := by
  obtain ⟨_,_,r,_,_⟩ := frame_from_potential hk hp 0
  exact r.transition rf d z

structure FrameCertificate (d : Model ι) (K : ℝ → Scalar n) (p : ℝ → Sites n → ℝ)
    (s : World n ι) (u : ℝ) (y : ℝ → World n ι) : Prop where
  start : y u = s
  hamilton : FramePath d K p y
  unique : ∀ w, w u = s → FramePath d K p w → w = y
  energy_all : ∀ t, energy d (y t) = energy d s
  total_all : ∀ t, particles d (y t) = particles d s
  number_all : ∀ t i, number ((y t).1.2.2 i) = number (s.1.2.2 i)
  additive : ∀ t x, gaussR d (y t) x = gaussR d s x
  colour : ∃ g : ℝ → Gauge n, g u = gUnit ∧ ∀ t x,
    gaussSU d (y t) x = (g t).val x * gaussSU d s x * ((g t).val x)ᴴ
  propagate : ∀ t, Law d (y t) ↔ Law d s
  constrained : Law d s → ∀ t, withPotential d (K t) (p t) (y t) = energy d s

theorem global_moving (hk : Continuous K) (hp : Continuous p) (d : Model ι)
    (s : World n ι) (hs : valid s) (u : ℝ) :
    ∃! y, FrameCertificate d K p s u y := by
  obtain ⟨g,h,r,gu,hu⟩ := frame_from_potential hk hp u
  obtain ⟨z,hc,_⟩ := certified_cauchy d s hs u
  have he : change d g h z u = s := by rw [change,gu,hu,transform_unit,hc.start]
  have hw := (r.path_iff d z).mpr hc.variational
  have hl (t : ℝ) : Law d (change d g h z t) ↔ Law d s :=
    (GaugeU.law_iff _ _ _ _).trans (hc.propagate t)
  refine ⟨change d g h z,⟨he,hw,fun w h₁ h₂ =>
      (r.cauchy d s hs u).unique ⟨h₁,h₂⟩ ⟨he,hw⟩,
      fun t => (energy_invariant _ _ _ _).trans (hc.energy_all t),
      fun t => (particles_invariant _ _ _ _).trans (hc.total_all t),?_,
      fun t x => (gaussR_invariant _ _ _ _ _).trans (hc.additive t x),⟨g,gu,?_⟩,hl,?_⟩,
    fun y hy => (hy.unique _ he hw).symm⟩
  · intro t i
    rw [← hc.number_all t i]
    simp only [change,GaugeU.transform,transformConfig,number,matterFrame_density]
  · intro t x
    rw [change,gaussSU_covariant,hc.colour]
  · intro h₀ t
    rw [potential_on_law d ((hl t).mpr h₀),change,energy_invariant,hc.energy_all]

end SeedCore.V5.Product
