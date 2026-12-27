import SeedCore.V5.LiePotential.LieAReduction

/-!
# Równania radialne

Na łączu stabilizującym H macierz U(φH)U† nadal jest równa φH.
Gradient Higgsa nie wywiera momentu na łącze, także przy niestałym φ.
Rzut siły skalarnej zawiera zwykły laplasjan oraz źródło ze znakiem −gY.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.V5.B1Restrict (axis axialSource)

variable {n : Fin 3 → ℕ} {u : SeedPair}

abbrev Radial (n : Fin 3 → ℕ) := JRState n × (Sites n → ℝ) × (Sites n → ℝ)

def paintSite (u : SeedPair) (f : Sites n → ℝ) : Scalar n := fun x => f x • fromSeed u

def readSite (u : SeedPair) (Φ : Scalar n) : Sites n → ℝ :=
  fun x => trPair (Φ x).val (fromSeed u).val

def radialConfig (u : SeedPair) (Ψ : DoubletField n) (A : LinkArray n)
    (φ : Sites n → ℝ) : Config n := ((paint u A, paintSite u φ), Ψ)

def radialLift (u : SeedPair) (s : Radial n) : Space n :=
  state (paint u s.1.2.1) (paintSite u s.2.1) s.1.1 (paint u s.1.2.2) (paintSite u s.2.2)

def readRadial (u : SeedPair) (s : Space n) : Radial n :=
  (readAxis u s,readSite u s.1.1.2,readSite u s.2.2)

theorem readSite_paint (hu : normSq u = 1) (f : Sites n → ℝ) :
    readSite u (paintSite u f) = f := by
  funext x
  rw [readSite,paintSite,Submodule.coe_smul,trPair_smul_left,seed_length hu,mul_one]

theorem readRadial_lift (hu : normSq u = 1) (s : Radial n) :
    readRadial u (radialLift u s) = s := by
  refine Prod.ext (Prod.ext rfl (Prod.ext (component_seed hu s.1.2.1) ?_))
    (Prod.ext (readSite_paint hu _) (readSite_paint hu _))
  change component (seedField u) (electric (state _ _ _ _ _)) = _
  rw [electric_state]
  exact component_seed hu _

theorem radial_const (u : SeedPair) (s : JRState n) :
    radialLift u (s,1,0) = axisLift u s := by
  have he : paintSite (n := n) u 1 = seedField u := by funext x; simp [paintSite,seedField]
  have hz : paintSite (n := n) u 0 = 0 := by funext x; simp [paintSite]
  rw [radialLift,he,hz]
  rfl

theorem site_rate_iff (hu : normSq u = 1) {f : ℝ → Sites n → ℝ} {d : Sites n → ℝ}
    {t : ℝ} : HasDerivAt (fun s => paintSite u (f s)) (paintSite u d) t ↔
      HasDerivAt f d t := by
  constructor
  · intro h
    refine hasDerivAt_pi.mpr fun x => ?_
    have he := trPair_deriv_iff.mp (hasDerivAt_pi.mp h x) (fromSeed u)
    simpa only [paintSite, Submodule.coe_smul, trPair_smul_left, seed_length hu, mul_one] using he
  · intro h
    exact hasDerivAt_pi.mpr fun x => (hasDerivAt_pi.mp h x).smul_const (fromSeed u)

variable [∀ a, NeZero (n a)]

def latticeLap (φ : Sites n → ℝ) (x : Sites n) : ℝ :=
  ∑ a, ((φ (after a x) - φ x) - (φ x - φ (before a x)))

def scalarAcceleration (c : Couplings) (u : SeedPair) (Ψ : DoubletField n)
    (φ : Sites n → ℝ) (x : Sites n) : ℝ :=
  latticeLap φ x - 4*c.lam*(φ x ^ 2 - c.v ^ 2)*φ x -
    c.gY * axialSource (blochHiggs u) (Ψ x)

theorem radial_transport (hu : normSq u = 1) (q : ℝ) (A : LinkArray n)
    (φ : Sites n → ℝ) (a : Fin 3) (x : Sites n) :
    embed u q A a x * (paintSite u φ (after a x)).val * (embed u q A a x)ᴴ =
      φ (after a x) • (fromSeed u).val := by
  have hs : embed u q A a x * (fromSeed u).val * (embed u q A a x)ᴴ =
      (fromSeed u).val := (embed_stabilizes hu q A a x).2
  rw [paintSite, Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul, hs]

theorem radial_torque (hu : normSq u = 1) (q : ℝ) (A : LinkArray n)
    (φ : Sites n → ℝ) (a : Fin 3) (x : Sites n) (K : Color) :
    linkResponse (embed u q A) (paintSite u φ) a x K = 0 := by
  have hU := adjoint_unitary (embed_stabilizes hu q A a x).1
  have he : adj hU (paintSite u φ (after a x)) = φ (after a x) • fromSeed u :=
    Subtype.ext (radial_transport hu q A φ a x)
  rw [linkResponse_eq _ _ _ _ _ hU, he]
  simp only [bracket, paintSite, Submodule.coe_smul, Matrix.smul_mul, Matrix.mul_smul]
  rw [smul_comm (φ x), sub_self, smul_zero]
  simp [trPair]

theorem electric_radial (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (Ψ : DoubletField n) (A : LinkArray n) (φ : Sites n → ℝ) :
    electricRate c q (radialConfig u Ψ A φ) = electricRate c q (axisConfig u Ψ A) := by
  funext a x
  apply color_ext
  intro K
  rw [electric_formula, electric_axis hu]
  simp only [radialConfig, links_paint hu, radial_torque hu, zero_add, curlForce_paint,
    paint_pair]
  rfl

theorem laplace_radial (hu : normSq u = 1) (q : ℝ) (A : LinkArray n)
    (φ : Sites n → ℝ) (x : Sites n) :
    trPair (adjointLaplacian (embed u q A) (paintSite u φ) x) (fromSeed u).val =
      latticeLap φ x := by
  rw [trPair_laplacian]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs (y : Sites n) : embed u q A a y * (fromSeed u).val * (embed u q A a y)ᴴ =
      (fromSeed u).val := (embed_stabilizes hu q A a y).2
  have hl (y : Sites n) :
      trPair (covariantDiff (embed u q A) (paintSite u φ) a y) (fromSeed u).val =
        φ (after a y) - φ y := by
    rw [covariantDiff, radial_transport hu, paintSite, Submodule.coe_smul, trPair_sub_left,
      trPair_smul_left, trPair_smul_left, seed_length hu, mul_one, mul_one]
  rw [hs,hl,hl,after_before]

theorem higgs_radial (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (Ψ : DoubletField n) (A : LinkArray n) (φ : Sites n → ℝ) :
    readSite u (momentumRate c q (radialConfig u Ψ A φ)).2 = scalarAcceleration c u Ψ φ := by
  funext x
  rw [readSite,higgs_formula,higgsRHS]
  simp only [radialConfig,bundled,links_paint hu,laplace_radial hu]
  simp only [paintSite,Submodule.coe_smul,trPair_smul_left,trPair_smul,seed_length hu,mul_one,sq,
    scalarAcceleration,yukawaSource,axialSource]
  rfl

end SeedCore.V5.LieA
