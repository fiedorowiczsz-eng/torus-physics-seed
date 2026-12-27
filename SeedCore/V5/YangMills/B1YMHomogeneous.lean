import SeedCore.V5.YangMills.B1YMComponents
import SeedCore.V5.YangMills.B1YMGauss

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Jednorodne pole Higgsa bez fermionów. Równanie wzdłuż każdej osi
redukuje się do oscylatora z siłą sześcienną. Przy zerowym λ ruch swobodny
daje dokładne globalne rozwiązanie o nieograniczonej amplitudzie. -/

theorem vacuum_inner (X : IsoSpinor) : jrInner 0 X = 0 := by
  rw [← jrInner_conj]
  have h : jrInner X 0 = 0 := by
    simpa only [zero_smul,zero_mul] using jrInner_smul X X (0 : ℂ)
  rw [h,star_zero]

theorem vacuum_charge : charge 0 = 0 := by
  apply color_ext
  intro K
  rw [charge_pair,vacuum_inner]
  simp [trPair]

theorem vacuum_yukawa (c : Couplings) (K : Color) : yukawaSource c 0 K = 0 := by
  simp [yukawaSource,vacuum_inner]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem vacuum_current (r : ℝ) (U : Links n) (K : Color) (a : Fin 3) (x : Sites n) :
    jrCurrent K.val r U 0 a x = 0 := by
  simp [jrCurrent_eval,jrBond,vacuum_inner]

theorem vacuum_dirac (c : Couplings) (U : Links n) (Φ : Scalar n) :
    dirac c (U,Φ,0) = 0 := by
  have hz {F : DiracSpinor → DiracSpinor} (h : SpinLinear F) : onSpin F 0 = 0 :=
    map_zero (spinMap h)
  have he (M : Mat2) : isoActSpinor M 0 = 0 := map_zero (isoTensor M)
  funext x
  simp [dirac,jrDiracH_hopping,onsite,hz betaSpin_linear,hz axial_linear,
    hz (hop_linear c.r 1 _),hz (hop_linear c.r (-1) _),he]

namespace Homogeneous

def state (n : Fin 3 → ℕ) (A : Color) (q p : ℝ) : Phase n :=
  (((fun _ _ => 1),(fun _ => q • A),0),0,fun _ => p • A)

def acceleration (c : Couplings) (A : Color) (q : ℝ) : ℝ :=
  -(4 * c.lam * (q^2 * trPair A.val A.val - c.v^2) * q)

omit [∀ a, NeZero (n a)] in
theorem physical (n : Fin 3 → ℕ) (A : Color) (q p : ℝ) : Physical (state n A q p) := by
  intro a x
  simp [state,IsSU2Mat]

theorem law (A : Color) (q p : ℝ) : GaussLaw (state n A q p) := by
  intro x
  have he : (q • A).val * (p • A).val = (p • A).val * (q • A).val := by
    rw [Submodule.coe_smul,Submodule.coe_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_smul,smul_comm q]
  simp only [gauss,covDivE,state,bracket,he]
  simp [vacuum_charge]

theorem electric (c : Couplings) (A : Color) (q p : ℝ) :
    (force c (state n A q p).1).1 = 0 := by
  funext a x
  apply color_ext
  intro K
  rw [electric_source,electric_bosonic_slope,
    magnetic_flat (U := (state n A q p).1.1) (fun _ _ => rfl)]
  simp [state,linkResponse,covariantDiff,trPair,vacuum_current]

theorem scalar (c : Couplings) (A : Color) (q p : ℝ) :
    (force c (state n A q p).1).2 = fun _ => acceleration c A q • A := by
  funext x
  apply color_ext
  intro K
  rw [scalar_force_local]
  have hz : adjointLaplacian (state n A q p).1.1 (state n A q p).1.2.1 x = 0 := by
    simp [state,adjointLaplacian,covariantDiff]
  have h0 : trPair 0 K.val = 0 := by simp [trPair]
  rw [hz,h0]
  simp only [state,Pi.zero_apply,vacuum_yukawa,Submodule.coe_smul,trPair_smul_left,
    trPair_smul,acceleration]
  ring

theorem evolve (c : Couplings) (A : Color) {q p : ℝ → ℝ}
    (hq : ∀ t, HasDerivAt q (p t) t)
    (hp : ∀ t, HasDerivAt p (acceleration c A (q t)) t) :
    Evolves c (fun t => state n A (q t) (p t)) := by
  intro t
  have he : rhs c (state n A (q t) (p t)) =
      (((0 : Links n),fun _ => p t • A,0),0,fun _ => acceleration c A (q t) • A) := by
    refine Prod.ext ?_ (Prod.ext (electric c A _ _) (scalar c A _ _))
    simp [rhs,fieldsSpeed,state,linkSpeed,vacuum_dirac]
    rfl
  change HasDerivAt _ (rhs c (state n A (q t) (p t))) t
  rw [he]
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
  · refine (derivative_prod_iff _ _ _).mpr ⟨hasDerivAt_const _ _,?_⟩
    exact (derivative_prod_iff _ _ _).mpr ⟨hasDerivAt_pi.mpr fun _ => (hq t).smul_const A,
      hasDerivAt_const _ _⟩
  · exact (derivative_prod_iff _ _ _).mpr ⟨hasDerivAt_const _ _,
      hasDerivAt_pi.mpr fun _ => (hp t).smul_const A⟩

theorem free (c : Couplings) (hc : c.lam = 0) (A : Color) :
    Evolves c (fun t => state n A t 1) := by
  refine evolve c A (q := fun t => t) (p := fun _ => 1) (fun t => hasDerivAt_id' t) ?_
  intro t
  simp only [acceleration,hc,mul_zero,zero_mul,neg_zero]
  exact hasDerivAt_const _ _

theorem amplitude (A : Color) (q p : ℝ) : |q| * ‖A‖ ≤ ‖state n A q p‖ := by
  have h : ‖(state n A q p).1.2.1 (0 : Sites n)‖ ≤ ‖state n A q p‖ :=
    (norm_le_pi_norm _ _).trans ((norm_fst_le _).trans
      ((norm_snd_le _).trans (norm_fst_le _)))
  simpa only [state,norm_smul,Real.norm_eq_abs] using h

theorem unlimited (A : Color) (ha : A ≠ 0) (R : ℝ) :
    ∃ t, R < ‖state n A t 1‖ := by
  let t := (R+1) / ‖A‖
  refine ⟨t,lt_of_lt_of_le ?_ (amplitude A t 1)⟩
  have he : t * ‖A‖ = R+1 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ha)
  exact lt_of_lt_of_le ((lt_add_one R).trans_eq he.symm)
    (mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg _))

end Homogeneous

end SeedCore.V5.B1YM
