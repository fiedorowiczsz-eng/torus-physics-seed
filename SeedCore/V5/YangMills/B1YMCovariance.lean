import SeedCore.V5.YangMills.B1YMGauge
import SeedCore.V5.YangMills.B1YMDynamics

set_option autoImplicit false
set_option maxHeartbeats 400000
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

/-! Kowariancja całego pola prędkości, włącznie z siłami pochodzącymi
od energii materii i od plakietek. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

omit [∀ a, NeZero (n a)] in
theorem linkSpeed_gauge {G : Mat2} (h : IsUnitaryMat G) (H U : Mat2) (E : Color) :
    linkSpeed (G * U * Hᴴ) (adj h E) = G * linkSpeed U E * Hᴴ := by
  simp only [linkSpeed, adj, conjugate_product h, Matrix.mul_smul, Matrix.smul_mul]

theorem tangent_gauge (g : Gauge n) (w : Fields n) (p : Mom n) :
    tangent (gaugeFields g w) (gaugeMom g p) = gaugeFields g (tangent w p) := by
  apply Prod.ext
  · funext a x
    exact linkSpeed_gauge (g.unitary x) _ _ _
  · apply Prod.ext
    · rfl
    · funext x
      exact (map_zero (isoTensor (g.val x))).symm

theorem differential_gauge (c : Couplings) (g : Gauge n) (w v : Fields n) :
    fderiv ℝ (potential c) (gaugeFields g w) (gaugeFields g v) =
      fderiv ℝ (potential c) w v := by
  have he : potential c ∘ gaugeFields g = potential c := funext (potential_gauge c g)
  have hd := (potential_deriv c (gaugeFields g w)).comp w (gaugeFields g).hasFDerivAt
  rw [he] at hd
  exact DFunLike.congr_fun (hd.unique (potential_deriv c w)) v

theorem force_gauge (c : Couplings) (g : Gauge n) (w : Fields n) :
    force c (gaugeFields g w) = gaugeMom g (force c w) := by
  apply metric_ext
  intro v
  obtain ⟨p,rfl⟩ := gaugeMom_surj g v
  rw [metric_gauge, force_pair, force_pair, tangent_gauge, differential_gauge]

theorem fieldsSpeed_gauge (c : Couplings) (g : Gauge n) (w : Fields n) (p : Mom n) :
    fieldsSpeed c (gaugeFields g w) (gaugeMom g p) = gaugeFields g (fieldsSpeed c w p) := by
  apply Prod.ext
  · funext a x
    exact linkSpeed_gauge (g.unitary x) _ _ _
  · apply Prod.ext
    · rfl
    · funext x
      change (-Complex.I) • dirac c (gaugeFields g w) x =
        isoActSpinor (g.val x) ((-Complex.I) • dirac c w x)
      rw [dirac_gauge, isoAct_complex]

theorem rhs_gauge (c : Couplings) (g : Gauge n) (s : Phase n) :
    rhs c (gauge g s) = gauge g (rhs c s) := by
  simp only [rhs, gauge_apply, fieldsSpeed_gauge, force_gauge]

theorem transform_deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] X) {z : ℝ → X} {v : X} {t : ℝ} (hd : HasDerivAt z v t) :
    HasDerivAt (fun u => T (z u)) (T v) t :=
  T.hasFDerivAt.comp_hasDerivAt t hd

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 850000 in
theorem Evolves.gauge_transform {c : Couplings} {z : ℝ → Phase n} (h : Evolves c z)
    (g : Gauge n) : Evolves c (fun t => gauge g (z t)) := by
  intro t
  rw [rhs_gauge]
  have hd := (derivative_prod_iff _ _ _).mp (h t)
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
  · exact transform_deriv (X := Fields n) (gaugeFields g) hd.1
  · exact transform_deriv (X := Mom n) (gaugeMom g) hd.2

end SeedCore.V5.B1YM
