import SeedCore.V5.YangMills.B1ModifiedHamilton
import SeedCore.V5.YangMills.B1ModifiedFlow

/-!
Momentum map and equivariance for all gauge-invariant increments.
In particular the entire matrix is conserved at every vertex, even
with nonzero initial constraint.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1Change

variable {n : Fin 3 → ℕ}

open B1Restrict.Regular (C11 smooth_pair_lip compose_clm_smooth)
open Set Metric
variable [∀ a, NeZero (n a)] {P : Links n → ℝ}

variable {c : Couplings} {z : ℝ → Phase n}

theorem Solves.gauss_conserved (hd : Solves c P z) (hP : C11 P) (hg : Invariant P)
    (h₀ : Physical (z 0)) (u v : ℝ) (x : Sites n) : gauss (z u) x = gauss (z v) x := by
  have hu := hd.physical h₀
  have ht (t : ℝ) : HasDerivAt z (velocity (z t) (tangentVector c P (z t))) t := by
    rw [speed_eq]
    exact hd t
  have he (K : Scalar n) : testGauss (z u) K = testGauss (z v) K :=
    fixed_on_line (f := fun t => testGauss (z t) K)
      (fun t => (momentum_map_rate hu (ht t) K).congr_deriv (gauge_zero c hP hg (hu t) K)) u v
  let G (t : ℝ) : Color := ⟨gauss (z t) x,gauss_color (hu t) x⟩
  suffices G u = G v from congrArg Subtype.val this
  apply color_ext
  intro A
  have h := he (fun y => if y = x then A else 0)
  rw [testGauss_local,testGauss_local] at h
  exact h

theorem delta_gauge (hP : C11 P) (hg : Invariant P) (g : Gauge n) (w : Fields n) :
    delta P (gaugeFields g w) = gaugeMom g (delta P w) := by
  apply metric_ext
  intro v
  obtain ⟨p,rfl⟩ := gaugeMom_surj g v
  rw [metric_gauge,delta_pair,delta_pair]
  have hv : vel (gaugeFields g w) (gaugeMom g p) = (gaugeFields g (tangent w p)).1 :=
    congrArg Prod.fst (tangent_gauge g w p)
  rw [hv]
  let r : Fields n →L[ℝ] Links n := ContinuousLinearMap.fst ℝ _ _
  have he : P ∘ (r.comp (gaugeFields g)) = P ∘ r := funext fun a => hg g a.1
  have hl := (hP.derivative ((r.comp (gaugeFields g)) w)).comp w (r.comp (gaugeFields g)).hasFDerivAt
  have hr := (hP.derivative (r w)).comp w r.hasFDerivAt
  rw [he] at hl
  exact congrArg Neg.neg (DFunLike.congr_fun (hl.unique hr) (tangent w p))

theorem Solves.gauge_transform (hd : Solves c P z) (hP : C11 P) (hg : Invariant P)
    (g : Gauge n) : Solves c P (fun t => gauge g (z t)) := by
  intro t
  have he (s : Phase n) : vector c P (gauge g s) = gauge g (vector c P s) := by
    simp only [vector,gauge_apply,fieldsSpeed_gauge,force_gauge,delta_gauge hP hg,map_add]
  rw [he]
  have hh := (derivative_prod_iff _ _ _).mp (hd t)
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
  · exact transform_deriv (X := Fields n) (gaugeFields g) hh.1
  · exact transform_deriv (X := Mom n) (gaugeMom g) hh.2

end SeedCore.V5.B1Change
