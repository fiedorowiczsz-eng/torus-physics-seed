import SeedCore.V5.Unification.GaugeUMatter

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
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.GaugeU

/-!
Różniczka cechowania jest liniowa. Nie przesuwa ona przyrostu A o ∇h.
Stąd działanie na siłę otrzymujemy przez różniczkowanie niezmiennika
na całej przestrzeni konfiguracji i niezdegenerowanie metryki pędów.
-/

variable {ι : Type} {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def configShift (ι : Type) (h : Sites n → ℝ) : Config n ι :=
  ((0, 0), gaugeLinks h 0, 0)

variable [Fintype ι]

def linearConfig (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) :
    Config n ι →L[ℝ] Config n ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        ((nonAbelianGaugeTransform g.val v.1.1, fun x => adjMap (g.unitary x) (v.1.2 x)),
          v.2.1, fun i x => isoTensor (matterFrame (d.Q i) g h x) (v.2.2 i x))
      map_add' := by
        intro v w
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext rfl ?_)
        · funext a x
          simp only [nonAbelianGaugeTransform, Prod.fst_add, Pi.add_apply,
            Matrix.mul_add, Matrix.add_mul]
        · funext x
          exact map_add (adjMap (g.unitary x)) _ _
        · funext i x
          exact map_add (isoTensor (matterFrame (d.Q i) g h x)) _ _
      map_smul' := by
        intro c v
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext rfl ?_)
        · funext a x
          simp only [nonAbelianGaugeTransform, Prod.smul_fst, Pi.smul_apply,
            RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
        · funext x
          exact map_smul (adjMap (g.unitary x)) c _
        · funext i x
          exact map_smul (isoTensor (matterFrame (d.Q i) g h x)) c _ }

theorem linearConfig_apply (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) (v : Config n ι) :
    linearConfig d g h v =
      ((nonAbelianGaugeTransform g.val v.1.1, fun x => adj (g.unitary x) (v.1.2 x)),
        v.2.1, fun i x => isoActSpinor (matterFrame (d.Q i) g h x) (v.2.2 i x)) := rfl

theorem transformConfig_affine (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) :
    transformConfig d g h = fun w => linearConfig d g h w + configShift ι h := by
  funext w
  refine Prod.ext (add_zero _).symm (Prod.ext ?_ (add_zero _).symm)
  funext a x
  change w.2.1 a x + (h (after a x) - h x) =
    w.2.1 a x + (0 + (h (after a x) - h x))
  rw [zero_add]

theorem transformConfig_deriv (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) (w : Config n ι) :
    HasFDerivAt (transformConfig d g h) (linearConfig d g h) w := by
  rw [transformConfig_affine]
  exact (linearConfig d g h).hasFDerivAt.add_const _

theorem push_covariant (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) (w : Config n ι)
    (p : Mom n) :
    push (transformConfig d g h w) (gaugeMom g p) = linearConfig d g h (push w p) := by
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl ?_)
  · funext a x
    exact linkSpeed_gauge (g.unitary x) _ _ _
  · funext i x
    exact (map_zero (isoTensor (matterFrame (d.Q i) g h x))).symm

theorem differential_covariant (d : Model ι) (hV : ContDiff ℝ 1 (vEnergy (n := n) d))
    (g : Gauge n) (h : Sites n → ℝ) (w v : Config n ι) :
    fderiv ℝ (vEnergy d) (transformConfig d g h w) (linearConfig d g h v) =
      fderiv ℝ (vEnergy d) w v := by
  have he : vEnergy d ∘ transformConfig d g h = vEnergy d :=
    funext (vEnergy_invariant d g h)
  have hd := hV.differentiable one_ne_zero
  have hc := (hd (transformConfig d g h w)).hasFDerivAt.comp w (transformConfig_deriv d g h w)
  rw [he] at hc
  exact DFunLike.congr_fun (hc.unique (hd w).hasFDerivAt) v

theorem forceU_covariant (d : Model ι) (hV : ContDiff ℝ 1 (vEnergy (n := n) d))
    (g : Gauge n) (h : Sites n → ℝ) (w : Config n ι) :
    forceU d (transformConfig d g h w) = gaugeMom g (forceU d w) := by
  apply metric_ext
  intro v
  obtain ⟨p, rfl⟩ := gaugeMom_surj g v
  rw [metric_gauge, forceU_pair, forceU_pair, push_covariant, differential_covariant d hV]

end SeedCore.V5.GaugeU
