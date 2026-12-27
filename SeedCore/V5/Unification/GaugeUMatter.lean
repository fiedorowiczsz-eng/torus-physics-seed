import SeedCore.V5.Unification.GaugeUAction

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
Oba operatory masowe są zespolono-liniowe i komutują z działaniem
na indeksie koloru. Jeden rachunek obejmuje oba znaki i dowolną
wartość sprzężenia, niezależną od ładunku elektrycznego.
-/

theorem massOp_linear (b : Mode) : SpinLinear (massOp b) := by
  cases b with
  | chiral => exact axial_linear
  | scalar => exact betaSpin_linear

theorem mass_covariant (b : Mode) {G : Mat2} (hu : IsUnitaryMat G)
    (K : Color) (X : IsoSpinor) :
    isoActSpinor (adj hu K).val (onSpin (massOp b) (isoActSpinor G X)) =
      isoActSpinor G (isoActSpinor K.val (onSpin (massOp b) X)) := by
  rw [onSpin_comm (massOp_linear b)]
  change isoActSpinor (G * K.val * Gᴴ) _ = _
  rw [← actSpinor_mul, Matrix.mul_assoc (G * K.val), hu.1, Matrix.mul_one, actSpinor_mul]

theorem onsiteY_covariant (b : Mode) (y : ℝ) {G : Mat2} (hu : IsUnitaryMat G)
    (K : Color) (X : IsoSpinor) :
    onsiteY b y (adj hu K) (isoActSpinor G X) = isoActSpinor G (onsiteY b y K X) := by
  rw [onsiteY, onsiteY, mass_covariant, isoAct_complex]

theorem sourceY_covariant (b : Mode) (y : ℝ) {G : Mat2} (hu : IsUnitaryMat G)
    (X : IsoSpinor) (K : Color) :
    sourceY b y (isoActSpinor G X) (adj hu K) = sourceY b y X K := by
  rw [sourceY, sourceY, mass_covariant, jrInner_unitary hu]

variable {ι : Type} {n : Fin 3 → ℕ}

theorem matterFrame_color (q : ℝ) (g : Gauge n) (h : Sites n → ℝ)
    (x : Sites n) (K : Color) :
    adj (matterFrame_unitary q g h x) K = adj (g.unitary x) K :=
  Subtype.ext (matterFrame_adj q g h x _)

theorem sourceY_invariant (b : Mode) (y q : ℝ) (g : Gauge n) (h : Sites n → ℝ)
    (x : Sites n) (X : IsoSpinor) (K : Color) :
    sourceY b y (isoActSpinor (matterFrame q g h x) X) (adj (g.unitary x) K) =
      sourceY b y X K := by
  rw [← matterFrame_color q g h x K, sourceY_covariant]

/-- Łącza efektywne używane przez dublet są unitarne na każdym stanie fizycznym.
Nie narzucamy warunku na ich wyznacznik. -/
theorem linksAt_unitary (d : Model ι) {s : World n ι} (hs : valid s)
    (i : ι) (a : Fin 3) (x : Sites n) : IsUnitaryMat (linksAt d s.1 i a x) := by
  have hu := adjoint_unitary (hs a x)
  constructor
  · rw [linksAt, parallelLink, conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_comm (gridLink _ _ _ _), gridLink_unit, one_smul, hu.1]
  · rw [linksAt, parallelLink, conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, gridLink_unit, one_smul, hu.2]

theorem spinArea_invariant (q : ℝ) (g : Gauge n) (h : Sites n → ℝ)
    (X Y : DoubletField n) :
    spinArea (fun x => isoActSpinor (matterFrame q g h x) (X x))
      (fun x => isoActSpinor (matterFrame q g h x) (Y x)) = spinArea X Y := by
  simp only [spinArea_apply, jrInner_unitary (matterFrame_unitary q g h _)]

variable [∀ a, NeZero (n a)]

/-- Po zamknięciu drogi fazy końcowe się znoszą.
Pozostaje sprzężenie tylko przez macierz SU(2) w węźle bazowym. -/
theorem matterPlaquette_covariant (d : Model ι) (g : Gauge n) (h : Sites n → ℝ)
    (w : Config n ι) (i : ι) (a b : Fin 3) (x : Sites n) :
    plaquette (linksAt d (transformConfig d g h w) i) a b x =
      g.val x * plaquette (linksAt d w i) a b x * (g.val x)ᴴ := by
  rw [linksAt_covariant, plaquette_gauge_covariant _ (matterFrame_unitary (d.Q i) g h),
    matterFrame_adj]

/-- Zmienna macierz unitarna nie musi mieć wyznacznika jeden. -/
theorem op_covariant (b : Mode) (m r y : ℝ) (G : GaugeField n 2)
    (hu : ∀ x, IsUnitaryMat (G x)) (U : Links n) (Φ : Scalar n)
    (X : DoubletField n) (x : Sites n) :
    op b m r y (nonAbelianGaugeTransform G U) (fun u => adj (hu u) (Φ u))
      (fun u => isoActSpinor (G u) (X u)) x = isoActSpinor (G x) (op b m r y U Φ X x) := by
  rw [op, op, Pi.add_apply, Pi.add_apply, onsiteY_covariant]
  have hD := jrDiracH_su2_gauge_covariant m r 0 G hu U (asMatrices Φ) X x
  have hΦ : asMatrices (fun u => adj (hu u) (Φ u)) =
      fun u => G u * asMatrices Φ u * (G u)ᴴ := rfl
  rw [hΦ, hD]
  exact (map_add (isoTensor (G x)) _ _).symm

theorem spinH_covariant (d : Model ι) (g : Gauge n) (h : Sites n → ℝ)
    (w : Config n ι) (i : ι) (x : Sites n) :
    spinH d (transformConfig d g h w) i x =
      isoActSpinor (matterFrame (d.Q i) g h x) (spinH d w i x) := by
  rw [spinH, linksAt_covariant]
  have he := op_covariant d.mode d.c.m d.c.r (d.y i) _ (matterFrame_unitary (d.Q i) g h)
    (linksAt d w i) w.1.2 (w.2.2 i) x
  simp only [matterFrame_color] at he
  exact he

theorem matterTerm_invariant (d : Model ι) (g : Gauge n) (h : Sites n → ℝ)
    (w : Config n ι) (i : ι) :
    matterTerm d (transformConfig d g h w) i = matterTerm d w i := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [spinH_covariant]
  exact congrArg Complex.re (jrInner_unitary (matterFrame_unitary (d.Q i) g h x) _ _)

/-- Każda składowa prądu koloru w obróconym generatorze K.
Generator należy do węzła początkowego łącza. -/
theorem colourCurrent_covariant (d : Model ι) (g : Gauge n) (h : Sites n → ℝ)
    (w : Config n ι) (i : ι) (a : Fin 3) (x : Sites n) (K : Color) :
    jrCurrent (adj (g.unitary x) K).val d.c.r (linksAt d (transformConfig d g h w) i)
      ((transformConfig d g h w).2.2 i) a x =
    jrCurrent K.val d.c.r (linksAt d w i) (w.2.2 i) a x := by
  rw [linksAt_covariant, ← matterFrame_color (d.Q i) g h x K]
  exact jrCurrent_gauge K.val d.c.r (linksAt d w i) (w.2.2 i) _
    (matterFrame_unitary (d.Q i) g h) a x

theorem numberCurrent_invariant (d : Model ι) (g : Gauge n) (h : Sites n → ℝ)
    (w : Config n ι) (i : ι) :
    jrNumberCurrent d.c.r (linksAt d (transformConfig d g h w) i)
      ((transformConfig d g h w).2.2 i) = jrNumberCurrent d.c.r (linksAt d w i) (w.2.2 i) := by
  rw [linksAt_covariant]
  exact jrNumber_gauge d.c.r (linksAt d w i) (w.2.2 i) _ (matterFrame_unitary (d.Q i) g h)

variable [Fintype ι]

theorem currentR_invariant (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) (w : Config n ι) :
    currentR d (transformConfig d g h w) = currentR d w := by
  funext a x
  simp only [currentR, numberCurrent_invariant]

theorem vEnergy_invariant (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) (w : Config n ι) :
    vEnergy d (transformConfig d g h w) = vEnergy d w := by
  have hb : bare (transformConfig d g h w) = gaugeFields g (bare w) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext x
    exact (map_zero (isoTensor (g.val x))).symm
  simp only [vEnergy, hb, bosonic_gauge, matterTerm_invariant]

theorem energy_invariant (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) (s : World n ι) :
    energy d (transform d g h s) = energy d s := by
  change kinetic (gaugeMom g s.2.1) + vEnergy d (transformConfig d g h s.1) +
    emEnergy (gaugeLinks h s.1.2.1) s.2.2 = _
  rw [vEnergy_invariant, emEnergy_gauge_invariant, kinetic, metric_gauge]
  rfl

theorem particles_invariant (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) (s : World n ι) :
    particles d (transform d g h s) = particles d s := by
  simp only [particles, transform, transformConfig, number, matterFrame_density]

end SeedCore.V5.GaugeU
