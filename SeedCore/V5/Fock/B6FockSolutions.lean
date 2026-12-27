import SeedCore.V5.Fock.B6FockExtension
import SeedCore.V5.Fock.B6FockCoordinates
import SeedCore.V5.Fock.B6FockL2

/-!
# B6.3. Bijekcja rozwiązań i działanie na wszystkich pędach

Pełne rozwiązania na sferze odpowiadają rozwiązaniom równania pędowego.
Obrót przenosimy przez tę bijekcję. Prawo grupowe obowiązuje punkt po
punkcie nawet w pędzie, którego obraz zostaje obrócony do bieguna.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set MeasureTheory Filter
open SeedCore.L5_FockSphereAndMadelungBounds
open scoped Topology

variable {a : ℝ} (ha : 0 < a)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

include ha

/-- Wersja na trójkach L5 z wyznaczoną wartością w biegunie. -/
theorem l5_full_equivalence (g : ℝ) (ψ : ℝ × ℝ × ℝ → E) :
    (∀ p, Integrable (fun q => (momentumSq (p - q))⁻¹ • ψ q) volume ∧
      fockDenom p a • ψ p = g • ∫ q, (momentumSq (p - q))⁻¹ • ψ q) ↔
    FockEquation (g / (2 * a)) (liftWave a (ψ ∘ triple) (g • ∫ q, ψ q)) := by
  have he : (∫ p, (ψ ∘ triple) p) = (∫ p, ψ p) := triple_preserving.integral_comp triple_embedding ψ
  rw [l5_fock_equivalence ha g ψ 0, ← coulomb_iff_fock_off ha, coulomb_iff_fock ha,
    completeWave, he]

theorem chart_at_infinity : Tendsto (chart ha) (cocompact P) (𝓝 pole) := by
  have hD : Tendsto (D a) (cocompact P) atTop := by
    have h : Tendsto (fun p : P => ‖p‖ ^ 2) (cocompact P) atTop :=
      (tendsto_pow_atTop (n := 2) (by decide)).comp tendsto_norm_cocompact_atTop
    refine tendsto_atTop_mono (fun p => ?_) h
    rw [D_eq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have he (p : P) : dist (chart ha p) pole ^ 2 = 4 * a ^ 2 / D a p := by
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm, ← inv_inv (‖pole.val - (chart ha p).val‖ ^ 2)]
    change (chord pole (chart ha p))⁻¹ = _
    rw [pole_kernel ha, inv_div]
  have ht := (hD.const_div_atTop (4 * a ^ 2)).sqrt
  rw [Real.sqrt_zero] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine ht.congr' (Eventually.of_forall (fun p => ?_))
  rw [← he, Real.sqrt_sq (dist_nonneg : 0 ≤ dist (chart ha p) pole)]

/-- Wartość w biegunie jest też granicą przekształconej amplitudy w nieskończoności. -/
theorem CoulombEquation.limit_infinity {g : ℝ} {ψ : P → E} (h : CoulombEquation a g ψ) :
    Tendsto (fun p => (a ^ 2 + ‖p‖ ^ 2) ^ 2 • ψ p) (cocompact P) (𝓝 (g • ∫ q, ψ q)) := by
  have hc := ((coulomb_iff_fock ha g ψ).mp h).continuous
  have ht := (hc.tendsto pole).comp (chart_at_infinity ha)
  simpa only [Function.comp_def, completeWave, liftWave_chart, liftWave_pole, D_eq] using ht

/-- Energia ważona jest skończona dla każdego rozwiązania prawie wszędzie. -/
theorem CoulombAE.finite_energy {g : ℝ} {ψ : P → E} (h : CoulombAE a g ψ) :
    Integrable (fun p => D a p * ‖ψ p‖ ^ 2) volume := by
  have hf := (coulomb_iff_fock_ae ha g ψ 0).mp h
  obtain ⟨M, _, hM⟩ := hf.bounded
  have hb := memLp_top_of_bound hf.integrable.aestronglyMeasurable M hM
  exact (lift_L2_iff ha (h.integrable ha).aestronglyMeasurable 0).mp (hb.mono_exponent le_top)

abbrev MomentumSolutions (a g : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {ψ : P → E // CoulombEquation a g ψ}

abbrev SphereSolutions (k : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {Φ : S → E // FockEquation k Φ}

/-- Całkowalność fali oraz ciągłość przedłużenia są już wnioskami z równań. -/
def solutionEquiv (g : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    MomentumSolutions a g E ≃ SphereSolutions (g / (2 * a)) E where
  toFun ψ := ⟨completeWave a g ψ.val, (coulomb_iff_fock ha g _).mp ψ.property⟩
  invFun Φ := ⟨lowerWave ha Φ.val, (lower_iff_fock_off ha g _).mpr (Φ.property.off pole)⟩
  left_inv ψ := Subtype.ext (lower_lift ha _ _)
  right_inv Φ := by
    apply Subtype.ext
    change completeWave a g (lowerWave ha Φ.val) = Φ.val
    rw [completeWave, ← ((full_sphere_lower_iff ha g _).mp Φ.property).2.2, lift_lower]

variable {g : ℝ}

def rotateSolution (A : SO4) (ψ : MomentumSolutions a g E) : MomentumSolutions a g E :=
  ⟨inMomentum ha A ψ.val (g • ∫ q, ψ.val q), so4_coulomb_pointwise ha A ψ.property⟩

theorem solution_intertwine (A : SO4) (ψ : MomentumSolutions a g E) :
    (solutionEquiv ha g E (rotateSolution ha A ψ)).val =
      act A (solutionEquiv ha g E ψ).val := by
  let Φ : SphereSolutions (g / (2 * a)) E :=
    ⟨act A (solutionEquiv ha g E ψ).val, (so4_full A _ _).mpr (solutionEquiv ha g E ψ).property⟩
  have he : rotateSolution ha A ψ = (solutionEquiv ha g E).symm Φ := rfl
  rw [he, Equiv.apply_symm_apply]

theorem rotateSolution_one (ψ : MomentumSolutions a g E) : rotateSolution ha 1 ψ = ψ :=
  Subtype.ext (momentum_one ha ψ.val _)

theorem rotateSolution_mul (A B : SO4) (ψ : MomentumSolutions a g E) :
    rotateSolution ha (A * B) ψ = rotateSolution ha A (rotateSolution ha B ψ) := by
  apply (solutionEquiv ha g E).injective
  apply Subtype.ext
  rw [solution_intertwine, act_mul, solution_intertwine, solution_intertwine]

/-- Homomorfizm do grupy permutacji zbioru wszystkich rozwiązań punktowych. -/
def solutionAction (g : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SO4 →* Equiv.Perm (MomentumSolutions a g E) where
  toFun A :=
    { toFun := rotateSolution ha A
      invFun := rotateSolution ha A⁻¹
      left_inv := fun ψ => by rw [← rotateSolution_mul, inv_mul_cancel, rotateSolution_one]
      right_inv := fun ψ => by rw [← rotateSolution_mul, mul_inv_cancel, rotateSolution_one] }
  map_one' := Equiv.ext (rotateSolution_one ha)
  map_mul' A B := Equiv.ext (rotateSolution_mul ha A B)

/-- Na zbiorze rozwiązań obroty zachowują energię punktowej reprezentacji. -/
theorem solutionAction_energy (A : SO4) (ψ : MomentumSolutions a g E) :
    Integrable (fun p => D a p * ‖ψ.val p‖ ^ 2) volume ∧
    Integrable (fun p => D a p * ‖(solutionAction ha g E A ψ).val p‖ ^ 2) volume ∧
    (∫ p, D a p * ‖(solutionAction ha g E A ψ).val p‖ ^ 2) =
      ∫ p, D a p * ‖ψ.val p‖ ^ 2 :=
  ⟨CoulombAE.finite_energy ha (g := g) (ae_of_all _ ψ.property),
    CoulombAE.finite_energy ha (g := g) (ae_of_all _ (solutionAction ha g E A ψ).property),
    so4_energy ha A ψ.val (g • ∫ q, ψ.val q)⟩

end SeedCore.V5.B6Fock
