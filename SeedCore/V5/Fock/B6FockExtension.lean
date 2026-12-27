import SeedCore.V5.Fock.B6FockRegularity
import SeedCore.V5.Fock.B6FockContinuity
import SeedCore.V5.Fock.B6FockMomentum

/-!
# B6.3. Usuwalność bieguna bez dalszych hipotez o rozwiązaniu

Równanie poza biegunem wyznacza ciągłe rozwiązanie na całej sferze.
Równanie prawie wszędzie wyznacza jedyny ciągły reprezentant. W obu
przypadkach nowa funkcja rozwiązuje równanie w każdym punkcie.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℝ} {Φ : S → E} {b : S}

/-- Wartości wyznaczone przez samo równanie, także w pominiętych punktach. -/
def representative (k : ℝ) (Φ : S → E) (u : S) : E := k • sphereIntegral Φ u

theorem FockAE.rep_eq (h : FockAE k Φ) : Φ =ᵐ[surface] representative k Φ :=
  h.mono (fun _ hu => hu.2)

theorem FockAE.rep_continuous (h : FockAE k Φ) : Continuous (representative k Φ) := by
  obtain ⟨_, _, hb⟩ := h.bounded
  exact continuous_const.smul (continuous_sphereIntegral h.integrable.aestronglyMeasurable hb)

theorem FockAE.rep_solves (h : FockAE k Φ) : FockEquation k (representative k Φ) := by
  intro u
  refine ⟨(integrable_congr (sphereRow_congr h.rep_eq u)).mp (h.all_rows u), ?_⟩
  rw [← sphereIntegral_congr h.rep_eq]
  rfl

theorem FockEquation.continuous (h : FockEquation k Φ) : Continuous Φ := by
  have he : Φ = representative k Φ := funext (fun u => (h u).2)
  rw [he]
  exact (h.off pole).ae.rep_continuous

theorem FockAE.unique_representative (h : FockAE k Φ) :
    ∃! Ψ, Continuous Ψ ∧ FockEquation k Ψ ∧ Φ =ᵐ[surface] Ψ := by
  refine ⟨representative k Φ, ⟨h.rep_continuous, h.rep_solves, h.rep_eq⟩, ?_⟩
  rintro Ψ ⟨hc, _, he⟩
  exact Measure.eq_of_ae_eq (he.symm.trans h.rep_eq) hc h.rep_continuous

theorem FockOff.rep_eq (h : FockOff k Φ b) : EqOn Φ (representative k Φ) {b}ᶜ :=
  fun u hu => (h u hu).2

/-- Każde rozwiązanie punktowe poza jednym punktem ma jedno ciągłe przedłużenie. -/
theorem FockOff.unique_continuous_extension (h : FockOff k Φ b) :
    ∃! Ψ, Continuous Ψ ∧ FockEquation k Ψ ∧ EqOn Φ Ψ {b}ᶜ := by
  refine ⟨representative k Φ, ⟨h.ae.rep_continuous, h.ae.rep_solves, h.rep_eq⟩, ?_⟩
  rintro Ψ ⟨hc, _, he⟩
  have hae : Φ =ᵐ[surface] Ψ := (ae_ne b).mono (fun _ hu => he hu)
  exact Measure.eq_of_ae_eq (hae.symm.trans h.ae.rep_eq) hc h.ae.rep_continuous

theorem fock_full_iff_continuous_ae (k : ℝ) (Φ : S → E) :
    FockEquation k Φ ↔ Continuous Φ ∧ FockAE k Φ := by
  refine ⟨fun h => ⟨h.continuous, (h.off pole).ae⟩, ?_⟩
  rintro ⟨hc, h⟩
  rw [Measure.eq_of_ae_eq h.rep_eq hc h.rep_continuous]
  exact h.rep_solves

/-- Dla punktowego równania bez bieguna wystarczy sprawdzić ciągłość w biegunie. -/
theorem fock_full_iff_continuousAt_off (k : ℝ) (Φ : S → E) (b : S) :
    FockEquation k Φ ↔ ContinuousAt Φ b ∧ FockOff k Φ b := by
  refine ⟨fun h => ⟨h.continuous.continuousAt, h.off b⟩, ?_⟩
  rintro ⟨hb, h⟩
  refine (fock_full_iff_continuous_ae k Φ).mpr ⟨continuous_iff_continuousAt.mpr ?_, h.ae⟩
  intro u
  rcases eq_or_ne u b with rfl | hu
  · exact hb
  refine h.ae.rep_continuous.continuousAt.congr ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds (show u ∈ ({b}ᶜ : Set S) from hu)] with v hv
  exact (h.rep_eq hv).symm

theorem so4_representative (A : SO4) (k : ℝ) (Φ : S → E) :
    representative k (act A Φ) = act A (representative k Φ) := by
  funext u
  rw [representative, so4_integral]
  rfl

theorem so4_extend_off (A : SO4) (h : FockOff k Φ b) :
    FockEquation k (act A (representative k Φ)) ∧
    EqOn (act A Φ) (act A (representative k Φ)) {turn (rotation A) b}ᶜ := by
  refine ⟨(so4_full A k _).mpr h.ae.rep_solves, ?_⟩
  rw [← so4_representative]
  exact ((so4_moving_pole A k Φ b).mpr h).rep_eq

variable {a g : ℝ} (ha : 0 < a) {ψ : P → E}

/-- Wartość w biegunie ustalona przez całkę w przestrzeni pędów. -/
def completeWave (a g : ℝ) (ψ : P → E) : S → E := liftWave a ψ (g • ∫ q, ψ q)

include ha

/-- Dokładny most dla wszystkich punktów, bez założenia L¹ na wejściu. -/
theorem coulomb_iff_fock (g : ℝ) (ψ : P → E) :
    CoulombEquation a g ψ ↔ FockEquation (g / (2 * a)) (completeWave a g ψ) := by
  rw [completeWave, full_sphere_iff ha]
  exact ⟨fun h => ⟨h, h.integrable ha, rfl⟩, And.left⟩

theorem coulomb_iff_unique_extension (g : ℝ) (ψ : P → E) :
    CoulombEquation a g ψ ↔ ∃! z, FockEquation (g / (2 * a)) (liftWave a ψ z) := by
  rw [unique_extension_iff ha]
  exact ⟨fun h => ⟨h, h.integrable ha⟩, And.left⟩

theorem continuous_lower {Ψ : S → E} (hc : Continuous Ψ) : Continuous (lowerWave ha Ψ) :=
  (((continuous_D a).pow 2).inv₀ (fun p => (pow_pos (D_pos ha p) _).ne')).smul
    (hc.comp (continuous_chart ha))

theorem CoulombEquation.continuous (h : CoulombEquation a g ψ) : Continuous ψ := by
  have hc := continuous_lower ha ((coulomb_iff_fock ha g ψ).mp h).continuous
  rwa [completeWave, lower_lift] at hc

theorem CoulombAE.unique_representative (h : CoulombAE a g ψ) :
    ∃! χ, Continuous χ ∧ CoulombEquation a g χ ∧ ψ =ᵐ[volume] χ := by
  have hf := (coulomb_iff_fock_ae ha g ψ 0).mp h
  have hc := continuous_lower ha hf.rep_continuous
  have he := lower_congr ha hf.rep_eq
  rw [lower_lift] at he
  refine ⟨_, ⟨hc, (lower_iff_fock_off ha g _).mpr (hf.rep_solves.off pole), he⟩, ?_⟩
  rintro χ ⟨hχ, _, heχ⟩
  exact Measure.eq_of_ae_eq (heχ.symm.trans he) hχ hc

theorem so4_coulomb_pointwise (A : SO4) (h : CoulombEquation a g ψ) :
    CoulombEquation a g (inMomentum ha A ψ (g • ∫ q, ψ q)) :=
  (so4_coulomb_full ha A g ψ h (h.integrable ha)).1

end SeedCore.V5.B6Fock
