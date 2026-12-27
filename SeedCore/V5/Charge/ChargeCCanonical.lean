import SeedCore.V5.Charge.ChargeCAction

/-!
# Kiedy zespolona liniowość jest konsekwencją założeń fizycznych

Zachowanie liczby JR i formy symplektycznej na każdej parze wektorów
przez surjekcję wymusza zespoloną liniowość. Nie zakładamy nawet
addytywności. Warunek na parach jest silniejszy od zachowania formy
przez różniczkę w każdym punkcie.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.L5_EmbeddedJRMaxwell (jrInner_conj)

theorem density_zero_iff (X : IsoSpinor) : jrDensity X = 0 ↔ X = 0 := by
  constructor
  · intro h
    by_contra hn
    have hh : (fun _ : Sites oneSite => X) ≠ 0 := fun e => hn (congrFun e 0)
    have hp := jrTotalNorm_pos hh
    simp [h] at hp
  · rintro rfl
    simp [jrDensity,diracDensity,normSq]

theorem inner_separates {X Y : IsoSpinor} (h : ∀ Z, jrInner Z X = jrInner Z Y) : X = Y := by
  have he := h (X-Y)
  have hz : jrInner (X-Y) (X-Y) = 0 := by
    rw [sub_eq_add_neg X Y] at he ⊢
    rw [jrInner_add, ← neg_one_smul ℂ Y, jrInner_smul]
    simp only [← neg_one_smul ℂ Y] at he
    rw [he, neg_one_mul, add_neg_cancel]
  rw [jrInner_self, Complex.ofReal_eq_zero, density_zero_iff] at hz
  exact sub_eq_zero.mp hz

theorem density_polarize (X Y : IsoSpinor) :
    jrDensity (X+Y) = jrDensity X + jrDensity Y + 2 * (jrInner X Y).re := by
  have he : jrInner (X+Y) (X+Y) =
      jrInner X X + star (jrInner X Y) + (jrInner X Y + jrInner Y Y) := by
    rw [jrInner_add, ← jrInner_conj X (X+Y), ← jrInner_conj Y (X+Y),
      jrInner_add, jrInner_add, star_add, star_add, jrInner_conj X X,
      jrInner_conj Y X, jrInner_conj Y Y]
  rw [jrInner_self, jrInner_self, jrInner_self] at he
  have hr := congrArg Complex.re he
  simp only [Complex.ofReal_re, Complex.add_re, Complex.star_def, Complex.conj_re] at hr
  linarith

theorem unitary_of_canonical {F : IsoSpinor → IsoSpinor}
    (ha : ∀ X Y, F (X+Y) = F X + F Y)
    (hn : ∀ X, jrDensity (F X) = jrDensity X)
    (hs : ∀ X Y, 2 * (jrInner (F X) (F Y)).im = 2 * (jrInner X Y).im) :
    ∀ X Y, jrInner (F X) (F Y) = jrInner X Y := by
  intro X Y
  apply Complex.ext
  · have e := hn (X+Y)
    rw [ha,density_polarize,density_polarize,hn,hn] at e
    linarith
  · exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) (hs X Y)

/-- Sama surjektywna izometria pełnego iloczynu JR jest już operatorem
zespolono-liniowym, bez wstępnej hipotezy o addytywności. -/
theorem linear_of_unitary {F : IsoSpinor → IsoSpinor} (ho : Function.Surjective F)
    (hu : ∀ X Y, jrInner (F X) (F Y) = jrInner X Y) :
    ∃! T : Internal, ∀ X, T X = F X := by
  have ha (X Y : IsoSpinor) : F (X+Y) = F X + F Y := by
    apply inner_separates
    intro Z
    obtain ⟨W,rfl⟩ := ho Z
    rw [hu, jrInner_add, jrInner_add, hu, hu]
  have hs (c : ℂ) (X : IsoSpinor) : F (c • X) = c • F X := by
    apply inner_separates
    intro Z
    obtain ⟨W,rfl⟩ := ho Z
    rw [hu, jrInner_smul, jrInner_smul, hu]
  let T : Internal := { toFun := F, map_add' := ha, map_smul' := hs }
  exact ⟨T,fun _ => rfl,fun _ h => LinearMap.ext h⟩

theorem imaginary_separates {X Y : IsoSpinor}
    (h : ∀ Z, (jrInner Z X).im = (jrInner Z Y).im) : X = Y := by
  apply inner_separates
  intro Z
  refine Complex.ext ?_ (h Z)
  have he (W : IsoSpinor) : (jrInner (Complex.I • Z) W).im = -(jrInner Z W).re := by
    rw [← jrInner_conj W (Complex.I • Z),jrInner_smul,← jrInner_conj W Z]
    simp [Complex.mul_im]
  have e := h (Complex.I • Z)
  rw [he,he,neg_inj] at e
  exact e

theorem canonical_add {F : IsoSpinor → IsoSpinor} (ho : Function.Surjective F)
    (hs : ∀ X Y, 2 * (jrInner (F X) (F Y)).im = 2 * (jrInner X Y).im)
    (X Y : IsoSpinor) : F (X+Y) = F X + F Y := by
  apply imaginary_separates
  intro Z
  obtain ⟨W,rfl⟩ := ho Z
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [hs,jrInner_add,jrInner_add,Complex.add_im,Complex.add_im,mul_add,mul_add,hs,hs]

theorem linear_of_canonical {F : IsoSpinor → IsoSpinor} (ho : Function.Surjective F)
    (hn : ∀ X, jrDensity (F X) = jrDensity X)
    (hs : ∀ X Y, 2 * (jrInner (F X) (F Y)).im = 2 * (jrInner X Y).im) :
    ∃! T : Internal, ∀ X, T X = F X :=
  linear_of_unitary ho (unitary_of_canonical (canonical_add ho hs) hn hs)

end SeedCore.V5.ChargeC
