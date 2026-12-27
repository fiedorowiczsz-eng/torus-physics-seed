import SeedCore.V5.Charge.ChargeCBackgroundEnergy

/-!
# Liniowość rzeczywista z samego skoku między różnymi węzłami

Rozważamy dowolne surjekcje na włóknach. Zachowanie rzeczywistej
energii skoku przy obu końcach węzła wymusza rzeczywistą liniowość.
Nie zakładamy regularności, zachowania liczby ani symplektyczności.
Dowód nie odwraca pojedynczego skoku Wilsona, który może być osobliwy.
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

/-- Rzeczywista część iloczynu JR rozdziela wektory. -/
theorem real_separates {X Y : IsoSpinor}
    (h : ∀ Z, (jrInner X Z).re = (jrInner Y Z).re) : X = Y := by
  have hc : (jrInner (X-Y) (X-Y)).re = 0 := by
    rw [← jrInner_conj (X-Y) (X-Y),jr_sub]
    simp only [Complex.star_def,Complex.conj_re,Complex.sub_re]
    rw [← jrInner_conj X (X-Y),← jrInner_conj Y (X-Y)]
    simp only [Complex.star_def,Complex.conj_re,h,sub_self]
  rwa [jrInner_self,Complex.ofReal_re,density_zero_iff,sub_eq_zero] at hc

theorem real_pair_add (X Y Z : IsoSpinor) :
    (jrInner (X+Y) Z).re = (jrInner X Z).re + (jrInner Y Z).re := by
  rw [← jrInner_conj Z (X+Y),← jrInner_conj Z X,← jrInner_conj Z Y,jrInner_add]
  simp

theorem real_pair_scale (t : ℝ) (X Y : IsoSpinor) :
    (jrInner (t • X) Y).re = t * (jrInner X Y).re := by
  rw [← jrInner_conj Y (t • X),← jrInner_conj Y X,← Complex.coe_smul,jrInner_smul]
  simp

/-- Istnienie reprezentanta każdej rzeczywistej formy po złożeniu z F.
Wykorzystujemy obie orientacje, więc nie ma ograniczeń na r. -/
theorem real_adjoint_of_hopping {F G H : IsoSpinor → IsoSpinor} {r : ℝ} {a : Fin 3}
    (hg : Function.Surjective G) (hh : Function.Surjective H)
    (hp : ∀ X Y, (jrInner (F X) (onSpin (hop r 1 a) (G Y))).re =
      (jrInner X (onSpin (hop r 1 a) Y)).re)
    (hm : ∀ X Y, (jrInner (F X) (onSpin (hop r (-1) a) (H Y))).re =
      (jrInner X (onSpin (hop r (-1) a) Y)).re)
    (Z : IsoSpinor) : ∃ W, ∀ X, (jrInner (F X) Z).re = (jrInner X W).re := by
  obtain ⟨V,rfl⟩ := difference_onto r a Z
  obtain ⟨A,hA⟩ := hg V
  obtain ⟨B,hB⟩ := hh V
  refine ⟨onSpin (hop r 1 a) A - onSpin (hop r (-1) a) B,fun X => ?_⟩
  rw [jr_sub,jr_sub,Complex.sub_re,Complex.sub_re,← hp X A,← hm X B,hA,hB]

theorem real_linear_of_adjoint {F : IsoSpinor → IsoSpinor}
    (h : ∀ Z, ∃ W, ∀ X, (jrInner (F X) Z).re = (jrInner X W).re) :
    ∃! L : IsoSpinor →ₗ[ℝ] IsoSpinor, ∀ X, L X = F X := by
  have ha (X Y : IsoSpinor) : F (X+Y) = F X + F Y := by
    apply real_separates
    intro Z
    obtain ⟨W,hw⟩ := h Z
    rw [hw,real_pair_add,real_pair_add,hw,hw]
  have hs (t : ℝ) (X : IsoSpinor) : F (t • X) = t • F X := by
    apply real_separates
    intro Z
    obtain ⟨W,hw⟩ := h Z
    rw [hw,real_pair_scale,real_pair_scale,hw]
  let L : IsoSpinor →ₗ[ℝ] IsoSpinor := { toFun := F, map_add' := ha, map_smul' := hs }
  exact ⟨L,fun _ => rfl,fun _ hL => LinearMap.ext hL⟩

/-- Warunek na różniczce wyłącznie w próżni. Istnienie różniczki
wynika osobno z analizy skoków. -/
def CanonicalAtZero (F : IsoSpinor → IsoSpinor) : Prop :=
  ∀ X Z, 2 * (jrInner (fderiv ℝ F 0 X) (fderiv ℝ F 0 Z)).im = 2 * (jrInner X Z).im

theorem unitary_of_real_linear {F : IsoSpinor → IsoSpinor}
    {L : IsoSpinor →ₗ[ℝ] IsoSpinor} (hL : ∀ X, L X = F X)
    (hn : ∀ X, jrDensity (F X) = jrDensity X) (hs : CanonicalAtZero F) :
    ∀ X Y, jrInner (F X) (F Y) = jrInner X Y := by
  have he : fderiv ℝ F 0 = L.toContinuousLinearMap := by
    rw [show F = (L.toContinuousLinearMap : IsoSpinor → IsoSpinor) from (funext hL).symm]
    exact L.toContinuousLinearMap.hasFDerivAt.fderiv
  apply unitary_of_canonical (fun X Y => by rw [← hL,map_add,hL,hL]) hn
  intro X Y
  have hd := hs X Y
  rw [he] at hd
  change 2 * (jrInner (L X) (L Y)).im = _ at hd
  rwa [hL,hL] at hd

end SeedCore.V5.ChargeC
