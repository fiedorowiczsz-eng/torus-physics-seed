import SeedCore.V5.Charge.ChargeCGradedVariation
import SeedCore.V5.Charge.ChargeCLocalUnique

/-!
# Rozróżnienie rozszerzeń przez energię już na czystym cechowaniu

Porównujemy przyrosty energii względem próżni, aby żaden człon
niezależny od fermionów nie wpływał na wynik. Wystarczają potencjały
abelowe otrzymane z zera i jeden dowolnie ustalony Higgs. Na co
najmniej dwóch węzłach test wykrywa każdą zmianę reprezentacji.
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
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d : Model Unit}
variable {R : Sites n → ProductRep} {F : ExtendedEnergy n}

/-- Zakaz przeciwnych faz na liniach izospinu, również we wszystkich
przypadkach szczególnych z reprezentacjami zależnymi od węzła. -/
theorem SiteExtension.no_local_split (h : SiteExtension d R F) {u : Sites n → SeedPair}
    (hu : ∀ z, normSq (u z) = 1) {q : ℝ} (he : ∀ (χ : Sites n → ℝ) (P D : DiracField n),
      (fun z => R z 1 (χ z) (localJoin u P D z)) =
        localJoin u (gaugeSpinor (-q) χ P) (gaugeSpinor q χ D)) : q = 0 := by
  apply no_opposite_action (T := fun t => R 0 1 t) (h.action 0).commute (hu 0)
  intro t P D
  exact congrFun (he (fun _ => t) (fun _ => P) (fun _ => D)) 0

def PureGaugeMatch (d : Model Unit) (F : ExtendedEnergy n) (Φ : Scalar n) : Prop :=
  ∀ (χ : Sites n → ℝ) (U : Links n), (∀ a x, IsSU2Mat (U a x)) → ∀ Ψ : DoubletField n,
    F U (gaugeLinks χ 0) (asMatrices Φ) Ψ - F U (gaugeLinks χ 0) (asMatrices Φ) 0 =
      vEnergy d ((U,Φ),gaugeLinks χ 0,fun _ => Ψ) - vEnergy d ((U,Φ),gaugeLinks χ 0,0)

omit [∀ a, NeZero (n a)] in
def siteOrbit (R : Sites n → ProductRep) (χ : Sites n → ℝ) (Ψ : DoubletField n) :
    DoubletField n := fun z => R z 1 (χ z) (Ψ z)

theorem SiteExtension.orbit (h : SiteExtension d R F) (Φ : Scalar n)
    (χ : Sites n → ℝ) (U : Links n) (hu : ∀ a z, IsSU2Mat (U a z)) (Ψ : DoubletField n) :
    F U (gaugeLinks χ 0) (asMatrices Φ) (siteOrbit R χ Ψ) = F U 0 (asMatrices Φ) Ψ := by
  have he := h.gauge (fun _ => 1) (fun _ => identity_su2) χ U hu 0
    (asMatrices Φ) (fun z => (Φ z).property) Ψ
  have hid : nonAbelianGaugeTransform (fun _ => 1) U = U := by
    funext a z
    simp [nonAbelianGaugeTransform]
  simp only [hid,conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at he
  exact he

theorem SiteExtension.gap (h : SiteExtension d R F) (Φ : Scalar n) (χ : Sites n → ℝ)
    (U : Links n) (hu : ∀ a z, IsSU2Mat (U a z)) (Ψ : DoubletField n) :
    (F U (gaugeLinks χ 0) (asMatrices Φ) (siteOrbit R χ Ψ) -
      F U (gaugeLinks χ 0) (asMatrices Φ) 0 =
        vEnergy d ((U,Φ),gaugeLinks χ 0,fun _ => siteOrbit R χ Ψ) -
          vEnergy d ((U,Φ),gaugeLinks χ 0,0)) ↔
    vEnergy d ((U,Φ),gaugeLinks χ 0,fun _ => siteOrbit R χ Ψ) =
      vEnergy d ((U,Φ),0,fun _ => Ψ) := by
  have h0 := h.orbit Φ χ U hu 0
  have hz : siteOrbit R χ 0 = 0 := funext fun _ => map_zero _
  rw [hz] at h0
  have hv := local_phase_energy d U Φ 0 χ 0
  have hp : localFields (localPhase d) χ 0 = 0 := by
    funext i z
    simp [localFields,localPhase,siteMap]
  rw [hp] at hv
  obtain ⟨k,hk⟩ := h.origin U hu Φ
  rw [h.orbit Φ χ U hu,h0,hk,hk,hv,single_energy_op]
  have hv0 : vEnergy d ((U,Φ),0,0) =
      bosonic d.c (U,Φ,0) + d.weight * spinPair 0 (op d.mode d.c.m d.c.r (d.y ()) U Φ 0) :=
    single_energy_op d U Φ 0
  rw [hv0]
  constructor <;> intro he <;> linarith

theorem SiteExtension.agreement (h : SiteExtension d R F) (Φ : Scalar n) :
    PureGaugeMatch d F Φ ↔
      LocalGaugeTest d Φ (fun z t X i => R z 1 t (X i)) := by
  constructor
  · intro hm
    refine ⟨fun z X => funext fun i => (h.action z).real.start (X i),?_⟩
    intro χ U hu Ψ
    have he := (h.gap Φ χ U hu (Ψ ())).mp (hm χ U hu _)
    have hΨ : Ψ = fun _ => Ψ () := by funext i; cases i; rfl
    rw [hΨ]
    exact he
  · intro ht χ U hu Ψ
    let V : DoubletField n := fun x => R x 1 (-(χ x)) (Ψ x)
    have hv : siteOrbit R χ V = Ψ := by
      funext x
      rw [siteOrbit,show V x = R x 1 (-(χ x)) (Ψ x) from rfl,← (h.action x).real.add,
        add_neg_cancel,(h.action x).real.start]
    have he := (h.gap Φ χ U hu V).mpr (ht.energy χ U hu (fun _ => V))
    rwa [hv] at he

theorem SiteExtension.pure_iff (h : SiteExtension d R F)
    {x y : Sites n} (hxy : x ≠ y) (Φ : Scalar n) :
    PureGaugeMatch d F Φ ↔ ∀ z t X, R z 1 t X = phase (d.Q ()) t • X := by
  rw [h.agreement Φ,local_gauge_iff hxy]
  constructor
  · intro he z t X
    exact congrFun (congrFun (congrFun (congrFun he z) t) (fun _ => X)) ()
  · intro he
    funext z t X i
    exact he z t (X i)

theorem SiteExtension.detect (h : SiteExtension d R F) {x y : Sites n} (hxy : x ≠ y)
    {μ : Sites n → IsoSpinor → ℝ} {Ψ : DoubletField n} {E : LinkArray n}
    (hm : ∀ z, RayMoment d.weight (fun t => R z 1 t) (μ z)) (hz : ∀ z, μ z 0 = 0)
    (hg : ∀ z, divergence E z = μ z (Ψ z)) (hn : ∃ z t, R z 1 t (Ψ z) ≠ Ψ z)
    (Φ : Scalar n) : ¬ PureGaugeMatch d F Φ := by
  intro he
  have ht := (h.agreement Φ).mp he
  have hl (z : Sites n) : gaussR d ((((fun _ _ => 1),Φ),0,fun _ => Ψ),0,E) z = 0 := by
    have hd (X : IsoSpinor) : HasDerivAt (fun t => R z 1 t X)
        (Complex.I • ((d.Q () : ℂ) • X)) 0 := ht.generator hxy z (fun _ => X) ()
    have hu := (scalar_moment_iff hd).mp (hm z) (Ψ z)
    simp only [gaussR,Fintype.sum_unique,hg,hu,hz,add_zero,sub_self]
  obtain ⟨z,t,hne⟩ := hn
  apply hne
  rcases ((model_single_iff d _).mp hl).2 with hq | h0
  · rw [(h.pure_iff hxy Φ).mp he,hq,phase_zero,one_smul]
  · change Ψ = 0 at h0
    simp [h0]

end SeedCore.V5.ChargeC
