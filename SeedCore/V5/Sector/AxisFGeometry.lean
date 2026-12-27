import SeedCore.V5.Sector.AxisFSymmetry
import SeedCore.V5.Sector.AxisFProjection
import SeedCore.V5.Sector.AxisFSpin

/-!
# Geometria Fix i wyrównanie źródeł

Punkt stały oznacza dokładnie transport osi, osiowość wszystkich
zmiennych algebrowych i rozdzielenie chiralności. Warunek na Ψ nie
narzuca równości ładunków. Wnioski o prądzie nie wymagają gałęzi logarytmu.
-/

set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open SeedCore.V5 SeedCore.V5.B1YM SeedCore.V5.B1Restrict
open SeedCore.V5.B1Bridge (unpack scalar_alg unpack_alg axisState axisPath axis_physical)
open SeedCore.V5.B1General (motion total)
open SeedCore.V5.B1Restrict.Regular (C11)
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

variable [∀ a, NeZero (n a)] {w : Sites n → SeedPair}
variable {u : SeedPair} {hu : normSq u = 1} {s : Phase n}

structure LocalData (w : Sites n → SeedPair) (s : Phase n) : Prop where
  link : ∀ a x, s.1.1 a x * blochHiggs (w (after a x)) = blochHiggs (w x) * s.1.1 a x
  electric : ∀ a x, (s.2.1 a x).val =
    (axis (w x) (s.2.1 a x).val : ℂ) • blochHiggs (w x)
  higgs : ∀ x, (s.1.2.1 x).val =
    (axis (w x) (s.1.2.1 x).val : ℂ) • blochHiggs (w x)
  momentum : ∀ x, (s.2.2 x).val =
    (axis (w x) (s.2.2 x).val : ℂ) • blochHiggs (w x)
  spin : ∀ x, reflectSpin (w x) (s.1.2.2 x) = s.1.2.2 x

theorem localSigma_fixed_iff (hw : ∀ x, normSq (w x) = 1) (s : Phase n) :
    localSigma hw s = s ↔ LocalData w s := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a x
      apply (mirror_fixed_iff (hw (after a x)) _ _).mp
      rw [← localSigma_link hw, h]
    · intro a x
      apply (mirror_alg_iff (hw x) (s.2.1 a x).property).mp
      rw [← localSigma_electric hw, h]
    · intro x
      apply (mirror_alg_iff (hw x) (s.1.2.1 x).property).mp
      rw [← localSigma_higgs hw, h]
    · intro x
      apply (mirror_alg_iff (hw x) (s.2.2 x).property).mp
      rw [← localSigma_momentum hw, h]
    · intro x
      rw [← localSigma_spin hw, h]
  · intro h
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
    · funext a x
      rw [localSigma_link, mirror_fixed_iff (hw _)]
      exact h.link a x
    · funext x
      apply Subtype.ext
      rw [localSigma_higgs, mirror_alg_iff (hw x) (s.1.2.1 x).property]
      exact h.higgs x
    · funext x
      rw [localSigma_spin, h.spin]
    · funext a x
      apply Subtype.ext
      rw [localSigma_electric, mirror_alg_iff (hw x) (s.2.1 a x).property]
      exact h.electric a x
    · funext x
      apply Subtype.ext
      rw [localSigma_momentum, mirror_alg_iff (hw x) (s.2.2 x).property]
      exact h.momentum x

theorem LocalData.parallel (h : LocalData w s) (hs : Physical s) (a : Fin 3) (x : Sites n) :
    s.1.1 a x * blochHiggs (w (after a x)) * (s.1.1 a x)ᴴ = blochHiggs (w x) := by
  rw [h.link, Matrix.mul_assoc, (hs a x).2.1, Matrix.mul_one]

theorem LocalData.current (h : LocalData w s) (hw : ∀ x, normSq (w x) = 1)
    (a : Fin 3) (x : Sites n) {K : Mat2} (hK : IsSu2Alg K) :
    jrCurrent K 0 s.1.1 s.1.2.2 a x =
      axis (w x) K * jrCurrent (blochHiggs (w x)) 0 s.1.1 s.1.2.2 a x := by
  apply projected_current (hw x) hK
  have hh := mirror_current hw K 0 s.1.1 s.1.2.2 a x
  rw [neg_zero] at hh
  change jrCurrent _ 0 (localSigma hw s).1.1 (localSigma hw s).1.2.2 a x = _ at hh
  rwa [(localSigma_fixed_iff hw s).mpr h] at hh

theorem LocalData.density (h : LocalData w s) (hw : ∀ x, normSq (w x) = 1)
    (x : Sites n) {K : Mat2} (hK : IsSu2Alg K) :
    colourDensity K (s.1.2.2 x) =
      axis (w x) K * colourDensity (blochHiggs (w x)) (s.1.2.2 x) := by
  let p := (unmix (w x) (s.1.2.2 x)).1
  let d := (unmix (w x) (s.1.2.2 x)).2
  have he : mix (w x) p d = s.1.2.2 x := mix_unmix (hw x) _
  have hs := (reflectSpin_mix_iff (hw x) p d).mp (by rw [he, h.spin])
  have hz : diracInner p d = 0 := by simp [diracInner, hs.1, hs.2, pairInner]
  rw [← he, colour_mixed (hw x) hK, colour_axis (hw x), hz, mul_zero,
    Complex.zero_re, mul_zero, add_zero]

theorem fix_iff (hu : normSq u = 1) (s : Phase n) :
    Fix hu s ↔ LocalData (fun _ => u) s :=
  localSigma_fixed_iff (w := fun _ => u) (fun _ => hu) s

theorem Fix.data (h : Fix hu s) : LocalData (fun _ => u) s := (fix_iff hu s).mp h

theorem Fix.stabilizes (h : Fix hu s) (hs : Physical s) (a : Fin 3) (x : Sites n) :
    s.1.1 a x * blochHiggs u * (s.1.1 a x)ᴴ = blochHiggs u :=
  h.data.parallel hs a x

theorem Fix.embed (h : Fix hu s) (hs : Physical s) {q : ℝ} (hq : q ≠ 0) :
    ∃ A, SeedCore.L5_HopfEmbedding.embed u q A = s.1.1 :=
  embed_surjective hu hq s.1.1 fun a x => ⟨hs a x, h.stabilizes hs a x⟩

theorem Fix.electric (h : Fix hu s) :
    unpack s.2.1 = axisLinks u (axisField u (unpack s.2.1)) :=
  funext fun a => funext (h.data.electric a)

theorem Fix.higgs (h : Fix hu s) :
    asMatrices s.1.2.1 = axisSite u (fun x => axis u (s.1.2.1 x).val) :=
  funext h.data.higgs

theorem Fix.momentum (h : Fix hu s) :
    asMatrices s.2.2 = axisSite u (fun x => axis u (s.2.2 x).val) :=
  funext h.data.momentum

theorem Fix.spin (h : Fix hu s) : ∃ P D, s.1.2.2 = join u P D ∧ Separated P D :=
  (reflectSpin_iff hu _).mp h.data.spin

theorem Fix.current (h : Fix hu s) : currentAligned u 0 s.1.1 s.1.2.2 :=
  fun a x _ hK => h.data.current (fun _ => hu) a x hK

theorem Fix.density (h : Fix hu s) : densityAligned u s.1.2.2 :=
  fun x _ hK => h.data.density (fun _ => hu) x hK

end SeedCore.V5.AxisF
