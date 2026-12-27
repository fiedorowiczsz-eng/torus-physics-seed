import SeedCore.V5.Unification.GaugeUFrame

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
Działanie w cechowaniu czasowym. Parametry g i h mogą być różne
w każdym węźle. Nie zależą od czasu. Pęd pola abelowego jest stały
pod działaniem, a jego potencjał przesuwa się o rzeczywisty gradient.
-/

variable {ι : Type} {n : Fin 3 → ℕ}

theorem adj_gComp (g k : Gauge n) (x : Sites n) (K : Color) :
    adj (g.unitary x) (adj (k.unitary x) K) = adj ((gComp g k).unitary x) K := by
  apply Subtype.ext
  simp only [adj, gComp, conjTranspose_mul, Matrix.mul_assoc]

theorem adj_unit (x : Sites n) (K : Color) : adj (gUnit.unitary x) K = K := by
  apply Subtype.ext
  simp only [adj, gUnit, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem gaugeMom_gComp (g k : Gauge n) (p : Mom n) :
    gaugeMom g (gaugeMom k p) = gaugeMom (gComp g k) p := by
  apply Prod.ext
  · funext a x
    exact adj_gComp g k x _
  · funext x
    exact adj_gComp g k x _

theorem gaugeMom_unit (p : Mom n) : gaugeMom gUnit p = p := by
  apply Prod.ext
  · funext a x
    exact adj_unit x _
  · funext x
    exact adj_unit x _

variable [∀ a, NeZero (n a)]

def transformConfig (d : Model ι) (g : Gauge n) (h : Sites n → ℝ)
    (w : Config n ι) : Config n ι :=
  ((nonAbelianGaugeTransform g.val w.1.1, fun x => adj (g.unitary x) (w.1.2 x)),
    gaugeLinks h w.2.1, fun i x => isoActSpinor (matterFrame (d.Q i) g h x) (w.2.2 i x))

def transform (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) (s : World n ι) : World n ι :=
  (transformConfig d g h s.1, gaugeMom g s.2.1, s.2.2)

theorem linksAt_covariant (d : Model ι) (g : Gauge n) (h : Sites n → ℝ)
    (w : Config n ι) (i : ι) :
    linksAt d (transformConfig d g h w) i =
      nonAbelianGaugeTransform (matterFrame (d.Q i) g h) (linksAt d w i) :=
  parallelLink_covariant _ _ _ _ _

theorem transformConfig_unit (d : Model ι) (w : Config n ι) :
    transformConfig d gUnit 0 w = w := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · funext a x
    simp only [transformConfig, nonAbelianGaugeTransform, gUnit, conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
  · funext x
    exact adj_unit x _
  · funext a x
    simp [transformConfig, gaugeLinks]
  · funext i x
    simp only [transformConfig, matterFrame_zero, gUnit, actSpinor_one]

theorem transform_unit (d : Model ι) (s : World n ι) : transform d gUnit 0 s = s :=
  Prod.ext (transformConfig_unit d s.1) (Prod.ext (gaugeMom_unit s.2.1) rfl)

theorem transformConfig_comp (d : Model ι) (g k : Gauge n) (h l : Sites n → ℝ)
    (w : Config n ι) :
    transformConfig d g h (transformConfig d k l w) =
      transformConfig d (gComp g k) (h + l) w := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · funext a x
    simp only [transformConfig, nonAbelianGaugeTransform, gComp, conjTranspose_mul, Matrix.mul_assoc]
  · funext x
    exact adj_gComp g k x _
  · funext a x
    simp only [transformConfig, gaugeLinks, Pi.add_apply]
    abel
  · funext i x
    simp only [transformConfig, matterFrame_comp, actSpinor_mul]

theorem transform_comp (d : Model ι) (g k : Gauge n) (h l : Sites n → ℝ)
    (s : World n ι) :
    transform d g h (transform d k l s) = transform d (gComp g k) (h + l) s :=
  Prod.ext (transformConfig_comp d g k h l s.1) (Prod.ext (gaugeMom_gComp g k s.2.1) rfl)

theorem transform_inverse (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) (s : World n ι) :
    transform d g.dagger (-h) (transform d g h s) = s := by
  rw [transform_comp, dagger_gComp, neg_add_cancel, transform_unit]

theorem transform_inverse_right (d : Model ι) (g : Gauge n) (h : Sites n → ℝ)
    (s : World n ι) : transform d g h (transform d g.dagger (-h) s) = s := by
  rw [transform_comp, gComp_dagger, add_neg_cancel, transform_unit]

def transformEquiv (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) :
    World n ι ≃ World n ι where
  toFun := transform d g h
  invFun := transform d g.dagger (-h)
  left_inv := transform_inverse d g h
  right_inv := transform_inverse_right d g h

theorem transform_split (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) (s : World n ι) :
    transform d g 0 (transform d gUnit h s) = transform d g h s := by
  rw [transform_comp, gComp_unit, zero_add]

theorem transform_commute (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) :
    Function.Commute (transform d g 0) (transform d gUnit h) := by
  intro s
  rw [transform_split, transform_comp, unit_gComp, add_zero]

theorem valid_transform (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) {s : World n ι}
    (hs : valid s) : valid (transform d g h s) := fun a x =>
  su2_mul (su2_mul (g.property x) (hs a x)) (su2_dagger (g.property (after a x)))

theorem valid_iff (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) (s : World n ι) :
    valid (transform d g h s) ↔ valid s := by
  refine ⟨fun hs => ?_, valid_transform d g h⟩
  have he := valid_transform d g.dagger (-h) hs
  rwa [transform_inverse] at he

/-- Rzeczywista wartość strumienia, także poza dowolnym przedziałem głównym. -/
theorem flux_invariant (d : Model ι) (g : Gauge n) (h : Sites n → ℝ)
    (s : World n ι) (a b : Fin 3) (x : Sites n) :
    SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux (transform d g h s).1.2.1 a b x =
      SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux s.1.2.1 a b x :=
  flux_gauge_invariant h s.1.2.1 a b x

end SeedCore.V5.GaugeU
