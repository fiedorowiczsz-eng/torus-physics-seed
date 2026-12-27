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
Oba więzy w każdym węźle, również poza poziomem zerowym.
Na wejściu do węzła pojawia się sprzężenie linkiem z poprzednika.
Fazy reprezentacji fermionów znikają w gęstościach obu ładunków.
-/

variable {ι : Type} {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem covDivE_covariant (g : Gauge n) (U : Links n) (p : Mom n) (x : Sites n) :
    covDivE (nonAbelianGaugeTransform g.val U) (gaugeMom g p).1 x =
      g.val x * covDivE U p.1 x * (g.val x)ᴴ := by
  unfold covDivE
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [gaugeMom_apply, adj, nonAbelianGaugeTransform, after_before,
    conjugate_dagger, conjugate_product (g.unitary _), conjugate_difference]

variable [Fintype ι]

theorem gaussSU_covariant (d : Model ι) (g : Gauge n) (h : Sites n → ℝ)
    (s : World n ι) (x : Sites n) :
    gaussSU d (transform d g h s) x = g.val x * gaussSU d s x * (g.val x)ᴴ := by
  have hc : d.weight • (∑ i, (charge ((transform d g h s).1.2.2 i x)).val) =
      g.val x * (d.weight • ∑ i, (charge (s.1.2.2 i x)).val) * (g.val x)ᴴ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    exact congrArg (fun M : Mat2 => d.weight • M) (Finset.sum_congr rfl fun i _ =>
      congrArg Subtype.val (matterFrame_charge (d.Q i) g h x (s.1.2.2 i x)))
  have he : covDivE (transform d g h s).1.1.1 (transform d g h s).2.1.1 x =
      g.val x * covDivE s.1.1.1 s.2.1.1 x * (g.val x)ᴴ :=
    covDivE_covariant g s.1.1.1 s.2.1 x
  rw [gaussSU, he, hc, gaussSU]
  simp only [transform, transformConfig, gaugeMom_apply, bracket_gauge]
  simp only [adj, conjugate_difference]

theorem gaussR_invariant (d : Model ι) (g : Gauge n) (h : Sites n → ℝ)
    (s : World n ι) (x : Sites n) :
    gaussR d (transform d g h s) x = gaussR d s x := by
  simp only [gaussR, transform, transformConfig, matterFrame_density]

theorem law_transform (d : Model ι) (g : Gauge n) (h : Sites n → ℝ)
    {s : World n ι} (hs : Law d s) : Law d (transform d g h s) := by
  constructor
  · intro x
    rw [gaussSU_covariant, hs.1 x, Matrix.mul_zero, Matrix.zero_mul]
  · intro x
    rw [gaussR_invariant, hs.2 x]

theorem law_iff (d : Model ι) (g : Gauge n) (h : Sites n → ℝ) (s : World n ι) :
    Law d (transform d g h s) ↔ Law d s := by
  refine ⟨fun hs => ?_, law_transform d g h⟩
  have he := law_transform d g.dagger (-h) hs
  rwa [transform_inverse] at he

end SeedCore.V5.GaugeU
