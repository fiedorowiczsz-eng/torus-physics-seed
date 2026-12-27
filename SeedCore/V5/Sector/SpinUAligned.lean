import SeedCore.V5.Sector.SpinUFixed
import SeedCore.V5.Sector.SpinUMotion
import SeedCore.V5.YangMills.B1RestrictForces
import SeedCore.V5.YangMills.B1RestrictGauss
import SeedCore.V5.YangMills.B1RestrictHiggs

/-!
# Zanikanie poprzecznych składowych ładunku i prądu

Projektor na oś działa na generatorze testowym. Pozwala to użyć dokładnie
definicji 36A także dla łączy z rzeczywistym potencjałem elektromagnetycznym.
-/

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
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.Product
namespace SeedCore.V5.SpinU

open SeedCore.V5.B1Restrict (axis colourDensity currentAligned densityAligned scalarBalanced)

/-- Ładunek lokalny jednego smaku leży na osi, przed sumowaniem. -/
theorem Split.charge_along {X : IsoSpinor} (h : Split X) : Along (charge X) := by
  apply (reflectC_iff _).mp
  rw [← twist_charge, (twist_iff _).mpr h]

theorem Split.colour {X : IsoSpinor} (h : Split X) {K : Mat2} (hK : IsSu2Alg K) :
    colourDensity K X = axis pole K * colourDensity Z X := by
  have hc : trPair (charge X).val K = -colourDensity K X := charge_pair X ⟨K,hK⟩
  have hz : coord (charge X) = -colourDensity Z X := charge_pair X (fromSeed pole)
  have he : trPair K Z = axis pole K := rfl
  rw [h.charge_along.reconstruct, Submodule.coe_smul, trPair_smul_left, hz] at hc
  change -colourDensity Z X * trPair Z K = _ at hc
  rw [trPair_comm, he] at hc
  linarith

/-- Źródło Yukawy może pozostać poprzeczne. W punkcie stałym zeruje
się jego rzut na σ₃ w obu trybach. -/
theorem Split.radial_source {X : IsoSpinor} (h : Split X) (b : Mode) (y : ℝ) :
    sourceY b y X (fromSeed pole) = 0 := by
  have he := twist_sourceY b y X (fromSeed pole)
  rw [(twist_iff _).mpr h, reflect_pole] at he
  linarith

variable {ι : Type} {n : Fin 3 → ℕ} {s : World n ι}

theorem Sector.density (h : Sector s) (i : ι) :
    densityAligned pole (s.1.2.2 i) :=
  fun x _ hK => (h.spin i x).colour hK

variable [∀ a, NeZero (n a)]

/-- Macierz U może zawierać dowolną fazę zespoloną wspólną dla obu
kolorów. Nie zakładamy jednostkowego wyznacznika. -/
theorem current_aligned {U : Links n} {X : DoubletField n}
    (hu : reflLinks U = U) (hx : reflSpin X = X) :
    currentAligned pole 0 U X := by
  intro a x K hK
  have he := refl_current K 0 U X
  rw [neg_zero, hu, hx] at he
  have h₁ := congrFun (congrFun (jrCurrent_linear K (reflect K) 1 1 0 U X) a) x
  have h₂ := congrFun (congrFun (jrCurrent_linear Z K (2 * axis pole K) 0 0 U X) a) x
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h₁ h₂
  rw [reflect_sum hK, h₂, he] at h₁
  change _ = axis pole K * jrCurrent Z 0 U X a x
  linarith

theorem Sector.current (h : Sector s) (d : Model ι) (hr : d.c.r = 0) (i : ι) :
    currentAligned pole d.c.r (linksAt d s.1 i) (s.1.2.2 i) := by
  rw [hr]
  exact current_aligned (h.effective_links_fixed d i) (h.spin_fixed i)

theorem Sector.current_bare (h : Sector s) (i : ι) :
    currentAligned pole 0 s.1.1.1 (s.1.2.2 i) :=
  current_aligned h.links_fixed (h.spin_fixed i)

/-- Bilans 36A dla pojedynczej linii smakowej z zerowym sprzężeniem.
W modelu wspólnym zeruje się też suma ważona obu źródeł. -/
theorem scalar_balanced {d : Model ι} (hy : d.c.gY = 0)
    (hv : d.c.lam = 0 ∨ d.c.v ^ 2 = 1) (X : DoubletField n) (i : ι) :
    scalarBalanced pole d.c.lam d.c.v (d.y i) X := by
  rw [Model.y, hy, zero_mul, SeedCore.V5.B1Restrict.scalarBalanced_zero pole_unit]
  exact hv

/-- Rzeczywiste, niezredukowane warunki dla wszystkich smaków. -/
def Aligned (d : Model ι) (s : World n ι) : Prop :=
  ∀ i, currentAligned pole d.c.r (linksAt d s.1 i) (s.1.2.2 i) ∧
    densityAligned pole (s.1.2.2 i) ∧
    ∀ x, diracInner (s.1.2.2 i x 0) (s.1.2.2 i x 1) = 0

theorem Sector.aligned {d : Model ι} (hs : Sector s) (hr : d.c.r = 0) : Aligned d s :=
  fun i => ⟨hs.current d hr i, hs.density i, fun x => (hs.spin i x).orthogonal⟩

variable [Fintype ι] {d : Model ι} {z : ℝ → World n ι}

theorem aligned_by_unique (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    (hz : Motion d z) (hu : ∃! y : ℝ → World n ι, y 0 = z 0 ∧ Motion d y)
    (hs : Sector (z 0)) (t : ℝ) : Sector (z t) ∧ Aligned d (z t) := by
  have h := (fixed_iff _).mp (propagate_by_unique hm hr hy hz hu ((fixed_iff _).mpr hs) t)
  exact ⟨h,h.aligned hr⟩

theorem aligned_by_initial (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    (hz : Motion d z)
    (hs : Sector (z 0)) (t : ℝ) : Sector (z t) ∧ Aligned d (z t) := by
  have h := (fixed_iff _).mp (propagate hm hr hy hz ((fixed_iff _).mpr hs) t)
  exact ⟨h,h.aligned hr⟩

end SeedCore.V5.SpinU
