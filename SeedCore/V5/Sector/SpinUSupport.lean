import SeedCore.V5.Sector.SpinUObstruction
import SeedCore.V5.Unification.UniSpinVariation

/-!
# Kiedy konkretny ruch pozostaje w Fix przy niezerowej Yukawie?

Przy zerowych m i r oraz początkowym Higgsie na biegunie warunkiem
koniecznym i wystarczającym jest brak obsady wszystkich smaków sprzężonych
z Higgsem. Dla smaków o zerowej orientacji nie ma takiego ograniczenia.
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

variable {ι : Type} {n : Fin 3 → ℕ} {d : Model ι}

/-- Warunek dotyczy obsady poszczególnych smaków, a nie sumy źródeł. -/
def Inactive (d : Model ι) (w : Config n ι) : Prop :=
  ∀ i, d.y i ≠ 0 → w.2.2 i = 0

def withoutY (d : Model ι) : Model ι := { d with c := { d.c with gY := 0 } }

theorem onsiteY_empty (b : Mode) (y : ℝ) (K : Color) : onsiteY b y K 0 = 0 := by
  have he : onSpin (massOp b) 0 = 0 := map_zero (spinMap (massOp_linear b))
  have hz : isoActSpinor K.val 0 = 0 := map_zero (isoTensor K.val)
  rw [onsiteY, he, hz, smul_zero]

variable [∀ a, NeZero (n a)] {w : Config n ι}

theorem Inactive.spin (h : Inactive d w) (i : ι) :
    spinH d w i = spinH (withoutY d) w i := by
  have he (x : Sites n) : onsiteY d.mode (d.y i) (w.1.2 x) (w.2.2 i x) = 0 := by
    by_cases hi : d.y i = 0
    · rw [hi, onsiteY, Complex.ofReal_zero, zero_smul]
    · rw [h i hi, Pi.zero_apply, onsiteY_empty]
  have hy : (withoutY d).y i = 0 := zero_mul _
  funext x
  rw [spinH, spinH, hy, op, op, Pi.add_apply, Pi.add_apply, he, onsiteY,
    Complex.ofReal_zero, zero_smul]
  rfl

variable [Fintype ι]

theorem Inactive.potential (h : Inactive d w) : vEnergy d w = vEnergy (withoutY d) w := by
  simp only [vEnergy, matterTerm, h.spin]
  rfl

/-- Każda wariacja bozonowa zostawia spinory bez zmian. Równość wartości
na całej takiej prostej daje równość sił we wszystkich kierunkach. -/
theorem Inactive.force (h : Inactive d w) : forceU d w = forceU (withoutY d) w := by
  apply metric_ext
  intro p
  let f := fun t : ℝ => w + t • push w p
  have hf : HasDerivAt f (push w p) 0 := by
    refine (((hasDerivAt_id' (0 : ℝ)).smul_const (push w p)).const_add w).congr_deriv ?_
    exact one_smul ℝ _
  have h0 : f 0 = w := by simp [f]
  have hi (t : ℝ) : Inactive d (f t) := by
    intro i he
    simp [f, push_apply, h i he]
  have hv : vEnergy d ∘ f = vEnergy (withoutY d) ∘ f := funext fun t => (hi t).potential
  have hl := (vEnergy_deriv d (f 0)).comp_hasDerivAt 0 hf
  have hr := (vEnergy_deriv (withoutY d) (f 0)).comp_hasDerivAt 0 hf
  rw [hv] at hl
  have hh := hl.unique hr
  rw [h0] at hh
  rw [forceU_pair, forceU_pair]
  exact congrArg Neg.neg hh

theorem Inactive.speed_eq {s : World n ι} (h : Inactive d s.1) :
    speed d s = speed (withoutY d) s := by
  simp only [speed, h.force, h.spin]
  rfl

variable {z : ℝ → World n ι}

/-- Z zachowania liczby w każdym smaku pusta składowa pozostaje pusta. -/
theorem Inactive.propagate (h : Inactive d (z 0).1) (hz : Motion d z) (t : ℝ) :
    Inactive d (z t).1 := by
  intro i hi
  have he := number_bound ((z t).1.2.2 i)
  rw [each_number d hz t 0 i, h i hi] at he
  have h0 : number (0 : DoubletField n) = 0 := by
    simp [number, jrDensity, diracDensity, normSq]
  rw [h0, Real.sqrt_zero] at he
  exact norm_le_zero_iff.mp he

theorem Inactive.motion (h : Inactive d (z 0).1) (hz : Motion d z) :
    Motion (withoutY d) z := by
  intro t
  rw [← (h.propagate hz t).speed_eq]
  exact hz t

/-- Ostry warunek propagacji dla konkretnego rozwiązania. Nie zakładamy
poprawności łączy, równowagi Higgsa ani więzów Gaussa. -/
theorem sector_persists_iff (hm : d.c.m = 0) (hr : d.c.r = 0) (hz : Motion d z)
    (hs : Sector (z 0)) (hφ : (z 0).1.1.2 = fun _ => fromSeed pole) :
    (∀ t, Sector (z t)) ↔ Inactive d (z 0).1 := by
  constructor
  · intro h i hi
    funext x
    by_contra hx
    obtain ⟨t,_,_,ht⟩ := sector_escape hm hr hz hs hi (congrFun hφ x) hx zero_lt_one
    exact ht (h t)
  · intro hi t
    exact (fixed_iff _).mp (propagate (d := withoutY d) hm hr rfl (hi.motion hz)
      ((fixed_iff _).mpr hs) t)

/-- Dla duo przy niezerowym gY cała materia musi być pusta, jeżeli
trajektoria o początkowym Higgsie na biegunie ma pozostać w tym Fix. -/
theorem duo_persists_iff {c : Couplings} {b : Mode} {q : ℝ}
    {u : ℝ → World n (Fin 2)} (hm : c.m = 0) (hr : c.r = 0) (hy : c.gY ≠ 0)
    (hu : Motion (duo c b q) u) (hs : Sector (u 0))
    (hφ : (u 0).1.1.2 = fun _ => fromSeed pole) :
    (∀ t, Sector (u t)) ↔ (u 0).1.2.2 = 0 := by
  rw [sector_persists_iff (d := duo c b q) hm hr hu hs hφ]
  exact ⟨fun h => funext fun i => h i (by simpa only [Model.y, duo, mul_one] using hy),
    fun he i _ => congrFun he i⟩

end SeedCore.V5.SpinU
