import SeedCore.V5.LiePotential.BchAAxial

/-!
# Ścisłe działanie zwartego U(1) na danych osiowych

Zachowujemy dokładne pary (rzut łączy, rzeczywisty strumień) pochodzące
od potencjałów. Działanie na takich parach jest jednoznaczne i ciągłe,
także dla strumieni poza zakresem głównego logarytmu. Definicja nie
wymaga odzyskiwania niewidocznych okresów potencjału z samej pary.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

open SeedCore.L4_DiracWilsonConservation
open SeedCore.V5.B1Restrict (Faces faceSum)
variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

theorem circle_at (hu : normSq u = 1) (z : Circle) :
    IsSU2Mat (embedCircle hu z) ∧
      embedCircle hu z * blochHiggs u * (embedCircle hu z)ᴴ = blochHiggs u := by
  change embedCircle hu z ∈ {G | IsSU2Mat G ∧ G * blochHiggs u * Gᴴ = blochHiggs u}
  rw [← embedCircle_range hu]
  exact Set.mem_range_self _

def circleGauge (hu : normSq u = 1) (g : Sites n → Circle) : Gauge n :=
  ⟨fun x => embedCircle hu (g x), fun x => (circle_at hu (g x)).1⟩

theorem circle_of_angles (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) :
    circleGauge hu (fun x => Circle.exp (-(q * h x))) = axialGauge hu q h := by
  apply Subtype.ext
  exact funext fun _ => embedCircle_exp hu _

theorem circle_range (hu : normSq u = 1) (g : Gauge n) :
    (∃ k : Sites n → Circle, circleGauge hu k = g) ↔
      ∀ x, g.val x * blochHiggs u * (g.val x)ᴴ = blochHiggs u := by
  constructor
  · rintro ⟨k,rfl⟩ x
    exact (circle_at hu (k x)).2
  · intro h
    obtain ⟨f,hf⟩ := (axial_gauge_range hu one_ne_zero g).mpr h
    exact ⟨_,(circle_of_angles hu 1 f).trans hf⟩

theorem circle_angles (hu : normSq u = 1) (hq : q ≠ 0) (g : Sites n → Circle) :
    ∃ h : Sites n → ℝ, axialGauge hu q h = circleGauge hu g := by
  apply (axial_gauge_range hu hq _).mpr
  intro x
  exact (circle_at hu (g x)).2

abbrev AxisData (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (u : SeedPair) (q : ℝ) :=
  {p : Links n × Faces n // ∃ A : LinkArray n, (project q (axialField u A), flux A) = p}

variable [∀ i, NeZero (n i)]

def recordAxis (u : SeedPair) (q : ℝ) (A : LinkArray n) : AxisData n u q :=
  ⟨(project q (axialField u A), flux A), A, rfl⟩

def turnData (hu : normSq u = 1) (hq : q ≠ 0) (g : Sites n → Circle)
    (p : AxisData n u q) : AxisData n u q :=
  ⟨(nonAbelianGaugeTransform (circleGauge hu g).val p.val.1, p.val.2), by
    obtain ⟨A,hA⟩ := p.property
    obtain ⟨h,hh⟩ := circle_angles hu hq g
    refine ⟨gaugeLinks h A, ?_⟩
    rw [← hA,← hh]
    exact Prod.ext (axial_symmetry hu q h A).1 (funext fun i => funext fun j =>
      funext fun x => flux_gauge_invariant h A i j x)⟩

theorem turnData_of_angles (hu : normSq u = 1) (hq : q ≠ 0) {g : Sites n → Circle}
    {h : Sites n → ℝ} (hh : axialGauge hu q h = circleGauge hu g) (A : LinkArray n) :
    turnData hu hq g (recordAxis u q A) = recordAxis u q (gaugeLinks h A) := by
  apply Subtype.ext
  apply Prod.ext
  · change nonAbelianGaugeTransform (circleGauge hu g).val (project q (axialField u A)) = _
    rw [← hh]
    exact (axial_symmetry hu q h A).1.symm
  · exact funext fun i => funext fun j => funext fun x => (flux_gauge_invariant h A i j x).symm

theorem turnData_one (hu : normSq u = 1) (hq : q ≠ 0) (p : AxisData n u q) :
    turnData hu hq 1 p = p := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  funext i x
  simp [turnData,circleGauge,nonAbelianGaugeTransform]

theorem transform_product (g k m : Gauge n) (he : ∀ x, m.val x = g.val x * k.val x)
    (U : Links n) :
    nonAbelianGaugeTransform m.val U =
      nonAbelianGaugeTransform g.val (nonAbelianGaugeTransform k.val U) := by
  funext i x
  simp only [nonAbelianGaugeTransform,he,conjTranspose_mul,Matrix.mul_assoc]

theorem turnData_mul (hu : normSq u = 1) (hq : q ≠ 0) (g k : Sites n → Circle)
    (p : AxisData n u q) :
    turnData hu hq (g*k) p = turnData hu hq g (turnData hu hq k p) := by
  have he (x : Sites n) : (circleGauge hu (g*k)).val x =
      (circleGauge hu g).val x * (circleGauge hu k).val x :=
    map_mul (embedCircle hu) (g x) (k x)
  exact Subtype.ext (Prod.ext (transform_product _ _ _ he p.val.1) rfl)

abbrev compactAction (hu : normSq u = 1) (hq : q ≠ 0) :
    MulAction (Sites n → Circle) (AxisData n u q) where
  smul := turnData hu hq
  one_smul := turnData_one hu hq
  mul_smul := turnData_mul hu hq

theorem turnData_continuous (hu : normSq u = 1) (hq : q ≠ 0) :
    Continuous (fun z : (Sites n → Circle) × AxisData n u q => turnData hu hq z.1 z.2) := by
  have hg (x : Sites n) : Continuous (fun z : (Sites n → Circle) × AxisData n u q =>
      (circleGauge hu z.1).val x) :=
    (embedCircle_closed hu).continuous.comp ((continuous_apply x).comp continuous_fst)
  have hp : Continuous (fun z : (Sites n → Circle) × AxisData n u q => z.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  apply Continuous.subtype_mk
  refine Continuous.prodMk ?_ hp.snd
  refine continuous_pi fun i => continuous_pi fun x => ?_
  have hU := (continuous_apply x).comp ((continuous_apply i).comp hp.fst)
  exact ((hg x).matrix_mul hU).matrix_mul (hg (after i x)).matrix_conjTranspose

def dataEnergy (p : AxisData n u q) : ℝ := faceSum (fun i j x => (p.val.2 i j x)^2) / 4

theorem dataEnergy_axis (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) :
    dataEnergy (recordAxis u q A) = energy (axialField u A) := by
  simp only [energy,curl_axis,axial_length hu,dataEnergy,recordAxis]

theorem data_invariance (hu : normSq u = 1) (hq : q ≠ 0) (g : Sites n → Circle)
    (p : AxisData n u q) :
    (turnData hu hq g p).val.2 = p.val.2 ∧ dataEnergy (turnData hu hq g p) = dataEnergy p :=
  ⟨rfl,rfl⟩

end SeedCore.V5.BchA
