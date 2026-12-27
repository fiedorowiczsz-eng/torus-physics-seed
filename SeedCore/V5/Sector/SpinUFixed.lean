import SeedCore.V5.Sector.SpinUAction
import SeedCore.V5.Unification.UniFlavour

/-!
# Dokładny zbiór punktów stałych

Łącza komutują z σ₃. W SU(2) są to dokładnie rotacje Hopfa.
Pędy elektryczne, Higgs i jego pęd leżą na tej samej rzeczywistej osi.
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

open SeedCore.V5.B1Restrict (axis inFrame_diagonal)

/-- Współrzędna na osi H bieguna, o długości jednostkowej. -/
def coord (K : Color) : ℝ := trPair K.val Z

def Along (K : Color) : Prop := ∃ c : ℝ, K = c • fromSeed pole

theorem coord_pole : coord (fromSeed pole) = 1 :=
  SeedCore.V5.B1Restrict.axis_self pole_unit

theorem coord_smul (c : ℝ) (K : Color) : coord (c • K) = c * coord K := by
  rw [coord, Submodule.coe_smul, trPair_smul_left]
  rfl

theorem coord_zero : coord 0 = 0 := by simp [coord, trPair]

theorem Along.reconstruct {K : Color} (h : Along K) : K = coord K • fromSeed pole := by
  obtain ⟨c,rfl⟩ := h
  rw [coord_smul, coord_pole, mul_one]

theorem reflect_iff (M : Mat2) : reflect M = M ↔ M * Z = Z * M := by
  constructor
  · intro h
    have e := congrArg (fun A => A * Z) h
    simp only [reflect, Matrix.mul_assoc, Z_unitary.1, Matrix.mul_one] at e
    exact e.symm
  · intro h
    rw [reflect, ← h, Matrix.mul_assoc, Z_unitary.2, Matrix.mul_one]

theorem reflect_pole : reflectC (fromSeed pole) = fromSeed pole :=
  Subtype.ext ((reflect_iff Z).mpr rfl)

/-- Projektor po uśrednieniu nad inwolucją. -/
theorem reflect_sum {K : Mat2} (hK : IsSu2Alg K) :
    K + reflect K = ((2 * axis pole K : ℝ) : ℂ) • Z := by
  obtain ⟨h₀,h₁⟩ := inFrame_diagonal pole_unit hK
  simp only [inFrame, frame_pole, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one] at h₀ h₁
  rw [reflect, Z_herm, Z_matrix]
  ext i j : 2
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [diag₂, h₀, h₁] <;> ring

theorem reflectC_iff (K : Color) : reflectC K = K ↔ Along K := by
  constructor
  · intro h
    refine ⟨coord K, Subtype.ext ?_⟩
    have he := reflect_sum (K := K.val) K.property
    rw [← reflectC_val, h] at he
    apply smul_right_injective Mat2 (by norm_num : (2 : ℝ) ≠ 0)
    change (2 : ℝ) • K.val = (2 : ℝ) • (coord K • fromSeed pole).val
    rw [two_smul, he, Submodule.coe_smul, smul_smul]
    exact Complex.coe_smul (2 * coord K) Z
  · rintro ⟨c,rfl⟩
    rw [map_smul, reflect_pole]

theorem neg_pair_zero {p : SeedPair} (h : -p = p) : p = 0 := by
  apply smul_right_injective SeedPair (by norm_num : (2 : ℝ) ≠ 0)
  change (2 : ℝ) • p = (2 : ℝ) • (0 : SeedPair)
  rw [two_smul, smul_zero]
  exact neg_eq_iff_add_eq_zero.mp h

/-- Nie wybieramy jednego koloru. Dopuszczone są dwa niezerowe
składniki pod warunkiem przeciwnych chiralności. -/
def Split (X : IsoSpinor) : Prop := (X 0).2 = 0 ∧ (X 1).1 = 0

theorem twist_iff (X : IsoSpinor) : twist X = X ↔ Split X := by
  constructor
  · intro h
    have hl := congrFun h 0
    have hr := congrFun h 1
    rw [twist_zero] at hl
    rw [twist_one] at hr
    exact ⟨neg_pair_zero (congrArg Prod.snd hl), neg_pair_zero (congrArg Prod.fst hr)⟩
  · intro h
    funext j
    fin_cases j
    · change twist X 0 = X 0
      rw [twist_zero]
      exact Prod.ext rfl (by simp [chir, h.1])
    · change twist X 1 = X 1
      rw [twist_one]
      exact Prod.ext (by simp [chir, h.2]) (by simp [chir])

theorem Split.orthogonal {X : IsoSpinor} (h : Split X) : diracInner (X 0) (X 1) = 0 := by
  simp [diracInner, h.1, h.2, pairInner]

variable {ι : Type} {n : Fin 3 → ℕ}

/-- Kryterium punktowe. Obie zmienne elektromagnetyczne pozostają dowolne. -/
structure Sector (s : World n ι) : Prop where
  links : ∀ a x, s.1.1.1 a x * Z = Z * s.1.1.1 a x
  electric : ∀ a x, Along (s.2.1.1 a x)
  higgs : ∀ x, Along (s.1.1.2 x)
  momentum : ∀ x, Along (s.2.1.2 x)
  spin : ∀ i x, Split (s.1.2.2 i x)

variable {s : World n ι}

theorem Sector.links_hopf (hs : Sector s) (hv : valid s) (a : Fin 3) (x : Sites n) :
    ∃ θ : ℝ, s.1.1.1 a x = hopfRot θ pole := by
  apply (stabilizer_iff pole_unit _).mp
  refine ⟨hv a x,?_⟩
  change _ * Z * _ = Z
  rw [hs.links, Matrix.mul_assoc, (hv a x).2.1, Matrix.mul_one]

theorem Sector.spin_fixed (hs : Sector s) (i : ι) :
    reflSpin (s.1.2.2 i) = s.1.2.2 i :=
  funext fun x => (twist_iff _).mpr (hs.spin i x)

theorem Sector.links_fixed (hs : Sector s) : reflLinks s.1.1.1 = s.1.1.1 :=
  funext fun a => funext fun x => (reflect_iff _).mpr (hs.links a x)

theorem Sector.effective_links_fixed (hs : Sector s) (d : Model ι) (i : ι) :
    reflLinks (linksAt d s.1 i) = linksAt d s.1 i := by
  funext a x
  simp only [reflLinks, linksAt, parallelLink, reflect_smul,
    (reflect_iff _).mpr (hs.links a x)]

theorem Sector.radial (hs : Sector s) :
    s.1.1.2 = radialField (fun x => coord (s.1.1.2 x)) ∧
    s.2.1.2 = radialField (fun x => coord (s.2.1.2 x)) :=
  ⟨funext fun x => (hs.higgs x).reconstruct, funext fun x => (hs.momentum x).reconstruct⟩

variable [Fintype ι]

theorem fixed_iff (s : World n ι) : sigma s = s ↔ Sector s := by
  constructor
  · intro h
    exact ⟨fun a x => (reflect_iff _).mp (congrArg (fun w : World n ι => w.1.1.1 a x) h),
      fun a x => (reflectC_iff _).mp (congrArg (fun w : World n ι => w.2.1.1 a x) h),
      fun x => (reflectC_iff _).mp (congrArg (fun w : World n ι => w.1.1.2 x) h),
      fun x => (reflectC_iff _).mp (congrArg (fun w : World n ι => w.2.1.2 x) h),
      fun i x => (twist_iff _).mp (congrArg (fun w : World n ι => w.1.2.2 i x) h)⟩
  · intro hs
    refine Prod.ext (Prod.ext (Prod.ext hs.links_fixed ?_) (Prod.ext rfl ?_))
      (Prod.ext (Prod.ext ?_ ?_) rfl)
    · exact funext fun x => (reflectC_iff _).mpr (hs.higgs x)
    · exact funext hs.spin_fixed
    · exact funext fun a => funext fun x => (reflectC_iff _).mpr (hs.electric a x)
    · exact funext fun x => (reflectC_iff _).mpr (hs.momentum x)

/-- Test danych z U=1, E=0 i już radialnymi polami skalarnymi
nie wymaga obliczania prądów, pochodnych ani sił. -/
theorem fixed_identity_iff (A E : LinkArray n) (φ πh : Sites n → ℝ)
    (X : ι → DoubletField n) :
    let w : World n ι := (((fun _ _ => 1, radialField φ), A, X), (0, radialField πh), E)
    sigma w = w ↔ ∀ i x, Split (X i x) := by
  dsimp only
  rw [fixed_iff]
  refine ⟨fun hs => hs.spin, fun h => ⟨?_,?_,?_,?_,h⟩⟩
  · intro a x
    exact (Matrix.one_mul _).trans (Matrix.mul_one _).symm
  · intro a x
    exact ⟨0, (zero_smul _ _).symm⟩
  · intro x
    exact ⟨φ x, rfl⟩
  · intro x
    exact ⟨πh x, rfl⟩

end SeedCore.V5.SpinU
