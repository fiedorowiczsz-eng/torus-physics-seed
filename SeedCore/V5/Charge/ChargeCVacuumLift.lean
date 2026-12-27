import SeedCore.V5.Charge.ChargeCMinimum
import SeedCore.V5.Charge.ChargeCBranchBound

/-!
# Dokładna krotność dla podniesień różniczkowalnych w próżni

Podniesienie pary P,D może być nieliniowe, różne w różnych węzłach.
Wymagamy różniczkowalności rzeczywistej tylko w zerze, osobno na obu
osiach. Nie zakładamy jej dla całej pary. Oba więzy przenosimy
wyłącznie z danych spełniających prawo Gaussa Diraca–Wilsona.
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
open SeedCore.L5_DiracMaxwellTwoSpecies

abbrev LiftMap (ι : Type) := DiracSpinor → DiracSpinor → ι → IsoSpinor

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

structure VacuumLift (d : Model ι) (q : ℝ) (U : Links n) (Φ : Scalar n) (A : LinkArray n)
    (F : Sites n → LiftMap ι) : Prop where
  vacuum : ∀ x, F x 0 0 = 0
  minus : ∀ x, DifferentiableAt ℝ (fun p => F x p 0) 0
  plus : ∀ x, DifferentiableAt ℝ (F x 0) 0
  equivariant : ∀ x t p v i, F x (phase (-q) t • p) (phase q t • v) i =
    phase (d.Q i) t • F x p v i
  law : ∀ (P D : DiracField n) (E : LinkArray n), twoSpeciesGauss q D P E = 0 →
    Law d (((U,Φ),A,fun i x => F x (P x) (D x) i),0,E)

variable {d : Model ι} {q : ℝ} {U : Links n} {Φ : Scalar n} {A : LinkArray n}
variable {F : Sites n → LiftMap ι} {L R : Sites n → Branch ι}

theorem GaussLift.vacuum_lift (h : GaussLift d q U Φ A L R) :
    VacuumLift d q U Φ A (fun x p v => L x p + R x v) := by
  refine ⟨fun x => by simp,?_,?_,?_,h.law⟩
  · intro x
    simp only [map_zero,add_zero]
    exact ((L x).restrictScalars ℝ).toContinuousLinearMap.differentiableAt
  · intro x
    simp only [map_zero,zero_add]
    exact ((R x).restrictScalars ℝ).toContinuousLinearMap.differentiableAt
  · intro x t p v i
    rw [Pi.add_apply,Pi.add_apply,h.minus x t p i,h.plus x t v i,smul_add]

/-- Drugie miejsce na torusie pozwala wymienić p i v, aby
doprowadzić do ścisłej neutralności całkowitej. -/
def packet (x y : Sites n) (p v : DiracSpinor) : DiracField n :=
  fun z => if z = x then p else if z = y then v else 0

omit [∀ a, NeZero (n a)] in
theorem packet_number {x y : Sites n} (hxy : x ≠ y) (p v : DiracSpinor) :
    (∑ z, diracDensity (packet x y p v z)) = diracDensity p + diracDensity v := by
  have he (z : Sites n) : diracDensity (packet x y p v z) =
      (if z = x then diracDensity p else 0) + (if z = y then diracDensity v else 0) := by
    by_cases hz : z = x
    · subst z
      simp [packet,hxy]
    · by_cases hy : z = y
      · subst z
        simp [packet,hxy.symm]
      · simp [packet,hz,hy,diracDensity,normSq]
  simp [he,Finset.sum_add_distrib]

/-- Wnioski dla wszystkich amplitud lokalnych, również o różnych normach. -/
theorem VacuumLift.local_equations (h : VacuumLift d q U Φ A F)
    {x y : Sites n} (hxy : x ≠ y) (p v : DiracSpinor) :
    (∑ i, (charge (F x p v i)).val) = 0 ∧
    d.weight * ∑ i, d.Q i * jrDensity (F x p v i) = q * (diracDensity v - diracDensity p) := by
  let P := packet x y p v
  let D := packet x y v p
  have hp : P x = p := by simp [P,packet]
  have hv : D x = v := by simp [D,packet]
  obtain ⟨E,⟨he,_⟩,_⟩ := twoSpecies_neutral_gauss_solvable q D P
    (by rw [show D = packet x y v p from rfl,show P = packet x y p v from rfl,
      packet_number hxy,packet_number hxy,add_comm])
  obtain ⟨hc,hr⟩ := h.law P D E he
  constructor
  · have hs : d.weight • (∑ i, (charge (F x p v i)).val) = (0 : Mat2) := by
      simpa [gaussSU,covDivE,bracket,hp,hv] using hc x
    exact (smul_right_inj d.positive.ne').mp (hs.trans (smul_zero d.weight).symm)
  · have h₁ : divergence E x = q * (diracDensity (D x) - diracDensity (P x)) :=
      sub_eq_zero.mp (congrFun he x)
    have h₂ : divergence E x = d.weight * ∑ i, d.Q i * jrDensity (F x (P x) (D x) i) :=
      sub_eq_zero.mp (hr x)
    rw [hp,hv] at h₁ h₂
    exact h₂.symm.trans h₁

theorem VacuumLift.multiplicities (h : VacuumLift d q U Φ A F) (hq : q ≠ 0)
    {x y : Sites n} (hxy : x ≠ y) :
    (∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q) ∧ (∃ i j, i ≠ j ∧ d.Q i = q ∧ d.Q j = q) := by
  have hz : diracDensity 0 = 0 := (spin_zero_iff _).mpr rfl
  constructor
  · apply differentiable_multiplicity (d := d) (F := fun p => F x p 0)
      (neg_ne_zero.mpr hq) (h.vacuum x) (h.minus x)
    · intro t p i
      simpa only [smul_zero] using h.equivariant x t p 0 i
    · exact fun p => (h.local_equations hxy p 0).1
    · intro p
      rw [(h.local_equations hxy p 0).2,hz,zero_sub,mul_neg,neg_mul]
  · apply differentiable_multiplicity (d := d) (F := F x 0) hq (h.vacuum x) (h.plus x)
    · intro t p i
      simpa only [smul_zero] using h.equivariant x t 0 p i
    · exact fun p => (h.local_equations hxy 0 p).1
    · intro p
      rw [(h.local_equations hxy 0 p).2,hz,sub_zero]

theorem VacuumLift.four_le (h : VacuumLift d q U Φ A F) (hq : q ≠ 0)
    {x y : Sites n} (hxy : x ≠ y) : 4 ≤ Fintype.card ι :=
  four_indices (d := d) hq (h.multiplicities hq hxy).1 (h.multiplicities hq hxy).2

/-- Kryterium w tej szerszej klasie jest takie samo jak w klasie
zespolono-liniowej. Dla wystarczalności wystarczy konstrukcja liniowa. -/
theorem vacuum_lift_iff (d : Model ι) (hq : q ≠ 0) {x y : Sites n} (hxy : x ≠ y)
    (U : Links n) (Φ : Scalar n) (A : LinkArray n) :
    (∃ F : Sites n → LiftMap ι, VacuumLift d q U Φ A F) ↔
      (∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q) ∧ (∃ k l, k ≠ l ∧ d.Q k = q ∧ d.Q l = q) := by
  constructor
  · rintro ⟨F,h⟩
    exact h.multiplicities hq hxy
  · intro hm
    obtain ⟨L,R,h⟩ := (gauss_lift_iff d hq hxy U Φ A).mpr hm
    exact ⟨_,h.vacuum_lift⟩

end SeedCore.V5.ChargeC
