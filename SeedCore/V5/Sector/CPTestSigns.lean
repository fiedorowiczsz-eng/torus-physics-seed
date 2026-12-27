import SeedCore.V5.Sector.CPTestAngle
import SeedCore.V5.Sector.CPTestDensity

/-!
# Wykluczenie każdej korekty kąta w obu pojedynczych kandydatach

Dla wszystkich dozwolonych par znaków pokazujemy punkt stały o dwóch
niezerowych gałęziach i gęstościach równych w każdym węźle. Nie spełnia
on koniunkcji obu testów poprzecznych nawet przy łączach jednostkowych.
Zwykła translacja o pół okresu jest przypadkiem θ = 0, z = 1.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed
open SID_Canonical.Act0_UnifiedPrimitives (kramersAntipode)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L0_SpinorLorentz SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1Restrict
open Matrix
open SeedCore.L5_DiracMaxwellPhysics
open scoped Fin.CommRing


namespace Angle

variable {n : Fin 3 → ℕ} {u : SeedPair}

theorem spin_choice {a b : ℂ} (ha : Sign a) (hb : Sign b) (r : ℝ) :
    ∃ p d : DiracSpinor, a • betaSpin p = p ∧ b • betaSpin d = d ∧
      diracDensity p = 2 ∧ diracDensity d = 2 ∧
      ¬(diracInner p d = 0 ∧ mixedCoeff r 0 p d = star (mixedCoeff r 0 d p)) := by
  let v := down 1
  let w := chargeConj v
  have hp : (1 : ℂ) • betaSpin w = w := by simp [w,v,C_down,betaSpin]
  have hd : (-1 : ℂ) • betaSpin v = v := by simp [v,down,betaSpin]
  have hv : diracDensity v = 2 := by norm_num [v,down,diracDensity,normSq]
  have hw : diracDensity w = 2 := (chargeConj_density v).trans hv
  have hj : mixedCoeff r 0 w v ≠ star (mixedCoeff r 0 v w) := by
    intro he
    have hh := sub_eq_zero.mpr he
    dsimp only [w,v] at hh
    rw [C_mixed_defect,down_bond] at hh
    simp at hh
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact ⟨w,w,hp,hp,hw,hw,fun h => by
      have hh := h.1
      norm_num [diracInner_self,hw] at hh⟩
  · exact ⟨w,v,hp,hd,hw,hv,fun h => hj h.2⟩
  · exact ⟨v,w,hd,hp,hv,hw,fun h => hj (by rw [h.2,star_star])⟩
  · exact ⟨v,v,hd,hd,hv,hv,fun h => by
      have hh := h.1
      norm_num [diracInner_self,hv] at hh⟩

variable [∀ a, NeZero (n a)] {z : ℂ} {θ : ℝ}

def Bad (u : SeedPair) (z : ℂ) (θ : ℝ) (F : DiracField n → DiracField n)
    (r q : ℝ) (A : LinkArray n) : Prop :=
  ∃ P D, Fixed u z θ F P D ∧ P ≠ 0 ∧ D ≠ 0 ∧
    (∀ x, diracDensity (P x) = diracDensity (D x)) ∧
    ¬(densityAligned u (join u P D) ∧ currentAligned u r (embed u q A) (join u P D))

theorem occupied {F : DiracField n → DiracField n} {r q : ℝ} {A : LinkArray n}
    (h : Bad u z θ F r q A) : Occupied u z θ F := by
  obtain ⟨P,D,hf,hp,hd,_⟩ := h
  exact ⟨P,D,hf,hp,hd⟩

theorem nonzero_at_origin {X : DiracField n} (h : diracDensity (X 0) = 2) : X ≠ 0 := by
  rintro rfl
  norm_num [diracDensity,normSq] at h

theorem parity_bad (hu : normSq u = 1) (hs : Signs z θ)
    (r q : ℝ) (A : LinkArray n) : Bad u z θ paritySpinor r q A := by
  obtain ⟨p,d,hp,hd,h₁,h₂,hn⟩ := spin_choice hs.1 hs.2 r
  refine ⟨fun _ => p,fun _ => d,(fixed_iff hu _ _ _ _ _).mpr
    ⟨funext fun _ => hp,funext fun _ => hd⟩,nonzero_at_origin h₁,nonzero_at_origin h₂,
    fun _ => h₁.trans h₂.symm,?_⟩
  rintro ⟨hρ,hj⟩
  exact hn ⟨(densityAligned_iff hu _ _).mp hρ 0,(currentAligned_iff hu r q A _ _).mp hj 0 0⟩

theorem parity_iff (hu : normSq u = 1) :
    Occupied (n := n) u z θ paritySpinor ↔ Signs z θ :=
  ⟨parity_signs hu,fun h => occupied (parity_bad (n := n) hu h 0 0 0)⟩

def projected (d : Sites n) (a : ℂ) : DiracField n :=
  orbitSpin 0 (down 1) + a • shiftSpin d (orbitSpin 0 (down 1))

theorem projected_fixed {d : Sites n} (hd : d + d = 0) {a : ℂ} (ha : Sign a) :
    a • shiftSpin d (projected d a) = projected d a := by
  have he : a * a = 1 := by rcases ha with rfl|rfl <;> simp
  funext x
  simp only [Pi.smul_apply,shiftSpin,projected,Pi.add_apply,smul_add,smul_smul,
    add_assoc x d d,hd,add_zero,he,one_smul]
  exact add_comm _ _

theorem projected_zero {d : Sites n} (hne : d ≠ 0) (a : ℂ) :
    projected d a 0 = down 1 := by simp [projected,shiftSpin,orbitSpin,hne]

theorem projected_density {d : Sites n} (hne : d ≠ 0) {a : ℂ} (ha : Sign a)
    (x : Sites n) : diracDensity (projected d a x) = diracDensity (projected d 1 x) := by
  by_cases hx : x = 0
  · rw [hx,projected_zero hne,projected_zero hne]
  rcases ha with rfl|rfl
  · rfl
  · simp [projected,shiftSpin,orbitSpin,hx,diracDensity,normSq]

theorem shift_bad (hu : normSq u = 1) {d : Sites n} (hne : d ≠ 0) (hd : d + d = 0)
    (hs : Signs z θ) (r q : ℝ) (A : LinkArray n) : Bad u z θ (shiftSpin d) r q A := by
  have hn (a) : projected d a ≠ 0 := by
    apply nonzero_at_origin
    rw [projected_zero hne]
    norm_num [down,diracDensity,normSq]
  refine ⟨projected d (z * fourierPhase θ),projected d (z * star (fourierPhase θ)),
    (fixed_iff hu _ _ _ _ _).mpr ⟨projected_fixed hd hs.1,projected_fixed hd hs.2⟩,
    hn _,hn _,fun x => (projected_density hne hs.1 x).trans (projected_density hne hs.2 x).symm,?_⟩
  intro h
  have he := (densityAligned_iff hu _ _).mp h.1 0
  rw [projected_zero hne,projected_zero hne,diracInner_self] at he
  norm_num [down,diracDensity,normSq] at he

theorem shift_iff (hu : normSq u = 1) {d : Sites n} (hne : d ≠ 0) (hd : d + d = 0) :
    Occupied u z θ (shiftSpin d) ↔ Signs z θ :=
  ⟨shift_signs hu hd,fun h => occupied (shift_bad hu hne hd h 0 0 0)⟩

end Angle
end SeedCore.V5.CPTest
