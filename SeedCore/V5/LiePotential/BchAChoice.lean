import SeedCore.V5.LiePotential.BchAAngles
import SeedCore.V5.LiePotential.BchACompactAxis

/-!
# Zwarte cechowanie na rzeczywistych potencjałach bez regularności

Po zapomnieniu ciągłości istnieje nawet ścisłe działanie grupowe na
samych potencjałach. Wybieramy przedstawiciela każdej klasy potencjałów
różniących się gradientami niewidocznymi w fazach węzłowych. Przy zmianie
klasy przenosimy bez zmian różnicę względem wybranego przedstawiciela.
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

variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

def phase (q : ℝ) (h : Sites n → ℝ) : Sites n → Circle :=
  fun x => Circle.exp (-(q * h x))

theorem phase_add (q : ℝ) (h k : Sites n → ℝ) : phase q (h+k) = phase q h * phase q k := by
  funext x
  simp only [phase,Pi.add_apply,Pi.mul_apply,mul_add,neg_add,Circle.exp_add]

theorem phase_sub (q : ℝ) (h k : Sites n → ℝ) : phase q (h-k) = phase q h / phase q k := by
  apply eq_div_iff_mul_eq'.mpr
  rw [← phase_add,sub_add_cancel]

theorem phase_surjective (hq : q ≠ 0) : Function.Surjective (phase (n := n) q) := by
  intro g
  choose t ht using fun x => Circle.exp_surjective (g x)
  refine ⟨fun x => -(t x / q),?_⟩
  funext x
  simp only [phase,mul_neg,neg_neg,mul_div_cancel₀ _ hq,ht]

variable [∀ i, NeZero (n i)]

def branches (q : ℝ) (g : Sites n → Circle) (A : LinkArray n) : Set (LinkArray n) :=
  {B | ∃ h, phase q h = g ∧ B = gaugeLinks h A}

theorem branches_mul (g k : Sites n → Circle) {A B : LinkArray n}
    (hB : B ∈ branches q k A) : branches q g B = branches q (g*k) A := by
  obtain ⟨h,hh,rfl⟩ := hB
  ext C
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r+h,by rw [phase_add,hr,hh],(axial_shift_add r h A).symm⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r-h,by rw [phase_sub,hr,hh,mul_div_cancel_right],
      by rw [← axial_shift_add,sub_add_cancel]⟩

def representative (hq : q ≠ 0) (g : Sites n → Circle) (A : LinkArray n) : LinkArray n :=
  (show (branches q g A).Nonempty from by
    obtain ⟨h,hh⟩ := phase_surjective hq g
    exact ⟨_,h,hh,rfl⟩).some

theorem representative_mem (hq : q ≠ 0) (g : Sites n → Circle) (A : LinkArray n) :
    representative hq g A ∈ branches q g A := by
  have hn : (branches q g A).Nonempty := by
    obtain ⟨h,hh⟩ := phase_surjective hq g
    exact ⟨_,h,hh,rfl⟩
  exact hn.some_mem

theorem representative_mul (hq : q ≠ 0) (g k : Sites n → Circle) {A B : LinkArray n}
    (hB : B ∈ branches q k A) :
    representative hq g B = representative hq (g*k) A := by
  have same {S T : Set (LinkArray n)} (hs : S.Nonempty) (ht : T.Nonempty)
      (he : S = T) : hs.some = ht.some := by
    subst T
    rfl
  unfold representative
  apply same
  exact branches_mul g k hB

def rawTurn (hq : q ≠ 0) (g : Sites n → Circle) (A : LinkArray n) : LinkArray n :=
  A + (representative hq g A - representative hq 1 A)

theorem rawTurn_mem (hq : q ≠ 0) (g : Sites n → Circle) (A : LinkArray n) :
    rawTurn hq g A ∈ branches q g A := by
  obtain ⟨h,hh,he⟩ := representative_mem hq g A
  obtain ⟨k,hk,ke⟩ := representative_mem hq 1 A
  refine ⟨h-k,by rw [phase_sub,hh,hk,div_one],?_⟩
  rw [rawTurn,he,ke]
  funext i x
  simp only [gaugeLinks,Pi.add_apply,Pi.sub_apply]
  ring

theorem rawTurn_mul (hq : q ≠ 0) (g k : Sites n → Circle) (A : LinkArray n) :
    rawTurn hq (g*k) A = rawTurn hq g (rawTurn hq k A) := by
  have hm := rawTurn_mem hq k A
  change A + (representative hq (g*k) A - representative hq 1 A) =
    rawTurn hq k A + (representative hq g (rawTurn hq k A) - representative hq 1 (rawTurn hq k A))
  rw [representative_mul hq g k hm,representative_mul hq 1 k hm,one_mul]
  unfold rawTurn
  abel

theorem rawTurn_one (hq : q ≠ 0) (A : LinkArray n) : rawTurn hq 1 A = A := by
  rw [rawTurn,sub_self,add_zero]

abbrev rawAction (hq : q ≠ 0) : MulAction (Sites n → Circle) (LinkArray n) where
  smul := rawTurn hq
  one_smul := rawTurn_one hq
  mul_smul := rawTurn_mul hq

theorem rawTurn_spec (hu : normSq u = 1) (hq : q ≠ 0) (g : Sites n → Circle) (A : LinkArray n) :
    Lifts q (circleGauge hu g) (axialField u A) (axialField u (rawTurn hq g A)) ∧
    curl (axialField u (rawTurn hq g A)) = curl (axialField u A) ∧
    energy (axialField u (rawTurn hq g A)) = energy (axialField u A) := by
  obtain ⟨h,hh,he⟩ := rawTurn_mem hq g A
  have hg : circleGauge hu g = axialGauge hu q h := by
    rw [← hh]
    exact circle_of_angles hu q h
  rw [he,hg]
  exact axial_symmetry hu q h A

end SeedCore.V5.BchA
