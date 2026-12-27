import SeedCore.V5.Charge.ChargeCPlacements

/-!
# Ostre kryteria dla map z całej przestrzeni stanów DW

Jeśli na wejściu wolno zmieniać wszystkie dopuszczalne dane, także
nielokalna mapa regularna w próżni wymaga dwóch pełnych dubletów na
każdy znak przy co najmniej dwóch węzłach. Na jednej komórce istotne
jest, czy żądamy zachowania liczby cząstek.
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

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {d : Model ι} {q : ℝ} {Φ : Scalar n}

/-- Włożenie na obserwablach może być dowolnie nieregularne, lecz
musi być lokalne. Kod całego stanu może być nielokalny, lecz musi
być regularny w próżni. Równoważne jest istnienie, nie poszczególne
mapy. Dla wystarczalności otrzymujemy nową mapę liniową na materii. -/
theorem regular_code_observable_iff (d : Model ι) (hq : q ≠ 0) (Φ : Scalar n) :
    (∃ F, RegularCode d q Φ F) ↔ (∃ G, CurrentLift d q Φ G) := by
  refine ⟨fun ⟨_,h⟩ => h.observable_exists hq,?_⟩
  rw [observable_lift_iff d hq]
  rintro ⟨i,j,hi,hj,hs | ⟨k,l,hik,hjl,hk,hl⟩⟩
  · exact ⟨_,lines_regular_code hq hi hj Φ⟩
  · exact ⟨_,copy_regular_code pole_unit hq hik hi hk hjl hj hl Φ⟩

theorem regular_code_iff (d : Model ι) (hq : q ≠ 0) (Φ : Scalar n) :
    (∃ F, RegularCode d q Φ F) ↔
      (∃ i j, d.Q i = -q ∧ d.Q j = q ∧
        (Subsingleton (Sites n) ∨ ∃ k l, i ≠ k ∧ j ≠ l ∧ d.Q k = -q ∧ d.Q l = q)) :=
  (regular_code_observable_iff d hq Φ).trans (observable_lift_iff d hq Φ)

/-- Do konieczności wystarczy zachowywać liczbę na powierzchni
więzów, bez zachowania prądu, injektywności i pełnego cechowania.
Odwrotnie otrzymujemy wszystko z definicji RegularCode. -/
theorem nonlocal_number_iff (d : Model ι) (hq : q ≠ 0) (Φ : Scalar n) :
    (∃ F : State2 n → World n ι, NonlocalLift d q F ∧
      ∀ s, OnGauss q s → particles d (F s) = pairNumber s.1.2 s.1.1) ↔
      ∃ F, RegularCode d q Φ F := by
  exact ⟨fun ⟨_,h,hn⟩ => (regular_code_observable_iff d hq Φ).mpr
    (h.observable_exists hq hn Φ),fun ⟨F,h⟩ => ⟨F,h.nonlocal_lift,fun s _ => h.number s⟩⟩

/-- Dwa różne miejsca pozwalają opuścić także warunek liczby. -/
theorem nonlocal_lift_iff (d : Model ι) (hq : q ≠ 0) {x y : Sites n} (hxy : x ≠ y) :
    (∃ F : State2 n → World n ι, NonlocalLift d q F) ↔
      (∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q) ∧ (∃ k l, k ≠ l ∧ d.Q k = q ∧ d.Q l = q) := by
  refine ⟨fun ⟨_,h⟩ => h.multiplicities hq hxy,?_⟩
  rintro ⟨⟨i,j,hij,hi,hj⟩,⟨k,l,hkl,hk,hl⟩⟩
  exact ⟨_,(copy_regular_code pole_unit hq hij hi hj hkl hk hl (0 : Scalar n)).nonlocal_lift⟩

theorem nonlocal_regular_iff (d : Model ι) (hq : q ≠ 0) {x y : Sites n} (hxy : x ≠ y)
    (Φ : Scalar n) :
    (∃ F : State2 n → World n ι, NonlocalLift d q F) ↔ ∃ F, RegularCode d q Φ F := by
  rw [nonlocal_lift_iff d hq hxy,regular_code_observable_iff d hq Φ,current_lift_exact d hq hxy]

/-- Brak warunku na liczbę lub rozróżnianie danych pozwala
na torusie jednopunktowym wyzerować całą materię nawet wtedy,
gdy model nie ma żadnego smaku o pożądanym ładunku. -/
theorem single_nonlocal_empty [Subsingleton (Sites n)] (d : Model ι) (q : ℝ) (Φ : Scalar n) :
    NonlocalLift d q (fun s : State2 n => ((((fun _ _ => 1),Φ),s.2.1,0),0,s.2.2)) := by
  refine ⟨fun _ => rfl,?_,?_,fun _ _ _ => rfl,?_,?_⟩
  · intro z
    change DifferentiableAt ℝ (fun _ : State2 n => (0 : ι → IsoSpinor)) 0
    exact differentiableAt_const _
  · intro s _
    constructor
    · intro z
      simp [gaussSU,covDivE,bracket,empty_charge]
    · intro z
      have hh (a : Fin 3) : before a z = z := Subsingleton.elim _ _
      simp [gaussR,divergence,diff,hh,(density_zero_iff _).mpr rfl]
  · intro s _ z
    simp [BosonBalance,covDivE,bracket]
  · intro s _ z t i
    simp [matterAt]

end SeedCore.V5.ChargeC
