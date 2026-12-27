import SeedCore.V5.Charge.ChargeCAlternating
import SeedCore.V5.Charge.ChargeCArithmetic
import SeedCore.V5.Charge.ChargeCDilationEnergy
import SeedCore.V5.Charge.ChargeCFrames
import SeedCore.V5.Charge.ChargeCFrontier
import SeedCore.V5.Charge.ChargeCGlobalExact
import SeedCore.V5.Charge.ChargeCLineModel
import SeedCore.V5.Charge.ChargeCLoopSign
import SeedCore.V5.Charge.ChargeCNonlinear
import SeedCore.V5.Charge.ChargeCObservableExact
import SeedCore.V5.Charge.ChargeCParameter
import SeedCore.V5.Charge.ChargeCPureLines
import SeedCore.V5.Charge.ChargeCSeparation
import SeedCore.V5.Charge.ChargeCVacuum

/-!
# Architektura III. Jeden dublet JR i minimalność rozszerzeń smakowych

Dla jednego smaku łączymy wniosek o fazie, zakaz rozszczepienia na
P i D, abelowy Gauss oraz zanik źródła Maxwella. Dla wielu smaków
badamy uniwersalne podniesienie obu więzów na całym zbiorze danych
DW z zerowym tłem. W CovariantLift i JointLift działania na smakach
nie wpisujemy z góry, a zgodność z cechowaniem sprawdzamy tylko
na danych dopuszczalnych.
Dla transportu dowolnego przy A ≠ 0 kryterium charged_extension_iff
rozstrzyga też przypadek innego działania w każdym węźle.
Na dowolnej kracie JointGauge.no_split i split_compensation_iff
wykluczają naprawienie przeciwnych faz przez zmianę Higgsa.
Na samym tryplecie Higgsa adjoint_action_scale klasyfikuje ciągłe
w parametrze działania liniowe. Test energii dilation_probe_iff
wyklucza wszystkie nietrywialne dylatacje.
Dla wiernego kodowania całego State2 bez hipotez regularności
state_code_arithmetic_iff wyznacza dokładnie dopuszczalne ładunki.
Dla lokalnego zachowania liczby, prądu i więzów observable_lift_iff
rozstrzyga też przypadki jednego i dwóch węzłów.
Dla map czytających cały stan DW warunki nonlocal_lift_iff
i regular_code_iff rozstrzygają minimalność przy różniczkowalności
materii w próżni, bez postulowania lokalności kodowania.
Ten moduł łączy wszystkie wyniki produkcyjne bez importowania testów.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Wersja dla wspólnej energii z ustalonym transportem. Nie ma
ograniczeń na m, r, gY, wielkość A, pole Higgsa ani rodzaj Yukawy.
Samo badanie grupy iloczynowej bez tego transportu rozstrzygają
ProductAction.no_local_split i architectureIII_no_go. -/
theorem single_obstruction {d : Model Unit} {s : World n Unit} {R : LocalAction n Unit}
    {x y : Sites n} (hxy : x ≠ y) (h : LocalGaugeTest d s.1.1.2 R)
    (hg : ∀ z, gaussR d s z = 0) :
    R = localPhase d ∧
    (∀ (u : Sites n → SeedPair), (∀ z, normSq (u z) = 1) → ∀ q : ℝ,
      (∀ (χ : Sites n → ℝ) (P D : DiracField n),
        localFields R χ (fun _ => localJoin u P D) () =
          localJoin u (gaugeSpinor (-q) χ P) (gaugeSpinor q χ D)) → q = 0) ∧
    (s.1.2.2 () = 0 ∨ (d.Q () = 0 ∧ ∀ z t X, R z t X = X)) ∧ currentR d s.1 = 0 :=
  ⟨h.unique hxy,fun _ hu _ he => local_gauge_no_split h hxy hu he,
    single_local_dichotomy h hxy hg,single_source_free hg⟩

/-- Wersja ze wspólnym działaniem na Higgsa i fermiony. Wystarcza
skończona rodzina pól U, cechowanie w jednym węźle od A = 0 i zerowa
suma reszt Gaussa. Funkcję momentu określa jej pochodna radialna
przy ustalonej wartości Higgsa i suma stałych w próżni. -/
theorem joint_obstruction {d : Model Unit} {w : Config n Unit} {S : JointAction n Unit}
    {x y : Sites n} (hxy : x ≠ y) (h : JointGaugeTest d S)
    {μ : Sites n → IsoSpinor → ℝ}
    (hm : ∀ z, RayMoment d.weight (fun t X => (S z t (w.1.2 z,fun _ => X)).2 ()) (μ z))
    (hbg : (∑ z, μ z 0) = 0) {E : LinkArray n}
    (ht : (∑ z, (divergence E z - μ z (w.2.2 () z))) = 0) :
    S = jointPhase d ∧
    (∀ (u : Sites n → SeedPair), (∀ z, normSq (u z) = 1) → ∀ q : ℝ,
      (∀ (χ : Sites n → ℝ) (P D : DiracField n),
        (fun z => (S z (χ z) (w.1.2 z,fun _ => localJoin u P D z)).2 ()) =
          localJoin u (gaugeSpinor (-q) χ P) (gaugeSpinor q χ D)) → q = 0) ∧
    (w.2.2 () = 0 ∨ (d.Q () = 0 ∧ ∀ z t W, S z t W = W)) ∧ currentR d w = 0 := by
  have hd := (h.total_iff hxy w.1.2 hm hbg (w.2.2 ()) E).mp ht
  refine ⟨h.unique hxy,fun _ hu _ he => h.no_split hxy w.1.2 hu he,?_,?_⟩
  · rcases hd with hq | hz
    · refine Or.inr ⟨hq,fun z t W => ?_⟩
      rw [h.unique hxy]
      exact Prod.ext rfl (funext fun i => by cases i; simp only [jointPhase,hq,phase_zero,one_smul])
    · exact Or.inl hz
  · have hs : ∀ z, gaussR d (w,0,0) z = 0 :=
      (model_single_iff d _).mpr ⟨by funext z; simp [divergence,diff],hd⟩
    exact single_source_free (w := (w,0,0)) hs

variable {ι : Type} [Fintype ι]

/-- F może być nieliniowe oraz zależne od węzła. Jest jedno i to
samo na całej orbicie cechowania. W teście więzów pola U, Φ i A są
dowolnie ustalone, E pozostaje bez zmian, a pędy nieabelowe są zerowe. -/
structure CovariantLift (d : Model ι) (q : ℝ) (U : Links n) (Φ : Scalar n) (A : LinkArray n)
    (R : LocalAction n ι) (F : Sites n → LiftMap ι) : Prop where
  gauge : LocalGaugeTest d Φ R
  vacuum : ∀ z, F z 0 0 = 0
  minus : ∀ z, DifferentiableAt ℝ (fun p => F z p 0) 0
  plus : ∀ z, DifferentiableAt ℝ (F z 0) 0
  lift : ∀ (P D : DiracField n) (E : LinkArray n), twoSpeciesGauss q D P E = 0 →
    Law d (((U,Φ),A,fun i z => F z (P z) (D z) i),0,E) ∧
    ∀ χ : Sites n → ℝ, (fun i z => F z (gaugeSpinor (-q) χ P z) (gaugeSpinor q χ D z) i) =
      localFields R χ (fun i z => F z (P z) (D z) i)

variable {d : Model ι} {q : ℝ} {U : Links n} {Φ : Scalar n} {A : LinkArray n}
variable {R : LocalAction n ι} {F : Sites n → LiftMap ι}

theorem CovariantLift.vacuum_lift (h : CovariantLift d q U Φ A R F)
    {x y : Sites n} (hxy : x ≠ y) : VacuumLift d q U Φ A F := by
  refine ⟨h.vacuum,h.minus,h.plus,?_,fun P D E he => (h.lift P D E he).1⟩
  intro z t p v i
  obtain ⟨w,hw⟩ : ∃ w, z ≠ w := by
    by_cases hz : z = x
    · exact ⟨y,hz.symm ▸ hxy⟩
    · exact ⟨x,hz⟩
  let P := packet z w p v
  let D := packet z w v p
  have hp : P z = p := by simp [P,packet]
  have hv : D z = v := by simp [D,packet]
  obtain ⟨E,⟨he,_⟩,_⟩ := twoSpecies_neutral_gauss_solvable q D P
    (by unfold P D; rw [packet_number hw,packet_number hw,add_comm])
  have hg := congrFun (congrFun ((h.lift P D E he).2 (fun _ => t)) i) z
  rw [h.gauge.unique hxy] at hg
  change F z (phase (-q) t • P z) (phase q t • D z) i =
    phase (d.Q i) t • F z (P z) (D z) i at hg
  rwa [hp,hv] at hg

theorem VacuumLift.covariant (h : VacuumLift d q U Φ A F) :
    CovariantLift d q U Φ A (localPhase d) F := by
  refine ⟨local_phase_test d Φ,h.vacuum,h.minus,h.plus,fun P D E he => ⟨h.law P D E he,?_⟩⟩
  intro χ
  funext i z
  exact h.equivariant z (χ z) (P z) (D z) i

theorem CovariantLift.four_le (h : CovariantLift d q U Φ A R F)
    (hq : q ≠ 0) {x y : Sites n} (hxy : x ≠ y) : 4 ≤ Fintype.card ι :=
  (h.vacuum_lift hxy).four_le hq hxy

/-- Dwa smaki o dokładnie zadanym ładunku na każdą gałąź.
Twierdzenie o więzach i lokalnych reprezentacjach, bez wymogu
zachowania prądów lub zgodności pełnej dynamiki. -/
theorem covariant_lift_iff (d : Model ι) (hq : q ≠ 0) {x y : Sites n} (hxy : x ≠ y)
    (U : Links n) (Φ : Scalar n) (A : LinkArray n) :
    (∃ R F, CovariantLift d q U Φ A R F) ↔
      (∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q) ∧
      (∃ k l, k ≠ l ∧ d.Q k = q ∧ d.Q l = q) := by
  rw [← vacuum_lift_iff d hq hxy]
  exact ⟨fun ⟨_,_,h⟩ => ⟨_,h.vacuum_lift hxy⟩,fun ⟨_,h⟩ => ⟨_,_,h.covariant⟩⟩

/-- Wersja włożenia, w której dopuszczamy działanie na całym
włóknie. Używamy jedynie lokalnego testu energii oraz zgodności na
danych dopuszczalnych. Higgs jest zadany w wejściu do włożenia. -/
structure JointLift (d : Model ι) (q : ℝ) (U : Links n) (Φ : Scalar n) (A : LinkArray n)
    (S : JointAction n ι) (F : Sites n → LiftMap ι) : Prop where
  gauge : JointGaugeTest d S
  vacuum : ∀ z, F z 0 0 = 0
  minus : ∀ z, DifferentiableAt ℝ (fun p => F z p 0) 0
  plus : ∀ z, DifferentiableAt ℝ (F z 0) 0
  lift : ∀ (P D : DiracField n) (E : LinkArray n), twoSpeciesGauss q D P E = 0 →
    Law d (((U,Φ),A,fun i z => F z (P z) (D z) i),0,E) ∧
    ∀ (χ : Sites n → ℝ) z,
      (Φ z,F z (gaugeSpinor (-q) χ P z) (gaugeSpinor q χ D z)) =
        S z (χ z) (Φ z,F z (P z) (D z))

theorem joint_lift_vacuum_iff {S : JointAction n ι} {x y : Sites n} (hxy : x ≠ y) :
    JointLift d q U Φ A S F ↔ S = jointPhase d ∧ VacuumLift d q U Φ A F := by
  constructor
  · intro h
    have hu := h.gauge.unique hxy
    refine ⟨hu,CovariantLift.vacuum_lift (R := localPhase d)
      ⟨local_phase_test d Φ,h.vacuum,h.minus,h.plus,?_⟩ hxy⟩
    intro P D E he
    refine ⟨(h.lift P D E he).1,fun χ => ?_⟩
    funext i z
    have hc := (h.lift P D E he).2 χ z
    rw [hu] at hc
    exact congrFun (congrArg Prod.snd hc) i
  · rintro ⟨rfl,h⟩
    exact ⟨(joint_gauge_iff hxy).mpr rfl,h.vacuum,h.minus,h.plus,
      fun P D E he => ⟨h.law P D E he,fun χ z =>
        Prod.ext rfl (funext fun i => h.equivariant z (χ z) (P z) (D z) i)⟩⟩

theorem joint_lift_iff (d : Model ι) (hq : q ≠ 0) {x y : Sites n} (hxy : x ≠ y)
    (U : Links n) (Φ : Scalar n) (A : LinkArray n) :
    (∃ S F, JointLift d q U Φ A S F) ↔
      (∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q) ∧
      (∃ k l, k ≠ l ∧ d.Q k = q ∧ d.Q l = q) := by
  rw [← vacuum_lift_iff d hq hxy]
  exact ⟨fun ⟨_,F,h⟩ => ⟨F,((joint_lift_vacuum_iff hxy).mp h).2⟩,
    fun ⟨F,h⟩ => ⟨jointPhase d,F,(joint_lift_vacuum_iff hxy).mpr ⟨rfl,h⟩⟩⟩

end SeedCore.V5.ChargeC
