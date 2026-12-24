import SeedCore.L5_HopfEmbedding

/-!
# Redukcja chiralna operatora Jackiwa–Rebbiego

Używamy oryginalnego `jrDiracH`. W ramie Higgsa obie linie mają masę m
i przeciwne chiralne składniki Yukawy. Twierdzenia o luce dotyczą stałego
kierunku Higgsa i zanurzonych łączy. Wariant `scalarYukawaH` z gY β Φ
wymaga odrębnego wyboru modelu. Służy wyłącznie do porównania.
Przeszkodę dla dowolnej zmiany bazy wykrywają już kraty o jednym i dwóch
węzłach.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace SeedCore.L5_JRChiralReduction

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_MonopoleChargeBianchi (latticeMonopoleCharge red red_eq_sub_div)
open SeedCore.L5_THooftProjectionAndDirac1D
open SeedCore.L5_THooftProjectorAndResidualU1
open SID_Canonical.Act0_UnifiedPrimitives (kramersAntipode)
open SeedCore.L4_DiracWilsonWellPosed (State diracMaxwell_global_well_posed)
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Matrix
open scoped BigOperators
open SeedCore.L5_HopfEmbedding

section Operators
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-! ## Rzeczywisty operator JR i chiralne sprzężenie Yukawy -/

/-- Składnik chiralny w ustalonej konwencji Weyla. -/
def axial (P : DiracSpinor) : DiracSpinor :=
  ((-Complex.I) • P.2, Complex.I • P.1)

/-- Jeden blok abelowy. Parametr g jest rzeczywisty i ma znak wartości własnej
Higgsa. Operator L4 pozostaje dosłownie oryginalnym `diracWilsonH`. -/
def chiralDW (m r g q : ℝ) (A : LinkArray n) (P : DiracField n) : DiracField n :=
  fun x => diracWilsonH m r q A P x + (g : ℂ) • axial (P x)

/-- Jawne współczynniki poza przekątną, wraz z pełnym członem Wilsona. -/
theorem chiralDW_explicit (m r g q : ℝ) (A : LinkArray n) (P : DiracField n) (x : Sites n) :
    chiralDW m r g q A P x =
      (weylKin 1 q A (fun y => (P y).1) x +
        ((m : ℂ) - (g : ℂ) * Complex.I) • (P x).2 +
        ((r / 2 : ℝ) : ℂ) • wilsonLap q A (fun y => (P y).2) x,
       weylKin (-1) q A (fun y => (P y).2) x +
        ((m : ℂ) + (g : ℂ) * Complex.I) • (P x).1 +
        ((r / 2 : ℝ) : ℂ) • wilsonLap q A (fun y => (P y).1) x) := by
  apply Prod.ext <;>
    simp only [chiralDW, axial, diracWilsonH, massWilsonOp, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd] <;> module

/-- Rozszczepienie dubletu na dwa niezależne bloki chiralne, na dowolnej
superpozycji, dla dowolnych m,r,gY,q i dowolnego potencjału. -/
theorem jrDiracH_join {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : LinkArray n) (P D : DiracField n) :
    jrDiracH m r gY (embed u q A) (fun _ => blochHiggs u) (join u P D) =
      join u (chiralDW m r gY (-q) A P) (chiralDW m r (-gY) q A D) := by
  have hL : (fun y j => (join u P D y j).1) =
      joinPair u (fun y => (P y).1) (fun y => (D y).1) := rfl
  have hR : (fun y j => (join u P D y j).2) =
      joinPair u (fun y => (P y).2) (fun y => (D y).2) := rfl
  funext x i
  simp only [jrDiracH, hL, hR, jrWeylKin_joinPair hu, jrWilsonLap_joinPair hu]
  simp only [joinPair, join, mix, actPair_mixPair (higgs_in_frame hu), mixPair_smul, mixPair_add]
  simp only [chiralDW, axial, diracWilsonH, massWilsonOp, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_smul, one_smul, neg_one_smul, Complex.ofReal_neg, smul_neg,
    mul_neg, neg_mul, neg_neg, ← add_assoc]
  simp only [neg_smul, neg_neg]

/-- Równość całych operatorów pod sprzężeniem, w obu kierunkach równoważności. -/
theorem jrDiracH_conjugacy {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : LinkArray n) :
    (fieldEquiv hu).symm ∘ jrDiracH m r gY (embed u q A) (fun _ => blochHiggs u) ∘
      fieldEquiv hu = Prod.map (chiralDW m r gY (-q) A) (chiralDW m r (-gY) q A) := by
  funext p
  apply (fieldEquiv (n := n) hu).injective
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact jrDiracH_join hu m r gY q A p.1 p.2

/-- Znikające sprzężenie pozostawia pełny operator L4. -/
theorem chiralDW_zero (m r q : ℝ) (A : LinkArray n) :
    chiralDW m r 0 q A = diracWilsonH m r q A := by
  funext P x
  simp only [chiralDW, Complex.ofReal_zero, zero_smul, add_zero]

/-- Dwa bloki Diraca–Wilsona z tą samą masą i przeciwnymi ładunkami. -/
theorem jrDiracH_zero {u : SeedPair} (hu : normSq u = 1) (m r q : ℝ)
    (A : LinkArray n) (P D : DiracField n) :
    jrDiracH m r 0 (embed u q A) (fun _ => blochHiggs u) (join u P D) =
      join u (diracWilsonH m r (-q) A P) (diracWilsonH m r q A D) := by
  rw [jrDiracH_join hu, neg_zero, chiralDW_zero, chiralDW_zero]

/-- Zamiana znaku potencjału zastępuje zamianę znaku ładunku w L4. -/
theorem diracWilsonH_neg_potential (m r q : ℝ) (A : LinkArray n) :
    diracWilsonH m r q (-A) = diracWilsonH m r (-q) A := by
  funext P x
  simp only [diracWilsonH, massWilsonOp, weylKin, covDiff, wilsonLap, gridLink, Pi.neg_apply,
    mul_neg, neg_mul]

/-- Ta sama tożsamość dla pełnego prądu liczby, bez dodatkowego znaku. -/
theorem diracWilsonCurrent_neg_potential (r q : ℝ) (A : LinkArray n) :
    diracWilsonCurrent r q (-A) = diracWilsonCurrent r (-q) A := by
  funext P a x
  simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
    gridLink, Pi.neg_apply, mul_neg, neg_mul]

/-- Wersja ze stałym ładunkiem q, potencjałami −A i A oraz gY = 0. -/
theorem jrDiracH_zero_negA {u : SeedPair} (hu : normSq u = 1) (m r q : ℝ)
    (A : LinkArray n) (P D : DiracField n) :
    jrDiracH m r 0 (embed u q A) (fun _ => blochHiggs u) (join u P D) =
      join u (diracWilsonH m r q (-A) P) (diracWilsonH m r q A D) := by
  rw [jrDiracH_zero hu, diracWilsonH_neg_potential]

/-- Przy g ≠ 0 chiralny blok i blok o dowolnej masie rzeczywistej μ
zgadzają się na danym polu dokładnie wtedy, gdy pole znika. -/
theorem chiralDW_eq_real_iff (m r g q μ : ℝ) (hg : g ≠ 0)
    (A : LinkArray n) (P : DiracField n) :
    chiralDW m r g q A P = diracWilsonH μ r q A P ↔ P = 0 := by
  have hd (x : Sites n) :
      chiralDW m r g q A P x - diracWilsonH μ r q A P x =
        ((((m : ℂ) - (g : ℂ) * Complex.I) - (μ : ℂ)) • (P x).2,
         (((m : ℂ) + (g : ℂ) * Complex.I) - (μ : ℂ)) • (P x).1) := by
    rw [chiralDW_explicit]
    apply Prod.ext <;> simp only [diracWilsonH, massWilsonOp, Prod.fst_sub, Prod.snd_sub] <;> module
  constructor
  · intro h
    have hl : (m : ℂ) - (g : ℂ) * Complex.I - (μ : ℂ) ≠ 0 := by
      intro he
      have him := congrArg Complex.im he
      simp [Complex.mul_im] at him
      exact hg him
    have hr : (m : ℂ) + (g : ℂ) * Complex.I - (μ : ℂ) ≠ 0 := by
      intro he
      have him := congrArg Complex.im he
      simp [Complex.mul_im] at him
      exact hg him
    funext x
    have hx := hd x
    rw [h, sub_self] at hx
    have h₁ := congrArg Prod.fst hx.symm
    have h₂ := congrArg Prod.snd hx.symm
    exact Prod.ext ((smul_eq_zero.mp h₂).resolve_left hr) ((smul_eq_zero.mp h₁).resolve_left hl)
  · intro h
    funext x
    apply sub_eq_zero.mp
    rw [hd, h, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, smul_zero, smul_zero]
    rfl

/-- Ostra granica postulatu m ± gY. Na niezerowej superpozycji jest on
równoważny zniknięciu sprzężenia, bez założeń o m, r, ładunku lub tle A. -/
theorem real_split_iff {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : LinkArray n) (P D : DiracField n) :
    jrDiracH m r gY (embed u q A) (fun _ => blochHiggs u) (join u P D) =
      join u (diracWilsonH (m + gY) r (-q) A P) (diracWilsonH (m - gY) r q A D) ↔
      gY = 0 ∨ (P = 0 ∧ D = 0) := by
  by_cases hg : gY = 0
  · simp only [hg, add_zero, sub_zero, jrDiracH_zero hu, true_or]
  rw [jrDiracH_join hu, join_inj hu, chiralDW_eq_real_iff _ _ _ _ _ hg,
    chiralDW_eq_real_iff _ _ _ _ _ (neg_ne_zero.mpr hg), or_iff_right hg]

/-- Na poziomie operatorów równoważność z postulowanymi masami zachodzi
dokładnie dla gY = 0. Świadkiem konieczności jest stały niezerowy spinor. -/
theorem real_operator_split_iff {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : LinkArray n) :
    (fieldEquiv hu).symm ∘ jrDiracH m r gY (embed u q A) (fun _ => blochHiggs u) ∘
      fieldEquiv hu =
    Prod.map (diracWilsonH (m + gY) r (-q) A) (diracWilsonH (m - gY) r q A) ↔
      gY = 0 := by
  rw [jrDiracH_conjugacy hu]
  constructor
  · intro h
    by_contra hg
    let P : DiracField n := fun _ => ((1,0),(0,0))
    have h₁ := congrArg Prod.fst (congrFun h (P, 0))
    have hp := (chiralDW_eq_real_iff m r gY (-q) (m + gY) hg A P).mp h₁
    have hz := congrArg (fun p : DiracField n => (p 0).1.1) hp
    exact one_ne_zero hz
  · rintro rfl
    rw [neg_zero, add_zero, sub_zero, chiralDW_zero, chiralDW_zero]

/-! ## Kwadrat hamiltonianu i dokładna granica m ± gY -/

/-- Operator chiralny na całym polu. -/
def axialField (P : DiracField n) : DiracField n := fun x => axial (P x)

omit [∀ a, NeZero (n a)] in
/-- Operator chiralny jest zespoloną inwolucją. -/
theorem axialField_sq (P : DiracField n) : axialField (axialField P) = P := by
  funext x
  simp only [axialField, axial, smul_smul, neg_mul, mul_neg, Complex.I_mul_I, neg_neg,
    one_smul]

omit [∀ a, NeZero (n a)] in
/-- Liniowość operatora chiralnego. -/
theorem axialField_linear (P Q : DiracField n) (c : ℂ) :
    axialField (P + c • Q) = axialField P + c • axialField Q := by
  funext x
  apply Prod.ext <;>
    simp only [axialField, axial, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd] <;> module

/-- Antykomutacja chiralnej macierzy Yukawy z H_DW. Dotyczy też sprzężenia
z dowolnym polem A i członu Wilsona o dowolnym rzeczywistym r. -/
theorem diracWilsonH_anticomm_axial (m r q : ℝ) (A : LinkArray n) (P : DiracField n) :
    diracWilsonH m r q A (axialField P) = -axialField (diracWilsonH m r q A P) := by
  have kin (s : ℝ) (c : ℂ) (p : Sites n → SeedPair) (x : Sites n) :
      weylKin s q A (fun y => c • p y) x = (-c) • weylKin (-s) q A p x := by
    unfold weylKin
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcov : covDiff q A a (fun y => c • p y) x = c • covDiff q A a p x := by
      unfold covDiff
      module
    rw [hcov, pauli_smul, Complex.ofReal_neg]
    module
  have mass (c : ℂ) (p : Sites n → SeedPair) (x : Sites n) :
      massWilsonOp m r q A (fun y => c • p y) x = c • massWilsonOp m r q A p x := by
    have hl : wilsonLap q A (fun y => c • p y) x = c • wilsonLap q A p x := by
      unfold wilsonLap
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => by module
    rw [massWilsonOp, hl, massWilsonOp]
    module
  funext x
  apply Prod.ext <;>
    simp only [axialField, axial, diracWilsonH, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg,
      kin, mass, neg_neg] <;> module

/-- Tożsamość dla kwadratu operatora na dowolnej kracie. Oba znaki Yukawy
dają ten sam dodatni składnik g², bez wyrazu mieszanego 2mg. -/
theorem chiralDW_sq (m r g q : ℝ) (A : LinkArray n) (P : DiracField n) :
    chiralDW m r g q A (chiralDW m r g q A P) =
      diracWilsonH m r q A (diracWilsonH m r q A P) + ((g : ℂ) ^ 2) • P := by
  have e (Q : DiracField n) :
      chiralDW m r g q A Q = diracWilsonH m r q A Q + (g : ℂ) • axialField Q := rfl
  rw [e, e, diracWilsonH_add, diracWilsonH_smul, diracWilsonH_anticomm_axial,
    axialField_linear, axialField_sq]
  module

/-- Kwadrat rzeczywistego hamiltonianu JR na obu gałęziach jednocześnie. -/
theorem jrDiracH_sq_join {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : LinkArray n) (P D : DiracField n) :
    let H := jrDiracH m r gY (embed u q A) (fun _ => blochHiggs u)
    H (H (join u P D)) =
      join u (diracWilsonH m r (-q) A (diracWilsonH m r (-q) A P) + ((gY : ℂ)^2) • P)
        (diracWilsonH m r q A (diracWilsonH m r q A D) + ((gY : ℂ)^2) • D) := by
  dsimp only
  rw [jrDiracH_join hu, jrDiracH_join hu, chiralDW_sq, chiralDW_sq, Complex.ofReal_neg,
    neg_sq]

/-- Postać chiralna zachowuje lokalną ciągłość z dokładnie tym samym prądem. -/
theorem chiralDW_local_continuity (m r g q : ℝ) (A : LinkArray n)
    (P : DiracField n) (x : Sites n) :
    2 * (diracInner (P x) (chiralDW m r g q A P x)).im +
      divergence (diracWilsonCurrent r q A P) x = 0 := by
  have him : (diracInner (P x) (chiralDW m r g q A P x)).im =
      (diracInner (P x) (diracWilsonH m r q A P x)).im := by
    simp only [chiralDW, axial, diracInner, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, pairInner_add_right, pairInner_smul_right,
      ← pairInner_conj (P x).1 (P x).2, Complex.star_def,
      Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.neg_im,
      Complex.neg_re, Complex.I_im, Complex.I_re, Complex.conj_re]
    ring
  rw [him]
  exact diracWilson_local_continuity m r q A P x

/-! ## Oddzielny wariant skalarny potrzebny do rzeczywistego m ± gY -/

/-- Zmiana modelu porównawczego: do operatora bez Yukawy dodajemy gY β Φ.
Nie utożsamiamy tej definicji z chiralnym operatorem 31B. -/
def scalarYukawaH (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) : DoubletField n :=
  fun x i =>
    ((jrDiracH m r 0 U Φ Ψ x i).1 + (gY : ℂ) • (isoActSpinor (Φ x) (Ψ x) i).2,
     (jrDiracH m r 0 U Φ Ψ x i).2 + (gY : ℂ) • (isoActSpinor (Φ x) (Ψ x) i).1)

/-- Rzeczywiste masy m ± gY wynikają dokładnie ze skalarnego wariantu gY β Φ. -/
theorem scalarYukawaH_join {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : LinkArray n) (P D : DiracField n) :
    scalarYukawaH m r gY (embed u q A) (fun _ => blochHiggs u) (join u P D) =
      join u (diracWilsonH (m + gY) r (-q) A P) (diracWilsonH (m - gY) r q A D) := by
  funext x i
  simp only [scalarYukawaH, jrDiracH_zero hu]
  simp only [join, actSpinor_mix (higgs_in_frame hu), one_smul, neg_one_smul]
  simp only [mix, Prod.fst_neg, Prod.snd_neg, mixPair_smul, mixPair_add]
  simp only [diracWilsonH, massWilsonOp, Complex.ofReal_add, Complex.ofReal_sub, add_smul,
    sub_smul, smul_neg]
  congr 2 <;> abel

/-- Oba modele zgadzają się na całej kracie tylko przy zerowym sprzężeniu
lub zerowym polu, także dla dowolnego niejawnie zadanego dubletu. -/
theorem chiral_scalar_iff {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : LinkArray n) (Ψ : DoubletField n) :
    jrDiracH m r gY (embed u q A) (fun _ => blochHiggs u) Ψ =
      scalarYukawaH m r gY (embed u q A) (fun _ => blochHiggs u) Ψ ↔
      gY = 0 ∨ Ψ = 0 := by
  obtain ⟨⟨P,D⟩, h, _⟩ := decomposition hu Ψ
  change join u P D = Ψ at h
  have hz : join u (0 : DiracField n) 0 = 0 := by
    funext x i
    simp [join, mix, mixPair_apply]
  rw [← h, scalarYukawaH_join hu, real_split_iff hu]
  have hzero : join u P D = 0 ↔ P = 0 ∧ D = 0 := by
    rw [← hz, join_inj hu]
  rw [hzero]

end Operators

/-! ## Działania liniowe na dublecie -/

/-- Rozwinięcie jednego wiersza działania izospinowego. -/
theorem actSpinor_apply (M : Mat2) (X : IsoSpinor) (i : Fin 2) :
    isoActSpinor M X i = M i 0 • X 0 + M i 1 • X 1 := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp [isoActSpinor, isoActPair, Fin.sum_univ_two]

/-- Addytywność działania w macierzy łącza. -/
theorem actSpinor_add (A B : Mat2) (X : IsoSpinor) :
    isoActSpinor (A + B) X = isoActSpinor A X + isoActSpinor B X := by
  funext i
  simp only [Pi.add_apply, actSpinor_apply, Matrix.add_apply, add_smul]
  abel

/-- Jednorodność działania w macierzy łącza. -/
theorem actSpinor_smul (c : ℂ) (A : Mat2) (X : IsoSpinor) :
    isoActSpinor (c • A) X = c • isoActSpinor A X := by
  funext i
  simp only [Pi.smul_apply, actSpinor_apply, Matrix.smul_apply, smul_eq_mul, smul_add, smul_smul]

/-- Addytywność w prawym argumencie iloczynu JR. -/
theorem jrInner_add (X Y Z : IsoSpinor) :
    jrInner X (Y + Z) = jrInner X Y + jrInner X Z := by
  simp only [jrInner, diracInner, Pi.add_apply, Prod.fst_add, Prod.snd_add,
    pairInner_add_right, Finset.sum_add_distrib]
  abel

/-- Liniowość w prawym argumencie iloczynu JR. -/
theorem jrInner_smul (X Y : IsoSpinor) (c : ℂ) : jrInner X (c • Y) = c * jrInner X Y := by
  simp only [jrInner, diracInner, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
    pairInner_smul_right, Finset.mul_sum, mul_add]

/-- Przeniesienie sumy po kierunkach przez iloczyn JR. -/
theorem jrInner_sum (X : IsoSpinor) (Y : Fin 3 → IsoSpinor) :
    jrInner X (∑ a, Y a) = ∑ a, jrInner X (Y a) := by
  simp only [Fin.sum_univ_three, jrInner_add]

/-- Operator spinowy działający jednakowo na oba składniki izospinu. -/
def onSpin (F : DiracSpinor → DiracSpinor) (X : IsoSpinor) : IsoSpinor := fun i => F (X i)

/-- Warunek liniowości potrzebny do przeniesienia macierzy przez operator spinowy. -/
def SpinLinear (F : DiracSpinor → DiracSpinor) : Prop :=
  ∀ (c d : ℂ) (p v : DiracSpinor), F (c • p + d • v) = c • F p + d • F v

/-- Działania w przestrzeni spinu i izospinu komutują. -/
theorem onSpin_comm {F : DiracSpinor → DiracSpinor} (hF : SpinLinear F)
    (M : Mat2) (X : IsoSpinor) : onSpin F (isoActSpinor M X) = isoActSpinor M (onSpin F X) := by
  funext i
  simp only [onSpin, actSpinor_apply, hF _ _ _ _]

/-- Przeniesienie sprzężenia hermitowskiego przez iloczyn tensorowy. -/
theorem jrInner_tensor_adj {F G : DiracSpinor → DiracSpinor} (hG : SpinLinear G)
    (hadj : ∀ p d, star (diracInner p (F d)) = diracInner d (G p))
    (M : Mat2) (X Y : IsoSpinor) :
    star (jrInner X (isoActSpinor M (onSpin F Y))) =
      jrInner Y (isoActSpinor Mᴴ (onSpin G X)) := by
  rw [jrInner_adj, ← onSpin_comm hG]
  simp only [jrInner, star_sum, onSpin, hadj]

/-- Wymiana lewego i prawego składnika Weyla. -/
def betaSpin (p : DiracSpinor) : DiracSpinor := (p.2, p.1)

/-- Liniowość macierzy masy. -/
theorem betaSpin_linear : SpinLinear betaSpin := by
  intro c d p v
  rfl

/-- Liniowość macierzy Yukawy. -/
theorem axial_linear : SpinLinear axial := by
  intro c d p v
  apply Prod.ext <;>
    simp only [axial, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;> module

/-- Sam sprzężony wkład masy jest rzeczywisty. -/
theorem betaSpin_hermitian (p d : DiracSpinor) :
    star (diracInner p (betaSpin d)) = diracInner d (betaSpin p) := by
  simp only [diracInner, betaSpin, star_add, pairInner_conj, add_comm]

/-- Hermitowskość chiralnej macierzy Yukawy. -/
theorem axial_hermitian (p d : DiracSpinor) :
    star (diracInner p (axial d)) = diracInner d (axial p) := by
  simp only [diracInner, axial, pairInner_smul_right, star_add, star_mul', star_neg,
    pairInner_conj]
  rw [Complex.star_def, Complex.conj_I]
  ring

/-! ## Konsekwencja spektralna w stałym tle -/

/-- Związek gęstości JR i zespolonego iloczynu wewnętrznego. -/
theorem jrInner_self (X : IsoSpinor) : jrInner X X = (jrDensity X : ℂ) := by
  simp only [jrInner, jrDensity, diracInner_self, Complex.ofReal_sum]

/-- Gęstość zmienia się kwadratowo pod rzeczywistym skalowaniem. -/
theorem jrDensity_scale (E : ℝ) (X : IsoSpinor) : jrDensity ((E : ℂ) • X) = E^2 * jrDensity X := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← jrInner_self, ← jrInner_self, jrInner_smul]
  have h : jrInner ((E : ℂ) • X) X = (E : ℂ) * jrInner X X := by
    simp only [jrInner, diracInner, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      pairInner_smul_left, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, mul_add]
  rw [h, ← mul_assoc, sq]

/-- Nieujemność normy w dowolnym węźle. -/
theorem jrDensity_nonneg (X : IsoSpinor) : 0 ≤ jrDensity X := by
  unfold jrDensity
  exact Finset.sum_nonneg fun i _ => by unfold diracDensity normSq; positivity

section Spectral
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

omit [∀ a, NeZero (n a)] in
/-- Dodatniość całkowitej normy niezerowego dubletu. -/
theorem jrTotalNorm_pos {Ψ : DoubletField n} (hΨ : Ψ ≠ 0) :
    0 < ∑ x, jrDensity (Ψ x) := by
  by_contra! h
  have hn := Finset.sum_nonneg (s := Finset.univ) fun x _ => jrDensity_nonneg (Ψ x)
  have he := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => jrDensity_nonneg (Ψ x)).mp
    (le_antisymm h hn)
  apply hΨ
  funext x i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (f := fun j => diracDensity (Ψ x j))
    fun j _ => by unfold diracDensity normSq; positivity).mp
    (he x (Finset.mem_univ x)) i (Finset.mem_univ i)
  unfold diracDensity normSq at hi
  have hh : ∀ a b c d : ℝ, a^2 + b^2 + (c^2 + d^2) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    intro a b c d hd
    exact ⟨by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d],
      by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d],
      by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d],
      by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh _ _ _ _ hi
  exact Prod.ext (Prod.ext (norm_eq_zero.mp h₁) (norm_eq_zero.mp h₂))
    (Prod.ext (norm_eq_zero.mp h₃) (norm_eq_zero.mp h₄))

/-- Kwadrat operatora JR w pierwotnych współrzędnych.
Zachodzi dla każdego pola, w tym superpozycji obu izospinów. -/
theorem jrDiracH_sq {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : LinkArray n) (Ψ : DoubletField n) :
    let H := fun g => jrDiracH m r g (embed u q A) (fun _ => blochHiggs u)
    H gY (H gY Ψ) = H 0 (H 0 Ψ) + ((gY : ℂ)^2) • Ψ := by
  obtain ⟨⟨P,D⟩, h, _⟩ := decomposition hu Ψ
  change join u P D = Ψ at h
  dsimp only
  rw [← h, jrDiracH_sq_join hu, jrDiracH_zero hu, jrDiracH_zero hu]
  funext x
  simp only [join, Pi.add_apply, Pi.smul_apply, mix_smul, mix_add]

/-- Dokładne oszacowanie normy operatora z hermitowskości JR.
Kwadrat normy zwiększa się o gY² razy kwadrat normy wejścia. -/
theorem jrDiracH_norm_identity {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : LinkArray n) (Ψ : DoubletField n) :
    let H := fun g => jrDiracH m r g (embed u q A) (fun _ => blochHiggs u)
    (∑ x, jrDensity (H gY Ψ x)) =
      (∑ x, jrDensity (H 0 Ψ x)) + gY^2 * ∑ x, jrDensity (Ψ x) := by
  intro H
  have hHerm (g : ℝ) : (∑ x, jrInner (H g Ψ x) (H g Ψ x)) =
      ∑ x, jrInner (Ψ x) (H g (H g Ψ) x) :=
    (jrDiracH_hermitian m r g (embed u q A) (fun _ => blochHiggs u)
      (fun _ => blochHiggs_hermitian u) Ψ (H g Ψ)).symm
  have he : H gY (H gY Ψ) = H 0 (H 0 Ψ) + ((gY : ℂ)^2) • Ψ := jrDiracH_sq hu m r gY q A Ψ
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum,
    ← jrInner_self]
  rw [hHerm gY, hHerm 0, he]
  simp only [Pi.add_apply, Pi.smul_apply, jrInner_add, jrInner_smul, Finset.sum_add_distrib,
    Finset.mul_sum]

/-- Każda rzeczywista wartość własna w jednorodnym sektorze spełnia
E² ≥ gY². Nie jest to twierdzenie o monopolu z niejednorodnym Φ. -/
theorem jrDiracH_gap {u : SeedPair} (hu : normSq u = 1) (m r gY q E : ℝ)
    (A : LinkArray n) {Ψ : DoubletField n} (hΨ : Ψ ≠ 0)
    (hE : jrDiracH m r gY (embed u q A) (fun _ => blochHiggs u) Ψ = (E : ℂ) • Ψ) :
    gY^2 ≤ E^2 := by
  have he := jrDiracH_norm_identity hu m r gY q A Ψ
  dsimp only at he
  rw [hE] at he
  simp only [Pi.smul_apply, jrDensity_scale, ← Finset.mul_sum] at he
  apply le_of_mul_le_mul_right _ (jrTotalNorm_pos hΨ)
  rw [he]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun x _ => jrDensity_nonneg _)

/-- Brak niezerowego modu zerowego na dowolnej kracie w rozważanym sektorze,
gdy gY ≠ 0. Nie wymaga to znaku m ani r. -/
theorem jrDiracH_no_zero_mode {u : SeedPair} (hu : normSq u = 1)
    (m r gY q : ℝ) (hg : gY ≠ 0) (A : LinkArray n) {Ψ : DoubletField n}
    (h : jrDiracH m r gY (embed u q A) (fun _ => blochHiggs u) Ψ = 0) : Ψ = 0 := by
  by_contra hn
  have hgap := jrDiracH_gap hu m r gY q 0 A hn (by rw [h, Complex.ofReal_zero, zero_smul])
  exact (sq_pos_of_ne_zero hg).not_ge (by simpa using hgap)

end Spectral

/-! ## Dodatkowa zmiana fazy chiralnej i jej koszt w członie Wilsona -/

section ChiralPhase
variable {n : Fin 3 → ℕ}

/-- Zmiana względnej fazy prawego spinora Weyla przy niezmienionym lewym. -/
def rightPhase (z : ℂ) (P : DiracField n) : DiracField n := fun x => ((P x).1, z • (P x).2)

/-- Sprzężona faza jest obustronną odwrotnością zmiany bazy. -/
theorem rightPhase_inverse {z : ℂ} (hz : star z * z = 1) (P : DiracField n) :
    rightPhase (star z) (rightPhase z P) = P ∧ rightPhase z (rightPhase (star z) P) = P := by
  constructor <;> funext x
  · simp only [rightPhase, smul_smul, hz, one_smul]
  · simp only [rightPhase, smul_smul, mul_comm z (star z), hz, one_smul]

/-- Względna faza zachowuje iloczyn wewnętrzny w każdym węźle. -/
theorem rightPhase_inner {z : ℂ} (hz : star z * z = 1) (P D : DiracField n) (x : Sites n) :
    diracInner (rightPhase z P x) (rightPhase z D x) = diracInner (P x) (D x) := by
  simp only [rightPhase, diracInner, pairInner_smul_left, pairInner_smul_right,
    ← mul_assoc, mul_comm z (star z), hz, one_mul]

/-- Rozkład biegunowy m + i g z jawną gałęzią zerową. -/
theorem polar_mass (m g : ℝ) :
    ∃ z : ℂ, star z * z = 1 ∧
      (m : ℂ) + (g : ℂ) * Complex.I = (Real.sqrt (m^2 + g^2) : ℂ) * z := by
  let μ := Real.sqrt (m^2 + g^2)
  let a := (m : ℂ) + (g : ℂ) * Complex.I
  have hμ : μ^2 = m^2 + g^2 := Real.sq_sqrt (by positivity)
  have he : star a * a = (μ : ℂ)^2 := by
    unfold a
    rw [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.ofReal_pow, hμ, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_pow]
    linear_combination -(g : ℂ)^2 * Complex.I_sq
  by_cases h : μ = 0
  · have hm : m = 0 := by nlinarith [sq_nonneg g]
    have hg : g = 0 := by nlinarith [sq_nonneg m]
    exact ⟨1, by simp, by simp [hm, hg]⟩
  have hn := Complex.ofReal_ne_zero.mpr h
  refine ⟨a / (μ : ℂ), ?_, ?_⟩
  · rw [star_div₀, show star (μ : ℂ) = (μ : ℂ) by simp, div_mul_div_comm, he,
      sq, div_self (mul_ne_zero hn hn)]
  · change a = (μ : ℂ) * (a / (μ : ℂ))
    field_simp

variable [∀ b, NeZero (n b)]

/-- Zmiana fazy usuwa zespolony składnik masowy, lecz obraca też pozadiagonalny
laplasjan. Prawa strona zawiera dokładny wyraz korygujący dla każdego r. -/
theorem chiralDW_phase_defect (m r g q μ : ℝ) (A : LinkArray n)
    {z : ℂ} (hz : star z * z = 1)
    (hp : (m : ℂ) + (g : ℂ) * Complex.I = (μ : ℂ) * z) (P : DiracField n) :
    chiralDW m r g q A (rightPhase z P) =
      rightPhase z (diracWilsonH μ r q A P) + fun x =>
        ((((r / 2 : ℝ) : ℂ) * (z - 1)) • wilsonLap q A (fun y => (P y).2) x,
         (((r / 2 : ℝ) : ℂ) * (1 - z)) • wilsonLap q A (fun y => (P y).1) x) := by
  have hpm : ((m : ℂ) - (g : ℂ) * Complex.I) * z = (μ : ℂ) := by
    have hc := congrArg star hp
    rw [star_add, star_mul', star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      ← sub_eq_add_neg] at hc
    rw [hc, mul_assoc, ← Complex.star_def, hz, mul_one]
  have hkin (p : Sites n → SeedPair) (x : Sites n) :
      weylKin (-1) q A (fun y => z • p y) x = z • weylKin (-1) q A p x := by
    unfold weylKin
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcov : covDiff q A b (fun y => z • p y) x = z • covDiff q A b p x := by
      unfold covDiff
      module
    rw [hcov, pauli_smul, smul_comm _ z]
  have hlap (p : Sites n → SeedPair) (x : Sites n) :
      wilsonLap q A (fun y => z • p y) x = z • wilsonLap q A p x := by
    unfold wilsonLap
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by module
  funext x
  rw [chiralDW_explicit]
  simp only [rightPhase, Pi.add_apply, diracWilsonH, massWilsonOp, hkin, hlap]
  apply Prod.ext
  · simp only [Prod.fst_add, smul_smul, hpm]
    module
  · simp only [Prod.snd_add, hp]
    module

/-- Przy r = 0 istnieje odwracalna zmiana fazy do rzeczywistej masy
√(m²+g²), wspólnej dla obu znaków sprzężenia. -/
theorem chiralDW_no_Wilson (m g q : ℝ) (A : LinkArray n) :
    ∃ z : ℂ, star z * z = 1 ∧ ∀ P : DiracField n,
      chiralDW m 0 g q A (rightPhase z P) =
      rightPhase z (diracWilsonH (Real.sqrt (m^2+g^2)) 0 q A P) := by
  obtain ⟨z,hz,hp⟩ := polar_mass m g
  refine ⟨z,hz,fun P => ?_⟩
  rw [chiralDW_phase_defect m 0 g q _ A hz hp]
  funext x
  simp [Pi.add_apply]

/-- Szczególny przypadek m = r = 0. Po dodatkowym obrocie prawej
chiralności przez i można nawet zachować znaki +gY i −gY. Równość w samej
bazie izospinu nadal podlega kryterium `real_split_iff`. -/
theorem jrDiracH_massless_rotated {u : SeedPair} (hu : normSq u = 1)
    (gY q : ℝ) (A : LinkArray n) (P D : DiracField n) :
    jrDiracH 0 0 gY (embed u q A) (fun _ => blochHiggs u)
      (join u (rightPhase Complex.I P) (rightPhase Complex.I D)) =
    join u (rightPhase Complex.I (diracWilsonH gY 0 (-q) A P))
      (rightPhase Complex.I (diracWilsonH (-gY) 0 q A D)) := by
  have hI : star Complex.I * Complex.I = 1 := by
    rw [Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
  have h (g Q : ℝ) (X : DiracField n) :
      chiralDW 0 0 g Q A (rightPhase Complex.I X) =
        rightPhase Complex.I (diracWilsonH g 0 Q A X) := by
    rw [chiralDW_phase_defect 0 0 g Q g A hI (by simp)]
    funext x
    simp [Pi.add_apply]
  rw [jrDiracH_join hu, h, h]

end ChiralPhase

section Branches
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Zerowe pole nie wnosi wkładu do hamiltonianu Diraca–Wilsona. -/
theorem dw_zero_input (m r q : ℝ) (A : LinkArray n) :
    diracWilsonH m r q A 0 = 0 := by
  simpa only [zero_smul] using diracWilsonH_smul m r q A (0 : ℂ) 0

/-- Także blok chiralny zachowuje pole zerowe. -/
theorem chiralDW_zero_input (m r g q : ℝ) (A : LinkArray n) :
    chiralDW m r g q A 0 = 0 := by
  funext x
  simp [chiralDW, dw_zero_input, axial]

/-- Każda linia pozostaje niezmiennicza dla dowolnego gY. -/
theorem pure_branches {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : LinkArray n) (P : DiracField n) :
    let H := jrDiracH m r gY (embed u q A) (fun _ => blochHiggs u)
    H (join u P 0) = join u (chiralDW m r gY (-q) A P) 0 ∧
    H (join u 0 P) = join u 0 (chiralDW m r (-gY) q A P) := by
  simp only [jrDiracH_join hu, chiralDW_zero_input, and_self]

end Branches

/-! ## Zmienna rama i odtworzenie operatora z projekcji -/

section Local
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Rozszczepienie całego JR po lokalnej zmianie bazy, z pełną Yukawą. -/
theorem jrDiracH_local {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1)
    (m r gY q : ℝ) (A : LinkArray n) (P D : DiracField n) :
    jrDiracH m r gY (localEmbed u q A) (fun x => blochHiggs (u x)) (localJoin u P D) =
      localJoin u (chiralDW m r gY (-q) A P) (chiralDW m r (-gY) q A D) := by
  have hf (y : Sites n) : IsUnitaryMat (frame (u y)) :=
    ⟨(frame_su2 (hu y)).1, (frame_su2 (hu y)).2.1⟩
  have he (y : Sites n) : frame (u y) * blochHiggs pole * (frame (u y))ᴴ = blochHiggs (u y) := by
    rw [← blochHiggs_su2_adjoint_covariant (frame_su2 (hu y)), frame_pole_act]
  have h := funext (jrDiracH_su2_gauge_covariant m r gY _ hf (embed pole q A)
    (fun _ => blochHiggs pole) (join pole P D))
  simpa only [localEmbed_gauge, he, localJoin_gauge, jrDiracH_join pole_unit] using h

/-- Gdy oś jest przenoszona na każdym łączu, projekcja ’t Hoofta daje oba
bloki operatora na wszystkich polach, bez wcześniejszego zadania potencjału. -/
theorem parallel_operator {u : Sites n → SeedPair}
    (hu : ∀ x, normSq (u x) = 1) {U : NonAbelianLinks n 2}
    (hU : ∀ a x, IsSU2Mat (U a x))
    (h : ∀ a x, U a x * blochHiggs (u (after a x)) = blochHiggs (u x) * U a x)
    (m r gY : ℝ) :
    (localEquiv hu).symm ∘ jrDiracH m r gY U (fun x => blochHiggs (u x)) ∘ localEquiv hu =
      Prod.map (chiralDW m r gY (-1) (tHooftLinkPhase U u))
        (chiralDW m r (-gY) 1 (tHooftLinkPhase U u)) := by
  have hU' := (parallel_iff_reconstruction hu hU).mp h
  funext p
  apply (localEquiv hu).injective
  simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
  exact (congrArg (fun V => jrDiracH m r gY V (fun x => blochHiggs (u x))
    (localJoin u p.1 p.2)) hU').trans (jrDiracH_local hu m r gY 1 _ p.1 p.2)

end Local

/-! ## Przeszkoda dla dowolnej liniowej zmiany bazy -/

/-- Zmiana względnej fazy jest odwracalną mapą zespolono-liniową. -/
def rightPhaseEquiv {n : Fin 3 → ℕ} {z : ℂ} (hz : star z * z = 1) :
    DiracField n ≃ₗ[ℂ] DiracField n where
  toFun := rightPhase z
  invFun := rightPhase (star z)
  left_inv P := (rightPhase_inverse hz P).1
  right_inv P := (rightPhase_inverse hz P).2
  map_add' P D := by
    funext x
    simp only [rightPhase, Pi.add_apply, Prod.fst_add, Prod.snd_add, smul_add]
    rfl
  map_smul' c P := by
    funext x
    simp only [rightPhase, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
      smul_comm z c]
    rfl

/-- Dopuszczamy dowolną zespolono-liniową zmianę bazy, także zależną od
kraty i łączy, z mieszaniem spinu, izospinu, chiralności i węzłów. -/
def realSplitAt {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (u : SeedPair)
    (m r gY q : ℝ) (A : LinkArray n) : Prop :=
  ∃ T : (DiracField n × DiracField n) ≃ₗ[ℂ] DoubletField n, ∀ p,
    jrDiracH m r gY (embed u q A) (fun _ => blochHiggs u) (T p) =
      T (Prod.map (diracWilsonH (m + gY) r (-q) A) (diracWilsonH (m - gY) r q A) p)

/-- Dwa przypadki, w których postulowane rzeczywiste masy można uzyskać
na każdej kracie. W drugim potrzebna jest dodatkowa zmiana fazy. -/
theorem realSplitAt_of_degenerate {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
    (hu : normSq u = 1) {m r gY : ℝ} (h : gY = 0 ∨ (m = 0 ∧ r = 0))
    (q : ℝ) (A : LinkArray n) : realSplitAt u m r gY q A := by
  rcases h with hg | ⟨hm, hr⟩
  · subst gY
    refine ⟨fieldLinearEquiv hu, fun p => ?_⟩
    rw [add_zero, sub_zero]
    exact jrDiracH_zero hu m r q A p.1 p.2
  · subst m
    subst r
    have hz : star Complex.I * Complex.I = 1 := by
      rw [Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
    let e := rightPhaseEquiv (n := n) hz
    refine ⟨(e.prodCongr e).trans (fieldLinearEquiv hu), fun p => ?_⟩
    rw [zero_add, zero_sub]
    exact jrDiracH_massless_rotated hu gY q A p.1 p.2

/-- Najmniejszy okresowy torus. Pozwala rozstrzygnąć tezę kwantyfikowaną
po wszystkich kratach, bez postulowania interpretacji widmowej. -/
abbrev oneSite : Fin 3 → ℕ := fun _ => 1

/-- Na jednej komórce dla stałego rzeczywistego łącza ε = ±1
część kinetyczna znika, a rzeczywista masa dostaje poprawkę 3r(1−ε). -/
theorem oneSite_hamiltonian (m r q ε : ℝ) (A : LinkArray oneSite)
    (h : ∀ a x, gridLink q A a x = (ε : ℂ)) (P : DiracField oneSite) :
    diracWilsonH m r q A P = fun x => ((m + 3*r*(1-ε) : ℝ) : ℂ) • betaSpin (P x) := by
  have hc (a : Fin 3) (p : Sites oneSite → SeedPair) (x : Sites oneSite) :
      covDiff q A a p x = 0 := by
    rw [covDiff, h, h, Subsingleton.elim (after a x) x, Subsingleton.elim (before a x) x]
    simp
  have hp (a : Fin 3) : pauli a 0 = 0 := by
    fin_cases a <;> simp [pauli, linearStep]
  have hk (s : ℝ) (p : Sites oneSite → SeedPair) (x : Sites oneSite) :
      weylKin s q A p x = 0 := by simp only [weylKin, hc, hp, smul_zero, Finset.sum_const_zero]
  have hw (p : Sites oneSite → SeedPair) (x : Sites oneSite) :
      wilsonLap q A p x = ((6 : ℂ) * (1-(ε : ℂ))) • p x := by
    have hterm (a : Fin 3) :
        (2 : ℂ) • p x - star (gridLink q A a x) • p (after a x) -
          gridLink q A a (before a x) • p (before a x) =
        ((2 : ℂ) * (1-(ε : ℂ))) • p x := by
      rw [h, h, Subsingleton.elim (after a x) x, Subsingleton.elim (before a x) x,
        Complex.star_def, Complex.conj_ofReal]
      module
    simp only [wilsonLap, hterm, Fin.sum_univ_three]
    module
  funext x
  apply Prod.ext <;>
    simp only [diracWilsonH, hk, massWilsonOp, hw, betaSpin, Prod.smul_fst, Prod.smul_snd,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_one] <;> module

/-- Kwadrat pojedynczego bloku o rzeczywistej masie na tej komórce. -/
theorem oneSite_square (m r q ε : ℝ) (A : LinkArray oneSite)
    (h : ∀ a x, gridLink q A a x = (ε : ℂ)) (P : DiracField oneSite) :
    diracWilsonH m r q A (diracWilsonH m r q A P) =
      (((m + 3*r*(1-ε))^2 : ℝ) : ℂ) • P := by
  rw [oneSite_hamiltonian m r q ε A h, oneSite_hamiltonian m r q ε A h]
  funext x
  simp only [betaSpin, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    pow_two, Complex.ofReal_mul, mul_smul]
  rfl

/-- Kwadrat chiralnego JR na całej przestrzeni stanów jednej komórki.
Łącze rzeczywiste daje tę samą fazę dla obu znaków ładunku. -/
theorem oneSite_JR_square {u : SeedPair} (hu : normSq u = 1) (m r gY q ε : ℝ)
    (A : LinkArray oneSite) (h : ∀ a x, gridLink q A a x = (ε : ℂ))
    (Ψ : DoubletField oneSite) :
    let H := jrDiracH m r gY (embed u q A) (fun _ => blochHiggs u)
    H (H Ψ) = (((m + 3*r*(1-ε))^2 + gY^2 : ℝ) : ℂ) • Ψ := by
  have hn (a : Fin 3) (x : Sites oneSite) : gridLink (-q) A a x = (ε : ℂ) := by
    have e : gridLink (-q) A a x = star (gridLink q A a x) := by
      rw [gridLink, gridLink, neg_mul, phase_neg]
    rw [e, h, Complex.star_def, Complex.conj_ofReal]
  obtain ⟨⟨P,D⟩, hPD, _⟩ := decomposition hu Ψ
  change join u P D = Ψ at hPD
  dsimp only
  rw [← hPD, jrDiracH_sq_join hu, oneSite_square m r (-q) ε A hn,
    oneSite_square m r q ε A h, Complex.ofReal_add, Complex.ofReal_pow gY,
    ← add_smul, ← add_smul]
  funext x
  exact (mix_smul u _ (P x) (D x)).symm

/-- Podobieństwo operatorów na tej kracie wymusza zniknięcie wyrazu
mieszanego. Dowód działa dla każdego izomorfizmu liniowego. -/
theorem realSplitAt_forces {u : SeedPair} (hu : normSq u = 1)
    {m r gY q ε : ℝ} {A : LinkArray oneSite} (h : ∀ a x, gridLink q A a x = (ε : ℂ))
    (hs : realSplitAt u m r gY q A) : (m + 3*r*(1-ε)) * gY = 0 := by
  obtain ⟨T, hT⟩ := hs
  let R := Prod.map (diracWilsonH (m + gY) r (-q) A) (diracWilsonH (m - gY) r q A)
  let c : ℂ := (((m + 3*r*(1-ε))^2 + gY^2 : ℝ) : ℂ)
  have he (p : DiracField oneSite × DiracField oneSite) : R (R p) = c • p := by
    apply T.injective
    rw [map_smul]
    have hsq := oneSite_JR_square hu m r gY q ε A h (T p)
    dsimp only at hsq
    rw [hT, hT] at hsq
    exact hsq
  let D : DiracField oneSite := fun _ => ((1,0),(0,0))
  have hd := congrArg Prod.snd (he (0,D))
  change diracWilsonH (m - gY) r q A (diracWilsonH (m - gY) r q A D) = c • D at hd
  rw [oneSite_square _ r q ε A h] at hd
  have hsc := congrArg (fun P : DiracField oneSite => (P 0).1.1) hd
  simp only [D, c, Pi.smul_apply, Prod.smul_fst, smul_eq_mul, mul_one] at hsc
  have hreal := Complex.ofReal_injective hsc
  nlinarith

/-- Dla każdego ustalonego q ≠ 0 wystarczy jedna komórka. Dwa potencjały
A = 0 i A = π/q wymuszają pełną klasyfikację również wtedy, gdy
izomorfizm przestrzeni stanów może zależeć od łączy. -/
theorem real_split_one_site_iff {u : SeedPair} (hu : normSq u = 1)
    (m r gY : ℝ) {q : ℝ} (hq : q ≠ 0) :
    (∀ A : LinkArray oneSite, realSplitAt u m r gY q A) ↔ gY = 0 ∨ (m = 0 ∧ r = 0) := by
  constructor
  · intro hs
    have h₀ (a : Fin 3) (x : Sites oneSite) :
        gridLink q 0 a x = ((1 : ℝ) : ℂ) := by rw [gridLink_zero, Complex.ofReal_one]
    let B : LinkArray oneSite := fun _ _ => Real.pi / q
    have hπ (a : Fin 3) (x : Sites oneSite) :
        gridLink q B a x = ((-1 : ℝ) : ℂ) := by
      unfold gridLink B
      rw [show q * (Real.pi / q) = Real.pi by field_simp, fourierPhase_eq, rot,
        Real.cos_pi, Real.sin_pi]
      simp
    have ha := realSplitAt_forces hu h₀ (hs 0)
    have hb := realSplitAt_forces hu hπ (hs B)
    by_cases hg : gY = 0
    · exact Or.inl hg
    have ha' := (mul_eq_zero.mp ha).resolve_right hg
    have hb' := (mul_eq_zero.mp hb).resolve_right hg
    exact Or.inr ⟨by linarith, by linarith⟩
  · intro h A
    exact realSplitAt_of_degenerate hu h q A

/-- Dwa węzły na osi 0, po jednym na pozostałych osiach.
Także ładunek zero widzi na tej kracie niezerowy człon Wilsona. -/
abbrev twoSites : Fin 3 → ℕ := fun a => (if a = 0 then 1 else 0) + 1

/-- Na tej kracie obaj sąsiedzi wzdłuż każdej osi są tym samym węzłem. -/
theorem twoSites_before (a : Fin 3) (x : Sites twoSites) : before a x = after a x := by
  have he : -(1 : Fin (twoSites a)) = 1 := by fin_cases a <;> decide
  simp only [before, after, sub_eq_add_neg, he]

/-- Podwójne przesunięcie wraca do węzła początkowego. -/
theorem twoSites_twice (x : Sites twoSites) : after 0 (after 0 x) = x := by
  rw [← twoSites_before 0 x, after_before]

/-- Dla A = 0 na dwóch węzłach pozostaje różnica Wilsona i masa. -/
theorem twoSites_hamiltonian (m r q : ℝ) (P : DiracField twoSites) (x : Sites twoSites) :
    diracWilsonH m r q 0 P x = (m : ℂ) • betaSpin (P x) +
      (r : ℂ) • (betaSpin (P x) - betaSpin (P (after 0 x))) := by
  have hc (a : Fin 3) (p : Sites twoSites → SeedPair) :
      covDiff q 0 a p x = 0 := by
    rw [covDiff, gridLink_zero, gridLink_zero, twoSites_before, star_one, sub_self, smul_zero]
  have hp (a : Fin 3) : pauli a 0 = 0 := by
    fin_cases a <;> simp [pauli, linearStep]
  have hk (s : ℝ) (p : Sites twoSites → SeedPair) :
      weylKin s q 0 p x = 0 := by simp only [weylKin, hc, hp, smul_zero, Finset.sum_const_zero]
  have ha (a : Fin 3) (ha : a ≠ 0) : after a x = x := by
    have h : x a + 1 = x a := by
      have hzero : (1 : Fin (twoSites a)) = 0 := by
        fin_cases a
        · exact False.elim (ha rfl)
        · decide
        · decide
      rw [hzero, add_zero]
    rw [after, h, Function.update_eq_self]
  have hw (p : Sites twoSites → SeedPair) :
      wilsonLap q 0 p x = (2 : ℂ) • (p x - p (after 0 x)) := by
    simp only [wilsonLap, Fin.sum_univ_three, gridLink_zero, star_one, one_smul,
      twoSites_before, ha 1 (by decide), ha 2 (by decide)]
    module
  apply Prod.ext <;>
    simp only [diracWilsonH, hk, massWilsonOp, hw, betaSpin, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Complex.ofReal_div,
      Complex.ofReal_ofNat] <;> module

/-- Jawny kwadrat części Wilsona przy zerowej masie. -/
theorem twoSites_square (r q : ℝ) (P : DiracField twoSites) (x : Sites twoSites) :
    diracWilsonH 0 r q 0 (diracWilsonH 0 r q 0 P) x =
      ((2 : ℂ) * (r : ℂ)^2) • (P x - P (after 0 x)) := by
  apply Prod.ext <;>
    simp only [twoSites_hamiltonian, twoSites_twice, betaSpin, Complex.ofReal_zero,
      zero_smul, zero_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub] <;> module

/-- Wzór na kwadrat całego chiralnego JR przy m = 0 i A = 0.
Pozostaje ważny dla dowolnego q, także dla q = 0. -/
theorem twoSites_JR_square {u : SeedPair} (hu : normSq u = 1) (r gY q : ℝ)
    (Ψ : DoubletField twoSites) (x : Sites twoSites) :
    let H := jrDiracH 0 r gY (embed u q (0 : LinkArray twoSites)) (fun _ => blochHiggs u)
    H (H Ψ) x = ((2 : ℂ) * (r : ℂ)^2) • (Ψ x - Ψ (after 0 x)) +
      (gY : ℂ)^2 • Ψ x := by
  obtain ⟨⟨P,D⟩, hPD, _⟩ := decomposition hu Ψ
  change join u P D = Ψ at hPD
  have hm (p d v w : DiracSpinor) :
      mix u p d - mix u v w = mix u (p-v) (d-w) := by
    funext i
    apply Prod.ext <;>
      simp only [mix, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, mixPair_sub]
  dsimp only
  rw [← hPD, jrDiracH_sq_join hu]
  simp only [join, Pi.add_apply, Pi.smul_apply, twoSites_square, hm, mix_add, mix_smul]

/-- Testowy stan antysymetryczny obu węzłów o dodatniej parzystości β. -/
def alternatingSpin : DiracField twoSites :=
  fun x => if x 0 = 0 then ((1,0),(1,0)) else ((-1,0),(-1,0))

/-- Antysymetryczny stan jest niezerowy. -/
theorem alternatingSpin_ne : alternatingSpin ≠ 0 := by
  intro h
  have he := congrArg (fun P : DiracField twoSites => (P 0).1.1) h
  exact one_ne_zero he

/-- Jego wartość własna to dokładnie m+2r dla każdego q. -/
theorem alternatingSpin_eigen (m r q : ℝ) :
    diracWilsonH m r q 0 alternatingSpin = ((m + 2*r : ℝ) : ℂ) • alternatingSpin := by
  funext x
  have hβ (y : Sites twoSites) : betaSpin (alternatingSpin y) = alternatingSpin y := by
    unfold alternatingSpin
    split <;> rfl
  have hf : alternatingSpin (after 0 x) = -alternatingSpin x := by
    unfold alternatingSpin after
    rw [Function.update_self]
    generalize x 0 = k
    fin_cases k <;> norm_num [twoSites]
  rw [twoSites_hamiltonian, hβ, hβ, hf, Pi.smul_apply]
  push_cast
  module

/-- Dopuszczalne kwadraty wartości własnych JR na dwóch węzłach.
Nie zakładamy, że wektor własny leży w jednej z dwu linii izospinu. -/
theorem twoSites_spectral {u : SeedPair} (hu : normSq u = 1) (r gY q w : ℝ)
    {Ψ : DoubletField twoSites} (hΨ : Ψ ≠ 0)
    (h : let H := jrDiracH 0 r gY (embed u q (0 : LinkArray twoSites)) (fun _ => blochHiggs u)
         H (H Ψ) = ((w : ℂ)^2) • Ψ) :
    w^2 = gY^2 ∨ w^2 = gY^2 + 4*r^2 := by
  let c := (w : ℂ)^2 - (gY : ℂ)^2
  let d := (2 : ℂ) * (r : ℂ)^2
  have he (x : Sites twoSites) : c • Ψ x = d • (Ψ x - Ψ (after 0 x)) := by
    have hh := congrFun h x
    rw [twoSites_JR_square hu, Pi.smul_apply] at hh
    rw [show c = (w : ℂ)^2 - (gY : ℂ)^2 from rfl, sub_smul, ← hh, add_sub_cancel_right]
  by_cases hc : c = 0
  · left
    apply Complex.ofReal_injective
    push_cast
    exact sub_eq_zero.mp hc
  by_cases hcd : c - 2*d = 0
  · right
    apply Complex.ofReal_injective
    push_cast
    unfold c d at hcd
    linear_combination hcd
  exfalso
  apply hΨ
  funext x
  have hsum : c • (Ψ x + Ψ (after 0 x)) = 0 := by
    rw [smul_add, he, he (after 0 x), twoSites_twice]
    module
  have hneg : Ψ (after 0 x) = -Ψ x :=
    eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp hsum).resolve_left hc)
  have hz : (c - 2*d) • Ψ x = 0 := by
    rw [sub_smul, he, hneg]
    module
  exact (smul_eq_zero.mp hz).resolve_left hcd

/-- Przy m = 0 obie rzeczywiste gałęzie na dwóch węzłach wymuszają
zanik r albo gY. Wynik nie wymaga naładowanego fermionu ani pola A. -/
theorem twoSites_forces {u : SeedPair} (hu : normSq u = 1) {r gY q : ℝ}
    (hs : realSplitAt u 0 r gY q (0 : LinkArray twoSites)) :
    r = 0 ∨ gY = 0 := by
  obtain ⟨T, hT⟩ := hs
  let R := Prod.map (diracWilsonH (0 + gY) r (-q) (0 : LinkArray twoSites))
    (diracWilsonH (0 - gY) r q (0 : LinkArray twoSites))
  have he (p : DiracField twoSites × DiracField twoSites) (hp : p ≠ 0)
      (w : ℝ) (hw : R p = (w : ℂ) • p) :
      w^2 = gY^2 ∨ w^2 = gY^2 + 4*r^2 := by
    refine twoSites_spectral hu r gY q w (Ψ := T p) (T.map_ne_zero_iff.mpr hp) ?_
    dsimp only
    rw [hT, hT]
    change T (R (R p)) = ((w : ℂ)^2) • T p
    have hp' : T (R p) = (w : ℂ) • T p := by rw [hw, map_smul]
    have hlin (c : ℂ) : R (c • p) = c • R p := by
      exact Prod.ext (diracWilsonH_smul _ _ _ _ _ _) (diracWilsonH_smul _ _ _ _ _ _)
    rw [hw, hlin, map_smul, hp', pow_two, mul_smul]
  have hP := he (alternatingSpin, 0) (by simp [alternatingSpin_ne]) (gY + 2*r) (by
    simp only [R, Prod.map, zero_add, alternatingSpin_eigen, dw_zero_input, Prod.smul_mk, smul_zero])
  have hD := he (0, alternatingSpin) (by simp [alternatingSpin_ne]) (-gY + 2*r) (by
    simp only [R, Prod.map, zero_sub, alternatingSpin_eigen, dw_zero_input, Prod.smul_mk, smul_zero])
  by_cases hr : r = 0
  · exact Or.inl hr
  by_cases hg : gY = 0
  · exact Or.inr hg
  have hrp : r*gY ≠ 0 := mul_ne_zero hr hg
  have ha := hP.resolve_right (fun h => hrp (by nlinarith))
  have hb := hD.resolve_right (fun h => hrp (by nlinarith))
  exact False.elim (hrp (by nlinarith))

/-- Klasyfikacja bez warunku q ≠ 0. Konieczność wynika już z pustego
potencjału na jednej i dwóch komórkach. Dopuszczamy różne izomorfizmy
dla różnych krat, a nawet dla różnych pól łączy. -/
theorem real_split_all_grids_iff {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ) :
    (∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (A : LinkArray n),
      realSplitAt u m r gY q A) ↔ gY = 0 ∨ (m = 0 ∧ r = 0) := by
  constructor
  · intro hs
    by_cases hg : gY = 0
    · exact Or.inl hg
    have h₀ (a : Fin 3) (x : Sites oneSite) : gridLink q 0 a x = ((1 : ℝ) : ℂ) := by
      rw [gridLink_zero, Complex.ofReal_one]
    have ha := (mul_eq_zero.mp (realSplitAt_forces hu h₀ (hs oneSite 0))).resolve_right hg
    have hm : m = 0 := by simpa using ha
    subst m
    exact Or.inr ⟨rfl, (twoSites_forces hu (hs twoSites 0)).resolve_right hg⟩
  · intro h n _ A
    exact realSplitAt_of_degenerate hu h q A

/-! ## Audyt zależności -/

#print axioms axial
#print axioms chiralDW
#print axioms chiralDW_explicit
#print axioms jrDiracH_join
#print axioms jrDiracH_conjugacy
#print axioms chiralDW_zero
#print axioms jrDiracH_zero
#print axioms diracWilsonH_neg_potential
#print axioms diracWilsonCurrent_neg_potential
#print axioms jrDiracH_zero_negA
#print axioms chiralDW_eq_real_iff
#print axioms real_split_iff
#print axioms real_operator_split_iff
#print axioms axialField
#print axioms axialField_sq
#print axioms axialField_linear
#print axioms diracWilsonH_anticomm_axial
#print axioms chiralDW_sq
#print axioms jrDiracH_sq_join
#print axioms chiralDW_local_continuity
#print axioms scalarYukawaH
#print axioms scalarYukawaH_join
#print axioms chiral_scalar_iff
#print axioms actSpinor_apply
#print axioms actSpinor_add
#print axioms actSpinor_smul
#print axioms jrInner_add
#print axioms jrInner_smul
#print axioms jrInner_sum
#print axioms onSpin
#print axioms SpinLinear
#print axioms onSpin_comm
#print axioms jrInner_tensor_adj
#print axioms betaSpin
#print axioms betaSpin_linear
#print axioms axial_linear
#print axioms betaSpin_hermitian
#print axioms axial_hermitian
#print axioms jrInner_self
#print axioms jrDensity_scale
#print axioms jrDensity_nonneg
#print axioms jrTotalNorm_pos
#print axioms jrDiracH_sq
#print axioms jrDiracH_norm_identity
#print axioms jrDiracH_gap
#print axioms jrDiracH_no_zero_mode
#print axioms rightPhase
#print axioms rightPhase_inverse
#print axioms rightPhase_inner
#print axioms polar_mass
#print axioms chiralDW_phase_defect
#print axioms chiralDW_no_Wilson
#print axioms jrDiracH_massless_rotated
#print axioms dw_zero_input
#print axioms chiralDW_zero_input
#print axioms pure_branches
#print axioms jrDiracH_local
#print axioms parallel_operator
#print axioms rightPhaseEquiv
#print axioms realSplitAt
#print axioms realSplitAt_of_degenerate
#print axioms oneSite
#print axioms oneSite_hamiltonian
#print axioms oneSite_square
#print axioms oneSite_JR_square
#print axioms realSplitAt_forces
#print axioms real_split_one_site_iff
#print axioms twoSites
#print axioms twoSites_before
#print axioms twoSites_twice
#print axioms twoSites_hamiltonian
#print axioms twoSites_square
#print axioms twoSites_JR_square
#print axioms alternatingSpin
#print axioms alternatingSpin_ne
#print axioms alternatingSpin_eigen
#print axioms twoSites_spectral
#print axioms twoSites_forces
#print axioms real_split_all_grids_iff

end SeedCore.L5_JRChiralReduction
