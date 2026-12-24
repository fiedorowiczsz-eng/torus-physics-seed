import SeedCore.L5_JRCurrent

/-!
# Globalna ewolucja osadzonego układu JR–Maxwella

Na skończonym torusie ewoluuje dublet i abelowe pole Maxwella.
Kierunek Higgsa jest stały. Pełne równania Yang–Millsa oraz własna
dynamika pola Higgsa pozostają poza zakresem. Dla gY = 0 i jednej
obsadzonej gałęzi odzyskujemy ewolucję Diraca–Wilsona z tłem.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace SeedCore.L5_EmbeddedJRMaxwell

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
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent

/-! ## Czas ciągły w sektorze z ograniczonym tłem -/

/-- Pochodna czterech składowych zespolonych zapisana w konwencji dynamiki 31B. -/
def SpinDeriv (P : ℝ → DiracSpinor) (v : DiracSpinor) (t : ℝ) : Prop :=
  HasDerivAt (fun s => (P s).1.1) v.1.1 t ∧
  HasDerivAt (fun s => (P s).1.2) v.1.2 t ∧
  HasDerivAt (fun s => (P s).2.1) v.2.1 t ∧
  HasDerivAt (fun s => (P s).2.2) v.2.2 t

/-- Pochodna ośmiu składowych dubletu. -/
def IsoDeriv (X : ℝ → IsoSpinor) (v : IsoSpinor) (t : ℝ) : Prop :=
  ∀ i, SpinDeriv (fun s => X s i) (v i) t

/-- Różniczkowanie stałej kombinacji liniowej spinorów. -/
theorem SpinDeriv.linear {P D : ℝ → DiracSpinor} {v w : DiracSpinor} {t : ℝ}
    (hP : SpinDeriv P v t) (hD : SpinDeriv D w t) (c d : ℂ) :
    SpinDeriv (fun s => c • P s + d • D s) (c • v + d • w) t := by
  exact ⟨(hP.1.const_mul c).add (hD.1.const_mul d),
    (hP.2.1.const_mul c).add (hD.2.1.const_mul d),
    (hP.2.2.1.const_mul c).add (hD.2.2.1.const_mul d),
    (hP.2.2.2.const_mul c).add (hD.2.2.2.const_mul d)⟩

/-- Różniczkowanie przez stałe działanie izospinu. -/
theorem IsoDeriv.act {X : ℝ → IsoSpinor} {v : IsoSpinor} {t : ℝ}
    (hX : IsoDeriv X v t) (M : Mat2) :
    IsoDeriv (fun s => isoActSpinor M (X s)) (isoActSpinor M v) t := by
  intro i
  simp only [actSpinor_apply]
  exact (hX 0).linear (hX 1) (M i 0) (M i 1)

/-- Równoważność pochodnych w obu stałych bazach. -/
theorem IsoDeriv.unitary_iff {M : Mat2} (hM : IsUnitaryMat M)
    (X : ℝ → IsoSpinor) (v : IsoSpinor) (t : ℝ) :
    IsoDeriv (fun s => isoActSpinor M (X s)) (isoActSpinor M v) t ↔ IsoDeriv X v t := by
  constructor
  · intro h
    simpa only [← actSpinor_mul, hM.1, actSpinor_one] using h.act Mᴴ
  · exact fun h => h.act M

/-- Dokładne rozdzielenie równań ewolucji również w kierunku odwrotnym. -/
theorem IsoDeriv.mix_iff {u : SeedPair} (hu : normSq u = 1)
    (P D : ℝ → DiracSpinor) (v w : DiracSpinor) (t : ℝ) :
    IsoDeriv (fun s => mix u (P s) (D s)) (mix u v w) t ↔
      SpinDeriv P v t ∧ SpinDeriv D w t := by
  simp only [mix_as_iso]
  rw [IsoDeriv.unitary_iff ⟨(frame_su2 hu).1, (frame_su2 hu).2.1⟩
    (fun s => ![P s,D s]) ![v,w] t]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨hp, hd⟩ i
    fin_cases i
    · exact hp
    · exact hd

section Dynamics
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Rzeczywiste równanie JR dla dowolnych, także zmiennych w czasie teł U i Φ. -/
def jrEvolution (m r gY : ℝ) (U : ℝ → NonAbelianLinks n 2)
    (Φ : ℝ → Sites n → Mat2) (Ψ : ℝ → DoubletField n) : Prop :=
  ∀ t x, IsoDeriv (fun s => Ψ s x) ((-Complex.I) • jrDiracH m r gY (U t) (Φ t) (Ψ t) x) t

/-- Dwie pełne, niezależne ewolucje w zadanym potencjale A(t).
Stałość u w czasie eliminuje dodatkowy człon od ruchomej bazy. -/
theorem jrEvolution_iff {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : ℝ → LinkArray n) (P D : ℝ → DiracField n) :
    jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u)
      (fun t => join u (P t) (D t)) ↔
    (∀ t x, SpinDeriv (fun s => P s x) ((-Complex.I) • chiralDW m r gY (-q) (A t) (P t) x) t) ∧
    (∀ t x, SpinDeriv (fun s => D s x) ((-Complex.I) • chiralDW m r (-gY) q (A t) (D t) x) t) := by
  simp only [jrEvolution, jrDiracH_join hu]
  simp only [join, mix_smul, IsoDeriv.mix_iff hu, forall_and]

/-- Jawnie ograniczony układ JR–Maxwella. Łącza pozostają w jednym
stabilizatorze i ewoluują według równań Maxwella z L4. Nie dopisujemy
równań ruchu dla poprzecznych składowych SU(2) ani dla pola Higgsa. -/
def embeddedJRMaxwell (u : SeedPair) (m r gY q : ℝ)
    (Ψ : ℝ → DoubletField n) (A E : ℝ → LinkArray n) : Prop :=
  jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u) Ψ ∧
  (∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t) ∧
  (∀ t a x, HasDerivAt (fun s => E s a x)
    (magnetic (A t) a x - jrChargeCurrent u r q (embed u q (A t)) (Ψ t) a x) t)

/-- Równoważność z układem dwóch gatunków L5. Kolejność D,P jest konieczna
dla +q,−q. Osobny przypadek jednego gatunku z tłem jest opisany w `restrictedFlow`. -/
theorem embeddedJRMaxwell_iff_twoSpecies {u : SeedPair} (hu : normSq u = 1) (m r q : ℝ)
    (A E : ℝ → LinkArray n) (P D : ℝ → DiracField n) :
    embeddedJRMaxwell u m r 0 q (fun t => join u (P t) (D t)) A E ↔
      DiracMaxwellTwoSpecies m r q D P A E := by
  rw [embeddedJRMaxwell, jrEvolution_iff hu]
  simp only [neg_zero, chiralDW_zero, jrCharge_twoSpecies hu, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩

/-- Równoważność dynamiczna dla każdego wejściowego dubletu, również gdy nie
podano jego składowych. Cechowanie i baza izospinu są ustalone w czasie. -/
theorem embeddedJRMaxwell_iff_all_fields {u : SeedPair} (hu : normSq u = 1) (m r q : ℝ)
    (A E : ℝ → LinkArray n) (Ψ : ℝ → DoubletField n) :
    embeddedJRMaxwell u m r 0 q Ψ A E ↔
      DiracMaxwellTwoSpecies m r q (fun t => ((fieldEquiv hu).symm (Ψ t)).2)
        (fun t => ((fieldEquiv hu).symm (Ψ t)).1) A E := by
  let P := fun t => ((fieldEquiv hu).symm (Ψ t)).1
  let D := fun t => ((fieldEquiv hu).symm (Ψ t)).2
  have he : (fun t => join u (P t) (D t)) = Ψ := by
    funext t
    exact (fieldEquiv hu).apply_symm_apply (Ψ t)
  exact (congrArg (fun X => embeddedJRMaxwell u m r 0 q X A E) he.symm).to_iff.trans
    (embeddedJRMaxwell_iff_twoSpecies hu m r q A E P D)

end Dynamics

/-! ## Obie czyste gałęzie i osadzenie trajektorii OneFlow -/

section Flow
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Ładunek +q zajmuje drugą linię. Pierwszą ustawiamy na zero,
a człon tła z więzu Gaussa pozostaje pełnoprawnym parametrem. -/
theorem embedded_single_iff {u : SeedPair} (hu : normSq u = 1) (m r q : ℝ)
    (A E : ℝ → LinkArray n) (P : ℝ → DiracField n) :
    embeddedJRMaxwell u m r 0 q (fun t => join u 0 (P t)) A E ↔
      DiracMaxwellDynamics m r q P A E := by
  have hz : ∀ t (x : Sites n), SpinDeriv (fun _ => 0)
      ((-Complex.I) • diracWilsonH m r (-q) (A t) 0 x) t := by
    intro t x
    rw [dw_zero_input, Pi.zero_apply, smul_zero]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  have hj (t : ℝ) : twoSpeciesCurrent r q (A t) (P t) 0 = diracWilsonCurrent r q (A t) (P t) := by
    funext a x
    rw [twoSpeciesCurrent, current_zero_input, Pi.zero_apply, Pi.zero_apply, sub_zero]
  rw [embeddedJRMaxwell_iff_twoSpecies hu m r q A E (fun _ => 0) P]
  simp only [DiracMaxwellTwoSpecies, hj]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hz, h.2⟩⟩

/-- Pełny stan w sektorze z ograniczonymi łączami. Zmienne A i E nadal są
rzeczywiste, a pole materii ma wszystkie osiem składowych zespolonych. -/
abbrev JRState (n : Fin 3 → ℕ) := DoubletField n × LinkArray n × LinkArray n

/-- Równoważność stanów obu gatunków i dubletu, z zamianą kolejności D,P. -/
def stateEquiv {u : SeedPair} (hu : normSq u = 1) : State2 n ≃ JRState n :=
  Equiv.prodCongr ((Equiv.prodComm _ _).trans (fieldEquiv hu)) (Equiv.refl _)

/-- Osadzenie stanu jednego gatunku z L4. -/
def liftState (u : SeedPair) (s : State n) : JRState n := (join u 0 s.1, s.2)

omit [∀ a, NeZero (n a)] in
/-- Oryginalny stan L4 jest jednoznacznie odzyskiwalny. -/
theorem liftState_injective {u : SeedPair} (hu : normSq u = 1) :
    Function.Injective (liftState (n := n) u) := by
  intro s t h
  exact Prod.ext ((join_inj hu).mp (congrArg Prod.fst h)).2 (congrArg (fun z : JRState n => z.2) h)

/-- Układ ewolucji z gY = 0 na funkcji stanu. -/
def restrictedDynamics (u : SeedPair) (m r q : ℝ) (s : ℝ → JRState n) : Prop :=
  embeddedJRMaxwell u m r 0 q (fun t => (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2)

/-- Istnienie i jednoznaczność rzeczywistej ewolucji w osadzonym sektorze,
dla dowolnego dubletu startowego. Korzystamy z twierdzenia Cauchy'ego L5. -/
theorem restricted_global {u : SeedPair} (hu : normSq u = 1) (m r q : ℝ) (s₀ : JRState n) :
    ∃! s : ℝ → JRState n, s 0 = s₀ ∧ restrictedDynamics u m r q s := by
  let e := stateEquiv (n := n) hu
  let y := e.symm s₀
  obtain ⟨z,⟨hz0,hz⟩,huniq⟩ :=
    twoSpecies_global_well_posed m r q y.1.1 y.1.2 y.2.1 y.2.2
  have hstart : z 0 = y := hz0
  refine ⟨fun t => e (z t), ⟨?_, ?_⟩, ?_⟩
  · exact (congrArg e hstart).trans (e.apply_symm_apply s₀)
  · exact (embeddedJRMaxwell_iff_twoSpecies hu m r q
      (fun t => (z t).2.1) (fun t => (z t).2.2)
      (fun t => (z t).1.2) (fun t => (z t).1.1)).mpr hz
  · rintro s ⟨hs0,hs⟩
    have hd := (embeddedJRMaxwell_iff_all_fields hu m r q
      (fun t => (s t).2.1) (fun t => (s t).2.2) (fun t => (s t).1)).mp hs
    have he : (fun t => e.symm (s t)) = z :=
      huniq _ ⟨congrArg e.symm hs0, hd⟩
    funext t
    exact (e.apply_symm_apply (s t)).symm.trans (congrArg e (congrFun he t))

/-- Więz Gaussa z dowolnym jawnie zadanym tłem b, także tym z wariantu B. -/
def jrGauss (u : SeedPair) (q : ℝ) (b : Sites n → ℝ) (s : JRState n) : Sites n → ℝ :=
  fun x => divergence s.2.2 x - (jrChargeDensity u q (s.1 x) - q * b x)

/-- Norma fermionowa całego stanu. -/
def jrTotalNorm (s : JRState n) : ℝ := ∑ x, jrDensity (s.1 x)

/-- Energia ograniczonego układu z gY = 0. -/
def jrTotalEnergy (u : SeedPair) (m r q : ℝ) (s : JRState n) : ℝ :=
  emEnergy s.2.1 s.2.2 + jrEnergy m r 0 (embed u q s.2.1) (fun _ => blochHiggs u) s.1

/-- Więz Gaussa z tłem zachowuje dokładną normalizację L4. -/
theorem jrGauss_lift {u : SeedPair} (hu : normSq u = 1) (q : ℝ) (b : Sites n → ℝ)
    (s : State n) :
    jrGauss u q b (liftState u s) = gaussDW q b s.1 s.2.2 := by
  funext x
  simp only [jrGauss, liftState, join, jrChargeDensity_mix hu, Pi.zero_apply, gaussDW]
  have h : diracDensity 0 = 0 := by simp [diracDensity, normSq]
  rw [h, sub_zero, mul_sub]

omit [∀ a, NeZero (n a)] in
/-- Norma włożonego stanu zachowuje normalizację jednego gatunku. -/
theorem jrTotalNorm_lift {u : SeedPair} (hu : normSq u = 1) (s : State n) :
    jrTotalNorm (liftState u s) = ∑ x, diracDensity (s.1 x) := by
  have h : diracDensity 0 = 0 := by simp [diracDensity, normSq]
  simp only [jrTotalNorm, liftState, join, jrDensity_mix hu, Pi.zero_apply, h, zero_add]

/-- Energia włożonego stanu zachowuje normalizację jednego gatunku. -/
theorem jrTotalEnergy_lift {u : SeedPair} (hu : normSq u = 1) (m r q : ℝ) (s : State n) :
    jrTotalEnergy u m r q (liftState u s) = totalEnergy m r q s.1 s.2.1 s.2.2 := by
  have hz : matterEnergy m r (-q) s.2.1 0 = 0 := by
    simp [matterEnergy, diracInner, pairInner]
  simp only [jrTotalEnergy, liftState, jrEnergy_twoSpecies hu, twoSpeciesTotalEnergy,
    hz, add_zero, totalEnergy]

/-- Pięć własności jednej trajektorii w sektorze JR. Wszystkie wielkości
po stronie dubletu zostały zdefiniowane przez operator JR i jego prądy. -/
def restrictedFlow (u : SeedPair) (m r q : ℝ) (b : Sites n → ℝ)
    (s₀ : JRState n) (s : ℝ → JRState n) : Prop :=
  s 0 = s₀ ∧ restrictedDynamics u m r q s ∧
  (∀ t, jrGauss u q b (s t) = 0) ∧
  (∀ t, jrTotalNorm (s t) = jrTotalNorm s₀) ∧
  (∀ t, jrTotalEnergy u m r q (s t) = jrTotalEnergy u m r q s₀)

/-- Port L5 dla L7. Prawa strona zawiera dokładnie pięć pól `OneFlow`
w kolejności start, dyn, gauss, norm, energy. Import L7 nie jest potrzebny. -/
theorem lift_oneFlow_iff {u : SeedPair} (hu : normSq u = 1) (m r q : ℝ)
    (b : Sites n → ℝ) (s₀ : State n) (s : ℝ → State n) :
    restrictedFlow u m r q b (liftState u s₀) (fun t => liftState u (s t)) ↔
      s 0 = s₀ ∧
      DiracMaxwellDynamics m r q
        (fun t => (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2) ∧
      (∀ t, gaussDW q b (s t).1 (s t).2.2 = 0) ∧
      (∀ t, (∑ x, diracDensity ((s t).1 x)) = ∑ x, diracDensity (s₀.1 x)) ∧
      (∀ t, totalEnergy m r q (s t).1 (s t).2.1 (s t).2.2 =
        totalEnergy m r q s₀.1 s₀.2.1 s₀.2.2) := by
  have hd : restrictedDynamics u m r q (fun t => liftState u (s t)) ↔
      DiracMaxwellDynamics m r q
        (fun t => (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2) :=
    embedded_single_iff hu m r q _ _ _
  simp only [restrictedFlow, hd, (liftState_injective hu).eq_iff,
    jrGauss_lift hu, jrTotalNorm_lift hu, jrTotalEnergy_lift hu]

/-- Dla każdego dopuszczalnego startu z L4 istnieje podniesiona trajektoria
spełniająca pięć praw. Jest ona jedyna nawet wśród wszystkich rozwiązań
ograniczonego układu dubletowego o tym starcie, bez postulowania z góry,
że pierwsza linia pozostaje pusta. -/
theorem lifted_flow_unique {u : SeedPair} (hu : normSq u = 1) (m r q : ℝ)
    (b : Sites n → ℝ) (s₀ : State n) (h0 : gaussDW q b s₀.1 s₀.2.2 = 0) :
    ∃ s : ℝ → State n,
      restrictedFlow u m r q b (liftState u s₀) (fun t => liftState u (s t)) ∧
      ∀ X : ℝ → JRState n, X 0 = liftState u s₀ → restrictedDynamics u m r q X →
        X = fun t => liftState u (s t) := by
  obtain ⟨s,⟨hs,hd⟩,_⟩ := diracMaxwell_global_well_posed m r q s₀.1 s₀.2.1 s₀.2.2
  have hstart : s 0 = s₀ := hs
  have hflow : restrictedFlow u m r q b (liftState u s₀) (fun t => liftState u (s t)) := by
    refine (lift_oneFlow_iff hu m r q b s₀ s).mpr ⟨hstart, hd, ?_, ?_, ?_⟩
    · intro t
      rw [gaussDW_conserved m r q b _ _ _ hd t 0, hstart, h0]
    · intro t
      rw [totalNorm_conserved m r q _ _ _ hd t 0, hstart]
    · intro t
      rw [totalEnergy_conserved m r q _ _ _ hd t 0, hstart]
  exact ⟨s, hflow, fun X hx hX =>
    (restricted_global hu m r q (liftState u s₀)).unique ⟨hx, hX⟩ ⟨hflow.1, hflow.2.1⟩⟩

end Flow

/-! ## Równania ciągłości w czasie i więz Gaussa także przy niezerowej Yukawie -/

/-- Reguła iloczynu dla dwóch różniczkowalnych spinorów Diraca. -/
theorem SpinDeriv.inner {P D : ℝ → DiracSpinor} {v w : DiracSpinor} {t : ℝ}
    (hP : SpinDeriv P v t) (hD : SpinDeriv D w t) :
    HasDerivAt (fun s => diracInner (P s) (D s))
      (diracInner v (D t) + diracInner (P t) w) t := by
  refine (((hP.1.star.mul hD.1).add (hP.2.1.star.mul hD.2.1)).add
    ((hP.2.2.1.star.mul hD.2.2.1).add (hP.2.2.2.star.mul hD.2.2.2))).congr_deriv ?_
  simp only [diracInner, pairInner]
  ring

/-- Reguła iloczynu dla dwóch różniczkowalnych dubletów. -/
theorem IsoDeriv.inner {X Y : ℝ → IsoSpinor} {v w : IsoSpinor} {t : ℝ}
    (hX : IsoDeriv X v t) (hY : IsoDeriv Y w t) :
    HasDerivAt (fun s => jrInner (X s) (Y s)) (jrInner v (Y t) + jrInner (X t) w) t := by
  unfold jrInner
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hX i).inner (hY i)).congr_deriv Finset.sum_add_distrib

/-- Symetria hermitowska iloczynu JR. -/
theorem jrInner_conj (X Y : IsoSpinor) : star (jrInner X Y) = jrInner Y X := by
  simp only [jrInner, diracInner, star_sum, star_add, pairInner_conj]

/-- Pochodna gęstości w dowolnym stałym hermitowskim kierunku K, gdy
pochodna stanu jest równa −iY. -/
theorem IsoDeriv.observable {X : ℝ → IsoSpinor} {Y : IsoSpinor} {t : ℝ}
    (hX : IsoDeriv X ((-Complex.I) • Y) t) {K : Mat2} (hK : Kᴴ = K) :
    HasDerivAt (fun s => (jrInner (X s) (isoActSpinor K (X s))).re)
      (2 * (jrInner (isoActSpinor K (X t)) Y).im) t := by
  have he (V : IsoSpinor) :
      jrInner V (isoActSpinor K (X t)) = star (jrInner (X t) (isoActSpinor K V)) := by
    rw [jrInner_adj, hK, jrInner_conj]
  have h := hX.inner (hX.act K)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).congr_deriv ?_
  simp only [Complex.reCLM_apply, he, jrInner_adj, hK, jrInner_smul,
    Complex.star_def, Complex.add_re, Complex.conj_re, Complex.mul_re,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

section Rates
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Równanie ciągłości liczby w czasie dla rzeczywistego `jrDiracH` z
dowolnym zmiennym w czasie tłem i hermitowskim polem Higgsa. -/
theorem jrNumber_rate {m r gY : ℝ} {U : ℝ → NonAbelianLinks n 2}
    {Φ : ℝ → Sites n → Mat2} {Ψ : ℝ → DoubletField n}
    (hd : jrEvolution m r gY U Φ Ψ) (hΦ : ∀ t x, (Φ t x)ᴴ = Φ t x)
    (t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => jrDensity (Ψ s x))
      (-divergence (jrNumberCurrent r (U t) (Ψ t)) x) t := by
  have h := (hd t x).observable (Matrix.conjTranspose_one (n := Fin 2) (α := ℂ))
  simp only [actSpinor_one, jrInner_self, Complex.ofReal_re] at h
  exact h.congr_deriv (eq_neg_of_add_eq_zero_left
    (jrNumber_continuity m r gY (U t) (Φ t) (hΦ t) (Ψ t) x))

/-- Kowariantny bilans izospinu w czasie dla dowolnych unitarnych łączy.
Komutator z Φ jest jedynym lokalnym źródłem w tym równaniu. -/
theorem jrCurrent_ward_rate {K : Mat2} (hK : Kᴴ = K) {m r gY : ℝ}
    {U : ℝ → NonAbelianLinks n 2} {Φ : ℝ → Sites n → Mat2} {Ψ : ℝ → DoubletField n}
    (hd : jrEvolution m r gY U Φ Ψ) (hU : ∀ t a x, IsUnitaryMat (U t a x))
    (hΦ : ∀ t x, (Φ t x)ᴴ = Φ t x) (t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => (jrInner (Ψ s x) (isoActSpinor K (Ψ s x))).re)
      (gY * (jrInner (Ψ t x)
        (isoActSpinor (K * Φ t x - Φ t x * K) (onSpin axial (Ψ t x)))).im -
        jrCovDiv K r (U t) (Ψ t) x) t :=
  ((hd t x).observable hK).congr_deriv
    (eq_sub_iff_add_eq.mpr (jrCurrent_ward hK m r gY (U t) (hU t) (Φ t) (hΦ t) (Ψ t) x))

/-- Czasowe równanie ciągłości ładunku po redukcji, także przy gY ≠ 0. -/
theorem jrCharge_rate {u : SeedPair} (hu : normSq u = 1) {m r gY q : ℝ}
    {A : ℝ → LinkArray n} {Ψ : ℝ → DoubletField n}
    (hd : jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u) Ψ)
    (t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => jrChargeDensity u q (Ψ s x))
      (-divergence (jrChargeCurrent u r q (embed u q (A t)) (Ψ t)) x) t := by
  have h := ((hd t x).observable (blochHiggs_hermitian u)).const_mul (-q)
  exact h.congr_deriv (eq_neg_of_add_eq_zero_left (jrCharge_continuity hu m r gY q (A t) (Ψ t) x))

/-- Całkowity ładunek jest zachowany dla każdej trajektorii JR w osadzonym
tle. Nie trzeba zakładać równań ewolucji dla A. -/
theorem jrCharge_conserved {u : SeedPair} (hu : normSq u = 1) {m r gY q : ℝ}
    {A : ℝ → LinkArray n} {Ψ : ℝ → DoubletField n}
    (hd : jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u) Ψ)
    (s t : ℝ) :
    (∑ x, jrChargeDensity u q (Ψ s x)) = ∑ x, jrChargeDensity u q (Ψ t x) := by
  have h (τ : ℝ) : HasDerivAt (fun v => ∑ x, jrChargeDensity u q (Ψ v x)) 0 τ := by
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      jrCharge_rate hu hd τ x).congr_deriv ?_
    rw [Finset.sum_neg_distrib, divergence_sum, neg_zero]
  exact is_const_of_deriv_eq_zero (fun τ => (h τ).differentiableAt) (fun τ => (h τ).deriv) s t

/-- Zachowanie więzu Gaussa na dowolnej istniejącej trajektorii ograniczonego
układu JR–Maxwella, dla dowolnego gY i dowolnego nieruchomego tła b. -/
theorem jrGauss_conserved {u : SeedPair} (hu : normSq u = 1) {m r gY q : ℝ}
    {A E : ℝ → LinkArray n} {Ψ : ℝ → DoubletField n}
    (hd : embeddedJRMaxwell u m r gY q Ψ A E) (b : Sites n → ℝ) (s t : ℝ) :
    jrGauss u q b (Ψ s, A s, E s) = jrGauss u q b (Ψ t, A t, E t) := by
  funext x
  have h (τ : ℝ) : HasDerivAt (fun v => jrGauss u q b (Ψ v, A v, E v) x) 0 τ := by
    let J := jrChargeCurrent u r q (embed u q (A τ)) (Ψ τ)
    have hdiv : HasDerivAt (fun v => divergence (E v) x)
        (divergence (magnetic (A τ) - J) x) τ := by
      exact HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
        (hd.2.2 τ a x).sub (hd.2.2 τ a (before a x))
    have hsub : divergence (magnetic (A τ) - J) x =
        divergence (magnetic (A τ)) x - divergence J x := by
      unfold divergence diff
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Pi.sub_apply]
      ring
    rw [hsub, divergence_magnetic, zero_sub] at hdiv
    exact (hdiv.sub ((jrCharge_rate hu hd.1 τ x).sub_const (q * b x))).congr_deriv (sub_self _)
  exact is_const_of_deriv_eq_zero (fun τ => (h τ).differentiableAt) (fun τ => (h τ).deriv) s t

end Rates

/-! ## Praca prądu przy dowolnym gY -/

/-- Zapis składowych jest równoważny pochodnej w przestrzeni spinorów. -/
theorem SpinDeriv.iff_vector {P : ℝ → DiracSpinor} {v : DiracSpinor} {t : ℝ} :
    SpinDeriv P v t ↔ HasDerivAt P v t := by
  constructor
  · intro h
    exact (h.1.prodMk h.2.1).prodMk (h.2.2.1.prodMk h.2.2.2)
  · intro h
    have hL := (ContinuousLinearMap.fst ℝ SeedPair SeedPair).hasFDerivAt.comp_hasDerivAt t h
    have hR := (ContinuousLinearMap.snd ℝ SeedPair SeedPair).hasFDerivAt.comp_hasDerivAt t h
    exact ⟨(ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hL,
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hL,
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hR,
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hR⟩

/-- Różniczkowanie przez dowolną stałą zespoloną macierz spinową. -/
theorem IsoDeriv.onSpin {X : ℝ → IsoSpinor} {v : IsoSpinor} {t : ℝ}
    (hX : IsoDeriv X v t) {F : DiracSpinor → DiracSpinor} (hF : SpinLinear F) :
    IsoDeriv (fun s => onSpin F (X s)) (onSpin F v) t := by
  let L : DiracSpinor →ₗ[ℂ] DiracSpinor :=
    { toFun := F
      map_add' := fun p d => by simpa only [one_smul] using hF 1 1 p d
      map_smul' := fun c p => by simpa only [zero_smul, add_zero, RingHom.id_apply] using hF c 0 p p }
  intro i
  exact SpinDeriv.iff_vector.mpr
    ((L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (SpinDeriv.iff_vector.mp (hX i)))

/-- Reguła sumy dla dubletów. -/
theorem IsoDeriv.add {X Y : ℝ → IsoSpinor} {v w : IsoSpinor} {t : ℝ}
    (hX : IsoDeriv X v t) (hY : IsoDeriv Y w t) :
    IsoDeriv (fun s => X s + Y s) (v + w) t := by
  intro i
  exact SpinDeriv.iff_vector.mpr ((SpinDeriv.iff_vector.mp (hX i)).add
    (SpinDeriv.iff_vector.mp (hY i)))

/-- Stały mnożnik zespolony w ewolucji dubletu. -/
theorem IsoDeriv.smul {X : ℝ → IsoSpinor} {v : IsoSpinor} {t : ℝ}
    (hX : IsoDeriv X v t) (c : ℂ) :
    IsoDeriv (fun s => c • X s) (c • v) t := by
  intro i
  simpa only [Pi.smul_apply, zero_smul, add_zero] using (hX i).linear (hX i) c 0

section Work
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Przy zamrożonym tle różniczkowanie komutuje z całym operatorem JR. -/
theorem jrDeriv_frozen (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    {Ψ : ℝ → DoubletField n} {v : DoubletField n} {t : ℝ}
    (h : ∀ x, IsoDeriv (fun s => Ψ s x) (v x) t) (x : Sites n) :
    IsoDeriv (fun s => jrDiracH m r gY U Φ (Ψ s) x) (jrDiracH m r gY U Φ v x) t := by
  have ha (a : Fin 3) :=
    (((h (after a x)).onSpin (hop_linear r 1 a)).act (U a x)).add
      (((h (before a x)).onSpin (hop_linear r (-1) a)).act (U a (before a x))ᴴ)
  simp only [jrDiracH_hopping, onsite, Fin.sum_univ_three]
  exact ((((h x).onSpin betaSpin_linear).smul _).add
    ((((h x).onSpin axial_linear).act _).smul _)).add (((ha 0).add (ha 1) |>.add (ha 2)).smul _)

/-- Ewolucja fermionu nie zmienia w pierwszym rzędzie energii obliczanej
z łączami i polem Higgsa zamrożonymi w chwili t. -/
theorem jrEnergy_frozen_rate {m r gY : ℝ} {U : ℝ → NonAbelianLinks n 2}
    {Φ : ℝ → Sites n → Mat2} {Ψ : ℝ → DoubletField n}
    (hd : jrEvolution m r gY U Φ Ψ) (t : ℝ) (hΦ : ∀ x, (Φ t x)ᴴ = Φ t x) :
    HasDerivAt (fun s => jrEnergy m r gY (U t) (Φ t) (Ψ s)) 0 t := by
  let H := jrDiracH m r gY (U t) (Φ t)
  let v := (-Complex.I) • H (Ψ t)
  have hv : ∀ x, IsoDeriv (fun s => Ψ s x) (v x) t := hd t
  have hsum : HasDerivAt (fun s => ∑ x, jrInner (Ψ s x) (H (Ψ s) x))
      (∑ x, (jrInner (v x) (H (Ψ t) x) + jrInner (Ψ t x) (H v x))) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      (hv x).inner (jrDeriv_frozen m r gY (U t) (Φ t) hv x)
  have hh : (∑ x, jrInner (Ψ t x) (H v x)) = ∑ x, jrInner (H (Ψ t) x) (v x) :=
    jrDiracH_hermitian m r gY (U t) (Φ t) hΦ (Ψ t) v
  have hz : (∑ x, (jrInner (v x) (H (Ψ t) x) + jrInner (Ψ t x) (H v x))) = 0 := by
    rw [Finset.sum_add_distrib, hh, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← jrInner_conj (H (Ψ t) x) (v x)]
    simp only [v, Pi.smul_apply, jrInner_smul, jrInner_self, star_mul', star_neg,
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_neg, neg_mul, add_neg_cancel]
  rw [hz] at hsum
  simpa only [jrEnergy, H, Function.comp_def, Complex.reCLM_apply, Complex.re_sum,
    Complex.zero_re] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hsum

/-- Reguła łańcuchowa dla dowolnego kierunku zmiany jednego łącza.
Tylko prędkość kąta mnoży prąd, także gdy oba końce łącza ewoluują. -/
theorem jrBond_work (K : Mat2) (r : ℝ) (U : NonAbelianLinks n 2)
    {Ψ : ℝ → DoubletField n} {v : DoubletField n} {t : ℝ}
    (h : ∀ x, IsoDeriv (fun s => Ψ s x) (v x) t)
    {θ : ℝ → ℝ} {w : ℝ} (hθ : HasDerivAt θ w t) (h0 : θ t = 0)
    (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun s => (jrBond r a (turn K (θ s) * U a x)
      (Ψ s x) (Ψ s (after a x))).re - (bondAt r U (Ψ s) a x).re)
      (w * jrCurrent K r U (Ψ t) a x) t := by
  let B := fun (M : Mat2) (s : ℝ) => jrBond r a M (Ψ s x) (Ψ s (after a x))
  have hB (M : Mat2) : DifferentiableAt ℝ (B M) t :=
    ((h x).inner (((h (after a x)).onSpin (hop_linear r 1 a)).act M)).differentiableAt
  have hf : DifferentiableAt ℝ (fun s => (B (U a x) s).re) t :=
    Complex.reCLM.differentiableAt.comp t (hB _)
  have hg : DifferentiableAt ℝ (fun s => (Complex.I * B (K * U a x) s).re) t :=
    Complex.reCLM.differentiableAt.comp t (((hB (K * U a x)).hasDerivAt.const_mul Complex.I).differentiableAt)
  have he (s : ℝ) :
      (jrBond r a (turn K (θ s) * U a x) (Ψ s x) (Ψ s (after a x))).re -
        (bondAt r U (Ψ s) a x).re =
        (Real.cos (θ s) - 1) * (B (U a x) s).re +
          Real.sin (θ s) * (Complex.I * B (K * U a x) s).re := by
    rw [turn, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      jrBond_linear, mul_assoc]
    simp only [B, bondAt, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, sub_mul, one_mul]
    ring
  simp only [he]
  refine (((hθ.cos.sub_const 1).mul hf.hasDerivAt).add
    (hθ.sin.mul hg.hasDerivAt)).congr_deriv ?_
  simp only [h0, Real.cos_zero, Real.sin_zero, sub_self, zero_mul, one_mul, neg_zero,
    add_zero, zero_add, jrCurrent_eval, B]

/-- Praca odpowiadająca jednoczesnej zmianie wszystkich łączy. -/
theorem jrEnergy_links_rate {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (Φ : Sites n → Mat2) {Ψ : ℝ → DoubletField n} {v : DoubletField n}
    {A : ℝ → LinkArray n} {dA : LinkArray n} {t : ℝ}
    (hΨ : ∀ x, IsoDeriv (fun s => Ψ s x) (v x) t)
    (hA : ∀ a x, HasDerivAt (fun s => A s a x) (dA a x) t) :
    HasDerivAt (fun s => jrEnergy m r gY (embed u q (A s)) Φ (Ψ s) -
      jrEnergy m r gY (embed u q (A t)) Φ (Ψ s))
      (∑ a, ∑ x, -(dA a x) * jrChargeCurrent u r q (embed u q (A t)) (Ψ t) a x) t := by
  simp only [jrEnergy_decomp, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ => ?_
  let θ := fun s => q * (A s a x - A t a x)
  have hθ : HasDerivAt θ (q * dA a x) t := ((hA a x).sub_const (A t a x)).const_mul q
  have he (s : ℝ) : turn (blochHiggs u) (θ s) * embed u q (A t) a x = embed u q (A s) a x := by
    rw [turn_hopf hu, embed, embed, hopf_add hu]
    congr 1
    unfold θ
    ring
  have hb := jrBond_work (blochHiggs u) r (embed u q (A t)) hΨ hθ (by simp [θ]) a x
  simp only [he] at hb
  refine hb.congr_deriv ?_
  rw [jrCharge_eq_axis hu]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Praca pełnego prądu ładunku na materii w ruchomym tle abelowym.
Potrzebne jest równanie dla Ψ i prędkość potencjału, bez równania dla E. -/
theorem jrEnergy_work {u : SeedPair} (hu : normSq u = 1) {m r gY q : ℝ}
    {A : ℝ → LinkArray n} {E : LinkArray n} {Ψ : ℝ → DoubletField n}
    (hd : jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u) Ψ)
    (t : ℝ) (hA : ∀ a x, HasDerivAt (fun s => A s a x) (-E a x) t) :
    HasDerivAt (fun s => jrEnergy m r gY (embed u q (A s)) (fun _ => blochHiggs u) (Ψ s))
      (∑ a, ∑ x, E a x * jrChargeCurrent u r q (embed u q (A t)) (Ψ t) a x) t := by
  have hf := jrEnergy_frozen_rate hd t (fun _ => blochHiggs_hermitian u)
  have hl := jrEnergy_links_rate hu m r gY q (fun _ => blochHiggs u)
    (A := A) (Ψ := Ψ) (v := (-Complex.I) • jrDiracH m r gY (embed u q (A t))
      (fun _ => blochHiggs u) (Ψ t)) (dA := -E) (t := t) (hd t) hA
  simpa only [Pi.neg_apply, neg_neg, sub_add_cancel, add_zero] using hl.fun_add hf

/-- Różniczka energii elektromagnetycznej z L4 dla dowolnych prędkości.
Tożsamość wariacyjna dla strumienia ustala orientację pola magnetycznego. -/
theorem emEnergy_differential {A E : ℝ → LinkArray n} {dA dE : LinkArray n} {t : ℝ}
    (hA : ∀ a x, HasDerivAt (fun s => A s a x) (dA a x) t)
    (hE : ∀ a x, HasDerivAt (fun s => E s a x) (dE a x) t) :
    HasDerivAt (fun s => emEnergy (A s) (E s))
      ((∑ a, ∑ x, E t a x * dE a x) + ∑ a, ∑ x, dA a x * magnetic (A t) a x) t := by
  have hf (a b : Fin 3) (x : Sites n) :
      HasDerivAt (fun s => flux (A s) a b x) (flux dA a b x) t :=
    (((hA a x).add (hA b (after a x))).sub (hA a (after b x))).sub (hA b x)
  rw [magnetic_variation_identity]
  unfold emEnergy
  refine HasDerivAt.fun_add ?_ ?_
  · refine ((HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun x _ => (hE a x).fun_pow 2).div_const 2).congr_deriv ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  · refine ((HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      (((hf 0 1 x).fun_pow 2).add ((hf 0 2 x).fun_pow 2)).add
        ((hf 1 2 x).fun_pow 2)).div_const 2).congr_deriv ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring

/-- Ubytek energii elektromagnetycznej to dokładnie praca prądu JR. -/
theorem jrEM_work {u : SeedPair} {m r gY q : ℝ}
    {A E : ℝ → LinkArray n} {Ψ : ℝ → DoubletField n}
    (hd : embeddedJRMaxwell u m r gY q Ψ A E) (t : ℝ) :
    HasDerivAt (fun s => emEnergy (A s) (E s))
      (-(∑ a, ∑ x, E t a x * jrChargeCurrent u r q (embed u q (A t)) (Ψ t) a x)) t := by
  refine (emEnergy_differential (A := A) (E := E) (dA := -E t)
    (dE := magnetic (A t) - jrChargeCurrent u r q (embed u q (A t)) (Ψ t))
    (t := t) (hd.2.1 t) (hd.2.2 t)).congr_deriv ?_
  simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.sub_apply, Pi.neg_apply]
  ring

/-- Łączna energia dla dowolnego gY. Przy gY = 0 jest to definicyjnie
energia z `jrTotalEnergy`, z pełnym wkładem obu linii i pojedynczym polem Maxwella. -/
def jrCoupledEnergy (u : SeedPair) (m r gY q : ℝ) (s : JRState n) : ℝ :=
  emEnergy s.2.1 s.2.2 + jrEnergy m r gY (embed u q s.2.1) (fun _ => blochHiggs u) s.1

/-- Ścisłe zachowanie energii rzeczywistego chiralnego układu
ograniczonego, dla wszystkich rozwiązań i każdego sprzężenia Yukawy. -/
theorem jrCoupledEnergy_conserved {u : SeedPair} (hu : normSq u = 1) {m r gY q : ℝ}
    {A E : ℝ → LinkArray n} {Ψ : ℝ → DoubletField n}
    (hd : embeddedJRMaxwell u m r gY q Ψ A E) (s t : ℝ) :
    jrCoupledEnergy u m r gY q (Ψ s, A s, E s) =
      jrCoupledEnergy u m r gY q (Ψ t, A t, E t) := by
  have h (τ : ℝ) : HasDerivAt (fun v => jrCoupledEnergy u m r gY q (Ψ v, A v, E v)) 0 τ :=
    ((jrEM_work hd τ).add
      (jrEnergy_work hu (E := E τ) hd.1 τ (hd.2.1 τ))).congr_deriv (neg_add_cancel _)
  exact is_const_of_deriv_eq_zero (fun τ => (h τ).differentiableAt) (fun τ => (h τ).deriv) s t

end Work

/-! ## Globalna dynamika w sektorze chiralnym dla dowolnego sprzężenia -/

section ChiralCauchy

open scoped Topology NNReal
open Set Metric
open SeedCore.L4_DiracWilsonWellPosed (diracWilsonCurrent_pointwise_bound
  state_norm_le_of_energy emPotEnergy)

/-- Różniczkowanie pary w iloczynie kartezjańskim nad ciałem liczb rzeczywistych. -/
theorem derivative_prod_iff {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (s : ℝ → X × Y) (v : X × Y) (t : ℝ) :
    HasDerivAt s v t ↔ HasDerivAt (fun τ => (s τ).1) v.1 t ∧
      HasDerivAt (fun τ => (s τ).2) v.2 t := by
  constructor
  · intro h
    exact ⟨(ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivAt t h,
      (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.comp_hasDerivAt t h⟩
  · rintro ⟨h₁,h₂⟩
    exact h₁.prodMk h₂

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Pole wektorowe w kolejności D,P z L5. Pole Maxwella ma ten sam prąd
co przy gY = 0. Cała zmiana prędkości to liniowa poprawka w części materii. -/
def chiralSpeed (m r gY q : ℝ) (s : State2 n) : State2 n :=
  (((-Complex.I) • chiralDW m r (-gY) q s.2.1 s.1.1,
    (-Complex.I) • chiralDW m r gY (-q) s.2.1 s.1.2), (speed2 m r q s).2)

/-- Gładkość C¹ pola wektorowego wynika z twierdzenia 31B dla dwóch gatunków
oraz liniowości dodatkowego członu chiralnego. -/
theorem chiralSpeed_contDiff (m r gY q : ℝ) : ContDiff ℝ 1 (chiralSpeed (n := n) m r gY q) := by
  have he : chiralSpeed (n := n) m r gY q = fun s =>
      speed2 m r q s + (((-Complex.I) • ((-gY : ℝ) : ℂ) • axialField s.1.1,
        (-Complex.I) • (gY : ℂ) • axialField s.1.2), 0) := by
    funext s
    refine Prod.ext (Prod.ext ?_ ?_) (by simp only [chiralSpeed, Prod.snd_add, add_zero])
    all_goals
      funext x
      simp only [chiralSpeed, chiralDW, speed2, axialField, Prod.fst_add, Prod.snd_add,
        Pi.smul_apply, Pi.add_apply, smul_add]
      rfl
  rw [he]
  refine (speed2_contDiff m r q).add (ContDiff.prodMk (ContDiff.prodMk ?_ ?_) contDiff_const)
  all_goals
    refine contDiff_pi.mpr fun x => ?_
    simp only [Pi.smul_apply, axialField, axial]
    fun_prop

/-- Przejście między równaniem różniczkowym na stanie pary a pełnym
ograniczonym układem JR–Maxwella dla każdego gY. -/
theorem chiralSpeed_iff_embedded {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (s : ℝ → State2 n) :
    (∀ t, HasDerivAt s (chiralSpeed m r gY q (s t)) t) ↔
      embeddedJRMaxwell u m r gY q (fun t => (stateEquiv hu (s t)).1)
        (fun t => (s t).2.1) (fun t => (s t).2.2) := by
  change _ ↔ embeddedJRMaxwell u m r gY q (fun t => join u (s t).1.2 (s t).1.1)
    (fun t => (s t).2.1) (fun t => (s t).2.2)
  rw [embeddedJRMaxwell, jrEvolution_iff hu]
  simp only [jrCharge_twoSpecies hu, Pi.smul_apply, smul_eq_mul, SpinDeriv.iff_vector,
    derivative_prod_iff, hasDerivAt_pi, chiralSpeed, speed2, Pi.neg_apply]
  constructor
  · intro h
    exact ⟨⟨fun t => (h t).1.2, fun t => (h t).1.1⟩, fun t => (h t).2.1, fun t => (h t).2.2⟩
  · rintro ⟨⟨hP,hD⟩,hA,hE⟩ t
    exact ⟨⟨hD t,hP t⟩,hA t,hE t⟩

omit [∀ a, NeZero (n a)] in
/-- Norma supremum pojedynczego pola jest ograniczona pierwiastkiem
z sumy gęstości, również na niejednorodnej kracie. -/
theorem field_bound (P : DiracField n) :
    ‖P‖ ≤ Real.sqrt (∑ x, diracDensity (P x)) := by
  have h := (norm_fst_le ((P, 0, 0) : State n)).trans (state_norm_le_of_energy _)
  simpa [emPotEnergy] using h

/-- Stały w przestrzeni czynnik η w równaniu dla jednego gatunku
nie zmienia zachowania normy. Może zależeć od czasu i całego stanu. -/
theorem chiral_scaled_rate (m r g q η : ℝ) (A : LinkArray n)
    (P : ℝ → DiracField n) (t : ℝ)
    (h : HasDerivAt P (η • (-Complex.I) • chiralDW m r g q A (P t)) t) :
    HasDerivAt (fun τ => ∑ x, diracDensity (P τ x)) 0 t := by
  have hx (x : Sites n) : HasDerivAt (fun τ => diracDensity (P τ x))
      (η * (-divergence (diracWilsonCurrent r q A (P t)) x)) t := by
    have hp := SpinDeriv.iff_vector.mpr (hasDerivAt_pi.mp h x)
    have hi := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hp.inner hp)
    simp only [Function.comp_def, Complex.reCLM_apply, diracInner_self, Complex.ofReal_re] at hi
    refine hi.congr_deriv ?_
    have hc (X Y : DiracSpinor) : diracInner X Y = star (diracInner Y X) := by
      simp only [diracInner, star_add, pairInner_conj]
    rw [← eq_neg_of_add_eq_zero_left (chiralDW_local_continuity m r g q A (P t) x),
      hc _ (P t x)]
    have he (c : ℂ) (X Y : DiracSpinor) : diracInner X (c • Y) = c * diracInner X Y := by
      simp only [diracInner, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right, mul_add]
    simp only [Pi.smul_apply, ← Complex.coe_smul, he, Complex.star_def, Complex.add_re,
      Complex.conj_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im]
    ring
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hx x).congr_deriv ?_
  rw [← Finset.mul_sum, Finset.sum_neg_distrib, divergence_sum, neg_zero, mul_zero]

/-- Prąd pojedynczej gałęzi ma normę supremum kontrolowaną przez liczbę
fermionów i współczynnik Wilsona, jednostajnie w całym potencjale. -/
theorem current_bound (r q : ℝ) (A : LinkArray n) (P : DiracField n) :
    ‖diracWilsonCurrent r q A P‖ ≤ (1 + |r|) * ∑ x, diracDensity (P x) := by
  have hn (x : Sites n) : 0 ≤ diracDensity (P x) := by unfold diracDensity normSq; positivity
  have hs : 0 ≤ ∑ x, diracDensity (P x) := Finset.sum_nonneg fun x _ => hn x
  have hb (x : Sites n) : diracDensity (P x) ≤ ∑ y, diracDensity (P y) :=
    Finset.single_le_sum (fun y _ => hn y) (Finset.mem_univ _)
  have hc : 0 ≤ (1 + |r|) * ∑ x, diracDensity (P x) := by positivity
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun a =>
    (pi_norm_le_iff_of_nonneg hc).mpr fun x => ?_
  rw [Real.norm_eq_abs]
  refine (diracWilsonCurrent_pointwise_bound r q A P a x).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (hb x) (hb (after a x))) (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- Liniowa część równań Maxwella jako operator ciągły w skończonym wymiarze. -/
def freeEMSpeed : (LinkArray n × LinkArray n) →L[ℝ] (LinkArray n × LinkArray n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s => (-s.2, magnetic s.1)
      map_add' := by
        intro s t
        refine Prod.ext (by simp [add_comm]) ?_
        funext a x
        simp only [magnetic, coDiv, diff, flux, Fin.sum_univ_three, Prod.fst_add, Prod.snd_add,
          Pi.add_apply]
        ring
      map_smul' := by
        intro c s
        refine Prod.ext (by simp) ?_
        funext a x
        simp only [magnetic, coDiv, diff, flux, Fin.sum_univ_three, Prod.smul_fst, Prod.smul_snd,
          RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        ring }

/-- Wkład źródła w oszacowaniu Grönwalla. -/
def sourceBound (r q : ℝ) (s : State2 n) : ℝ :=
  |q| * ((1+|r|) * ((∑ x, diracDensity (s.1.1 x)) + ∑ x, diracDensity (s.1.2 x)))

omit [∀ a, NeZero (n a)] in
/-- Nieujemność oszacowania źródła przy obu znakach ładunku. -/
theorem sourceBound_nonneg (r q : ℝ) (s : State2 n) : 0 ≤ sourceBound r q s := by
  unfold sourceBound diracDensity normSq
  positivity

/-- Prędkość pola jest co najwyżej liniowa w samym polu przy ustalonych
normach materii. Ten sam warunek zachodzi po ograniczeniu prędkości przez η. -/
theorem scaled_EM_bound (m r gY q : ℝ) (s : State2 n) {η : ℝ} (hη : |η| ≤ 1) :
    ‖η • (chiralSpeed m r gY q s).2‖ ≤
      ‖freeEMSpeed (n := n)‖ * ‖s.2‖ + sourceBound r q s := by
  let J := twoSpeciesCurrent r q s.2.1 s.1.1 s.1.2
  have he : (chiralSpeed m r gY q s).2 =
      freeEMSpeed s.2 - ((0 : LinkArray n), q • J) := by
    refine Prod.ext ?_ rfl
    change -s.2.2 = -s.2.2 - 0
    rw [sub_zero]
  have hj : ‖J‖ ≤ (1+|r|) * ((∑ x, diracDensity (s.1.1 x)) + ∑ x, diracDensity (s.1.2 x)) := by
    rw [mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (current_bound r q s.2.1 s.1.1)
      (current_bound r (-q) s.2.1 s.1.2))
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) hη).trans ?_
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add (freeEMSpeed.le_opNorm _) ?_)
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)

/-- Promień kuli wystarczającej do konstrukcji rozwiązania na odcinku.
Dwa pierwsze składniki wynikają z zachowania norm, ostatni z oszacowania
Grönwalla dla wymuszonego układu Maxwella. -/
def chiralRadius (r q : ℝ) (s₀ : State2 n) (T : ℝ) : ℝ :=
  max (max (Real.sqrt (∑ x, diracDensity (s₀.1.1 x))) (Real.sqrt (∑ x, diracDensity (s₀.1.2 x))))
    (max 1 (gronwallBound ‖s₀.2‖ ‖freeEMSpeed (n := n)‖ (sourceBound r q s₀) T))

/-- Obie normy pozostają stałe na każdym przedziale, na którym ruch
spełnia równania z dowolnym wspólnym przeskalowaniem czasu. -/
theorem scaled_norm_on {m r g q : ℝ} {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → LinkArray n} {P : ℝ → DiracField n} {η : ℝ → ℝ}
    (hd : ∀ t ∈ Icc 0 T,
      HasDerivAt P (η t • (-Complex.I) • chiralDW m r g q (A t) (P t)) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    (∑ x, diracDensity (P t x)) = ∑ x, diracDensity (P 0 x) := by
  have hz (v : ℝ) (hv : v ∈ Icc 0 T) := chiral_scaled_rate m r g q (η v) (A v) P v (hd v hv)
  have hc := constant_of_has_deriv_right_zero
    (f := fun v => ∑ x, diracDensity (P v x))
    (fun v hv => (hz v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hz v (Ico_subset_Icc_self hv)).hasDerivWithinAt)
  exact (hc t ht).trans (hc 0 ⟨le_rfl, hT⟩).symm

/-- Nie ma ucieczki w skończonym czasie. Ograniczenie pozostaje prawdziwe
również na trajektoriach zmodyfikowanych gładkim odcięciem prędkości. -/
theorem scaled_bound_forward {m r gY q : ℝ} {T : ℝ} (hT : 0 ≤ T)
    {s : ℝ → State2 n} {η : ℝ → ℝ} (hη : ∀ t, |η t| ≤ 1)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt s (η t • chiralSpeed m r gY q (s t)) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) : ‖s t‖ ≤ chiralRadius r q (s 0) T := by
  have hr (v : ℝ) (hv : v ∈ Icc 0 T) :=
    (derivative_prod_iff _ _ _).mp (hd v hv)
  have hD (v : ℝ) (hv : v ∈ Icc 0 T) := scaled_norm_on (m := m) (r := r) (g := -gY)
    (q := q) hT (A := fun w => (s w).2.1) (P := fun w => (s w).1.1) (η := η)
    (fun w hw => ((derivative_prod_iff _ _ _).mp (hr w hw).1).1) v hv
  have hP (v : ℝ) (hv : v ∈ Icc 0 T) := scaled_norm_on (m := m) (r := r) (g := gY)
    (q := -q) hT (A := fun w => (s w).2.1) (P := fun w => (s w).1.2) (η := η)
    (fun w hw => ((derivative_prod_iff _ _ _).mp (hr w hw).1).2) v hv
  rw [Prod.norm_def, Prod.norm_def]
  apply max_le
  · have hbD := field_bound (s t).1.1
    have hbP := field_bound (s t).1.2
    rw [hD t ht] at hbD
    rw [hP t ht] at hbP
    exact (max_le_max hbD hbP).trans (le_max_left _ _)
  · have hJ := sourceBound_nonneg r q (s 0)
    have hg : ‖(s t).2‖ ≤ gronwallBound ‖(s 0).2‖ ‖freeEMSpeed (n := n)‖
        (sourceBound r q (s 0)) (t-0) := by
      refine norm_le_gronwallBound_of_norm_deriv_right_le
        (f := fun v => (s v).2) (f' := fun v => η v • (chiralSpeed m r gY q (s v)).2)
        (fun v hv => (hr v hv).2.continuousAt.continuousWithinAt)
        (fun v hv => (hr v (Ico_subset_Icc_self hv)).2.hasDerivWithinAt)
        le_rfl ?_ t ht
      intro v hv
      have hh := scaled_EM_bound m r gY q (s v) (hη v)
      simpa only [sourceBound, hD v (Ico_subset_Icc_self hv), hP v (Ico_subset_Icc_self hv)] using hh
    rw [sub_zero] at hg
    exact ((hg.trans (gronwallBound_mono (norm_nonneg _) hJ (norm_nonneg _) ht.2)).trans
      (le_max_right _ _)).trans (le_max_right _ _)

/-- Oszacowanie w obu kierunkach czasu. Cofnięcie czasu zmienia wyłącznie
znak współczynnika η w już udowodnionej nierówności. -/
theorem scaled_bound_interval {m r gY q : ℝ} {T : ℝ} (hT : 0 ≤ T)
    {s : ℝ → State2 n} {η : ℝ → ℝ} (hη : ∀ t, |η t| ≤ 1)
    (hd : ∀ t ∈ Icc (-T) T, HasDerivAt s (η t • chiralSpeed m r gY q (s t)) t)
    (t : ℝ) (ht : t ∈ Icc (-T) T) : ‖s t‖ ≤ chiralRadius r q (s 0) T := by
  rcases le_total 0 t with hp | hn
  · exact scaled_bound_forward hT hη
      (fun v hv => hd v ⟨(neg_nonpos.mpr hT).trans hv.1,hv.2⟩) t ⟨hp,ht.2⟩
  have hd' (v : ℝ) (hv : v ∈ Icc 0 T) : HasDerivAt (fun w => s (-w))
      ((-η (-v)) • chiralSpeed m r gY q (s (-v))) v := by
    have hh := hd (-v) ⟨neg_le_neg hv.2, (neg_nonpos.mpr hv.1).trans hT⟩
    simpa only [Function.comp_def, one_smul, neg_smul] using
      hh.scomp v (hasDerivAt_id' v).neg
  have hb := scaled_bound_forward hT (η := fun v => -η (-v)) (s := fun v => s (-v))
    (fun v => by rw [abs_neg]; exact hη (-v)) hd' (-t) ⟨neg_nonneg.mpr hn, neg_le.mp ht.1⟩
  simpa only [neg_neg,neg_zero] using hb

/-- Istnienie na dowolnym przedziale symetrycznym. Odcięcie gładką
funkcją o nośniku zwartym umożliwia użycie twierdzenia Picarda–Lindelöfa.
Oszacowanie a priori następnie usuwa je na całym przedziale naraz. -/
theorem chiralSpeed_exists_Icc (m r gY q : ℝ) (s₀ : State2 n) (T : ℝ) (hT : 0 < T) :
    ∃ s : ℝ → State2 n, s 0 = s₀ ∧
      ∀ t ∈ Icc (-T) T, HasDerivAt s (chiralSpeed m r gY q (s t)) t := by
  let R := chiralRadius r q s₀ T
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one
    ((le_max_left _ _).trans (le_max_right _ _))
  let χ : ContDiffBump (0 : State2 n) := ⟨R,R+1,hR,by linarith⟩
  let F := chiralSpeed (n := n) m r gY q
  let V := fun y => ContDiffBump.toFun χ y • F y
  have hc : ContDiff ℝ 1 V := (show ContDiff ℝ 1 (ContDiffBump.toFun χ) from χ.contDiff).smul
    (chiralSpeed_contDiff m r gY q)
  have hs : HasCompactSupport V := χ.hasCompactSupport.smul_right (f' := F)
  obtain ⟨B,hB⟩ := hc.continuous.bounded_above_of_compact_support hs
  let M : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  let L : ℝ≥0 := ⟨T+1,by linarith⟩
  obtain ⟨K,hK⟩ := hc.contDiffOn.exists_lipschitzOnWith
    (s := closedBall s₀ ((M * L : ℝ≥0) : ℝ)) one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  have hPL : IsPicardLindelof (fun _ : ℝ => V) (tmin := -(T+1)) (tmax := T+1)
      ⟨0,⟨by linarith, by linarith⟩⟩ s₀ (M * L) 0 M K :=
    IsPicardLindelof.of_time_independent (fun y _ => (hB y).trans (le_max_left _ _)) hK
      (by rw [NNReal.coe_mul, show (L : ℝ) = T + 1 from rfl]; simp)
  obtain ⟨s,h0,hd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hs₀ : s 0 = s₀ := h0
  let η := fun t => ContDiffBump.toFun χ (s t)
  have hη (t : ℝ) : |η t| ≤ 1 := by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
  have hv (t : ℝ) (ht : t ∈ Icc (-T) T) : HasDerivAt s (η t • F (s t)) t :=
    (hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  refine ⟨s,hs₀,fun t ht => ?_⟩
  have hb := scaled_bound_interval hT.le hη hv t ht
  rw [hs₀] at hb
  have he : η t = 1 := χ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hb)
  simpa only [he, one_smul, F] using hv t ht

/-- Jednoznaczność na przedziale wynika z lokalnego warunku Lipschitza
na zwartej kuli zawierającej obrazy obu rozwiązań. -/
theorem chiralSpeed_unique_Icc {m r gY q : ℝ} {s z : ℝ → State2 n} {T : ℝ}
    (hT : 0 < T) (h₀ : s 0 = z 0)
    (hs : ∀ t ∈ Icc (-T) T, HasDerivAt s (chiralSpeed m r gY q (s t)) t)
    (hz : ∀ t ∈ Icc (-T) T, HasDerivAt z (chiralSpeed m r gY q (z t)) t) :
    EqOn s z (Icc (-T) T) := by
  have hcs : ContinuousOn s (Icc (-T) T) := fun t ht => (hs t ht).continuousAt.continuousWithinAt
  have hcz : ContinuousOn z (Icc (-T) T) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have hc := (isCompact_Icc.image_of_continuousOn hcs).union
    (isCompact_Icc.image_of_continuousOn hcz)
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : State2 n)
  obtain ⟨K,hK⟩ := (chiralSpeed_contDiff (n := n) m r gY q).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0 : State2 n) R) (isCompact_closedBall _ _)
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => chiralSpeed m r gY q)
    (s := fun _ => closedBall (0 : State2 n) R) (t₀ := 0)
    (fun _ _ => hK) ⟨neg_lt_zero.mpr hT,hT⟩ hcs
    (fun t ht => hs t (Ioo_subset_Icc_self ht))
    (fun t ht => hR (Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩)) hcz
    (fun t ht => hz t (Ioo_subset_Icc_self ht))
    (fun t ht => hR (Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩)) h₀

/-- Sklejenie rozwiązań na nakładających się przedziałach. W pobliżu
każdego t rozwiązanie globalne pokrywa się z jednym rozwiązaniem lokalnym. -/
theorem chiralSpeed_global (m r gY q : ℝ) (s₀ : State2 n) :
    ∃! s : ℝ → State2 n, s 0 = s₀ ∧ ∀ t, HasDerivAt s (chiralSpeed m r gY q (s t)) t := by
  let R := fun t : ℝ => |t| + 1
  have hr (t : ℝ) : 0 < R t := by unfold R; positivity
  choose loc h0 hd using fun t => chiralSpeed_exists_Icc m r gY q s₀ (R t) (hr t)
  let s := fun t : ℝ => loc t t
  have hstart : s 0 = s₀ := h0 0
  have he (v t : ℝ) (ht : t ∈ Icc (-(R v)) (R v)) : s t = loc v t := by
    have hsub {T W : ℝ} (h : T ≤ W) : Icc (-T) T ⊆ Icc (-W) W :=
      Icc_subset_Icc (neg_le_neg h) h
    exact chiralSpeed_unique_Icc (lt_min (hr t) (hr v)) ((h0 t).trans (h0 v).symm)
      (fun a ha => hd t a (hsub (min_le_left _ _) ha))
      (fun a ha => hd v a (hsub (min_le_right _ _) ha))
      (abs_le.mp (le_min (by unfold R; linarith) (abs_le.mpr ht)))
  have hs (t : ℝ) : HasDerivAt s (chiralSpeed m r gY q (s t)) t := by
    have hlt : |t| < R t := by unfold R; linarith
    have hn : Icc (-(R t)) (R t) ∈ 𝓝 t :=
      Icc_mem_nhds (abs_lt.mp hlt).1 (abs_lt.mp hlt).2
    have hev : s =ᶠ[𝓝 t] loc t := Filter.eventually_of_mem hn fun v hv => he t v hv
    exact (hd t t (abs_le.mp hlt.le)).congr_of_eventuallyEq hev
  refine ⟨s,⟨hstart,hs⟩,?_⟩
  rintro z ⟨hz0,hz⟩
  funext t
  exact chiralSpeed_unique_Icc (hr t) (hz0.trans hstart.symm) (fun v _ => hz v)
    (fun v _ => hs v) (abs_le.mp (by unfold R; linarith))

/-- Istnienie i jednoznaczność rzeczywistej ewolucji JR–Maxwella na całej
osi czasu, przy dowolnych m,r,gY,q i dowolnym stanie początkowym.
W układzie dynamiczne pozostają dublet oraz abelowy potencjał i pole E.
Tło `blochHiggs u` jest stałe. Twierdzenie nie obejmuje dynamiki
Yang–Millsa ani dynamicznego pola Higgsa. -/
theorem embeddedJRMaxwell_global {u : SeedPair} (hu : normSq u = 1)
    (m r gY q : ℝ) (s₀ : JRState n) :
    ∃! s : ℝ → JRState n, s 0 = s₀ ∧
      embeddedJRMaxwell u m r gY q (fun t => (s t).1)
        (fun t => (s t).2.1) (fun t => (s t).2.2) := by
  let e := stateEquiv (n := n) hu
  obtain ⟨z,⟨h₀,hz⟩,huniq⟩ := chiralSpeed_global m r gY q (e.symm s₀)
  refine ⟨fun t => e (z t), ⟨(congrArg e h₀).trans (e.apply_symm_apply s₀),
    (chiralSpeed_iff_embedded hu m r gY q z).mp hz⟩, ?_⟩
  rintro s ⟨hs₀,hs⟩
  have hd : ∀ t, HasDerivAt (fun v => e.symm (s v))
      (chiralSpeed m r gY q (e.symm (s t))) t := by
    apply (chiralSpeed_iff_embedded hu m r gY q (fun v => e.symm (s v))).mpr
    have h (t : ℝ) : stateEquiv hu (e.symm (s t)) = s t := e.apply_symm_apply _
    simp only [h]
    exact hs
  have he : (fun t => e.symm (s t)) = z := huniq _ ⟨congrArg e.symm hs₀,hd⟩
  funext t
  exact (e.apply_symm_apply (s t)).symm.trans (congrArg e (congrFun he t))

/-- Globalne rozwiązanie zagadnienia Cauchy'ego dla dowolnego sprzężenia chiralnego.
Każdy start zgodny z więzem Gaussa ma dokładnie jedną trajektorię
z zachowaniem więzu, normy, ładunku i całkowitej energii. -/
theorem embeddedJRMaxwell_Cauchy {u : SeedPair} (hu : normSq u = 1)
    (m r gY q : ℝ) (b : Sites n → ℝ) (s₀ : JRState n) (hG : jrGauss u q b s₀ = 0) :
    ∃! s : ℝ → JRState n, s 0 = s₀ ∧
      embeddedJRMaxwell u m r gY q (fun t => (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2) ∧
      (∀ t, jrGauss u q b (s t) = 0) ∧
      (∀ t, jrTotalNorm (s t) = jrTotalNorm s₀) ∧
      (∀ t, (∑ x, jrChargeDensity u q ((s t).1 x)) = ∑ x, jrChargeDensity u q (s₀.1 x)) ∧
      (∀ t, jrCoupledEnergy u m r gY q (s t) = jrCoupledEnergy u m r gY q s₀) := by
  obtain ⟨s,⟨h₀,hd⟩,huniq⟩ := embeddedJRMaxwell_global hu m r gY q s₀
  refine ⟨s, ⟨h₀, hd, ?_, ?_, ?_, ?_⟩, fun z hz => huniq z ⟨hz.1,hz.2.1⟩⟩
  · intro t
    have h : jrGauss u q b (s t) = jrGauss u q b (s 0) := jrGauss_conserved hu hd b t 0
    exact h.trans ((congrArg (jrGauss u q b) h₀).trans hG)
  · intro t
    rw [← h₀]
    exact jr_norm_conserved m r gY (fun v => embed u q (s v).2.1)
      (fun _ _ => blochHiggs u) (fun _ _ => blochHiggs_hermitian u)
      (fun v => (s v).1) hd.1 t 0
  · intro t
    rw [← h₀]
    exact jrCharge_conserved hu hd.1 t 0
  · intro t
    rw [← h₀]
    exact jrCoupledEnergy_conserved hu hd t 0

end ChiralCauchy

/-! ## Niezmienniki i symetrie dynamiki ograniczonej -/

section Invariants
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Zachowanie obu norm z osobna także przy q = 0. Nie dzielimy przez
ładunek. Pole abelowe może być dowolnie zadane jako funkcja czasu. -/
theorem jrBranch_norms {u : SeedPair} (hu : normSq u = 1) {m r gY q : ℝ}
    {A : ℝ → LinkArray n} {P D : ℝ → DiracField n}
    (hd : jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u)
      (fun t => join u (P t) (D t))) (s t : ℝ) :
    (∑ x, diracDensity (P s x)) = (∑ x, diracDensity (P t x)) ∧
    (∑ x, diracDensity (D s x)) = (∑ x, diracDensity (D t x)) := by
  have hn (g Q : ℝ) (X : ℝ → DiracField n)
      (hx : ∀ τ x, SpinDeriv (fun v => X v x)
        ((-Complex.I) • chiralDW m r g Q (A τ) (X τ) x) τ) :
      (∑ x, diracDensity (X s x)) = (∑ x, diracDensity (X t x)) := by
    have hz (τ : ℝ) : HasDerivAt (fun v => ∑ x, diracDensity (X v x)) 0 τ := by
      apply chiral_scaled_rate m r g Q 1 (A τ) X τ
      rw [one_smul]
      exact hasDerivAt_pi.mpr fun x => SpinDeriv.iff_vector.mp (hx τ x)
    exact is_const_of_deriv_eq_zero (fun τ => (hz τ).differentiableAt) (fun τ => (hz τ).deriv) s t
  obtain ⟨hp,hD⟩ := (jrEvolution_iff hu m r gY q A P D).mp hd
  exact ⟨hn _ _ P hp, hn _ _ D hD⟩

/-- Ewolucja nie wzbudza początkowo pustej linii izospinowej, także przy
niezerowej Yukawie i wspólnym polu. Dotyczy obu linii symetrycznie. -/
theorem jrBranch_zero_iff {u : SeedPair} (hu : normSq u = 1) {m r gY q : ℝ}
    {A : ℝ → LinkArray n} {P D : ℝ → DiracField n}
    (hd : jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u)
      (fun t => join u (P t) (D t))) (s t : ℝ) :
    (P s = 0 ↔ P t = 0) ∧ (D s = 0 ↔ D t = 0) := by
  have hz (X Y : DiracField n) (he : (∑ x, diracDensity (X x)) = ∑ x, diracDensity (Y x))
      (h : X = 0) : Y = 0 := by
    have hb := field_bound Y
    rw [← he,h] at hb
    simpa [diracDensity, normSq] using hb
  obtain ⟨hp,hD⟩ := jrBranch_norms hu hd s t
  exact ⟨⟨hz _ _ hp, hz _ _ hp.symm⟩,⟨hz _ _ hD, hz _ _ hD.symm⟩⟩

/-- Niezmienniczość całej energii przy dowolnym resztkowym cechowaniu. -/
theorem jrCoupledEnergy_gauge {u : SeedPair} (hu : normSq u = 1)
    (m r gY q : ℝ) (h : Sites n → ℝ) (Ψ : DoubletField n) (A E : LinkArray n) :
    jrCoupledEnergy u m r gY q
      ((fun x => isoActSpinor (residual u q h x) (Ψ x)), gaugeLinks h A, E) =
      jrCoupledEnergy u m r gY q (Ψ, A, E) := by
  have hf (x : Sites n) : IsUnitaryMat (residual u q h x) :=
    hopfRot_unitary _ (ne_zero_of_eq_one hu)
  simp only [jrCoupledEnergy, emEnergy_gauge_invariant, jrEnergy, jr_gauge hu,
    jrInner_unitary (hf _)]

/-- Resztkowa symetria jest zachowana przez cały układ równań z dowolnym
gY, przy funkcji cechowania stałej w czasie. -/
theorem embeddedJRMaxwell_gauge {u : SeedPair} (hu : normSq u = 1)
    {m r gY q : ℝ} {A E : ℝ → LinkArray n} {Ψ : ℝ → DoubletField n}
    (hd : embeddedJRMaxwell u m r gY q Ψ A E) (h : Sites n → ℝ) :
    embeddedJRMaxwell u m r gY q (fun t x => isoActSpinor (residual u q h x) (Ψ t x))
      (fun t => gaugeLinks h (A t)) E := by
  refine ⟨?_,?_,?_⟩
  · intro t x
    rw [jr_gauge hu]
    have he (K : Mat2) (Y : IsoSpinor) :
        isoActSpinor K ((-Complex.I) • Y) = (-Complex.I) • isoActSpinor K Y := by
      funext i
      simp only [actSpinor_apply, Pi.smul_apply, smul_add, smul_comm (-Complex.I)]
    rw [← he]
    exact (hd.1 t x).act _
  · intro t a x
    exact (hd.2.1 t a x).add_const (h (after a x) - h x)
  · intro t a x
    rw [magnetic_gauge_invariant, ← embed_gauge hu, jrCharge_residual hu]
    exact hd.2.2 t a x

omit [∀ a, NeZero (n a)] in
/-- Moduł chiralnej wartości oczekiwanej nie przekracza normy fermionowej. -/
theorem axialExpectation_bound (P : DiracField n) :
    |axialExpectation P| ≤ ∑ x, diracDensity (P x) := by
  have hp (v w : SeedPair) : ‖pairInner v w‖ ≤ (normSq v + normSq w) / 2 := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_star, normSq]
    nlinarith [sq_nonneg (‖v.1‖ - ‖w.1‖), sq_nonneg (‖v.2‖ - ‖w.2‖)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [diracInner, axial, pairInner_smul_right]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, diracDensity]
  linarith [hp (P x).1 (P x).2,hp (P x).2 (P x).1]

/-- Jednostajna w potencjale granica energii materii JR.
Względem stałej L5 wystarcza dodatkowe |gY|. -/
theorem jrEnergy_abs_le {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : LinkArray n) (Ψ : DoubletField n) :
    |jrEnergy m r gY (embed u q A) (fun _ => blochHiggs u) Ψ| ≤
      (|m| + 3 + 6*|r| + |gY|) * ∑ x, jrDensity (Ψ x) := by
  obtain ⟨⟨P,D⟩, h, _⟩ := decomposition hu Ψ
  change join u P D = Ψ at h
  rw [← h, jrEnergy_join hu]
  simp only [join, jrDensity_mix hu, Finset.sum_add_distrib]
  have hw (Q : ℝ) (X : DiracField n) :=
    SeedCore.L5_DiracMaxwellPhysics.matterEnergy_abs_le m r Q A X
  have ha := (abs_sub (axialExpectation P) (axialExpectation D)).trans
    (add_le_add (axialExpectation_bound P) (axialExpectation_bound D))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hm := (abs_add_le _ _).trans (add_le_add (hw (-q) P) (hw q D))
  linarith [mul_le_mul_of_nonneg_left ha (abs_nonneg gY)]

/-- Energia elektromagnetyczna jest ograniczona na całej osi czasu.
Prawa strona zależy wyłącznie od parametrów i stanu początkowego. -/
theorem jrEM_uniform_bound {u : SeedPair} (hu : normSq u = 1) {m r gY q : ℝ}
    {A E : ℝ → LinkArray n} {Ψ : ℝ → DoubletField n}
    (hd : embeddedJRMaxwell u m r gY q Ψ A E) (t : ℝ) :
    emEnergy (A t) (E t) ≤ jrCoupledEnergy u m r gY q (Ψ 0,A 0,E 0) +
      (|m| + 3 + 6*|r| + |gY|) * ∑ x, jrDensity (Ψ 0 x) := by
  have hm := (abs_le.mp (jrEnergy_abs_le hu m r gY q (A t) (Ψ t))).1
  have hn := jr_norm_conserved m r gY (fun v => embed u q (A v))
    (fun _ _ => blochHiggs u) (fun _ _ => blochHiggs_hermitian u) Ψ hd.1 t 0
  rw [hn] at hm
  have he := jrCoupledEnergy_conserved hu hd t 0
  unfold jrCoupledEnergy at he ⊢
  linarith

end Invariants

/-! ## Audyt zależności -/

#print axioms SpinDeriv
#print axioms IsoDeriv
#print axioms SpinDeriv.linear
#print axioms IsoDeriv.act
#print axioms IsoDeriv.unitary_iff
#print axioms IsoDeriv.mix_iff
#print axioms jrEvolution
#print axioms jrEvolution_iff
#print axioms embeddedJRMaxwell
#print axioms embeddedJRMaxwell_iff_twoSpecies
#print axioms embeddedJRMaxwell_iff_all_fields
#print axioms embedded_single_iff
#print axioms JRState
#print axioms stateEquiv
#print axioms liftState
#print axioms liftState_injective
#print axioms restrictedDynamics
#print axioms restricted_global
#print axioms jrGauss
#print axioms jrTotalNorm
#print axioms jrTotalEnergy
#print axioms jrGauss_lift
#print axioms jrTotalNorm_lift
#print axioms jrTotalEnergy_lift
#print axioms restrictedFlow
#print axioms lift_oneFlow_iff
#print axioms lifted_flow_unique
#print axioms SpinDeriv.inner
#print axioms IsoDeriv.inner
#print axioms jrInner_conj
#print axioms IsoDeriv.observable
#print axioms jrNumber_rate
#print axioms jrCurrent_ward_rate
#print axioms jrCharge_rate
#print axioms jrCharge_conserved
#print axioms jrGauss_conserved
#print axioms SpinDeriv.iff_vector
#print axioms IsoDeriv.onSpin
#print axioms IsoDeriv.add
#print axioms IsoDeriv.smul
#print axioms jrDeriv_frozen
#print axioms jrEnergy_frozen_rate
#print axioms jrBond_work
#print axioms jrEnergy_links_rate
#print axioms jrEnergy_work
#print axioms emEnergy_differential
#print axioms jrEM_work
#print axioms jrCoupledEnergy
#print axioms jrCoupledEnergy_conserved
#print axioms derivative_prod_iff
#print axioms chiralSpeed
#print axioms chiralSpeed_contDiff
#print axioms chiralSpeed_iff_embedded
#print axioms field_bound
#print axioms chiral_scaled_rate
#print axioms current_bound
#print axioms freeEMSpeed
#print axioms sourceBound
#print axioms sourceBound_nonneg
#print axioms scaled_EM_bound
#print axioms chiralRadius
#print axioms scaled_norm_on
#print axioms scaled_bound_forward
#print axioms scaled_bound_interval
#print axioms chiralSpeed_exists_Icc
#print axioms chiralSpeed_unique_Icc
#print axioms chiralSpeed_global
#print axioms embeddedJRMaxwell_global
#print axioms embeddedJRMaxwell_Cauchy
#print axioms jrBranch_norms
#print axioms jrBranch_zero_iff
#print axioms jrCoupledEnergy_gauge
#print axioms embeddedJRMaxwell_gauge
#print axioms axialExpectation_bound
#print axioms jrEnergy_abs_le
#print axioms jrEM_uniform_bound

end SeedCore.L5_EmbeddedJRMaxwell
