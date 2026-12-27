import SeedCore.V5.YangMills.B1RestrictSpin
import SeedCore.V5.YangMills.B1RestrictWilson

/-!
# Dwie wariacje w tym samym stabilizatorze

Dla energii kwadratowej na rzeczywistym nakryciu otrzymujemy dosłownie
równania osadzonego JR–Maxwella. Dla działania Wilsona obliczamy odrębne
równanie i dokładny warunek zgodności. Wariacje pól nie zmieniają osi u.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix

variable {n : Fin 3 → ℕ} {u : SeedPair} {m r gY q : ℝ}

abbrev Energy (n : Fin 3 → ℕ) := DoubletField n → LinkArray n → LinkArray n → ℝ

/-- Równania Hamiltona określone przez różniczki energii testowane we
wszystkich kierunkach. Pędem sprzężonym z A w konwencji SEED jest −E. -/
def hamiltonPath (W : Energy n) (Ψ : ℝ → DoubletField n) (A E : ℝ → LinkArray n) : Prop :=
  ∀ t, ∃ v V Z, HasDerivAt Ψ v t ∧ HasDerivAt A V t ∧ HasDerivAt E Z t ∧
    spinHamilton (fun X => W X (A t) (E t)) (Ψ t) v ∧
    ∀ D F : LinkArray n, HasDerivAt
      (fun s : ℝ => W (Ψ t) (A t + s • D) (E t + s • F))
      (linkPair D Z - linkPair F V) 0

def fieldDifferential (B : LinkArray n → LinkArray n → ℝ)
    (M : LinkArray n → LinkArray n) : Prop :=
  ∀ A E D F, HasDerivAt (fun s : ℝ => B (A + s • D) (E + s • F))
    (linkPair D (M A) + linkPair F E) 0

theorem linkDeriv_vector {A : ℝ → LinkArray n} {V : LinkArray n} {t : ℝ} :
    (∀ a x, HasDerivAt (fun s => A s a x) (V a x) t) ↔ HasDerivAt A V t := by
  constructor
  · intro h
    exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => h a x
  · intro h a x
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h a) x

theorem linkPair_flip (A B : LinkArray n) : linkPair A B = linkPair B A := by
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem linkPair_neg (A B : LinkArray n) : linkPair A (-B) = -linkPair A B := by
  simp only [linkPair, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem linkPair_sub (A B C : LinkArray n) :
    linkPair A (B - C) = linkPair A B - linkPair A C := by
  simp only [linkPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem linkPair_zero_left (A : LinkArray n) : linkPair 0 A = 0 := by simp [linkPair]

theorem symplectic_links_iff (E M V Z : LinkArray n) :
    (∀ D F, linkPair D Z - linkPair F V = linkPair D M + linkPair F E) ↔
      V = -E ∧ Z = M := by
  constructor
  · intro h
    constructor
    · refine linkPair_separates fun F => ?_
      have he := h 0 F
      rw [linkPair_zero_left, linkPair_zero_left, zero_sub, zero_add] at he
      rw [linkPair_neg, ← he, neg_neg]
    · refine linkPair_separates fun D => ?_
      simpa only [linkPair_zero_left, sub_zero, add_zero] using h D 0
  · rintro ⟨rfl,rfl⟩ D F
    rw [linkPair_neg, sub_neg_eq_add]

variable [∀ a, NeZero (n a)]

def coupled (u : SeedPair) (m r gY q : ℝ) (B : LinkArray n → LinkArray n → ℝ) :
    Energy n :=
  fun Ψ A E => B A E + jrEnergy m r gY (embed u q A) (fun _ => blochHiggs u) Ψ

def coverEnergy (u : SeedPair) (m r gY q : ℝ) : Energy n :=
  coupled u m r gY q emEnergy

def wilsonField (u : SeedPair) (q : ℝ) (A E : LinkArray n) : ℝ :=
  emEnergy 0 E + wilsonEnergy q (embed u q A)

def compactEnergy (u : SeedPair) (m r gY q : ℝ) : Energy n :=
  coupled u m r gY q (wilsonField u q)

theorem maxwell_differential : fieldDifferential (n := n) emEnergy magnetic := by
  intro A E D F
  have ha := linkDeriv_vector.mpr (affine_derivative A D 0)
  have he := linkDeriv_vector.mpr (affine_derivative E F 0)
  refine (emEnergy_differential ha he).congr_deriv ?_
  rw [linkPair_flip F E, add_comm]
  simp only [linkPair, zero_smul, add_zero]

theorem wilson_differential (hu : normSq u = 1) (hq : q ≠ 0) :
    fieldDifferential (n := n) (wilsonField u q) (wilsonMagnetic q) := by
  intro A E D F
  have ha := linkDeriv_vector.mpr (affine_derivative A D 0)
  have he := linkDeriv_vector.mpr (affine_derivative E F 0)
  have hz := linkDeriv_vector.mpr (hasDerivAt_const (0 : ℝ) (0 : LinkArray n))
  refine ((emEnergy_differential hz he).add
    (wilsonEnergy_derivative hu hq ha)).congr_deriv ?_
  rw [linkPair_flip F E, add_comm]
  simp only [linkPair, zero_smul, add_zero, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero]

theorem jr_affine_links (hu : normSq u = 1) (m r gY q : ℝ)
    (Ψ : DoubletField n) (A D : LinkArray n) :
    HasDerivAt (fun s : ℝ =>
      jrEnergy m r gY (embed u q (A + s • D)) (fun _ => blochHiggs u) Ψ)
      (-linkPair D (jrChargeCurrent u r q (embed u q A) Ψ)) 0 := by
  have ha := linkDeriv_vector.mpr (affine_derivative A D 0)
  have hp := isoDeriv_vector.mpr (hasDerivAt_const (0 : ℝ) Ψ)
  have h := jrEnergy_links_rate hu m r gY q (fun _ => blochHiggs u) hp ha
  have h' := h.add_const (jrEnergy m r gY (embed u q (A + (0 : ℝ) • D))
      (fun _ => blochHiggs u) Ψ)
  simpa only [linkPair, sub_add_cancel, zero_smul, add_zero, neg_mul,
    Finset.sum_neg_distrib] using h'

theorem coupled_links_derivative (hu : normSq u = 1) (m r gY q : ℝ)
    {B : LinkArray n → LinkArray n → ℝ} {M : LinkArray n → LinkArray n}
    (hB : fieldDifferential B M) (Ψ : DoubletField n) (A E D F : LinkArray n) :
    HasDerivAt (fun s : ℝ => coupled u m r gY q B Ψ (A + s • D) (E + s • F))
      (linkPair D (M A - jrChargeCurrent u r q (embed u q A) Ψ) + linkPair F E) 0 := by
  refine ((hB A E D F).add (jr_affine_links hu m r gY q Ψ A D)).congr_deriv ?_
  rw [linkPair_sub]
  ring

/-- Schemat wariacyjny. Hipoteza o części polowej jest obliczana niezależnie
dla obydwu funkcjonałów w lematach powyżej. -/
theorem hamilton_coupled_iff (hu : normSq u = 1) (m r gY q : ℝ)
    {B : LinkArray n → LinkArray n → ℝ} {M : LinkArray n → LinkArray n}
    (hB : fieldDifferential B M) (Ψ : ℝ → DoubletField n) (A E : ℝ → LinkArray n) :
    hamiltonPath (coupled u m r gY q B) Ψ A E ↔
      jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u) Ψ ∧
      (∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t) ∧
      (∀ t a x, HasDerivAt (fun s => E s a x)
        (M (A t) a x - jrChargeCurrent u r q (embed u q (A t)) (Ψ t) a x) t) := by
  let v : ℝ → DoubletField n := fun t =>
    (-Complex.I) • jrDiracH m r gY (embed u q (A t)) (fun _ => blochHiggs u) (Ψ t)
  let Z : ℝ → LinkArray n := fun t =>
    M (A t) - jrChargeCurrent u r q (embed u q (A t)) (Ψ t)
  have hs (t : ℝ) (w : DoubletField n) :
      spinHamilton (fun X => coupled u m r gY q B X (A t) (E t)) (Ψ t) w ↔ w = v t :=
    spinHamilton_iff m r gY _ _ (fun _ => blochHiggs_hermitian u) _ _ _
  have hl (t : ℝ) := coupled_links_derivative hu m r gY q hB (Ψ t) (A t) (E t)
  constructor
  · intro h
    have hd (t : ℝ) : HasDerivAt Ψ (v t) t ∧ HasDerivAt A (-E t) t ∧ HasDerivAt E (Z t) t := by
      obtain ⟨w,W,Y,hp,ha,he,hw,hf⟩ := h t
      obtain ⟨hW,hY⟩ := (symplectic_links_iff (E t) (Z t) W Y).mp
        (fun D F => (hf D F).unique (hl t D F))
      exact ⟨hp.congr_deriv ((hs t w).mp hw), ha.congr_deriv hW, he.congr_deriv hY⟩
    exact ⟨fun t => isoDeriv_vector.mpr (hd t).1,
      fun t => linkDeriv_vector.mpr (hd t).2.1, fun t => linkDeriv_vector.mpr (hd t).2.2⟩
  · rintro ⟨hp,ha,he⟩ t
    refine ⟨v t, -E t, Z t, isoDeriv_vector.mp (hp t), linkDeriv_vector.mp (ha t),
      linkDeriv_vector.mp (he t), (hs t _).mpr rfl, fun D F => ?_⟩
    exact (hl t D F).congr_deriv
      (((symplectic_links_iff (E t) (Z t) (-E t) (Z t)).mpr ⟨rfl,rfl⟩) D F).symm

/-- Ścisła poprawiona redukcja na nakryciu, dla wszystkich czterech
parametrów rzeczywistych, obu gałęzi i wszystkich rozmiarów kraty. -/
theorem hamilton_cover_iff (hu : normSq u = 1) (m r gY q : ℝ)
    (Ψ : ℝ → DoubletField n) (A E : ℝ → LinkArray n) :
    hamiltonPath (coverEnergy u m r gY q) Ψ A E ↔ embeddedJRMaxwell u m r gY q Ψ A E :=
  hamilton_coupled_iff hu m r gY q maxwell_differential Ψ A E

theorem hamilton_wilson_iff (hu : normSq u = 1) (hq : q ≠ 0) (m r gY : ℝ)
    (Ψ : ℝ → DoubletField n) (A E : ℝ → LinkArray n) :
    hamiltonPath (compactEnergy u m r gY q) Ψ A E ↔
      jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u) Ψ ∧
      (∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t) ∧
      (∀ t a x, HasDerivAt (fun s => E s a x)
        (wilsonMagnetic q (A t) a x - jrChargeCurrent u r q (embed u q (A t)) (Ψ t) a x) t) :=
  hamilton_coupled_iff hu m r gY q (wilson_differential hu hq) Ψ A E

/-- Wspólne trajektorie obu wariacji są dokładnie trajektoriami L5
pozostającymi w zerowym strumieniu przez cały czas. -/
theorem simultaneous_iff (hu : normSq u = 1) (hq : q ≠ 0)
    {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}
    (hd : embeddedJRMaxwell u m r gY q Ψ A E) :
    hamiltonPath (compactEnergy u m r gY q) Ψ A E ↔ ∀ t, flux (A t) = 0 := by
  rw [hamilton_wilson_iff hu hq]
  constructor
  · intro hw t
    apply (wilsonMagnetic_eq_iff hq _).mp
    funext a x
    exact sub_left_inj.mp ((hw.2.2 t a x).unique (hd.2.2 t a x))
  · intro hf
    refine ⟨hd.1, hd.2.1, fun t a x => ?_⟩
    rw [(wilsonMagnetic_eq_iff hq _).mpr (hf t)]
    exact hd.2.2 t a x

end SeedCore.V5.B1Restrict
