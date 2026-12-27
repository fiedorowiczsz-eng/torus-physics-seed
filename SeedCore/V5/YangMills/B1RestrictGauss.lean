import SeedCore.V5.YangMills.B1RestrictColour
import SeedCore.L5_EmbeddedJRMaxwell

/-!
# Więzy Gaussa na osi i w kierunkach poprzecznych

W konwencji lewego obrotu iK oraz prędkości −iq E U badamy moment
cechowania pomnożony przez −q. Dodatkowe pole B jest jawnym zewnętrznym
źródłem w algebrze. Własny układ bez tła otrzymujemy przez B = 0.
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

variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

def axisSite (u : SeedPair) (b : Sites n → ℝ) : Sites n → Mat2 :=
  fun x => (b x : ℂ) • blochHiggs u

def axisLinks (u : SeedPair) (E : LinkArray n) : NonAbelianLinks n 2 :=
  fun a => axisSite u (E a)

theorem axisSite_alg (u : SeedPair) (b : Sites n → ℝ) (x : Sites n) :
    IsSu2Alg (axisSite u b x) := by
  constructor
  · rw [axisSite, Matrix.conjTranspose_smul, blochHiggs_hermitian,
      Complex.star_def, Complex.conj_ofReal]
  · rw [axisSite, Matrix.trace_smul, blochHiggs_traceless, smul_zero]

theorem pair_axisSite (u : SeedPair) (b : Sites n → ℝ) (x : Sites n) (K : Mat2) :
    colourPair K (axisSite u b x) = b x * axis u K := colourPair_smul_right _ _ _

def densityAligned (u : SeedPair) (Ψ : DoubletField n) : Prop :=
  ∀ x K, IsSu2Alg K → colourDensity K (Ψ x) =
    axis u K * colourDensity (blochHiggs u) (Ψ x)

theorem densityAligned_pure (hu : normSq u = 1) (D : DiracField n) :
    densityAligned u (join u 0 D) := by
  intro x K hK
  simp only [join, Pi.zero_apply, pure_density hu hK, pure_density hu (axis_alg u), axis_self hu]
  ring

variable [∀ a, NeZero (n a)]

/-- Przychodzące pole elektryczne żyje w ramie początku łącza, tak jak w
tożsamości Warda dla prądu JR. -/
def colourDivergence (U F : NonAbelianLinks n 2) (K : Mat2) (x : Sites n) : ℝ :=
  ∑ a, (colourPair K (F a x) -
    colourPair (U a (before a x) * K * (U a (before a x))ᴴ) (F a (before a x)))

/-- Wszystkie lokalne testy algebry. Człon Higgsa pochodzi od
infinitesymalnego działania i(KΦ−ΦK) na polu dołączonym. -/
def gaussLaw (q : ℝ) (B : Sites n → Mat2) (U F : NonAbelianLinks n 2)
    (Φ PiH : Sites n → Mat2) (Ψ : DoubletField n) : Prop :=
  ∀ x K, IsSu2Alg K →
    colourDivergence U F K x -
      q * colourPair (PiH x) (Complex.I • (K * Φ x - Φ x * K)) +
      q * (colourDensity K (Ψ x) + colourPair K (B x)) = 0

theorem colourDivergence_axis (hu : normSq u = 1) (q : ℝ) (A E : LinkArray n)
    (K : Mat2) (x : Sites n) :
    colourDivergence (embed u q A) (axisLinks u E) K x = axis u K * divergence E x := by
  simp only [colourDivergence, axisLinks, pair_axisSite, axis_transport hu,
    divergence, diff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Jawna dekompozycja reszty. Nie zakładamy zaniku gęstości poprzecznej. -/
theorem gauss_split (hu : normSq u = 1) (q : ℝ) (b : Sites n → ℝ)
    (Ψ : DoubletField n) (A E : LinkArray n) (x : Sites n) (K : Mat2) :
    colourDivergence (embed u q A) (axisLinks u E) K x +
      q * (colourDensity K (Ψ x) + colourPair K (axisSite u b x)) =
    axis u K * jrGauss u q b (Ψ,A,E) x +
      q * (colourDensity K (Ψ x) - axis u K * colourDensity (blochHiggs u) (Ψ x)) := by
  rw [colourDivergence_axis hu, pair_axisSite]
  simp only [jrGauss, jrChargeDensity, colourDensity]
  ring

/-- Przy niezerowym q więzy pełne wymagają dokładnie prawa L5 i braku
składowej gęstości izospinowej poprzecznej do Higgsa. -/
theorem gauss_axis_iff (hu : normSq u = 1) (hq : q ≠ 0) (b : Sites n → ℝ)
    (Ψ : DoubletField n) (A E : LinkArray n) :
    gaussLaw q (axisSite u b) (embed u q A) (axisLinks u E) (fun _ => blochHiggs u) 0 Ψ ↔
      jrGauss u q b (Ψ,A,E) = 0 ∧ densityAligned u Ψ := by
  have hz (L : Mat2) : colourPair 0 L = 0 := by simp [colourPair]
  simp only [gaussLaw, Pi.zero_apply, hz, mul_zero, sub_zero, gauss_split hu]
  constructor
  · intro h
    have hg : jrGauss u q b (Ψ,A,E) = 0 := by
      funext x
      simpa only [axis_self hu, one_mul, sub_self, mul_zero, add_zero, Pi.zero_apply] using
        h x (blochHiggs u) (axis_alg u)
    refine ⟨hg, fun x K hK => ?_⟩
    have he := h x K hK
    rw [hg, Pi.zero_apply, mul_zero, zero_add] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hq)
  · rintro ⟨hg,hd⟩ x K hK
    rw [hg, Pi.zero_apply, mul_zero, hd x K hK, sub_self, mul_zero, add_zero]

theorem gauss_pure_iff (hu : normSq u = 1) (hq : q ≠ 0) (b : Sites n → ℝ)
    (D : DiracField n) (A E : LinkArray n) :
    gaussLaw q (axisSite u b) (embed u q A) (axisLinks u E) (fun _ => blochHiggs u) 0
      (join u 0 D) ↔ gaussDW q b D E = 0 := by
  rw [gauss_axis_iff hu hq, and_iff_left (densityAligned_pure hu D)]
  exact congrArg (· = 0) (jrGauss_lift hu q b (D,A,E)) |>.to_iff

/-- Wersja z tłem zerowym nie pozwala na stan materii pojedynczej gałęzi
o niezerowej normie, nawet po doborze E i A. -/
theorem gauss_pure_no_background (hu : normSq u = 1) (hq : q ≠ 0)
    (D : DiracField n) (A E : LinkArray n)
    (hg : gaussLaw q 0 (embed u q A) (axisLinks u E) (fun _ => blochHiggs u) 0 (join u 0 D)) :
    D = 0 := by
  have hb : axisSite (n := n) u 0 = 0 := by funext x; simp [axisSite]
  have h := (gauss_pure_iff hu hq 0 D A E).mp (by simpa only [hb] using hg)
  exact funext (SeedCore.L5_DiracMaxwellPhysics.singleSpecies_bgZero_forces_zero q hq D E h)

/-- Dla danego stanu tło neutralizujące, o ile istnieje, jest wyznaczone
punkt po punkcie przez więzy pełne. -/
theorem background_unique (hu : normSq u = 1) (hq : q ≠ 0) (b c : Sites n → ℝ)
    (Ψ : DoubletField n) (A E : LinkArray n)
    (hb : gaussLaw q (axisSite u b) (embed u q A) (axisLinks u E)
      (fun _ => blochHiggs u) 0 Ψ)
    (hc : gaussLaw q (axisSite u c) (embed u q A) (axisLinks u E)
      (fun _ => blochHiggs u) 0 Ψ) : b = c := by
  have hb' := ((gauss_axis_iff hu hq b Ψ A E).mp hb).1
  have hc' := ((gauss_axis_iff hu hq c Ψ A E).mp hc).1
  funext x
  have h := congrFun (hb'.trans hc'.symm) x
  simp only [jrGauss] at h
  apply mul_left_cancel₀ hq
  linarith

end SeedCore.V5.B1Restrict
