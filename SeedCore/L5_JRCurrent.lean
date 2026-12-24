import SeedCore.L5_JRChiralReduction

/-!
# Prąd JR z wariacji energii na łączu

Różniczkujemy energię fermionową wraz z poprawką Wilsona.
Prądy liczby i osi Higgsa dają odpowiednio sumę i różnicę prądów gałęzi.
Abelowe źródło ma współczynniki (−q,+q). Pozostałe składowe mogą zawierać
wyrazy mieszane. Formuły projekcyjne działają również przy q = 0.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace SeedCore.L5_JRCurrent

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

/-! ## Energia na pojedynczym łączu -/

/-- Podwojony współczynnik skoku. Znak s = +1 oznacza transport z przodu,
s = −1 z tyłu. Część proporcjonalna do r zawiera oba sprzężenia Wilsona. -/
def hop (r s : ℝ) (a : Fin 3) (p : DiracSpinor) : DiracSpinor :=
  ((-(s : ℂ) * Complex.I) • pauli a p.1 - (r : ℂ) • p.2,
   ((s : ℂ) * Complex.I) • pauli a p.2 - (r : ℂ) • p.1)

/-- Liniowość skoku w polu fermionowym. -/
theorem hop_linear (r s : ℝ) (a : Fin 3) : SpinLinear (hop r s a) := by
  intro c d p v
  apply Prod.ext <;>
    simp only [hop, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      pauli_add, pauli_smul] <;> module

/-- Para skierowanych skoków jest sprzężona hermitowsko. -/
theorem hop_adj (r : ℝ) (a : Fin 3) (p d : DiracSpinor) :
    star (diracInner p (hop r 1 a d)) = diracInner d (hop r (-1) a p) := by
  simp only [diracInner, hop, pairInner_sub_right, pairInner_smul_right, star_add, star_sub,
    star_mul', star_neg, pairInner_conj, ← pauli_hermitian, Complex.ofReal_neg,
    Complex.ofReal_one, star_one, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Zespolona amplituda łącza o macierzy M. Re jest wkładem pary skoków do
energii. W definicji nie ma pól zredukowanych, ładunku ani prądów abelowych. -/
def jrBond (r : ℝ) (a : Fin 3) (M : Mat2) (X Y : IsoSpinor) : ℂ :=
  jrInner X (isoActSpinor M (onSpin (hop r 1 a) Y))

/-- Część energii pochodząca z odwróconego skoku. -/
theorem jrBond_adj (r : ℝ) (a : Fin 3) (M : Mat2) (X Y : IsoSpinor) :
    star (jrBond r a M X Y) = jrInner Y (isoActSpinor Mᴴ (onSpin (hop r (-1) a) X)) :=
  jrInner_tensor_adj (hop_linear r (-1) a) (hop_adj r a) M X Y

/-- Liniowość amplitudy w dowolnej kombinacji macierzy. -/
theorem jrBond_linear (r : ℝ) (a : Fin 3) (M N : Mat2) (X Y : IsoSpinor) (z w : ℂ) :
    jrBond r a (z • M + w • N) X Y = z * jrBond r a M X Y + w * jrBond r a N X Y := by
  simp only [jrBond, actSpinor_add, actSpinor_smul, jrInner_add, jrInner_smul]

/-- Niezmienniczość amplitudy przy niezależnej zmianie bazy na obu końcach. -/
theorem jrBond_gauge (r : ℝ) (a : Fin 3) (M : Mat2) (X Y : IsoSpinor)
    {G H : Mat2} (hG : IsUnitaryMat G) (hH : IsUnitaryMat H) :
    jrBond r a (G * M * Hᴴ) (isoActSpinor G X) (isoActSpinor H Y) = jrBond r a M X Y := by
  simp only [jrBond, onSpin_comm (hop_linear r 1 a), ← actSpinor_mul]
  rw [Matrix.mul_assoc, hH.1, Matrix.mul_one, actSpinor_mul, jrInner_unitary hG]

/-- Lokalny blok operatora zawiera masę, diagonalne 3r i sprzężenie Yukawy. -/
def onsite (m r gY : ℝ) (Φ : Mat2) (X : IsoSpinor) : IsoSpinor :=
  ((m + 3*r : ℝ) : ℂ) • onSpin betaSpin X +
  (gY : ℂ) • isoActSpinor Φ (onSpin axial X)

/-- Dla hermitowskiego pola Higgsa lokalny blok nie jest źródłem liczby. -/
theorem onsite_im_zero (m r gY : ℝ) {Φ : Mat2} (hΦ : Φᴴ = Φ) (X : IsoSpinor) :
    (jrInner X (onsite m r gY Φ X)).im = 0 := by
  have hb := jrInner_tensor_adj betaSpin_linear betaSpin_hermitian (1 : Mat2) X X
  rw [actSpinor_one, Matrix.conjTranspose_one, actSpinor_one] at hb
  have ha := jrInner_tensor_adj axial_linear axial_hermitian Φ X X
  rw [hΦ] at ha
  have hs : star (jrInner X (onsite m r gY Φ X)) = jrInner X (onsite m r gY Φ X) := by
    simp only [onsite, jrInner_add, jrInner_smul, star_add, star_mul', hb, ha]
    simp
  have hi := congrArg Complex.im hs
  rw [Complex.star_def, Complex.conj_im] at hi
  linarith

section Energy
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Amplituda skoku w przód na łączu (a,x). -/
def bondAt (r : ℝ) (U : NonAbelianLinks n 2) (Ψ : DoubletField n)
    (a : Fin 3) (x : Sites n) : ℂ :=
  jrBond r a (U a x) (Ψ x) (Ψ (after a x))

/-- Rozkład rzeczywistego `jrDiracH` z 31B na blok lokalny i skoki.
Tutaj nie zakłada się abelowości, unitarności U ani stałości Φ. -/
theorem jrDiracH_hopping (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) (x : Sites n) :
    jrDiracH m r gY U Φ Ψ x = onsite m r gY (Φ x) (Ψ x) +
      (2 : ℂ)⁻¹ • ∑ a : Fin 3,
        (isoActSpinor (U a x) (onSpin (hop r 1 a) (Ψ (after a x))) +
         isoActSpinor (U a (before a x))ᴴ (onSpin (hop r (-1) a) (Ψ (before a x)))) := by
  simp only [onsite, ← onSpin_comm axial_linear, ← onSpin_comm (hop_linear _ _ _)]
  funext i
  apply Prod.ext <;>
    simp only [jrDiracH, jrWeylKin, jrCovDiff, jrWilsonLap, Fin.sum_univ_three,
      Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      onSpin, betaSpin, hop, axial, isoActSpinor, pauli_smul, pauli_sub, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat] <;> module

/-- Wkład łącza odwróconego jest sprzężeniem amplitudy skoku do przodu. -/
theorem jrInner_hopping (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) (x : Sites n) :
    jrInner (Ψ x) (jrDiracH m r gY U Φ Ψ x) =
      jrInner (Ψ x) (onsite m r gY (Φ x) (Ψ x)) +
      (2 : ℂ)⁻¹ * ∑ a : Fin 3, (bondAt r U Ψ a x + star (bondAt r U Ψ a (before a x))) := by
  rw [jrDiracH_hopping, jrInner_add, jrInner_smul, jrInner_sum]
  simp only [jrInner_add, bondAt, jrBond_adj, after_before]
  rfl

/-- Energia materii na całym torusie, zdefiniowana bezpośrednio przez JR. -/
def jrEnergy (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) : ℝ :=
  ∑ x, (jrInner (Ψ x) (jrDiracH m r gY U Φ Ψ x)).re

/-- Dokładny rozkład energii z uwzględnieniem obu orientacji, także na
torusach z osiami długości jeden i dwa. Każde łącze występuje w sumie raz. -/
theorem jrEnergy_decomp (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) :
    jrEnergy m r gY U Φ Ψ =
      (∑ x, (jrInner (Ψ x) (onsite m r gY (Φ x) (Ψ x))).re) +
      ∑ a, ∑ x, (bondAt r U Ψ a x).re := by
  have hc : (2 : ℂ)⁻¹ = ((1/2 : ℝ) : ℂ) := by push_cast; ring
  simp only [jrEnergy, jrInner_hopping, hc, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, Complex.star_def, Complex.conj_re]
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs : (∑ x, (bondAt r U Ψ a (before a x)).re) =
      ∑ x, (bondAt r U Ψ a x).re :=
    Equiv.sum_comp (translation (n := n) a).symm (fun x => (bondAt r U Ψ a x).re)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hs]
  ring

/-- Zamiana dokładnie jednej macierzy łącza, z zachowaniem obu kierunków
jej użycia w rzeczywistym hamiltonianie JR. -/
def replaceLink (U : NonAbelianLinks n 2) (a : Fin 3) (x : Sites n) (M : Mat2) :
    NonAbelianLinks n 2 :=
  fun b y => if b = a then if y = x then M else U b y else U b y

/-- Skończona zmiana energii przy dowolnej zamianie jednego łącza. -/
theorem jrEnergy_replace (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) (a : Fin 3) (x : Sites n) (M : Mat2) :
    jrEnergy m r gY (replaceLink U a x M) Φ Ψ =
      jrEnergy m r gY U Φ Ψ - (bondAt r U Ψ a x).re +
        (jrBond r a M (Ψ x) (Ψ (after a x))).re := by
  let δ := (jrBond r a M (Ψ x) (Ψ (after a x))).re - (bondAt r U Ψ a x).re
  have hb (b : Fin 3) (y : Sites n) :
      (bondAt r (replaceLink U a x M) Ψ b y).re =
        (bondAt r U Ψ b y).re + if b = a then (if y = x then δ else 0) else 0 := by
    by_cases h : b = a
    · subst b
      by_cases k : y = x
      · subst y
        simp only [bondAt, replaceLink, δ, ite_true]
        ring
      · simp [bondAt, replaceLink, k]
    · simp [bondAt, replaceLink, h]
  rw [jrEnergy_decomp, jrEnergy_decomp]
  simp only [hb, Finset.sum_add_distrib]
  have hs : (∑ b : Fin 3, ∑ y : Sites n,
      if b = a then (if y = x then δ else 0) else 0) = δ := by
    rw [Finset.sum_comm]
    simp
  rw [hs]
  unfold δ
  ring

/-- Pochodna energii jednego skoku jest pochodną pełnej energii
wzdłuż tej samej jednoparametrowej wariacji łącza. -/
theorem jrEnergy_link_deriv (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) (a : Fin 3) (x : Sites n) {M : ℝ → Mat2} {d t : ℝ}
    (hd : HasDerivAt (fun s => (jrBond r a (M s) (Ψ x) (Ψ (after a x))).re) d t) :
    HasDerivAt (fun s => jrEnergy m r gY (replaceLink U a x (M s)) Φ Ψ) d t := by
  simp only [jrEnergy_replace]
  exact hd.const_add _

end Energy

/-! ## Pochodna po kącie i jej interpretacja -/

/-- Droga o stycznej iK w jedynce. Dla K = I jest to wspólna faza U(2),
dla K = Φ(u) jest to rzeczywisty obrót Hopfa w SU(2). Dla ogólnego K
korzystamy jedynie ze stycznej, bez założenia o przynależności drogi do grupy. -/
def turn (K : Mat2) (t : ℝ) : Mat2 :=
  (Real.cos t : ℂ) • (1 : Mat2) + ((Real.sin t : ℂ) * Complex.I) • K

/-- Punkt początkowy obu wariacji. -/
theorem turn_zero (K : Mat2) : turn K 0 = 1 := by simp [turn]

/-- Wariacja liczby mnoży łącze przez wspólną fazę. -/
theorem turn_one (t : ℝ) : turn 1 t = rot t • (1 : Mat2) := by
  rw [turn, ← add_smul, rot, mul_comm Complex.I]

/-- Wariacja generatora Higgsa odbywa się w grupie SU(2). -/
theorem turn_hopf {u : SeedPair} (hu : normSq u = 1) (t : ℝ) :
    turn (blochHiggs u) t = hopfRot t u := by
  rw [turn, hopfRot, hu, Complex.ofReal_one, div_one]

/-- Dokładna pochodna energii skoku w kierunku generatora K. -/
theorem jrBond_turn_deriv (K : Mat2) (r : ℝ) (a : Fin 3) (M : Mat2) (X Y : IsoSpinor) :
    HasDerivAt (fun t => (jrBond r a (turn K t * M) X Y).re)
      (Complex.I * jrBond r a (K * M) X Y).re 0 := by
  have he (t : ℝ) :
      (jrBond r a (turn K t * M) X Y).re =
        Real.cos t * (jrBond r a M X Y).re +
        Real.sin t * (Complex.I * jrBond r a (K * M) X Y).re := by
    rw [turn, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      jrBond_linear, mul_assoc]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  simp only [he]
  refine (((Real.hasDerivAt_cos 0).mul_const _).add
    ((Real.hasDerivAt_sin 0).mul_const _)).congr_deriv ?_
  simp

section Currents
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Prąd izospinowy w kierunku K, zdefiniowany przez różniczkowanie
energii pojedynczego łącza, z generatorem działającym od lewej. -/
def jrCurrent (K : Mat2) (r : ℝ) (U : NonAbelianLinks n 2)
    (Ψ : DoubletField n) : LinkArray n :=
  fun a x => deriv (fun t => (jrBond r a (turn K t * U a x) (Ψ x) (Ψ (after a x))).re) 0

/-- Prąd liczby odpowiada fazie wspólnej obu izospinów. -/
def jrNumberCurrent (r : ℝ) (U : NonAbelianLinks n 2) (Ψ : DoubletField n) : LinkArray n :=
  jrCurrent 1 r U Ψ

/-- Prąd ładunku odpowiada minus pochodnej energii po rzeczywistym potencjale.
Przy wzroście A o t kąt rośnie o q t, a nie o sam t. -/
def jrChargeCurrent (u : SeedPair) (r q : ℝ) (U : NonAbelianLinks n 2)
    (Ψ : DoubletField n) : LinkArray n :=
  fun a x => -deriv
    (fun t => (jrBond r a (hopfRot (q * t) u * U a x) (Ψ x) (Ψ (after a x))).re) 0

/-- Wartość prądu jako biliniowej formy na polach. -/
theorem jrCurrent_eval (K : Mat2) (r : ℝ) (U : NonAbelianLinks n 2)
    (Ψ : DoubletField n) (a : Fin 3) (x : Sites n) :
    jrCurrent K r U Ψ a x = (Complex.I * jrBond r a (K * U a x) (Ψ x) (Ψ (after a x))).re :=
  (jrBond_turn_deriv K r a (U a x) (Ψ x) (Ψ (after a x))).deriv

/-- Prąd liczby to minus część urojona pełnej amplitudy. -/
theorem jrNumber_eval (r : ℝ) (U : NonAbelianLinks n 2) (Ψ : DoubletField n)
    (a : Fin 3) (x : Sites n) :
    jrNumberCurrent r U Ψ a x = -(bondAt r U Ψ a x).im := by
  rw [jrNumberCurrent, jrCurrent_eval, Matrix.one_mul]
  simp [bondAt]

/-- Liniowość prądu w generatorze jako rzeczywistej zmiennej. -/
theorem jrCurrent_linear (K L : Mat2) (c d r : ℝ) (U : NonAbelianLinks n 2)
    (Ψ : DoubletField n) :
    jrCurrent ((c : ℂ) • K + (d : ℂ) • L) r U Ψ =
      c • jrCurrent K r U Ψ + d • jrCurrent L r U Ψ := by
  funext a x
  simp only [jrCurrent_eval, Matrix.add_mul, Matrix.smul_mul, jrBond_linear, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Wariacja energii całego torusa odtwarza lokalną definicję prądu. -/
theorem jrEnergy_current (K : Mat2) (m r gY : ℝ) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2) (Ψ : DoubletField n) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun t =>
      jrEnergy m r gY (replaceLink U a x (turn K t * U a x)) Φ Ψ)
      (jrCurrent K r U Ψ a x) 0 := by
  rw [jrCurrent_eval]
  exact jrEnergy_link_deriv m r gY U Φ Ψ a x (jrBond_turn_deriv K r a (U a x) _ _)

/-- Identyfikacja prądu liczby przez wariację globalnej energii względem
kąta wspólnej fazy U(2) na jednym łączu. -/
theorem jrEnergy_number (m r gY : ℝ) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2) (Ψ : DoubletField n) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun t =>
      jrEnergy m r gY (replaceLink U a x (rot t • U a x)) Φ Ψ)
      (jrNumberCurrent r U Ψ a x) 0 := by
  simpa only [turn_one, Matrix.smul_mul, Matrix.one_mul, jrNumberCurrent] using
    jrEnergy_current 1 m r gY U Φ Ψ a x

/-- Reguła łańcuchowa dla obrotu przez kąt q t wokół osi u. -/
theorem jrBond_hopf_deriv {u : SeedPair} (hu : normSq u = 1) (r q : ℝ)
    (U : NonAbelianLinks n 2) (Ψ : DoubletField n) (a : Fin 3) (x : Sites n) :
    HasDerivAt
      (fun t => (jrBond r a (hopfRot (q * t) u * U a x) (Ψ x) (Ψ (after a x))).re)
      (q * jrCurrent (blochHiggs u) r U Ψ a x) 0 := by
  have hd : HasDerivAt
      (fun t => (jrBond r a (hopfRot t u * U a x) (Ψ x) (Ψ (after a x))).re)
      (jrCurrent (blochHiggs u) r U Ψ a x) (q * 0) := by
    rw [mul_zero, jrCurrent_eval]
    simpa only [turn_hopf hu] using
      jrBond_turn_deriv (blochHiggs u) r a (U a x) (Ψ x) (Ψ (after a x))
  have hc := hd.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul q)
  rw [mul_one, mul_comm _ q] at hc
  exact hc

/-- Czynnik ładunku i znak wynikają z różniczkowania. -/
theorem jrCharge_eq_axis {u : SeedPair} (hu : normSq u = 1) (r q : ℝ)
    (U : NonAbelianLinks n 2) (Ψ : DoubletField n) :
    jrChargeCurrent u r q U Ψ = (-q) • jrCurrent (blochHiggs u) r U Ψ := by
  funext a x
  rw [jrChargeCurrent, (jrBond_hopf_deriv hu r q U Ψ a x).deriv]
  simp only [Pi.smul_apply, smul_eq_mul, neg_mul]

/-- Minus prąd ładunku jest pochodną całej energii wzdłuż tej wariacji SU(2). -/
theorem jrEnergy_charge {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (Ψ : DoubletField n)
    (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun t =>
      jrEnergy m r gY (replaceLink U a x (hopfRot (q * t) u * U a x)) Φ Ψ)
      (-jrChargeCurrent u r q U Ψ a x) 0 := by
  rw [jrCharge_eq_axis hu]
  simp only [Pi.smul_apply, smul_eq_mul, neg_mul, neg_neg]
  exact jrEnergy_link_deriv m r gY U Φ Ψ a x (jrBond_hopf_deriv hu r q U Ψ a x)

omit [∀ a, NeZero (n a)] in
/-- Potencjał po zmianie tylko jednej liczby rzeczywistej A(a,x). -/
def bump (A : LinkArray n) (a : Fin 3) (x : Sites n) (t : ℝ) : LinkArray n :=
  fun b y => if b = a then if y = x then A b y + t else A b y else A b y

omit [∀ a, NeZero (n a)] in
/-- Zmienianie liczby A(a,x) i osadzenie komutują z odpowiednim obrotem łącza. -/
theorem embed_bump {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (A : LinkArray n) (a : Fin 3) (x : Sites n) (t : ℝ) :
    embed u q (bump A a x t) =
      replaceLink (embed u q A) a x (hopfRot (q * t) u * embed u q A a x) := by
  funext b y
  by_cases hb : b = a
  · subst b
    by_cases hy : y = x
    · subst y
      simp only [embed, bump, replaceLink, ite_true, hopf_add hu, mul_add, add_comm]
    · simp [embed, bump, replaceLink, hy]
  · simp [embed, bump, replaceLink, hb]

/-- Formuła wariacyjna bez pomocniczego parametru macierzowego: minus pochodna
względem jednej współrzędnej rzeczywistego potencjału z 31B. -/
theorem jrEnergy_bump {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : LinkArray n) (Φ : Sites n → Mat2) (Ψ : DoubletField n) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun t => jrEnergy m r gY (embed u q (bump A a x t)) Φ Ψ)
      (-jrChargeCurrent u r q (embed u q A) Ψ a x) 0 := by
  simp only [embed_bump hu]
  exact jrEnergy_charge hu m r gY q _ Φ Ψ a x

/-! ## Kowariancja i bilans lokalny przed i po redukcji -/

/-- Kowariancja wszystkich składowych prądu przy lokalnej zmianie bazy.
Generator na początku łącza transformuje się w reprezentacji dołączonej. -/
theorem jrCurrent_gauge (K : Mat2) (r : ℝ) (U : NonAbelianLinks n 2)
    (Ψ : DoubletField n) (G : GaugeField n 2) (hG : ∀ x, IsUnitaryMat (G x))
    (a : Fin 3) (x : Sites n) :
    jrCurrent (G x * K * (G x)ᴴ) r (nonAbelianGaugeTransform G U)
      (fun y => isoActSpinor (G y) (Ψ y)) a x = jrCurrent K r U Ψ a x := by
  have h : G x * K * (G x)ᴴ * (G x * U a x * (G (after a x))ᴴ) =
      G x * (K * U a x) * (G (after a x))ᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (G x)ᴴ (G x), (hG x).1, Matrix.one_mul]
  rw [jrCurrent_eval, jrCurrent_eval, nonAbelianGaugeTransform, h,
    jrBond_gauge _ _ _ _ _ (hG x) (hG (after a x))]

/-- Prąd liczby jest niezmiennikiem lokalnego cechowania unitarnego. -/
theorem jrNumber_gauge (r : ℝ) (U : NonAbelianLinks n 2)
    (Ψ : DoubletField n) (G : GaugeField n 2) (hG : ∀ x, IsUnitaryMat (G x)) :
    jrNumberCurrent r (nonAbelianGaugeTransform G U) (fun y => isoActSpinor (G y) (Ψ y)) =
      jrNumberCurrent r U Ψ := by
  funext a x
  simpa only [jrNumberCurrent, Matrix.mul_one, (hG x).2] using
    jrCurrent_gauge 1 r U Ψ G hG a x

/-- Prąd ładunku jest niezmiennikiem resztkowego cechowania Hopfa. -/
theorem jrCharge_residual {u : SeedPair} (hu : normSq u = 1) (r q : ℝ)
    (U : NonAbelianLinks n 2) (Ψ : DoubletField n) (h : Sites n → ℝ) :
    jrChargeCurrent u r q (nonAbelianGaugeTransform (residual u q h) U)
      (fun y => isoActSpinor (residual u q h y) (Ψ y)) =
      jrChargeCurrent u r q U Ψ := by
  have hG (x : Sites n) : IsUnitaryMat (residual u q h x) :=
    hopfRot_unitary _ (ne_zero_of_eq_one hu)
  have hcurr : jrCurrent (blochHiggs u) r (nonAbelianGaugeTransform (residual u q h) U)
      (fun y => isoActSpinor (residual u q h y) (Ψ y)) = jrCurrent (blochHiggs u) r U Ψ := by
    funext a x
    have hh := jrCurrent_gauge (blochHiggs u) r U Ψ (residual u q h) hG a x
    rw [(residual_stabilizes hu q h x).2] at hh
    exact hh
  exact (jrCharge_eq_axis hu r q _ _).trans
    ((congrArg (fun J : LinkArray n => (-q) • J) hcurr).trans
      (jrCharge_eq_axis hu r q U Ψ).symm)

/-- Lokalne równanie ciągłości liczby dla dowolnych łączy, bez założenia
o abelowym tle lub stałości Higgsa. -/
theorem jrNumber_continuity (m r gY : ℝ) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x) (Ψ : DoubletField n) (x : Sites n) :
    2 * (jrInner (Ψ x) (jrDiracH m r gY U Φ Ψ x)).im +
      divergence (jrNumberCurrent r U Ψ) x = 0 := by
  have hc : (2 : ℂ)⁻¹ = ((1/2 : ℝ) : ℂ) := by push_cast; ring
  rw [jrInner_hopping, Complex.add_im, onsite_im_zero _ _ _ (hΦ x)]
  simp only [hc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    zero_add, Complex.im_sum, Complex.add_im, Complex.star_def, Complex.conj_im,
    divergence, diff, jrNumber_eval]
  rw [← mul_assoc, show (2 : ℝ) * (1/2) = 1 by norm_num, one_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun a _ => by ring

/-- Dywergencja izospinowa. Generator przychodzącego łącza przenosimy
z węzła x do jego początku x−a, zgodnie z konwencją JR. -/
def jrCovDiv (K : Mat2) (r : ℝ) (U : NonAbelianLinks n 2) (Ψ : DoubletField n)
    (x : Sites n) : ℝ :=
  ∑ a, (jrCurrent K r U Ψ a x -
    jrCurrent (U a (before a x) * K * (U a (before a x))ᴴ) r U Ψ a (before a x))

omit [∀ a, NeZero (n a)] in
/-- Wkład lokalny w równaniu izospinu jest dokładnie komutatorem z polem Higgsa. -/
theorem onsite_torque (m r gY : ℝ) {K Φ : Mat2} (hK : Kᴴ = K) (hΦ : Φᴴ = Φ)
    (X : IsoSpinor) :
    2 * (jrInner (isoActSpinor K X) (onsite m r gY Φ X)).im =
      gY * (jrInner X (isoActSpinor (K * Φ - Φ * K) (onSpin axial X))).im := by
  have hb := jrInner_tensor_adj betaSpin_linear betaSpin_hermitian K X X
  rw [hK] at hb
  have ha := jrInner_tensor_adj axial_linear axial_hermitian (K * Φ) X X
  rw [Matrix.conjTranspose_mul, hK, hΦ] at ha
  have hbi := congrArg Complex.im hb
  have hai := congrArg Complex.im ha
  rw [Complex.star_def, Complex.conj_im] at hbi hai
  have hleft (Y : IsoSpinor) : jrInner (isoActSpinor K X) Y = jrInner X (isoActSpinor K Y) := by
    rw [jrInner_adj, hK]
  have hsub : jrInner X (isoActSpinor (K * Φ - Φ * K) (onSpin axial X)) =
      jrInner X (isoActSpinor (K * Φ) (onSpin axial X)) -
      jrInner X (isoActSpinor (Φ * K) (onSpin axial X)) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (Φ * K), actSpinor_add, actSpinor_smul,
      jrInner_add, jrInner_smul, neg_one_mul, sub_eq_add_neg]
  rw [hsub, onsite, jrInner_add, jrInner_smul, jrInner_smul, hleft, hleft, ← actSpinor_mul]
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    zero_mul, add_zero]
  linear_combination -(m + 3*r) * hbi - gY * hai

/-- Dokładne lokalne równanie bilansu w każdym hermitowskim kierunku K.
Dla ogólnego generatora pojawia się źródło związane z komutatorem [K,Φ]. -/
theorem jrCurrent_ward {K : Mat2} (hK : Kᴴ = K) (m r gY : ℝ)
    (U : NonAbelianLinks n 2) (hU : ∀ a x, IsUnitaryMat (U a x))
    (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x) (Ψ : DoubletField n) (x : Sites n) :
    2 * (jrInner (isoActSpinor K (Ψ x)) (jrDiracH m r gY U Φ Ψ x)).im +
      jrCovDiv K r U Ψ x =
    gY * (jrInner (Ψ x) (isoActSpinor (K * Φ x - Φ x * K) (onSpin axial (Ψ x)))).im := by
  have hc : (2 : ℂ)⁻¹ = ((1/2 : ℝ) : ℂ) := by push_cast; ring
  have hleft (Y : IsoSpinor) :
      jrInner (isoActSpinor K (Ψ x)) Y = jrInner (Ψ x) (isoActSpinor K Y) := by
    rw [jrInner_adj, hK]
  have hf (a : Fin 3) :
      jrInner (isoActSpinor K (Ψ x))
        (isoActSpinor (U a x) (onSpin (hop r 1 a) (Ψ (after a x)))) =
      jrBond r a (K * U a x) (Ψ x) (Ψ (after a x)) := by
    rw [hleft, ← actSpinor_mul]
    rfl
  have hb (a : Fin 3) :
      jrInner (isoActSpinor K (Ψ x))
        (isoActSpinor (U a (before a x))ᴴ (onSpin (hop r (-1) a) (Ψ (before a x)))) =
      star (jrBond r a (U a (before a x) * K) (Ψ (before a x)) (Ψ x)) := by
    rw [hleft, ← actSpinor_mul, jrBond_adj, Matrix.conjTranspose_mul, hK]
  have ht (a : Fin 3) (y : Sites n) :
      U a y * K * (U a y)ᴴ * U a y = U a y * K := by
    rw [Matrix.mul_assoc, (hU a y).1, Matrix.mul_one]
  rw [← onsite_torque m r gY hK (hΦ x), jrDiracH_hopping, jrInner_add, jrInner_smul,
    jrInner_sum, Complex.add_im, mul_add, add_assoc]
  apply add_eq_left.mpr
  simp only [jrInner_add, hf, hb, hc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.im_sum, Complex.add_im, Complex.star_def, Complex.conj_im,
    jrCovDiv, jrCurrent_eval, ht, after_before, Complex.mul_re, Complex.I_re, Complex.I_im,
    one_mul, zero_sub]
  rw [← mul_assoc, show (2 : ℝ) * (1/2) = 1 by norm_num, one_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun a _ => by ring

/-- W kierunku stabilizatora znika zarówno źródło, jak i transport generatora
w dywergencji. Dotyczy także pól łączy podanych bez wyboru kątów. -/
theorem jrCurrent_stabilizer_continuity {K : Mat2} (hK : Kᴴ = K) (m r gY : ℝ)
    (U : NonAbelianLinks n 2) (hU : ∀ a x, IsUnitaryMat (U a x))
    (hs : ∀ a x, U a x * K * (U a x)ᴴ = K)
    (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x) (hcomm : ∀ x, K * Φ x = Φ x * K)
    (Ψ : DoubletField n) (x : Sites n) :
    2 * (jrInner (isoActSpinor K (Ψ x)) (jrDiracH m r gY U Φ Ψ x)).im +
      divergence (jrCurrent K r U Ψ) x = 0 := by
  have hw := jrCurrent_ward hK m r gY U hU Φ hΦ Ψ x
  have hz : isoActSpinor (0 : Mat2) (onSpin axial (Ψ x)) = 0 := by
    funext i
    simp [actSpinor_apply]
  have hi : jrInner (Ψ x) 0 = 0 := by simp [jrInner, diracInner, pairInner]
  simpa only [jrCovDiv, hs, divergence, diff, hcomm, sub_self, hz, hi, Complex.zero_im,
    mul_zero] using hw

/-- Lokalne równanie ciągłości ładunku na osadzonym tle. -/
theorem jrCharge_continuity {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : LinkArray n) (Ψ : DoubletField n) (x : Sites n) :
    (-q) * (2 * (jrInner (isoActSpinor (blochHiggs u) (Ψ x))
      (jrDiracH m r gY (embed u q A) (fun _ => blochHiggs u) Ψ x)).im) +
      divergence (jrChargeCurrent u r q (embed u q A) Ψ) x = 0 := by
  have hU (a : Fin 3) (y : Sites n) : IsUnitaryMat (embed u q A a y) :=
    hopfRot_unitary _ (ne_zero_of_eq_one hu)
  have hw := jrCurrent_stabilizer_continuity (blochHiggs_hermitian u) m r gY _ hU
    (fun a y => (embed_stabilizes hu q A a y).2) (fun _ => blochHiggs u)
    (fun _ => blochHiggs_hermitian u) (fun _ => rfl) Ψ x
  have hd (J : LinkArray n) : divergence ((-q) • J) x = (-q) * divergence J x := by
    simp only [divergence, diff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub]
  rw [jrCharge_eq_axis hu, hd, ← mul_add, hw, mul_zero]

end Currents

/-! ## Redukcja wszystkich prądów w kierunku stabilizatora -/

/-- Operator liniowy na spinie zachowuje superpozycję izospinową. -/
theorem onSpin_mix {F : DiracSpinor → DiracSpinor} (hF : SpinLinear F)
    (u : SeedPair) (P D : DiracSpinor) :
    onSpin F (mix u P D) = mix u (F P) (F D) := by
  rw [mix_as_iso, onSpin_comm hF, mix_as_iso]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Gęstość ładunku dubletu, bez podstawiania rozkładu pól. -/
def jrChargeDensity (u : SeedPair) (q : ℝ) (X : IsoSpinor) : ℝ :=
  (-q) * (jrInner X (isoActSpinor (blochHiggs u) X)).re

/-- Różnica gęstości liczby z odpowiednimi znakami ładunku. -/
theorem jrChargeDensity_mix {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (P D : DiracSpinor) :
    jrChargeDensity u q (mix u P D) = q * (diracDensity D - diracDensity P) := by
  rw [jrChargeDensity, actSpinor_mix (higgs_in_frame hu), jrInner_mix hu, one_smul,
    neg_one_smul, diracInner_self]
  have h : diracInner D (-D) = -(diracDensity D : ℂ) := by
    rw [← diracInner_self]
    simp only [diracInner, pairInner, Prod.fst_neg, Prod.snd_neg, mul_neg]
    ring
  rw [h, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_re]
  ring

section Reduction
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Rozkład amplitudy skoku. `linkCoeff` pochodzi z dowodu zachowania
energii w L4, zarówno z członem kinetycznym, jak i członem Wilsona. -/
theorem jrBond_diag {u : SeedPair} (hu : normSq u = 1) {M : Mat2} {z w : ℂ}
    (hM : M * frame u = frame u * diag₂ z w)
    (r : ℝ) (P D : DiracField n) (a : Fin 3) (x : Sites n) :
    jrBond r a M (join u P D x) (join u P D (after a x)) =
      z * linkCoeff r P a x + w * linkCoeff r D a x := by
  rw [jrBond, join, join, onSpin_mix (hop_linear _ _ _), actSpinor_mix hM, jrInner_mix hu]
  simp only [diracInner, hop, linkCoeff, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right,
    pairInner_sub_right, Complex.ofReal_one]
  ring

/-- Na osadzonym łączu amplituda energii jest sumą składników 31B. -/
theorem bondAt_join {u : SeedPair} (hu : normSq u = 1) (r q : ℝ)
    (A : LinkArray n) (P D : DiracField n) (a : Fin 3) (x : Sites n) :
    bondAt r (embed u q A) (join u P D) a x =
      star (gridLink (-q) A a x) * linkCoeff r P a x +
      star (gridLink q A a x) * linkCoeff r D a x :=
  jrBond_diag hu (forward_frame hu q A a x) r P D a x

/-- Tożsamość dla dowolnej rzeczywistej wagi jednej gałęzi. -/
theorem weighted_link_current (k r q : ℝ) (A : LinkArray n) (P : DiracField n)
    (a : Fin 3) (x : Sites n) :
    (Complex.I * ((k : ℂ) * star (gridLink q A a x) * linkCoeff r P a x)).re =
      k * diracWilsonCurrent r q A P a x := by
  have he (z w : ℂ) : Complex.I * ((k : ℂ) * z * w) =
      -(k : ℂ) * (-Complex.I * z * w) := by ring
  rw [he, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, linkCoeff_current_identity]
  ring

/-- Dla każdego generatora diagonalnego w bazie u, K u prąd jest ważoną
sumą pełnych prądów liczby obu gałęzi. Nie ma wyrazów mieszanych. -/
theorem jrCurrent_diag {u : SeedPair} (hu : normSq u = 1) {K : Mat2} (k l : ℝ)
    (hK : K * frame u = frame u * diag₂ k l)
    (r q : ℝ) (A : LinkArray n) (P D : DiracField n) :
    jrCurrent K r (embed u q A) (join u P D) =
      k • diracWilsonCurrent r (-q) A P + l • diracWilsonCurrent r q A D := by
  funext a x
  have hM : (K * embed u q A a x) * frame u =
      frame u * diag₂ ((k : ℂ) * star (gridLink (-q) A a x))
        ((l : ℂ) * star (gridLink q A a x)) := by
    rw [Matrix.mul_assoc, forward_frame hu, ← Matrix.mul_assoc, hK, Matrix.mul_assoc,
      diag₂_mul]
  rw [jrCurrent_eval, jrBond_diag hu hM r P D a x, mul_add, Complex.add_re,
    weighted_link_current, weighted_link_current]
  rfl

/-- Wspólna faza mierzy sumę prądów liczby, z pełnym wkładem Wilsona. -/
theorem jrNumber_join {u : SeedPair} (hu : normSq u = 1) (r q : ℝ)
    (A : LinkArray n) (P D : DiracField n) :
    jrNumberCurrent r (embed u q A) (join u P D) =
      diracWilsonCurrent r (-q) A P + diracWilsonCurrent r q A D := by
  have hid : (1 : Mat2) * frame u = frame u * diag₂ ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one, show diag₂ 1 1 = 1 from Matrix.one_fin_two.symm,
      Matrix.mul_one, Matrix.one_mul]
  rw [jrNumberCurrent, jrCurrent_diag hu 1 1 hid, one_smul, one_smul]

/-- Obrót wokół osi Higgsa mierzy różnicę prądów, przed przemnożeniem
przez sprzężenie do potencjału rzeczywistego. -/
theorem jrAxis_join {u : SeedPair} (hu : normSq u = 1) (r q : ℝ)
    (A : LinkArray n) (P D : DiracField n) :
    jrCurrent (blochHiggs u) r (embed u q A) (join u P D) =
      diracWilsonCurrent r (-q) A P - diracWilsonCurrent r q A D := by
  have hb : blochHiggs u * frame u = frame u * diag₂ ((1 : ℝ) : ℂ) ((-1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.ofReal_one, higgs_in_frame hu]
  rw [jrCurrent_diag hu 1 (-1) hb, one_smul, neg_one_smul, sub_eq_add_neg]

/-- Źródło Maxwella ma wagi −q i +q zgodne z ładunkami obu składowych. -/
theorem jrCharge_join {u : SeedPair} (hu : normSq u = 1) (r q : ℝ)
    (A : LinkArray n) (P D : DiracField n) :
    jrChargeCurrent u r q (embed u q A) (join u P D) =
      (-q) • diracWilsonCurrent r (-q) A P + q • diracWilsonCurrent r q A D := by
  rw [jrCharge_eq_axis hu, jrAxis_join hu, smul_sub, neg_smul q (diracWilsonCurrent r q A D),
    sub_neg_eq_add]

/-- Bezpośrednie połączenie z `twoSpeciesCurrent` L5. Pole D ma ładunek +q,
pole P ma ładunek −q. L5 dokłada czynnik q dopiero w równaniu Maxwella. -/
theorem jrCharge_twoSpecies {u : SeedPair} (hu : normSq u = 1) (r q : ℝ)
    (A : LinkArray n) (P D : DiracField n) :
    jrChargeCurrent u r q (embed u q A) (join u P D) = q • twoSpeciesCurrent r q A D P := by
  rw [jrCharge_join hu]
  funext a x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, twoSpeciesCurrent]
  ring

/-- Weryfikacja prądu jako pochodnej pełnej energii `jrDiracH`, bezpośrednio
z prawą stroną L5, dla każdego gY i nawet dowolnego zamrożonego Φ. -/
theorem jrEnergy_variation_twoSpecies {u : SeedPair} (hu : normSq u = 1)
    (m r gY q : ℝ) (A : LinkArray n) (Φ : Sites n → Mat2) (P D : DiracField n)
    (a : Fin 3) (x : Sites n) :
    HasDerivAt
      (fun t => jrEnergy m r gY (embed u q (bump A a x t)) Φ (join u P D))
      (-(q * twoSpeciesCurrent r q A D P a x)) 0 := by
  simpa only [jrCharge_twoSpecies hu, Pi.smul_apply, smul_eq_mul] using
    jrEnergy_bump hu m r gY q A Φ (join u P D) a x

/-- Równoczesne rozłożenie obu prądów dla dowolnego pola bez jawnie zadanej pary. -/
theorem currents_all_fields {u : SeedPair} (hu : normSq u = 1) (r q : ℝ)
    (A : LinkArray n) (Ψ : DoubletField n) :
    let p := (fieldEquiv hu).symm Ψ
    jrNumberCurrent r (embed u q A) Ψ =
      diracWilsonCurrent r (-q) A p.1 + diracWilsonCurrent r q A p.2 ∧
    jrChargeCurrent u r q (embed u q A) Ψ = q • twoSpeciesCurrent r q A p.2 p.1 := by
  intro p
  have h : join u p.1 p.2 = Ψ := (fieldEquiv hu).apply_symm_apply Ψ
  exact ⟨by rw [← h, jrNumber_join hu], by rw [← h, jrCharge_twoSpecies hu]⟩

/-! ## Energia i więzy dwóch gatunków -/

/-- Składnik chiralny poza energią standardowego operatora L4. -/
def axialExpectation (P : DiracField n) : ℝ :=
  ∑ x, (diracInner (P x) (axial (P x))).re

/-- Podział energii na dwa wkłady L4 i różnicę członów chiralnych. -/
theorem jrEnergy_join {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : LinkArray n) (P D : DiracField n) :
    jrEnergy m r gY (embed u q A) (fun _ => blochHiggs u) (join u P D) =
      matterEnergy m r (-q) A P + matterEnergy m r q A D +
      gY * (axialExpectation P - axialExpectation D) := by
  have he (g q' : ℝ) (Q : DiracField n) (x : Sites n) :
      (diracInner (Q x) (chiralDW m r g q' A Q x)).re =
        (diracInner (Q x) (diracWilsonH m r q' A Q x)).re +
        g * (diracInner (Q x) (axial (Q x))).re := by
    simp only [diracInner, chiralDW, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      pairInner_add_right, pairInner_smul_right, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  simp only [jrEnergy, jrDiracH_join hu]
  simp only [join, jrInner_mix hu, Complex.add_re, he, matterEnergy, axialExpectation,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Dla gY = 0 odzyskujemy energię układu dwugatunkowego bez tła neutralizującego.
Część elektromagnetyczna jest oryginalnym `emEnergy` L4. -/
theorem jrEnergy_twoSpecies {u : SeedPair} (hu : normSq u = 1) (m r q : ℝ)
    (A E : LinkArray n) (P D : DiracField n) :
    emEnergy A E + jrEnergy m r 0 (embed u q A) (fun _ => blochHiggs u) (join u P D) =
      twoSpeciesTotalEnergy m r q D P A E := by
  rw [jrEnergy_join hu, zero_mul, add_zero, twoSpeciesTotalEnergy]
  ring

/-- Dokładne powiązanie z więzem Gaussa L5 z bg = 0. -/
theorem jrGauss_twoSpecies {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (E : LinkArray n) (P D : DiracField n) :
    (fun x => divergence E x - jrChargeDensity u q (join u P D x)) =
      twoSpeciesGauss q D P E := by
  funext x
  rw [join, jrChargeDensity_mix hu]
  rfl

/-- Niezmienniczość obu pełnych prądów przy lokalnym cechowaniu dwóch pól L4. -/
theorem currents_gauge_join {u : SeedPair} (hu : normSq u = 1) (r q : ℝ)
    (A : LinkArray n) (h : Sites n → ℝ) (P D : DiracField n) :
    let Ψ' := join u (gaugeSpinor (-q) h P) (gaugeSpinor q h D)
    jrNumberCurrent r (embed u q (gaugeLinks h A)) Ψ' =
      jrNumberCurrent r (embed u q A) (join u P D) ∧
    jrChargeCurrent u r q (embed u q (gaugeLinks h A)) Ψ' =
      jrChargeCurrent u r q (embed u q A) (join u P D) := by
  dsimp only
  simp only [jrNumber_join hu, jrCharge_join hu, diracWilsonCurrent_gauge_invariant, and_self]

end Reduction

/-! ## Pełny prąd i człony mieszane -/

/-- Współczynnik skoku z niezależnym stanem na początku i na końcu. -/
def mixedCoeff (r : ℝ) (a : Fin 3) (p d : DiracSpinor) : ℂ :=
  diracInner p (hop r 1 a d)

/-- Macierz dowolnego generatora lub łącza w bazie u oraz K u. -/
def inFrame (u : SeedPair) (K : Mat2) : Mat2 := (frame u)ᴴ * K * frame u

/-- Pełna amplituda dla dowolnej macierzy łącza w stałej bazie. -/
theorem jrBond_all (u : SeedPair) (r : ℝ) (a : Fin 3) (M : Mat2)
    (P D P' D' : DiracSpinor) :
    jrBond r a M (mix u P D) (mix u P' D') =
      (inFrame u M 0 0 * mixedCoeff r a P P' + inFrame u M 0 1 * mixedCoeff r a P D') +
      (inFrame u M 1 0 * mixedCoeff r a D P' + inFrame u M 1 1 * mixedCoeff r a D D') := by
  have move (X Y : IsoSpinor) :
      jrInner (isoActSpinor (frame u) X) Y = jrInner X (isoActSpinor (frame u)ᴴ Y) := by
    rw [jrInner_adj, Matrix.conjTranspose_conjTranspose]
  rw [jrBond, onSpin_mix (hop_linear r 1 a), mix_as_iso, mix_as_iso, move,
    ← actSpinor_mul, ← actSpinor_mul]
  change jrInner ![P,D] (isoActSpinor (inFrame u M) ![hop r 1 a P',hop r 1 a D']) = _
  simp only [jrInner, Fin.sum_univ_two, actSpinor_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mixedCoeff, diracInner, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, pairInner_add_right, pairInner_smul_right]
  ring

section AllDirections
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Gdy oba końce pochodzą z tego samego pola, odzyskujemy dokładnie `linkCoeff` L4. -/
theorem mixedCoeff_same (r : ℝ) (a : Fin 3) (P : DiracField n) (x : Sites n) :
    mixedCoeff r a (P x) (P (after a x)) = linkCoeff r P a x := by
  simp only [mixedCoeff, diracInner, hop, linkCoeff, pairInner_sub_right, pairInner_smul_right,
    Complex.ofReal_one]
  ring

/-- Wszystkie składowe nieabelowe prądu w osadzonym tle. Elementy C₀₁ i C₁₀
ważą przejścia między dwiema liniami. Dopiero dla diagonalnego generatora
zostają same prądy dwóch niezależnych pól. -/
theorem jrCurrent_all_generators {u : SeedPair} (hu : normSq u = 1)
    (K : Mat2) (r q : ℝ) (A : LinkArray n) (P D : DiracField n)
    (a : Fin 3) (x : Sites n) :
    let C := inFrame u K
    jrCurrent K r (embed u q A) (join u P D) a x =
      (Complex.I *
        (star (gridLink (-q) A a x) *
          (C 0 0 * linkCoeff r P a x + C 1 0 * mixedCoeff r a (D x) (P (after a x))) +
         star (gridLink q A a x) *
          (C 0 1 * mixedCoeff r a (P x) (D (after a x)) + C 1 1 * linkCoeff r D a x))).re := by
  intro C
  have he : inFrame u (K * embed u q A a x) =
      C * diag₂ (star (gridLink (-q) A a x)) (star (gridLink q A a x)) := by
    unfold C inFrame
    simp only [Matrix.mul_assoc, forward_frame hu]
  rw [jrCurrent_eval, join, join, jrBond_all, he, mixedCoeff_same, mixedCoeff_same]
  congr 2
  simp only [Matrix.mul_apply, diag₂, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Każdy kierunek bezmasowy Georgiego–Glashowa daje dokładnie wielokrotność
różnicy prądów obu linii. Nie trzeba zakładać diagonalności generatora. -/
theorem massless_current {u : SeedPair} (hu : normSq u = 1)
    {K : Mat2} (hK : IsSu2Alg K) (h0 : ggMassSq (blochHiggs u) K = 0)
    (r q : ℝ) (A : LinkArray n) (P D : DiracField n) :
    ∃ c : ℝ, K = (c : ℂ) • blochHiggs u ∧
      jrCurrent K r (embed u q A) (join u P D) =
        c • (diracWilsonCurrent r (-q) A P - diracWilsonCurrent r q A D) := by
  obtain ⟨c, hc⟩ := (ggMassSq_eq_zero_iff_parallel (ne_zero_of_eq_one hu) hK).mp h0
  refine ⟨c, hc, ?_⟩
  rw [hc]
  simpa only [Complex.ofReal_zero, zero_smul, add_zero, jrAxis_join hu] using
    jrCurrent_linear (blochHiggs u) 0 c 0 r (embed u q A) (join u P D)

end AllDirections

/-! ## Realizacja dowolnego generatora algebry su(2) prawdziwym obrotem -/

/-- Każda bezśladowa macierz hermitowska 2×2 to rzeczywista wielokrotność
inwolucji tego typu. Dla zera dopuszczamy zerową szybkość obrotu. -/
theorem generator_unit_axis {K : Mat2} (hK : IsSu2Alg K) :
    ∃ (c : ℝ) (L : Mat2), IsSu2Alg L ∧ L * L = 1 ∧ K = (c : ℂ) • L := by
  have h00 : star (K 0 0) = K 0 0 := congrFun (congrFun hK.1 0) 0
  have h10 : star (K 0 1) = K 1 0 := congrFun (congrFun hK.1 1) 0
  have h11 : K 1 1 = - K 0 0 :=
    eq_neg_of_add_eq_zero_right (by simpa only [Matrix.trace_fin_two] using hK.2)
  let c := Real.sqrt (‖K 0 0‖ ^ 2 + ‖K 0 1‖ ^ 2)
  have hc : c^2 = ‖K 0 0‖ ^ 2 + ‖K 0 1‖ ^ 2 := Real.sq_sqrt (by positivity)
  by_cases h : c = 0
  · have h₀ : K 0 0 = 0 := by
      exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖K 0 1‖])
    have h₁ : K 0 1 = 0 := by
      exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖K 0 0‖])
    have he : K = 0 := by
      ext i j : 2
      fin_cases i <;> fin_cases j <;> simp [h11, ← h10, h₀, h₁]
    refine ⟨0, diag₂ 1 (-1), ⟨?_, ?_⟩, ?_, ?_⟩
    · ext i j : 2
      fin_cases i <;> fin_cases j <;> simp [diag₂, Matrix.conjTranspose_apply]
    · simp [diag₂, Matrix.trace_fin_two]
    · rw [diag₂_mul, one_mul, neg_mul_neg, one_mul]
      exact Matrix.one_fin_two.symm
    · rw [he, Complex.ofReal_zero, zero_smul]
  have hne := Complex.ofReal_ne_zero.mpr h
  have hn : K 0 0 * K 0 0 + K 0 1 * K 1 0 = (c : ℂ)^2 := by
    calc _ = K 0 0 * star (K 0 0) + K 0 1 * star (K 0 1) := by rw [h00, h10]
      _ = _ := by
        rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← Complex.ofReal_add,
          ← hc, Complex.ofReal_pow]
  have hs : K * K = ((c : ℂ)^2) • (1 : Mat2) := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h11] <;>
      first | ring1 | linear_combination hn
  refine ⟨c, (c : ℂ)⁻¹ • K, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, hK.1, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  · rw [Matrix.trace_smul, hK.2, smul_zero]
  · rw [Matrix.smul_mul, Matrix.mul_smul, hs, smul_smul, smul_smul]
    have he : (c : ℂ)⁻¹ * (c : ℂ)⁻¹ * (c : ℂ)^2 = 1 := by field_simp
    rw [he, one_smul]
  · rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Obrót wokół znormalizowanej osi hermitowskiej jest macierzą SU(2)
dla każdego rzeczywistego kąta. -/
theorem turn_su2 {L : Mat2} (hL : IsSu2Alg L) (hs : L * L = 1) (t : ℝ) :
    IsSU2Mat (turn L t) := by
  let c := (Real.cos t : ℂ)
  let d := (Real.sin t : ℂ) * Complex.I
  have hid : c * c - d * d = 1 := by
    have hcs : (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq t
    unfold c d
    linear_combination hcs - (Real.sin t : ℂ)^2 * Complex.I_sq
  have hc : star c = c := by rw [Complex.star_def, Complex.conj_ofReal]
  have hd : star d = -d := by
    unfold d
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hu : (turn L t)ᴴ * turn L t = 1 := by
    change (c • (1 : Mat2) + d • L)ᴴ * (c • (1 : Mat2) + d • L) = 1
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hc, hd,
      Matrix.conjTranspose_one, hL.1, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hs]
    calc _ = (c * c - d * d) • (1 : Mat2) := by module
      _ = 1 := by rw [hid, one_smul]
  refine ⟨hu, mul_eq_one_comm.mp hu, ?_⟩
  have h11 : L 1 1 = - L 0 0 :=
    eq_neg_of_add_eq_zero_right (by simpa only [Matrix.trace_fin_two] using hL.2)
  have h00 := congrFun (congrFun hs 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h00
  change (c • (1 : Mat2) + d • L).det = 1
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), h11]
  linear_combination hid - d^2 * h00

/-- Styczna do obrotu z zadaną prędkością kątową. -/
theorem turn_tangent (L : Mat2) (c : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t => turn L (c * t) i j) (Complex.I * ((c : ℂ) • L) i j) 0 := by
  have hc : HasDerivAt (fun t => (Real.cos t : ℂ)) ((-Real.sin (0 : ℝ) : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Real.hasDerivAt_cos 0)
  have hs : HasDerivAt (fun t => (Real.sin t : ℂ)) ((Real.cos 0 : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Real.hasDerivAt_sin 0)
  have he : HasDerivAt (fun t => turn L t i j) (Complex.I * L i j) (c * 0) := by
    rw [mul_zero]
    refine ((hc.mul_const ((1 : Mat2) i j)).add
      ((hs.mul_const Complex.I).mul_const (L i j))).congr_deriv ?_
    simp
  refine (he.scomp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul c)).congr_deriv ?_
  rw [Complex.real_smul, mul_one, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Dla każdego generatora z algebry su(2) funkcjonał prądu ma realizację
na krzywej zawartej w SU(2) z dokładnie zadaną styczną iK. Dowód używa
pochodnej pełnej energii, także dla kierunków poprzecznych do Higgsa. -/
theorem jrCurrent_SU2_path {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {K : Mat2}
    (hK : IsSu2Alg K) (m r gY : ℝ) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2) (Ψ : DoubletField n) (a : Fin 3) (x : Sites n) :
    ∃ γ : ℝ → Mat2, γ 0 = 1 ∧ (∀ t, IsSU2Mat (γ t)) ∧
      (∀ i j, HasDerivAt (fun t => γ t i j) (Complex.I * K i j) 0) ∧
      HasDerivAt (fun t => jrEnergy m r gY (replaceLink U a x (γ t * U a x)) Φ Ψ)
        (jrCurrent K r U Ψ a x) 0 := by
  obtain ⟨c,L,hL,hs,rfl⟩ := generator_unit_axis hK
  refine ⟨fun t => turn L (c * t), by simp only [mul_zero, turn_zero],
    fun t => turn_su2 hL hs _, turn_tangent L c, ?_⟩
  have hd : HasDerivAt
      (fun t => jrEnergy m r gY (replaceLink U a x (turn L t * U a x)) Φ Ψ)
      (jrCurrent L r U Ψ a x) (c * 0) := by
    rw [mul_zero]
    exact jrEnergy_current L m r gY U Φ Ψ a x
  have hlin : jrCurrent ((c : ℂ) • L) r U Ψ = c • jrCurrent L r U Ψ := by
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using jrCurrent_linear L 0 c 0 r U Ψ
  refine (hd.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul c)).congr_deriv ?_
  rw [hlin, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_comm]

/-! ## Czyste gałęzie i zmienna rama -/

section Local
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Zerowe pole nie wnosi prądu liczby. -/
theorem current_zero_input (r q : ℝ) (A : LinkArray n) :
    diracWilsonCurrent r q A 0 = 0 := by
  funext a x
  simp [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent, pairInner]

/-- Oba prądy liczby i oba prądy ładunku na czystych liniach. -/
theorem pure_currents {u : SeedPair} (hu : normSq u = 1) (r q : ℝ)
    (A : LinkArray n) (P : DiracField n) :
    let U := embed u q A
    (jrNumberCurrent r U (join u P 0) = diracWilsonCurrent r (-q) A P ∧
     jrChargeCurrent u r q U (join u P 0) = (-q) • diracWilsonCurrent r (-q) A P) ∧
    (jrNumberCurrent r U (join u 0 P) = diracWilsonCurrent r q A P ∧
     jrChargeCurrent u r q U (join u 0 P) = q • diracWilsonCurrent r q A P) := by
  simp only [jrNumber_join hu, jrCharge_join hu, current_zero_input, smul_zero,
    add_zero, zero_add, and_self]

/-- Oba prądy w zmiennej bazie. Do obliczenia prądu ładunku na krawędzi
używamy generatora w węźle początkowym x. -/
theorem currents_local {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1)
    (r q : ℝ) (A : LinkArray n) (P D : DiracField n) :
    jrNumberCurrent r (localEmbed u q A) (localJoin u P D) =
      diracWilsonCurrent r (-q) A P + diracWilsonCurrent r q A D ∧
    (fun a x => jrChargeCurrent (u x) r q (localEmbed u q A) (localJoin u P D) a x) =
      q • twoSpeciesCurrent r q A D P := by
  have hf (y : Sites n) : IsUnitaryMat (frame (u y)) :=
    ⟨(frame_su2 (hu y)).1, (frame_su2 (hu y)).2.1⟩
  constructor
  · simpa only [localEmbed_gauge, localJoin_gauge, jrNumber_join pole_unit] using
      jrNumber_gauge r (embed pole q A) (join pole P D) _ hf
  · funext a x
    have h := jrCurrent_gauge (blochHiggs pole) r (embed pole q A) (join pole P D) _ hf a x
    rw [localEmbed_gauge, localJoin_gauge,
      ← blochHiggs_su2_adjoint_covariant (frame_su2 (hu x)), frame_pole_act] at h
    rw [← jrCharge_twoSpecies pole_unit, jrCharge_eq_axis pole_unit, jrCharge_eq_axis (hu x)]
    simp only [Pi.smul_apply, h]

end Local

/-! ## Oba prądy liczby bez dzielenia przez q -/

/-- Obrót w jednej podprzestrzeni. Dla rzutu hermitowskiego
K jest to unitarna droga, która na obrazie K obraca o t, a na jądrze działa
identycznie. W ogólności wyznacznik nie jest równy jeden. -/
def projectedPhase (K : Mat2) (t : ℝ) : Mat2 := 1 - K + rot t • K

/-- Punkt początkowy obrotu. -/
theorem projectedPhase_zero (K : Mat2) : projectedPhase K 0 = 1 := by
  simp [projectedPhase, rot]

/-- Sprawdzenie przynależności całej drogi do U(2), bez liniowego
przybliżenia zmiany łącza. -/
theorem projectedPhase_unitary {K : Mat2} (hK : Kᴴ = K) (hsq : K * K = K) (t : ℝ) :
    IsUnitaryMat (projectedPhase K t) := by
  have hc : (1 - K) * (1 - K) = 1 - K := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hsq, sub_self, sub_zero]
  have hl : (1 - K) * K = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hsq, sub_self]
  have hr : K * (1 - K) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hsq, sub_self]
  have h : (projectedPhase K t)ᴴ * projectedPhase K t = 1 := by
    rw [projectedPhase, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hK, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, hc, Matrix.mul_smul, hl, smul_zero, add_zero,
      Matrix.smul_mul, hr, smul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, hsq,
      smul_smul, rot_star_mul_self, one_smul, sub_add_cancel]
  exact ⟨h,mul_eq_one_comm.mp h⟩

/-- Oba rzuty ’t Hoofta wyznaczają dopuszczalne niezależne fazy.
Do grupy SU(2) należy obrót tych dwóch linii o przeciwne kąty. -/
theorem projectedPhase_both {u : SeedPair} (hu : normSq u = 1) (t : ℝ) :
    IsUnitaryMat (projectedPhase (blochProj u) t) ∧
    IsUnitaryMat (projectedPhase (1 - blochProj u) t) := by
  have hi := blochProj_idempotent (ne_zero_of_eq_one hu)
  refine ⟨projectedPhase_unitary (blochProj_hermitian u) hi t,
    projectedPhase_unitary ?_ ?_ t⟩
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, blochProj_hermitian]
  · rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hi, sub_self, sub_zero]

/-- Obrót wybranej linii mnoży przez fazę tylko odpowiadającą jej część
amplitudy. Reszta nie ma wkładu do pochodnej. -/
theorem jrBond_projected_deriv (K : Mat2) (r : ℝ) (a : Fin 3)
    (M : Mat2) (X Y : IsoSpinor) :
    HasDerivAt (fun t => (jrBond r a (projectedPhase K t * M) X Y).re)
      (Complex.I * jrBond r a (K * M) X Y).re 0 := by
  have he (t : ℝ) :
      (jrBond r a (projectedPhase K t * M) X Y).re =
        (jrBond r a ((1-K)*M) X Y).re + (jrBond r a (turn 1 t * (K * M)) X Y).re := by
    rw [projectedPhase, Matrix.add_mul, Matrix.smul_mul, ← one_smul ℂ ((1-K)*M),
      jrBond_linear, one_mul, Complex.add_re, turn_one, Matrix.smul_mul, Matrix.one_mul]
    simp only [one_smul, jrBond, actSpinor_smul, jrInner_smul]
  simp only [he]
  have hd := jrBond_turn_deriv 1 r a (K*M) X Y
  rw [Matrix.one_mul] at hd
  exact hd.const_add _

section ProjectedCurrents
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Interpretacja prądu w kierunku rzutu jako pochodnej pełnej energii
względem jednej z dwóch niezależnych faz. -/
theorem jrEnergy_projected (K : Mat2) (m r gY : ℝ) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2) (Ψ : DoubletField n) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun t =>
      jrEnergy m r gY (replaceLink U a x (projectedPhase K t * U a x)) Φ Ψ)
      (jrCurrent K r U Ψ a x) 0 := by
  rw [jrCurrent_eval]
  exact jrEnergy_link_deriv m r gY U Φ Ψ a x (jrBond_projected_deriv K r a _ _ _)

/-- Dwa rzuty wydzielają każdy z oryginalnych prądów L4 z osobna także
na superpozycji i przy q = 0. Nie trzeba dzielić przez ładunek. -/
theorem jrCurrent_projectors {u : SeedPair} (hu : normSq u = 1) (r q : ℝ)
    (A : LinkArray n) (P D : DiracField n) :
    jrCurrent (blochProj u) r (embed u q A) (join u P D) =
      diracWilsonCurrent r (-q) A P ∧
    jrCurrent (1 - blochProj u) r (embed u q A) (join u P D) =
      diracWilsonCurrent r q A D := by
  have hp : blochProj u * frame u = frame u * diag₂ ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one, Complex.ofReal_zero, projector_in_frame hu]
  have hd : (1 - blochProj u) * frame u = frame u * diag₂ ((0 : ℝ) : ℂ) ((1 : ℝ) : ℂ) := by
    rw [Matrix.sub_mul, Matrix.one_mul, projector_in_frame hu, Complex.ofReal_zero,
      Complex.ofReal_one]
    have he : diag₂ 1 0 + diag₂ 0 1 = 1 := by
      ext i j : 2
      fin_cases i <;> fin_cases j <;> simp [diag₂]
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm, ← Matrix.mul_add, he, Matrix.mul_one]
  rw [jrCurrent_diag hu 1 0 hp, jrCurrent_diag hu 0 1 hd, one_smul, zero_smul, add_zero,
    zero_smul, one_smul, zero_add]
  exact ⟨rfl,rfl⟩

/-- Zmieniamy fizyczną fazę tylko jednej linii na wskazanej krawędzi.
Obie pochodne energii globalnej są odpowiednimi prądami Diraca–Wilsona. -/
theorem jrEnergy_two_phases {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (A : LinkArray n) (Φ : Sites n → Mat2) (P D : DiracField n)
    (a : Fin 3) (x : Sites n) :
    let U := embed u q A
    let W := fun K t => jrEnergy m r gY (replaceLink U a x (projectedPhase K t * U a x))
      Φ (join u P D)
    HasDerivAt (W (blochProj u)) (diracWilsonCurrent r (-q) A P a x) 0 ∧
    HasDerivAt (W (1 - blochProj u)) (diracWilsonCurrent r q A D a x) 0 := by
  obtain ⟨hp,hd⟩ := jrCurrent_projectors hu r q A P D
  rw [← hp, ← hd]
  exact ⟨jrEnergy_projected _ _ _ _ _ _ _ _ _,jrEnergy_projected _ _ _ _ _ _ _ _ _⟩

end ProjectedCurrents

/-- Złożenie niezależnych obrotów o kątach t i −t daje dokładnie
obrót w stabilizatorze SU(2) z definicji 31B. -/
theorem projectedPhase_hopf {u : SeedPair} (hu : normSq u = 1) (t : ℝ) :
    projectedPhase (blochProj u) t * projectedPhase (1 - blochProj u) (-t) =
      hopfRot t u := by
  have he (K : Mat2) :
      projectedPhase K t = 1 - K + rot t • K := rfl
  have hP : (1 - blochProj u) * frame u = frame u - frame u * diag₂ 1 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, projector_in_frame hu]
  have hp : projectedPhase (blochProj u) t * frame u = frame u * diag₂ (rot t) 1 := by
    rw [he, Matrix.add_mul, hP, Matrix.smul_mul, projector_in_frame hu]
    ext i j : 2
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, diag₂]
    ring
  have hd : projectedPhase (1-blochProj u) (-t) * frame u = frame u * diag₂ 1 (rot (-t)) := by
    rw [projectedPhase, sub_sub_cancel, Matrix.add_mul, Matrix.smul_mul, hP, projector_in_frame hu]
    ext i j : 2
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, diag₂]
    ring
  have hh : projectedPhase (blochProj u) t * projectedPhase (1 - blochProj u) (-t) * frame u =
      hopfRot t u * frame u := by
    rw [Matrix.mul_assoc, hd, ← Matrix.mul_assoc, hp, Matrix.mul_assoc, diag₂_mul,
      mul_one, one_mul, hopf_in_frame hu, ← phase_neg, fourierPhase_eq, fourierPhase_eq]
  have h := congrArg (fun M => M * (frame u)ᴴ) hh
  simpa only [Matrix.mul_assoc, (frame_su2 hu).2.1, Matrix.mul_one] using h

/-! ## Audyt zależności -/

#print axioms hop
#print axioms hop_linear
#print axioms hop_adj
#print axioms jrBond
#print axioms jrBond_adj
#print axioms jrBond_linear
#print axioms jrBond_gauge
#print axioms onsite
#print axioms onsite_im_zero
#print axioms bondAt
#print axioms jrDiracH_hopping
#print axioms jrInner_hopping
#print axioms jrEnergy
#print axioms jrEnergy_decomp
#print axioms replaceLink
#print axioms jrEnergy_replace
#print axioms jrEnergy_link_deriv
#print axioms turn
#print axioms turn_zero
#print axioms turn_one
#print axioms turn_hopf
#print axioms jrBond_turn_deriv
#print axioms jrCurrent
#print axioms jrNumberCurrent
#print axioms jrChargeCurrent
#print axioms jrCurrent_eval
#print axioms jrNumber_eval
#print axioms jrCurrent_linear
#print axioms jrEnergy_current
#print axioms jrEnergy_number
#print axioms jrBond_hopf_deriv
#print axioms jrCharge_eq_axis
#print axioms jrEnergy_charge
#print axioms bump
#print axioms embed_bump
#print axioms jrEnergy_bump
#print axioms jrCurrent_gauge
#print axioms jrNumber_gauge
#print axioms jrCharge_residual
#print axioms jrNumber_continuity
#print axioms jrCovDiv
#print axioms onsite_torque
#print axioms jrCurrent_ward
#print axioms jrCurrent_stabilizer_continuity
#print axioms jrCharge_continuity
#print axioms onSpin_mix
#print axioms jrChargeDensity
#print axioms jrChargeDensity_mix
#print axioms jrBond_diag
#print axioms bondAt_join
#print axioms weighted_link_current
#print axioms jrCurrent_diag
#print axioms jrNumber_join
#print axioms jrAxis_join
#print axioms jrCharge_join
#print axioms jrCharge_twoSpecies
#print axioms jrEnergy_variation_twoSpecies
#print axioms currents_all_fields
#print axioms axialExpectation
#print axioms jrEnergy_join
#print axioms jrEnergy_twoSpecies
#print axioms jrGauss_twoSpecies
#print axioms currents_gauge_join
#print axioms mixedCoeff
#print axioms inFrame
#print axioms jrBond_all
#print axioms mixedCoeff_same
#print axioms jrCurrent_all_generators
#print axioms massless_current
#print axioms generator_unit_axis
#print axioms turn_su2
#print axioms turn_tangent
#print axioms jrCurrent_SU2_path
#print axioms current_zero_input
#print axioms pure_currents
#print axioms currents_local
#print axioms projectedPhase
#print axioms projectedPhase_zero
#print axioms projectedPhase_unitary
#print axioms projectedPhase_both
#print axioms jrBond_projected_deriv
#print axioms jrEnergy_projected
#print axioms jrCurrent_projectors
#print axioms jrEnergy_two_phases
#print axioms projectedPhase_hopf

end SeedCore.L5_JRCurrent
