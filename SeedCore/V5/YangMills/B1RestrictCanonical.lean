import SeedCore.V5.YangMills.B1RestrictGauss
import SeedCore.V5.YangMills.B1RestrictHiggs
import SeedCore.V5.YangMills.B1RestrictPlaquette
import SeedCore.V5.YangMills.B1RestrictSpin

/-!
# Niezależne testy kanoniczne układu zwartego

Łącza mają prędkość −iq F U. W lewym trywializowaniu pęd sprzężony
z kątem to −F/q. Dla izotropowej energii kinetycznej komutator F z F
znika. Równania sił zapisujemy przez wszystkie rzeczywiste wariacje
w algebrze hermitowskiej. Pole tła może wystąpić osobno w prawie Gaussa.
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

def sitePair (K L : Sites n → Mat2) : ℝ := ∑ x, colourPair (K x) (L x)
def edgePair (K L : NonAbelianLinks n 2) : ℝ := ∑ a, sitePair (K a) (L a)

def changeLinks (F D : NonAbelianLinks n 2) (s : ℝ) : NonAbelianLinks n 2 :=
  fun a => changeHiggs (F a) (D a) s

def kinetic (F : NonAbelianLinks n 2) (PiH : Sites n → Mat2) : ℝ :=
  edgePair F F / 2 + sitePair PiH PiH / 2

theorem site_norm_rate (P D : Sites n → Mat2) :
    HasDerivAt (fun s => sitePair (changeHiggs P D s) (changeHiggs P D s))
      (2 * sitePair D P) 0 := by
  unfold sitePair
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun x _ => ?_
  have h := MRate.line (P x) (D x)
  refine ((h.mul h).trace_re.div_const 2).congr_deriv ?_
  simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.trace_add, Complex.add_re,
    Matrix.trace_mul_comm (P x) (D x), colourPair]
  ring

theorem kinetic_rate (F D : NonAbelianLinks n 2) (PiH R : Sites n → Mat2) :
    HasDerivAt (fun s => kinetic (changeLinks F D s) (changeHiggs PiH R s))
      (edgePair D F + sitePair R PiH) 0 := by
  have he : HasDerivAt (fun s => edgePair (changeLinks F D s) (changeLinks F D s))
      (2 * edgePair D F) 0 := by
    unfold edgePair
    rw [Finset.mul_sum]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun a _ => site_norm_rate (F a) (D a)
  refine ((he.div_const 2).add ((site_norm_rate PiH R).div_const 2)).congr_deriv ?_
  ring

theorem edgePair_axis (K : NonAbelianLinks n 2) (u : SeedPair) (E : LinkArray n) :
    edgePair K (axisLinks u E) = linkPair (axisField u K) E := by
  unfold edgePair sitePair axisLinks linkPair axisField
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  rw [pair_axisSite, mul_comm]

theorem kinetic_axis (hu : normSq u = 1) (E : LinkArray n) :
    kinetic (axisLinks u E) 0 = linkPair E E / 2 := by
  have h : axisField u (axisLinks u E) = E := by
    funext a x
    rw [axisField, axisLinks, axis, axisSite, colourPair_smul_left,
      show colourPair (blochHiggs u) (blochHiggs u) = 1 from axis_self hu, mul_one]
  rw [kinetic, edgePair_axis, h]
  simp [sitePair, colourPair]

variable [∀ a, NeZero (n a)]

abbrev GaugeAction (n : Fin 3 → ℕ) := NonAbelianLinks n 2 → ℝ

def fullEnergyWith (W : GaugeAction n) (lam v m r gY : ℝ) (U F : NonAbelianLinks n 2)
    (Φ PiH : Sites n → Mat2) (Ψ : DoubletField n) : ℝ :=
  kinetic F PiH + W U + higgsMatter lam v m r gY U Φ Ψ

abbrev fullEnergy (lam v m r gY q : ℝ) :=
  fullEnergyWith (n := n) (wilsonEnergy q) lam v m r gY

/-- Z definicji energii wynikają obie prędkości sprzężone z pędami. -/
theorem full_momentum_rate (W : GaugeAction n) (lam v m r gY : ℝ) (U F : NonAbelianLinks n 2)
    (Φ PiH : Sites n → Mat2) (Ψ : DoubletField n) (D : NonAbelianLinks n 2)
    (R : Sites n → Mat2) :
    HasDerivAt (fun s => fullEnergyWith W lam v m r gY U (changeLinks F D s)
      Φ (changeHiggs PiH R s) Ψ) (edgePair D F + sitePair R PiH) 0 :=
  ((kinetic_rate F D PiH R).add_const _).add_const _

/-- Wariacja energii całkowitej po Ψ. -/
theorem full_spin_iff (W : GaugeAction n) (lam v m r gY : ℝ) (U F : NonAbelianLinks n 2)
    (Φ PiH : Sites n → Mat2) (hΦ : AlgSites Φ) (Ψ w : DoubletField n) :
    spinHamilton (fullEnergyWith W lam v m r gY U F Φ PiH) Ψ w ↔
      w = (-Complex.I) • jrDiracH m r gY U Φ Ψ := by
  have he : fullEnergyWith W lam v m r gY U F Φ PiH =
      fun X => (kinetic F PiH + W U + (higgsSpatial U Φ + higgsPotential lam v Φ)) +
        jrEnergy m r gY U Φ X := by
    funext X
    simp only [fullEnergyWith, higgsMatter, add_assoc]
  rw [he]
  exact spinHamilton_iff m r gY U Φ (fun x => (hΦ x).1) _ _ _

/-- Wariacja energii całkowitej po Φ w konfiguracji osadzonej. -/
theorem full_higgs_rate (W : GaugeAction n) (hu : normSq u = 1) (lam v m r gY q : ℝ) (A : LinkArray n)
    (F : NonAbelianLinks n 2) (PiH : Sites n → Mat2) (Ψ : DoubletField n) (D : Sites n → Mat2) :
    HasDerivAt (fun s => fullEnergyWith W lam v m r gY (embed u q A) F
      (changeHiggs (constantHiggs u) D s) PiH Ψ)
      (∑ x, scalarResidual u lam v gY Ψ x (D x)) 0 :=
  (higgsMatter_rate hu lam v m r gY q A Ψ D).const_add _

/-- Wspólny typ obliczonej pochodnej części magnetycznej. -/
def ActionGradient (u : SeedPair) (q : ℝ) (W : GaugeAction n) (A Z : LinkArray n) : Prop :=
  ∀ K, AlgLinks K → ∀ γ, LeftPath (embed u q A) K γ →
    HasDerivAt (fun s => W (γ s)) (linkPair (axisField u K) Z / q) 0

theorem wilson_gradient (hu : normSq u = 1) (hq : q ≠ 0) (A : LinkArray n) :
    ActionGradient u q (wilsonEnergy q) A (wilsonMagnetic q A) :=
  fun _ hK _ hγ => wilson_left_rate hu hq hK hγ

/-- Wariacja energii całkowitej po U w dowolnym kierunku nieabelowym. -/
theorem full_left_rate (hu : normSq u = 1) {W : GaugeAction n} {A Z : LinkArray n}
    (hW : ActionGradient u q W A Z) (lam v m r gY : ℝ)
    (F : NonAbelianLinks n 2) (PiH : Sites n → Mat2) (Ψ : DoubletField n)
    {K : NonAbelianLinks n 2} (hK : AlgLinks K)
    {γ : ℝ → NonAbelianLinks n 2} (hγ : LeftPath (embed u q A) K γ) :
    HasDerivAt (fun s => fullEnergyWith W lam v m r gY (γ s) F (constantHiggs u) PiH Ψ)
      (linkPair (axisField u K) Z / q +
        ∑ a, ∑ x, jrCurrent (K a x) r (embed u q A) Ψ a x) 0 := by
  have hs := higgsSpatial_rate hu (Φ := fun _ => constantHiggs u)
    (V := fun a x => Complex.I • (K a x * embed u q A a x)) (D := 0)
    hγ.1 rfl hγ.2.2 (fun _ => MRate.const _ _)
  have h := ((hW K hK γ hγ).const_add (kinetic F PiH)).add
    ((hs.add_const (higgsPotential (n := n) lam v (constantHiggs u))).add
      (jr_left_rate m r gY hγ (constantHiggs u) Ψ))
  rw [zero_add] at h
  exact h

/-- Lokalna postać zasady Hamiltona dla wszystkich pól. Dwie
prędkości kinematyczne wykorzystują różniczkę obliczoną w full_momentum_rate. -/
structure CanonicalFor (W : GaugeAction n) (lam v m r gY q : ℝ) (U F : ℝ → NonAbelianLinks n 2)
    (Φ PiH : ℝ → Sites n → Mat2) (Ψ : ℝ → DoubletField n) : Prop where
  group : ∀ t a x, IsSU2Mat (U t a x)
  electric : ∀ t, AlgLinks (F t)
  scalar : ∀ t, AlgSites (Φ t)
  momentum : ∀ t, AlgSites (PiH t)
  linkVelocity : ∀ t a x, MRate (fun s => U s a x)
    ((((-q : ℝ) : ℂ) * Complex.I) • (F t a x * U t a x)) t
  higgsVelocity : ∀ t x, MRate (fun s => Φ s x) (PiH t x) t
  spin : ∀ t, ∃ w, HasDerivAt Ψ w t ∧
    spinHamilton (fullEnergyWith W lam v m r gY (U t) (F t) (Φ t) (PiH t)) (Ψ t) w
  force : ∀ t K, AlgLinks K → ∀ γ, LeftPath (U t) K γ → ∃ d : ℝ,
    HasDerivAt (fun s => fullEnergyWith W lam v m r gY (γ s) (F t) (Φ t) (PiH t) (Ψ t)) d 0 ∧
    HasDerivAt (fun s => edgePair K (F s)) (q * d) t
  source : ∀ t D, AlgSites D → ∃ d : ℝ,
    HasDerivAt (fun s => fullEnergyWith W lam v m r gY (U t) (F t)
      (changeHiggs (Φ t) D s) (PiH t) (Ψ t)) d 0 ∧
    HasDerivAt (fun s => sitePair D (PiH s)) (-d) t

abbrev Canonical (lam v m r gY q : ℝ) :=
  CanonicalFor (n := n) (wilsonEnergy q) lam v m r gY q

/-- Substytucja pól. Własności poprzeczne ani równania L5 nie wchodzą
w tę definicję. -/
abbrev onAxis (W : GaugeAction n) (u : SeedPair) (lam v m r gY q : ℝ) (Ψ : ℝ → DoubletField n)
    (A E : ℝ → LinkArray n) : Prop :=
  CanonicalFor W lam v m r gY q (fun t => embed u q (A t)) (fun t => axisLinks u (E t))
    (fun _ => constantHiggs u) (fun _ => 0) Ψ

abbrev axisCanonical (u : SeedPair) (lam v m r gY q : ℝ) :=
  onAxis (n := n) (wilsonEnergy q) u lam v m r gY q

end SeedCore.V5.B1Restrict
