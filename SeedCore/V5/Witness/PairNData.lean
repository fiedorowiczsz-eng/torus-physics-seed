import SeedCore.L5_EmbeddedJRMaxwell

/-!
# Neutralna warstwa dwóch chiralności w układzie v4

P ma ładunek −q i tylko lewą składową, D ma ładunek +q i tylko prawą.
W L5 kolejność argumentów `join` to P,D, a w `DiracMaxwellTwoSpecies` to D,P.
Poniższe dane i certyfikaty nie zależą od wyboru energii nieabelowej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.PairN

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ}

/-- Sektor zdefiniowany na jednym przekroju czasowym. -/
def Split (P D : DiracField n) : Prop :=
  (∀ x, (P x).2 = 0) ∧ ∀ x, (D x).1 = 0

/-- Dublet w dowolnej ustalonej ramie Hopfa. -/
abbrev paired (u : SeedPair) (P D : ℝ → DiracField n) : ℝ → DoubletField n :=
  fun t => join u (P t) (D t)

variable [∀ a, NeZero (n a)]

def layer (x : Sites n) : SeedPair := if x 0 = 0 then pole else 0

def layerP (x : Sites n) : DiracSpinor := (layer x, 0)

def layerD (x : Sites n) : DiracSpinor := (0, layer x)

def layerSize (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : ℝ :=
  ∑ x : Sites n, if x 0 = 0 then (1 : ℝ) else 0

def start (u : SeedPair) (A₀ : LinkArray n) : JRState n :=
  (join u layerP layerD, A₀, 0)

/-- Dane pozwalające przenieść JEDNĄ trajektorię do innej teorii.
Jednoznaczność dotyczy pełnej przestrzeni stanów L5, bez warunku `Split`. -/
structure Solution (u : SeedPair) (q : ℝ) (A₀ : LinkArray n)
    (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n) : Prop where
  initP : P 0 = layerP
  initD : D 0 = layerD
  initA : A 0 = A₀
  initE : E 0 = 0
  l5 : embeddedJRMaxwell u 0 0 0 q (paired u P D) A E
  two : DiracMaxwellTwoSpecies 0 0 q D P A E
  unique : ∀ s : ℝ → JRState n, s 0 = start u A₀ →
    embeddedJRMaxwell u 0 0 0 q (fun t => (s t).1) (fun t => (s t).2.1)
      (fun t => (s t).2.2) → s = fun t => (paired u P D t, A t, E t)
  split : ∀ t, Split (P t) (D t)
  gauss : ∀ t, jrGauss u q 0 (paired u P D t, A t, E t) = 0
  neutral : ∀ t, (∑ x, jrChargeDensity u q (paired u P D t x)) = 0
  nonzero : ∀ t, P t ≠ 0 ∧ D t ≠ 0
  norms : ∀ t, (∑ x, diracDensity (P t x)) = layerSize n ∧
    (∑ x, diracDensity (D t x)) = layerSize n
  number : ∀ t, jrTotalNorm (paired u P D t, A t, E t) = 2 * layerSize n
  positive : 0 < 2 * layerSize n
  energy : ∀ t, jrCoupledEnergy u 0 0 0 q (paired u P D t, A t, E t) =
    jrCoupledEnergy u 0 0 0 q (start u A₀)

/-- Wzbudzenie na konkretnej ścianie (2,0) przy węźle 0.
Znak uwzględnia konwencje `flux`, A' = −E i E' = magnetic A − J. -/
structure Excitation (u : SeedPair) (q : ℝ) (P D : ℝ → DiracField n)
    (A E : ℝ → LinkArray n) : Prop where
  flat : flux (A 0) = 0
  curl : flux (jrChargeCurrent u 0 q (embed u q (A 0)) (paired u P D 0)) 2 0 0 = -2 * q
  current : jrChargeCurrent u 0 q (embed u q (A 0)) (paired u P D 0) ≠ 0
  rate : ∀ t, HasDerivAt (fun s => flux (A s) 2 0 0) (-flux (E t) 2 0 0) t
  acceleration : HasDerivAt (fun s => -flux (E s) 2 0 0) (-2 * q) 0
  immediate : ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ flux (A t) 2 0 0 ≠ 0

/-- Przekroczenie zadanego progu zarówno w rzeczywistych jednostkach
strumienia, jak i dla kąta przed redukcją modulo 2π. -/
def Huge (q M : ℝ) (A : LinkArray n) : Prop :=
  max M (2 * Real.pi) < |q * flux A 2 0 0| ∧ max M (2 * Real.pi) < |flux A 2 0 0|

end SeedCore.V5.PairN
