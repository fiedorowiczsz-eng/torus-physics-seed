import SeedCore.V5.Sector.AxisFChirality
import SeedCore.V5.Sector.AxisFCanonical
import SeedCore.V5.Sector.AxisFSymmetry
import SeedCore.V5.Sector.AxisFSpin
import SeedCore.V5.Sector.AxisFProjection
import SeedCore.V5.Sector.AxisFGeometry
import SeedCore.V5.Sector.AxisFParallel
import SeedCore.V5.Sector.AxisFParity
import SeedCore.V5.Sector.AxisFVacuum
import SeedCore.V5.Sector.AxisFFrames
import SeedCore.V5.Sector.AxisFGlobal
import SeedCore.V5.Sector.AxisFLift
import SeedCore.V5.Sector.AxisFNeutral
import SeedCore.V5.Sector.AxisFFlux
import SeedCore.V5.Sector.AxisFLayer
import SeedCore.V5.Sector.AxisFScale
import SeedCore.V5.Sector.AxisFSmall
import SeedCore.V5.Sector.AxisFWide
import SeedCore.V5.Sector.AxisFProbe
import SeedCore.V5.Sector.AxisFSharp
import SeedCore.V5.Sector.AxisFConstraint
import SeedCore.V5.Sector.AxisFInstant
import SeedCore.V5.Sector.AxisFTransverse
import SeedCore.V5.Sector.AxisFSymplectic
import SeedCore.V5.Sector.AxisFStatic
import SeedCore.V5.Sector.AxisFZero

/-!
# Testy pełnej symetrii, gałęzi magnetycznych i ostrych przeszkód

Przykłady używają rzeczywistych przepływów, w tym przeciwnych znaków q,
obu możliwości zerowania siły radialnej oraz wyjścia poza oś Higgsa.
-/

set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open SeedCore.V5 SeedCore.V5.B1YM SeedCore.V5.B1Restrict
open SeedCore.V5.B1Bridge (unpack scalar_alg unpack_alg axisState axisPath axis_physical)
open SeedCore.V5.B1General (motion total)
open SeedCore.V5.B1Restrict.Regular (C11)
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

namespace Tests
open Filter Topology

def model : Couplings := ⟨0,0,0,2,-1,by norm_num⟩
def freeScalar : Couplings := ⟨0,0,0,0,7,le_rfl⟩
def withMass : Couplings := { model with m := 1 }
def withWilson : Couplings := { model with r := 1 }
def withYukawa : Couplings := { model with gY := 3 }
def offMinimum : Couplings := { model with v := 0 }

theorem model_chiral : Chiral model := ⟨rfl,rfl,rfl⟩
theorem free_chiral : Chiral freeScalar := ⟨rfl,rfl,rfl⟩
theorem model_minimum : model.lam = 0 ∨ model.v ^ 2 = 1 := by norm_num [model]

variable [∀ b, NeZero (n b)] {u : SeedPair}

/-- W bazie bieguna działanie na łączach jest dokładnie sprzężeniem σ₃. -/
theorem pole_link (s : Phase n) (i : Fin 3) (x : Sites n) :
    (sigma pole_unit s).1.1 i x = diag₂ 1 (-1) * s.1.1 i x * diag₂ 1 (-1) := by
  rw [sigma,localSigma_link,pole_matrix]

theorem pole_fermion (s : Phase n) (x : Sites n) :
    (sigma pole_unit s).1.2.2 x =
      isoActSpinor (diag₂ 1 (-1)) (onSpin (chi 1) (s.1.2.2 x)) := by
  rw [sigma,localSigma_spin,reflectSpin,pole_matrix]

/-- Brak ograniczenia na stan w teście energii i formy symplektycznej. -/
theorem full_invariance (s : Phase n) (X Y : Variation n) :
    let hw := fun _ : Sites n => pole_unit
    total model (wilsonEnergy (-1)) (sigma pole_unit s) =
      total model (wilsonEnergy (-1)) s ∧
    total model (capEnergy 2) (sigma pole_unit s) = total model (capEnergy 2) s ∧
    omega (sigma pole_unit s) (sigmaVariation (w := fun _ => pole) hw X)
      (sigmaVariation (w := fun _ => pole) hw Y) = omega s X Y :=
  ⟨sigma_total pole_unit (B1Restrict.Gauge.wilson_invariant _) model_chiral s,
   sigma_total pole_unit (B1Restrict.Gauge.cap_invariant _) model_chiral s,
   localSigma_omega (w := fun _ => pole) (fun _ => pole_unit) s X Y⟩

theorem local_frames {w : Sites n → SeedPair} (hw : ∀ x, normSq (w x) = 1) :
    let s := gauge (hopfGauge hw) (probe n pole (-1))
    Physical s ∧ LocalData w s ∧ AtVacuum w s :=
  ⟨(probe_physical (Or.inr rfl) pole).gauge (hopfGauge hw),
    (frame_fixed_iff hw _).mpr (probe_fixed pole_unit _), frame_vacuum hw ⟨rfl,rfl⟩⟩

/-- Sektor zawiera też ładunki niezrównoważone. -/
theorem fixed_violates_gauss :
    ∃ s : Phase n, Physical s ∧ Fix pole_unit s ∧ ¬∀ x, B1Bridge.G 1 s x = 0 := by
  let P : DiracField n := fun _ => (pole,0)
  have hs : Separated P 0 := ⟨fun _ => rfl,fun _ => rfl⟩
  refine ⟨axisState pole 1 (join pole P 0) 0 0,axis_physical pole_unit _ _ _ _,
    (axisState_fixed_iff pole_unit _ _ _ _ _).mpr hs,fun hg => ?_⟩
  have he := (hs.initial_gauss pole_unit one_ne_zero 0 0).mp hg 0
  norm_num [divergence,diff,P,diracDensity,pole,normSq] at he

/-- Przykład bez konieczności przyjmowania v² = 1, także dla q = 0. -/
theorem zero_charge_vacuum (hu : normSq u = 1) :
    ∃ z, FullSector hu freeScalar (capEnergy 0) 0 (probe n u (-1)) z :=
  cap_all 0 free_chiral (Or.inl rfl) (probe_physical (Or.inr rfl) u)
    (probe_fixed hu _) rfl rfl

/-- Dwa neutralne przepływy z jednym i tym samym niezerowym startem.
Przy q = -2 przyspieszenie strumienia wynosi 4a² > 0. -/
theorem charge_layer (hu : normSq u = 1) (hn : 1 < n 0) :
    ∃ (a : ℝ) (y z : ℝ → Phase n), 0 < a ∧ y 0 = z 0 ∧
      LayerMotion hu model (wilsonEnergy (-2)) (-2) a y ∧
      LayerMotion hu model (capEnergy (-2)) (-2) a z ∧
      ¬MaxwellPair hu model (-2) 0 y ∧ MaxwellPair hu model (-2) 0 z ∧
      HasDerivAt (deriv (face u z 2 0 0)) (4*a^2) 0 := by
  obtain ⟨a,y,z,ha,hy,hz,hi,hw,hc,_⟩ :=
    same_layer hu (by norm_num : (-2 : ℝ) ≠ 0) model_chiral model_minimum hn
  exact ⟨a,y,z,ha,hi,hy,hz,hw,hc,hz.acceleration.congr_deriv (by ring)⟩

/-- Konkretny torus 2 × 2 × 2. Ta sama warstwa wyprowadza oba ruchy
z płaskości w czasie dodatnim mniejszym od 1/1000. -/
theorem cube :
    ∃ y z : ℝ → Phase (fun _ => 2), y 0 = z 0 ∧
      motion model (wilsonEnergy (-2)) (-2) y ∧ motion model (capEnergy (-2)) (-2) z ∧
      (∀ t, readP pole_unit z t ≠ 0 ∧ readD pole_unit z t ≠ 0) ∧
      (∀ t x, B1Bridge.G (-2) (z t) x = 0) ∧
      (∃ t, 0 < t ∧ t < 1/1000 ∧ face pole y 2 0 0 t ≠ 0 ∧
        ∀ g : B1YM.Gauge (fun _ => 2), 0 < wilsonPlaquetteAction (B1YM.gauge g (y t)).1.1 2 0 0) ∧
      (∃ t, 0 < t ∧ t < 1/1000 ∧ face pole z 2 0 0 t ≠ 0 ∧
        ∀ g : B1YM.Gauge (fun _ => 2), 0 < wilsonPlaquetteAction (B1YM.gauge g (z t)).1.1 2 0 0) ∧
      ¬MaxwellPair pole_unit model (-2) 0 y ∧ MaxwellPair pole_unit model (-2) 0 z := by
  obtain ⟨_,y,z,_,hi,hy,hz,hw,hc,_⟩ :=
    charge_layer (n := fun _ => 2) pole_unit (by decide)
  exact ⟨y,z,hi,hy.solves,hz.solves,hz.nonzero,hz.no_background,
    hy.curvature (by norm_num) (by norm_num),hz.curvature (by norm_num) (by norm_num),hw,hc⟩

/-- Przeszkoda dla każdego podniesienia przy |qB| > 10π w wybranym
podniesieniu. Obie trajektorie mają stałe Φ i Π oraz zachowane G = 0. -/
theorem large_field (hn : 1 < n 0) :
    ∃ (A : LinkArray n) (y z : ℝ → Phase n), 10*Real.pi < |flux A 2 0 0| ∧
      NeutralMotion pole_unit freeScalar (wilsonEnergy 1) 1 chargeLayer secondLayer A y ∧
      NeutralMotion pole_unit freeScalar (capEnergy 1) 1 chargeLayer secondLayer A z ∧
      NoMaxwellLift pole_unit freeScalar 1 y ∧ NoMaxwellLift pole_unit freeScalar 1 z := by
  obtain ⟨A,y,z,hA,_,_,hy,hz,_,hc,hw⟩ :=
    wide_neutral pole_unit one_ne_zero free_chiral (Or.inl rfl) hn layer_pair (10*Real.pi)
  exact ⟨A,y,z, by simpa only [one_mul] using hA,hy,hz,hc,hw⟩

theorem signs_detected :
    mixing withMass 1 = 1 ∧ mixing withWilson 1 = 0 ∧
    mixing withWilson (-1) = 6 ∧ mixing withYukawa 1 = 3 * Complex.I := by
  norm_num [mixing,model,withMass,withWilson,withYukawa]

theorem broken_on_constraint :
    ∃ s : Phase n, Physical s ∧ (∀ x, B1Bridge.G 2 s x = 0) ∧
      total withWilson (capEnergy 2) (sigma pole_unit s) < total withWilson (capEnergy 2) s :=
  energy_gap pole_unit (B1Restrict.Gauge.cap_invariant 2) 2 (fun hc => one_ne_zero hc.wilson)

theorem broken_symmetries :
    (¬∀ s : Phase n, Physical s →
      total withMass (wilsonEnergy 1) (sigma pole_unit s) = total withMass (wilsonEnergy 1) s) ∧
    (¬∀ z : ℝ → Phase n, motion withWilson (capEnergy 1) 1 z →
      motion withWilson (capEnergy 1) 1 (fun t => sigma pole_unit (z t))) ∧
    (¬∀ z : ℝ → Phase n, motion withYukawa (wilsonEnergy 1) 1 z →
      Fix pole_unit (z 0) → ∀ t, Fix pole_unit (z t)) := by
  rw [sigma_energy_iff pole_unit (B1Restrict.Gauge.wilson_invariant 1),
    sigma_covariance_iff pole_unit (B1General.regular_cap 1)
      (B1Restrict.Gauge.cap_invariant 1) one_ne_zero,
    propagation_iff pole_unit (B1General.regular_wilson 1)
      (B1Restrict.Gauge.wilson_invariant 1) one_ne_zero]
  exact ⟨fun h => one_ne_zero h.mass,fun h => one_ne_zero h.wilson,
    fun h => (by norm_num : (3 : ℝ) ≠ 0) h.yukawa⟩

/-- G pozostaje zerowe, chociaż ani Fix, ani nawet radialność Φ
nie utrzymują się na żadnym prawostronnym przedziale. -/
theorem yukawa_departure (hu : normSq u = 1) (x : Sites n) :
    ∃ z : ℝ → Phase n, motion withYukawa (capEnergy 1) 1 z ∧ z 0 = probe n u 1 ∧
      Fix hu (z 0) ∧ (∀ t y, B1Bridge.G 1 (z t) y = 0) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬Radial u ((z t).2.2 x).val) ∧
      ∀ δ : ℝ, 0 < δ → ∃ t, 0 < t ∧ t < δ ∧ ¬Radial u ((z t).1.2.1 x).val := by
  have he : B1Change.Invariant (capEnergy (n := n) 1) :=
    fun g => B1Restrict.Gauge.cap_invariant 1 g.val g.unitary
  obtain ⟨z,hi,h,_,_,_,hG,_⟩ := B1General.full_dynamics (B1General.regular_cap 1)
    he one_ne_zero withYukawa 0 (probe n u 1) (probe_physical (Or.inl rfl) u)
  have hf : Fix hu (z 0) := by rw [hi]; exact probe_fixed hu 1
  have hΦ : (z 0).1.2.1 = fun _ => fromSeed u := by rw [hi]; rfl
  have hπ : (z 0).2.2 = 0 := by rw [hi]; rfl
  let P : DiracField n := fun _ => (pole,0)
  let D : DiracField n := fun _ => (0,pole)
  have hy : (z 0).1.2.2 = join u P D := by rw [hi]; rfl
  have hx : pairInner (P x).1 (D x).2 ≠ 0 := by norm_num [P,D,pairInner,pole]
  have hg : withYukawa.gY ≠ 0 := by norm_num [withYukawa]
  exact ⟨z,h,hi,hf,fun t y => (hG t y).trans (probe_gauss hu (Or.inl rfl) 1 y),
    transverse_momentum h hf hΦ hπ hy hg hx,fun _ => transverse_higgs h hf hΦ hy hg hx⟩

/-- Złamanie warunku próżni przy zachowanej symetrii. -/
theorem wrong_minimum :
    ∃ z : ℝ → Phase n, motion offMinimum (wilsonEnergy 1) 1 z ∧
      z 0 = probe n pole 1 ∧ (∀ t, Fix pole_unit (z t)) ∧
      ¬∀ t, (z t).1.2.1 = fun _ => fromSeed pole := by
  have hw := B1General.regular_wilson (n := n) 1
  have hg := B1Restrict.Gauge.wilson_invariant (n := n) 1
  obtain ⟨z,⟨hi,h⟩,_⟩ := B1General.global hw one_ne_zero offMinimum 0
    (probe n pole 1) (probe_physical (Or.inl rfl) pole)
  have hf : Fix pole_unit (z 0) := by rw [hi]; exact probe_fixed pole_unit 1
  have hc : Chiral offMinimum := ⟨rfl,rfl,rfl⟩
  refine ⟨z,h,hi,hf.propagates hw hg one_ne_zero hc h,fun hh => ?_⟩
  have hv := ((frozen_iff hw hg one_ne_zero hc h hf (hh 0)).mp hh).2
  norm_num [offMinimum,model] at hv

end Tests

end SeedCore.V5.AxisF
