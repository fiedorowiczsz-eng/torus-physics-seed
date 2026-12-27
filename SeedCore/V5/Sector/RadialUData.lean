import SeedCore.V5.Unification.UniData
import SeedCore.V5.Unification.UniFlavour
import SeedCore.V5.Unification.UniLocal

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.RadialU

/-! On the locked sector P has charge -q, D charge +q. The second index
of Four labels two distinct flavours, one supported in each colour.
The residual force along the pole is a difference of mass observables,
not a difference of particle densities. -/

variable {n : Fin 3 → ℕ}

/-- Spin expectation of the relevant mass matrix at a single site. -/
def moment (b : Mode) (p : DiracSpinor) : ℝ := (diracInner p (massOp b p)).re

/-- Signed derivative of the Yukawa energy with respect to the radius. -/
def source (c : Couplings) (b : Mode) (p d : DiracSpinor) : ℝ :=
  c.gY * (moment b p - moment b d)

/-- Derivative of the quartic potential λ (s² − v²)². -/
def slope (c : Couplings) (s : ℝ) : ℝ :=
  4 * c.lam * (s ^ 2 - c.v ^ 2) * s

def vacuum (c : Couplings) : Prop := c.lam = 0 ∨ c.v ^ 2 = 1

theorem slope_one_iff (c : Couplings) : slope c 1 = 0 ↔ vacuum c := by
  simp [slope, vacuum, sub_eq_zero, eq_comm (a := (1 : ℝ))]

variable [∀ a, NeZero (n a)]

/-- Centred lattice Laplacian, including both neighbours even if they coincide. -/
def lap (φ : Sites n → ℝ) (x : Sites n) : ℝ :=
  ∑ a : Fin 3, (φ (after a x) - φ x + (φ (before a x) - φ x))

def kg (c : Couplings) (b : Mode) (P D : DiracField n) (φ : Sites n → ℝ)
    (x : Sites n) : ℝ := lap φ x - slope c (φ x) - source c b (P x) (D x)

/-- One Dirac–Wilson block. Both y (Yukawa sign) and e (electric charge)
are signed parameters. The Wilson term retains its original coefficient r. -/
def radialDW (b : Mode) (m r y e : ℝ) (A : LinkArray n) (φ : Sites n → ℝ)
    (P : DiracField n) (x : Sites n) : DiracSpinor :=
  diracWilsonH m r e A P x + ((y * φ x : ℝ) : ℂ) • massOp b (P x)

/-- Four equations for matter and the real Maxwell field in the prescribed
radial background. The charge q occurs once outside the number currents. -/
def DWMaxwell (c : Couplings) (b : Mode) (q : ℝ) (P D : ℝ → DiracField n)
    (A E : ℝ → LinkArray n) (φ : ℝ → Sites n → ℝ) : Prop :=
  (∀ t x, HasDerivAt (fun s => P s x)
    ((-Complex.I) • radialDW b c.m c.r c.gY (-q) (A t) (φ t) (P t) x) t) ∧
  (∀ t x, HasDerivAt (fun s => D s x)
    ((-Complex.I) • radialDW b c.m c.r (-c.gY) q (A t) (φ t) (D t) x) t) ∧
  (∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t) ∧
  (∀ t a x, HasDerivAt (fun s => E s a x)
    (magnetic (A t) a x - q * twoSpeciesCurrent c.r q (A t) (D t) (P t) a x) t)

/-- The closed radial system. No restriction on electric flux, coupling
signs, orthogonality or Gauss data is included in this definition. -/
def RadialSystem (c : Couplings) (b : Mode) (q : ℝ) (P D : ℝ → DiracField n)
    (A E : ℝ → LinkArray n) (φ πh : ℝ → Sites n → ℝ) : Prop :=
  DWMaxwell c b q P D A E φ ∧
  (∀ t x, HasDerivAt (fun s => φ s x) (πh t x) t) ∧
  (∀ t x, HasDerivAt (fun s => πh s x) (kg c b (P t) (D t) (φ t) x) t)

theorem lap_const (s : ℝ) (x : Sites n) : lap (fun _ => s) x = 0 := by
  simp [lap]

theorem radialDW_zero (b : Mode) (m r e : ℝ) (A : LinkArray n)
    (φ : Sites n → ℝ) (P : DiracField n) (x : Sites n) :
    radialDW b m r 0 e A φ P x = diracWilsonH m r e A P x := by
  simp [radialDW]

theorem radialDW_chiral (m r y e : ℝ) (A : LinkArray n)
    (φ : Sites n → ℝ) (P : DiracField n) (x : Sites n) :
    radialDW .chiral m r y e A φ P x = chiralDW m r (y * φ x) e A P x := rfl

theorem radialDW_scalar (m r y e : ℝ) (A : LinkArray n)
    (φ : Sites n → ℝ) (P : DiracField n) (x : Sites n) :
    radialDW .scalar m r y e A φ P x = diracWilsonH (m + y * φ x) r e A P x := by
  apply Prod.ext <;>
    simp only [radialDW, massOp, betaSpin, diracWilsonH, massWilsonOp,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.ofReal_add] <;> module

end SeedCore.V5.RadialU
