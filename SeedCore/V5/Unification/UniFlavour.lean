import SeedCore.V5.Unification.UniData
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

/-- The order P,D used by join. P has charge -q, D charge +q. -/
def pol (i : Fin 2) : ℝ := if i = 0 then 1 else -1

def duo (c : Couplings) (b : Mode) (q : ℝ) : Model (Fin 2) :=
  ⟨c,b,(fun i => -(pol i) * q), (fun _ => 1), 1 / 2, by norm_num⟩

abbrev Four := Fin 2 × Fin 2

def quartet (c : Couplings) (b : Mode) (q : ℝ) : Model Four :=
  ⟨c,b,(fun i => -(pol i.1) * q), (fun i => pol i.1 * pol i.2), 1 / 2, by norm_num⟩

variable {n : Fin 3 → ℕ}

def lockSpin (P D : DiracField n) (i : Four) : DoubletField n :=
  fun x j => if j = i.2 then (if i.1 = 0 then P x else D x) else 0

def radialField (φ : Sites n → ℝ) : Scalar n := fun x => φ x • fromSeed pole

def lock (P D : DiracField n) (A E : LinkArray n) (φ πh : Sites n → ℝ) : World n Four :=
  (((fun _ _ => 1, radialField φ), A, lockSpin P D), (0, radialField πh), E)

def frozen (P D : DiracField n) (A E : LinkArray n) : World n Four :=
  lock P D A E 1 0

def zeroMass (l : ℝ) (hl : 0 ≤ l) : Couplings :=
  ⟨0,0,0,l,1,hl⟩

end SeedCore.V5.Product
