import SeedCore.V5.Sector.JetObserver
import SeedCore.V5.Sector.JetBonds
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

end SeedCore.V5.Product

namespace SeedCore.V5.Polynomial

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies

open SeedCore.V5.B1Restrict (axis mixedDefect densityAligned currentAligned
  scalarBalanced densityAligned_iff currentAligned_iff mixed_inner_re
  axis_alg axis_self inFrame_higgs offdiag_zero_iff)

/-- The extra moment test is the transverse first variation of a
single observed pair. It need not vanish for a balanced sum of flavours. -/
inductive Meter (n : Fin 3 → ℕ)
  | link (a : Fin 3) (x : Sites n) (imag : Bool)
  | site (x : Sites n) (imag : Bool)
  | radial (x : Sites n)
  | transverse (x : Sites n) (imag : Bool)
  deriving Fintype

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
def reading (c : Couplings) (b : Mode) : Meter n → RadialState n → ℝ
  | .link a x i => fun s => part i (mixedDefect c.r s.1.1 s.1.2 a x)
  | .site x i => fun s => part i (diracInner (s.1.1 x) (s.1.2 x))
  | .radial x => fun s => 4*c.lam*(1-c.v^2) -
      c.gY * (moment b (s.1.2 x) - moment b (s.1.1 x))
  | .transverse x i => fun s => part i ((c.gY : ℂ) * diracInner (s.1.1 x) (massOp b (s.1.2 x)))

theorem reading_mem (c : Couplings) (b : Mode) (q : ℝ) (j : Meter n) :
    reading c b j ∈ generated q := by
  let A := generated (n := n) q
  cases j with
  | link a x i => exact (mixed_mem q c.r a x).part_mem i
  | site x i => exact ((generated_spin q false x).inner (generated_spin q true x)).part_mem i
  | radial x =>
    exact (scalar A (4*c.lam*(1-c.v^2))).sub ((scalar A c.gY).mul
      (((generated_spin q true x).mean b).sub ((generated_spin q false x).mean b)))
  | transverse x i =>
    exact ((constantC A (c.gY:ℂ)).mul ((generated_spin q false x).inner
      ((generated_spin q true x).mass b))).part_mem i

def Measured (c : Couplings) (b : Mode) (q : ℝ) (u : SeedPair) (s : RadialState n) :=
  let X := join u s.1.1 s.1.2
  currentAligned u c.r (embed u q s.2.1.1) X ∧ densityAligned u X ∧ Balance c b u X

theorem measured_iff (c : Couplings) (b : Mode) (q : ℝ) (hu : normSq u = 1)
    (s : RadialState n) : Measured c b q u s ↔ ∀ j, reading c b j s = 0 := by
  unfold Measured
  dsimp only
  rw [currentAligned_iff hu,densityAligned_iff hu,balance_iff hu]
  constructor
  · rintro ⟨hl,hs,hb⟩ j
    cases j with
    | link a x i => exact (part_exact _).mpr (sub_eq_zero.mpr (hl a x)) i
    | site x i => exact (part_exact _).mpr (hs x) i
    | radial x => exact sub_eq_zero.mpr (hb x).1
    | transverse x i =>
      have he := (hb x).2
      exact (part_exact _).mpr (mul_eq_zero.mpr (he.imp_left (fun h => by rw [h,Complex.ofReal_zero]))) i
  · intro hm
    refine ⟨fun a x => sub_eq_zero.mp ((part_exact _).mp (fun i => hm (.link a x i))),
      fun x => (part_exact _).mp (fun i => hm (.site x i)),fun x => ⟨?_,?_⟩⟩
    · exact sub_eq_zero.mp (hm (.radial x))
    · have he : (c.gY : ℂ) * diracInner (s.1.1 x) (massOp b (s.1.2 x)) = 0 :=
        (part_exact _).mp (fun i => hm (.transverse x i))
      exact (mul_eq_zero.mp he).imp_left Complex.ofReal_eq_zero.mp

end SeedCore.V5.Polynomial
