import SeedCore.V5.Sector.UniHiggsBlocks
import SeedCore.V5.Sector.UniHiggsLeading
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

namespace SeedCore.V5.Response

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.V5.Polynomial (Measured measured_iff reading)
open Filter Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode} {q a : ℝ}

theorem shifted_fields (c : Couplings) (b : Mode) (q a t : ℝ) :
    let w := tangent (n := n) c b q (preparation a) t
    w.1.1 = (fun _ => shifted b (-(k q a)) (eff c q a) c.gY p t) ∧
    w.1.2 = (fun _ => shifted b (k q a) (eff c q a) (-c.gY) d t) ∧
    w.2.1.1 = bias a ∧ w.2.2.1 = 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · funext x
    change p + t • ((-Complex.I) • radialDW b c.m c.r c.gY (-q)
      (bias a) 1 (fun _ => p) x) = _
    rw [exact_local c,k_neg,eff_neg]
    rfl
  · funext x
    change d + t • ((-Complex.I) • radialDW b c.m c.r (-c.gY) q
      (bias a) 1 (fun _ => d) x) = _
    rw [exact_local c]
    rfl
  · change bias a + t • (-(0 : LinkArray n)) = _
    simp
  · change (1 : Sites n → ℝ) + t • (0 : Sites n → ℝ) = _
    simp

theorem scalar_rate_affine (c : Couplings) (q a : ℝ) (x : Sites n) :
    rate c .scalar q x ∘ tangent c .scalar q (preparation a) =
      fun t => (8*c.gY*k q a*eff c q a)*t := by
  funext t
  obtain ⟨hP,hD,hA,hφ⟩ := shifted_fields (n := n) c .scalar q a t
  rw [Function.comp_apply,rate,hP,hD,hA,hφ]
  simp only [sourceRate,exact_local c,k_neg,eff_neg]
  rw [scalar_drift_p,scalar_drift_d]
  ring

variable {z : ℝ → RadialState n}

theorem scalar_jet (hz : Solves c .scalar q z) (hi : z 0 = preparation a) (x : Sites n) :
    Jet (drive c .scalar z x) 2 (4*c.gY*k q a*eff c q a) := by
  have ht := rate_deriv hz hi x (a := 8*c.gY*k q a*eff c q a) (by
    rw [scalar_rate_affine]
    exact ((hasDerivAt_id' 0).const_mul _).congr_deriv (mul_one _))
  have hr : rate c .scalar q x (z 0) = 0 := by rw [hi,initial_slope]
  have hs : drive c .scalar z x 0 = 0 := by
    rw [drive,hi]
    exact (data c .scalar).2.2.2.2.2.2
  have hd : ∀ t, HasDerivAt (drive c .scalar z x) ((rate c .scalar q x ∘ z) t) t :=
    fun t => ((solves_iff _ _ _ _).mp hz).1.source_deriv t x
  exact quadratic_limit hd hs hr (ht.congr_deriv (by ring))

theorem chiral_jet (hz : Solves c .chiral q z) (hi : z 0 = preparation a) (x : Sites n) :
    Jet (drive c .chiral z x) 1 (-4*c.gY*eff c q a) := by
  have hr : rate c .chiral q x (z 0) = -4*c.gY*eff c q a := by rw [hi,initial_slope]
  have hs : drive c .chiral z x 0 = 0 := by
    rw [drive,hi]
    exact (data c .chiral).2.2.2.2.2.2
  have hd : HasDerivAt (drive c .chiral z x) (rate c .chiral q x (z 0)) 0 :=
    ((solves_iff _ _ _ _).mp hz).1.source_deriv 0 x
  exact Jet.of_first (hd.congr_deriv hr) hs

end SeedCore.V5.Response
