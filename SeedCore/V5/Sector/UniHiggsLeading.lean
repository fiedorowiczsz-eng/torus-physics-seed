import SeedCore.V5.Sector.OnsetComplete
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
open Filter Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode} {q a : ℝ}

variable {z : ℝ → RadialState n}

def gap (z : ℝ → RadialState n) (x : Sites n) (t : ℝ) :=
  (z t).2.2.1 x - 1
def drive (c : Couplings) (b : Mode) (z : ℝ → RadialState n) (x : Sites n) (t : ℝ) :=
  source c b ((z t).1.1 x) ((z t).1.2 x)

theorem lap_zero_jet {φ : ℝ → Sites n → ℝ} {j : ℕ}
    (h : ∀ x, Jet (fun t => φ t x - 1) j 0) (x : Sites n) :
    Jet (fun t => lap (φ t) x) j 0 := by
  have hd (y : Sites n) : Jet (fun t => φ t y - φ t x) j 0 := by
    simpa only [sub_sub_sub_cancel_right,sub_zero] using (h y).sub (h x)
  have he (i : Fin 3) : Jet (fun t => φ t (after i x) - φ t x +
      (φ t (before i x) - φ t x)) j 0 := by
    simpa only [add_zero] using (hd (after i x)).add (hd (before i x))
  simpa only [lap,Fin.sum_univ_three,add_zero] using ((he 0).add (he 1)).add (he 2)

theorem radius_jet (hv : vacuum c) (hz : Solves c b q z) (hφ : (z 0).2.2.1 = 1)
    (hπ : (z 0).2.2.2 = 0) {j : ℕ} (ht : ∀ x, Jet (gap z x) j 0) (x : Sites n)
    {r : ℝ} (hy : Jet (drive c b z x) j r) :
    Jet (gap z x) (j+2) ((-r) / (j+1 : ℕ) / (j+2 : ℕ)) := by
  obtain ⟨_,hf,hm⟩ := (solves_iff _ _ _ _).mp hz
  have hl := lap_zero_jet (φ := fun t => (z t).2.2.1) ht x
  have hs := Jet.restoring (f := fun t => (z t).2.2.1 x) hv (ht x) (hf 0 x).continuousAt
  have hg := (hl.sub hs).sub hy
  rw [sub_zero,zero_sub] at hg
  exact hg.second (f := fun t => (z t).2.2.1 x) (v := fun t => (z t).2.2.2 x)
    (fun t => hf t x) (fun t => hm t x) (congrFun hπ x) (congrFun hφ x)

theorem initial_radius_jet (hz : Solves c b q z) (hφ : (z 0).2.2.1 = 1)
    (hπ : (z 0).2.2.2 = 0) (x : Sites n) : Jet (gap z x) 1 0 := by
  have hd := ((solves_iff _ _ _ _).mp hz).2.1 0 x
  exact Jet.of_first ((hd.sub_const 1).congr_deriv (congrFun hπ x))
    (sub_eq_zero.mpr (congrFun hφ x))

theorem second_radius_jet (hz : Solves c b q z) (hφ : (z 0).2.2.1 = 1)
    (hπ : (z 0).2.2.2 = 0)
    (h : ∀ x, kg c b (z 0).1.1 (z 0).1.2 (z 0).2.2.1 x = 0)
    (x : Sites n) : Jet (gap z x) 2 0 := by
  obtain ⟨_,hf,hm⟩ := (solves_iff _ _ _ _).mp hz
  exact quadratic_limit (dB := fun t => (z t).2.2.2 x) (fun t => (hf t x).sub_const 1)
    (sub_eq_zero.mpr (congrFun hφ x)) (congrFun hπ x)
    ((hm 0 x).congr_deriv (by rw [h x,mul_zero]))

end SeedCore.V5.Response
