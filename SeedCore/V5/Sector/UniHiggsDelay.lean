import SeedCore.V5.Sector.UniHiggsTangent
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

def step : Mode → ℕ
  | .chiral => 1
  | .scalar => 2

def coefficient (c : Couplings) (q a : ℝ) : Mode → ℝ
  | .chiral => -4 * c.gY * eff c q a
  | .scalar => 4 * c.gY * k q a * eff c q a

def response (c : Couplings) (q a : ℝ) : Mode → ℝ
  | .chiral => 2 * c.gY * eff c q a / 3
  | .scalar => -c.gY * k q a * eff c q a / 3

theorem leading_ne (hy : c.gY ≠ 0) (hk : k q a ≠ 0) (hm : eff c q a ≠ 0) (b : Mode) :
    coefficient c q a b ≠ 0 ∧ response c q a b ≠ 0 := by
  cases b <;> simp [coefficient,response,hy,hk,hm]

theorem persistent_sign {f : ℝ → ℝ} {a : ℝ} {j : ℕ} (hj : Jet f j a) (ha : a ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ≠ 0 := by
  have hh : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < a * (f t / t^j) :=
    ((show Tendsto _ _ _ from hj).const_mul a).eventually (lt_mem_nhds (mul_self_pos.mpr ha))
  filter_upwards [hh] with t ht
  intro hf
  simp [hf] at ht

variable {z : ℝ → RadialState n}

theorem source_limit (hz : Solves c b q z) (hi : z 0 = preparation a) (x : Sites n) :
    Jet (drive c b z x) (step b) (coefficient c q a b) := by
  cases b
  · exact chiral_jet hz hi x
  · exact scalar_jet hz hi x

theorem radius_limit (hz : Solves c b q z) (hi : z 0 = preparation a) (hv : vacuum c)
    (x : Sites n) : Jet (gap z x) (step b+2) (response c q a b) := by
  have hφ : (z 0).2.2.1 = 1 := by rw [hi]; rfl
  have hπ : (z 0).2.2.2 = 0 := by rw [hi]; rfl
  have hl (y : Sites n) : kg c b (z 0).1.1 (z 0).1.2 (z 0).2.2.1 y = 0 := by
    rw [hi]
    exact initial_zero hv b y
  have he (y : Sites n) : Jet (gap z y) (step b) 0 := by
    cases b
    · exact initial_radius_jet hz hφ hπ y
    · exact second_radius_jet hz hφ hπ hl y
  have h := radius_jet hv hz hφ hπ he x (source_limit hz hi x)
  convert h using 1
  cases b <;> norm_num [response,coefficient,step] <;> ring

theorem strict_change (hz : Solves c b q z) (hi : z 0 = preparation a) (hv : vacuum c)
    (hy : c.gY ≠ 0) (hk : k q a ≠ 0) (hm : eff c q a ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x, drive c b z x t ≠ 0 ∧ (z t).2.2.1 x ≠ 1 := by
  obtain ⟨hd,hf⟩ := leading_ne hy hk hm b
  apply eventually_all.mpr
  intro x
  filter_upwards [persistent_sign (source_limit hz hi x) hd,
    persistent_sign (radius_limit hz hi hv x) hf] with t ht ht'
  exact ⟨ht,sub_ne_zero.mp ht'⟩

end SeedCore.V5.Response
