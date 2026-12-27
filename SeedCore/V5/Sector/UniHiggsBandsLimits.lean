import SeedCore.V5.Sector.UniHiggsBandsJet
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

namespace Bands

open SeedCore.V5.LightU (Site after_one after_two)

variable {z : ℝ → RadialState twoSites}

theorem first_jet (hz : Solves c b q z) (hi : z 0 = seed q) (hq : q ≠ 0) (x : Site) :
    Jet (drive c b z x) 1 (first (c.m+c.r) c.gY b) := by
  have hr : rate c b q x (z 0) = first (c.m+c.r) c.gY b := by rw [hi,base_rate c b hq]
  have hs : drive c b z x 0 = 0 := by rw [drive,hi]; exact empty_source c b x
  have hd : HasDerivAt (drive c b z x) (rate c b q x (z 0)) 0 :=
    ((solves_iff _ _ _ _).mp hz).1.source_deriv 0 x
  exact Jet.of_first (hd.congr_deriv hr) hs

theorem second_jet (hz : Solves c b q z) (hi : z 0 = seed q) (hq : q ≠ 0)
    (h : b = .scalar ∨ c.m+c.r = 0) (x : Site) :
    Jet (drive c b z x) 2 (8*c.gY^2) := by
  have ht := rate_deriv hz hi x (a := 16*c.gY^2) (by
    rw [quadratic_tangent hq h]
    exact ((hasDerivAt_id' 0).const_mul _).congr_deriv (mul_one _))
  have hr : rate c b q x (z 0) = 0 := by
    rw [hi,base_rate c b hq]
    rcases h with h|h
    · rw [h]; rfl
    · cases b <;> simp [first,h]
  have hs : drive c b z x 0 = 0 := by rw [drive,hi]; exact empty_source c b x
  have hd : ∀ t, HasDerivAt (drive c b z x) ((rate c b q x ∘ z) t) t :=
    fun t => ((solves_iff _ _ _ _).mp hz).1.source_deriv t x
  exact quadratic_limit hd hs hr (ht.congr_deriv (by ring))

def Starts (c : Couplings) (b : Mode) (z : ℝ → RadialState twoSites) : Prop :=
  (b = .scalar ∨ c.m+c.r = 0 → ∀ x,
    Jet (drive c b z x) 2 (8*c.gY^2) ∧ Jet (gap z x) 4 (-2*c.gY^2/3)) ∧
  (b = .chiral → ∀ x, Jet (drive c b z x) 1 (-8*c.gY*(c.m+c.r)) ∧
    Jet (gap z x) 3 (4*c.gY*(c.m+c.r)/3))

theorem starts (hz : Solves c b q z) (hi : z 0 = seed q) (hv : vacuum c)
    (hq : q ≠ 0) : Starts c b z := by
  have hf : (z 0).2.2.1 = 1 := by rw [hi]; rfl
  have hp : (z 0).2.2.2 = 0 := by rw [hi]; rfl
  have hl (x : Site) : kg c b (z 0).1.1 (z 0).1.2 (z 0).2.2.1 x = 0 := by
    rw [hi]; exact kg_zero hv b x
  constructor
  · intro h x
    have hh := second_jet hz hi hq h x
    refine ⟨hh,?_⟩
    convert radius_jet hv hz hf hp (second_radius_jet hz hf hp hl) x hh using 1
    norm_num
    ring
  · rintro rfl x
    have hh := first_jet hz hi hq x
    refine ⟨hh,?_⟩
    convert radius_jet hv hz hf hp (initial_radius_jet hz hf hp) x hh using 1
    norm_num [first]
    ring

theorem leaves (hs : Starts c b z) (hy : c.gY ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x, drive c b z x t ≠ 0 ∧ (z t).2.2.1 x ≠ 1 := by
  apply eventually_all.mpr
  intro x
  by_cases h : b = .scalar ∨ c.m+c.r = 0
  · obtain ⟨ha,hb⟩ := hs.1 h x
    filter_upwards [persistent_sign ha (by simp [hy]),persistent_sign hb (by simp [hy])] with t ht ht'
    exact ⟨ht,sub_ne_zero.mp ht'⟩
  · obtain ⟨hn,hm⟩ := not_or.mp h
    obtain ⟨ha,hb⟩ := hs.2 (by cases b; rfl; exact (hn rfl).elim) x
    filter_upwards [persistent_sign ha (by simp [hy,hm]),
      persistent_sign hb (by simp [hy,hm])] with t ht ht'
    exact ⟨ht,sub_ne_zero.mp ht'⟩

end Bands

end SeedCore.V5.Response
