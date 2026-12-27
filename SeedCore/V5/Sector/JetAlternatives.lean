import SeedCore.V5.Sector.JetBound
import SeedCore.V5.Sector.JetFiniteZeros
import SeedCore.V5.Sector.JetFiniteBound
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

open SeedCore.V5.JetFinite SeedCore.V5.LockU
open Filter Topology
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- A checkable closure certificate exists. Negating the initial test
proves more than one departure: returns to the original Higgs value
are locally finite. The same applies to the zeros of its velocity. -/
theorem rigidity (c : Couplings) (b : Mode) (q : ℝ) :
    ∃ N : ℕ, ClosesAt (system (n := n) c b q) momentum N ∧
      ∀ (s : RadialState n) (u : ℝ) (z : ℝ → World n Four),
      Motion (quartet c b q) z → z u = toWorld s →
      ((∀ t, (z t).1.1.2 = radialField s.2.2.1 ∧ (z t).2.1.2 = 0) ↔ Passes c b q N s) ∧
      (¬Passes c b q N s → ∀ T : Set ℝ, IsCompact T →
        {t ∈ T | (z t).1.1.2 = radialField s.2.2.1}.Finite ∧
        {t ∈ T | (z t).2.1.2 = 0}.Finite) := by
  let _ : IsNoetherianRing (generated (n := n) q) := isNoetherianRing_of_fg (generated_fg q)
  have hd := closed (n := n) c b q
  obtain ⟨N,hN⟩ := hd.exists_closesAt (f := momentum) (generated_pi q)
  refine ⟨N,hN,?_⟩
  intro s u z hz hi
  obtain ⟨hr,hs⟩ := locked_solution hz hi
  have he := hN.test hr u
  rw [hs] at he
  refine ⟨(world_constant hz hi).trans he,?_⟩
  intro hn T hT
  have hno := mt he.mp hn
  let f (x : Sites n) (w : RadialState n) := w.2.2.1 x - s.2.2.1 x
  have hf (x) : f x ∈ generated q :=
    (generated_phi q x).sub (scalar _ (s.2.2.1 x))
  have nh : ¬∀ t x, f x ((observe ∘ z) t) = 0 := by
    intro h
    apply hno
    apply (position_constant hr u).mp
    intro t
    rw [hs]
    exact funext fun x => sub_eq_zero.mp (h t x)
  constructor
  · refine (hd.finite_zero_times hf hr nh hT).subset ?_
    rintro t ⟨ht,e⟩
    refine ⟨ht,?_⟩
    intro x
    change amplitude (z t).1.1.2 x - s.2.2.1 x = 0
    rw [e,amplitude_radial,sub_self]
  · refine (hd.finite_zero_times (f := momentum) (generated_pi q) hr hno hT).subset ?_
    rintro t ⟨ht,e⟩
    refine ⟨ht,?_⟩
    intro x
    change amplitude (z t).2.1.2 x = 0
    have e₀ : radialField (0 : Sites n → ℝ) = 0 := funext fun y => by simp [radialField]
    rw [e,← e₀,amplitude_radial]
    rfl

def face (i j : Fin 3) (x : Sites n) (s : RadialState n) :=
  SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux s.2.1.1 i j x

theorem face_mem (q : ℝ) (i j : Fin 3) (x : Sites n) : face i j x ∈ generated q :=
  (((generated_A q i x).add (generated_A q j (after i x))).sub
    (generated_A q i (after j x))).sub (generated_A q j x)

/-- A finite initial-state test decides whether one particular real
face ever lights up. If it does, every time has a punctured neighbourhood
throughout which that face is nonzero. -/
theorem face_test (c : Couplings) (b : Mode) (q : ℝ) (i j : Fin 3) (x : Sites n) :
    ∃ N : ℕ, ∀ z : ℝ → RadialState n, Solves c b q z → ∀ u : ℝ,
      (∃ k ≤ N, ((along (system c b q))^[k] (face i j x)) (z u) ≠ 0) ↔
        ∀ v : ℝ, ∀ᶠ t in 𝓝[≠] v, face i j x (z t) ≠ 0 := by
  let _ : IsNoetherianRing (generated (n := n) q) := isNoetherianRing_of_fg (generated_fg q)
  have hd := closed (n := n) c b q
  let f := fun _ : Unit => face i j x
  have hf : ∀ a, f a ∈ generated q := fun _ => face_mem q i j x
  obtain ⟨N,hN⟩ := hd.exists_closesAt hf
  refine ⟨N,?_⟩
  intro z hz u
  constructor
  · rintro ⟨k,hk,h⟩ v
    have hn : ¬∀ t a, f a (z t) = 0 := fun e => h ((hN.test hz u).mp e () k hk)
    exact (hd.isolated_zeros hf hz hn v).mono fun _ ht e => ht (fun _ => e)
  · intro h
    by_contra! h₀
    have he := (hN.test hz u).mpr (fun _ => h₀)
    obtain ⟨t,ht⟩ := (h u).exists
    exact ht (he t ())

end SeedCore.V5.Polynomial
