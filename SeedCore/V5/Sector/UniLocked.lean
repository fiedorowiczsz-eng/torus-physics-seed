import SeedCore.V5.Unification.UniExistence
import SeedCore.V5.Sector.OnsetSystem
import SeedCore.V5.Sector.LockU
import SeedCore.V5.Sector.RadialU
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

open SeedCore.V5.LockU SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.V5.B1Restrict (densityAligned currentAligned)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def observe (w : World n Four) : RadialState n :=
  ((readP w.1.2.2,readD w.1.2.2),(w.1.2.1,w.2.2),amplitude w.1.1.2,amplitude w.2.1.2)

omit [∀ a, NeZero (n a)] in
theorem observe_toWorld (s : RadialState n) : observe (toWorld s) = s := by
  simp only [observe,toWorld,lock,readP_lockSpin,readD_lockSpin,amplitude_radial]

omit [∀ a, NeZero (n a)] in
theorem lock_injective : Function.Injective (toWorld (n := n)) :=
  Function.LeftInverse.injective observe_toWorld

omit [∀ a, NeZero (n a)] in
theorem lock_physical (s : RadialState n) : valid (toWorld s) := by
  intro a x
  simp [toWorld,lock,IsSU2Mat]

omit [∀ a, NeZero (n a)] in
theorem lock_in_fix (s : RadialState n) : Fixed (toWorld s) :=
  lock_fixed _ _ _ _ _ _

omit [∀ a, NeZero (n a)] in
theorem exactly_fixed (w : World n Four) :
    Fixed w ∧ w.1.1.1 = (fun _ _ => 1) ↔ toWorld (observe w) = w := by
  constructor
  · rintro ⟨h,he⟩
    exact (h.eq_lock he).symm
  · intro h
    rw [← h]
    exact ⟨lock_in_fix _,rfl⟩

theorem lock_eom (c : Couplings) (b : Mode) (q : ℝ) (r : ℝ → RadialState n) :
    Motion (quartet c b q) (toWorld ∘ r) ↔ Solves c b q r :=
  (motion_lock_iff c b q (fun t => (r t).1.1) (fun t => (r t).1.2) (fun t => (r t).2.1.1)
    (fun t => (r t).2.1.2) (fun t => (r t).2.2.1) (fun t => (r t).2.2.2)
    (calibrated_model _)).trans (solves_iff _ _ _ _).symm

theorem locked_forever {c : Couplings} {b : Mode} {q t₀ : ℝ}
    {s : RadialState n} {z : ℝ → World n Four}
    (hm : Motion (quartet c b q) z) (hi : z t₀ = toWorld s) :
    toWorld ∘ observe ∘ z = z := by
  funext t
  exact (lock_propagates hm (fun _ h h' => h'.equality hm h) hi t).symm

theorem locked_solution {c : Couplings} {b : Mode} {q t₀ : ℝ}
    {s : RadialState n} {z : ℝ → World n Four}
    (hm : Motion (quartet c b q) z) (hi : z t₀ = toWorld s) :
    Solves c b q (observe ∘ z) ∧ (observe ∘ z) t₀ = s := by
  rw [← lock_eom,locked_forever hm hi,Function.comp_apply,hi,observe_toWorld]
  exact ⟨hm,rfl⟩

/-- Global well-posedness of the Dirac–Wilson–Maxwell–radial Higgs
system follows by lifting the initial data and restricting the full flow. -/
theorem radial_global (c : Couplings) (b : Mode) (q : ℝ) (s : RadialState n) (t₀ : ℝ) :
    ∃! r : ℝ → RadialState n, r t₀ = s ∧ Solves c b q r := by
  obtain ⟨z,h,_⟩ := certified_cauchy (quartet c b q) (toWorld s) (lock_physical s) t₀
  obtain ⟨hm,hi⟩ := locked_solution h.evolves h.start
  refine ⟨observe ∘ z,⟨hi,hm⟩,?_⟩
  rintro r ⟨hr,hs⟩
  have he := h.unique (toWorld ∘ r) (congrArg toWorld hr) ((lock_eom _ _ _ r).mpr hs)
  funext t
  rw [← he]
  exact (observe_toWorld (r t)).symm

theorem radial_certificate {c : Couplings} {b : Mode} {q t₀ : ℝ}
    {s : RadialState n} {r : ℝ → RadialState n} (hr : Solves c b q r)
    (hi : r t₀ = s) :
    Certified (quartet c b q) (toWorld s) t₀ (toWorld ∘ r) :=
  certify (congrArg toWorld hi) ((lock_eom _ _ _ _).mpr hr) (fun t => lock_physical (r t))

end SeedCore.V5.Product
