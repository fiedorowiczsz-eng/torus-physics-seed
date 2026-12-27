import SeedCore.V5.Witness.PullGridMotion
import SeedCore.V5.Witness.PullGridPeriod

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
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.PullGrid

/-!
An initial condition may be given directly upstairs. Its invariance under
the transformations preserving the projection suffices to recover the
small trajectory, even without an existence theorem for the latter.
-/

open scoped Fin.CommRing

variable {n l : Fin 3 → ℕ} [∀ a, NeZero (n a)] [∀ a, NeZero (l a)]
variable {ι : Type}

/-- All dynamical coordinates at one vertex, including its outgoing links. -/
abbrev Slice (ι : Type) :=
  (((Fin 3 → Mat2) × Color) × (Fin 3 → ℝ) × (ι → IsoSpinor)) ×
    ((Fin 3 → Color) × Color) × (Fin 3 → ℝ)

def slice (s : World n ι) (x : Sites n) : Slice ι :=
  (((fun a => s.1.1.1 a x, s.1.1.2 x), fun a => s.1.2.1 a x, fun i => s.1.2.2 i x),
    (fun a => s.2.1.1 a x, s.2.1.2 x), fun a => s.2.2 a x)

def assemble (v : Sites n → Slice ι) : World n ι :=
  (((fun a x => (v x).1.1.1 a, fun x => (v x).1.1.2), fun a x => (v x).1.2.1 a,
    fun i x => (v x).1.2.2 i), (fun a x => (v x).2.1.1 a, fun x => (v x).2.1.2),
    fun a x => (v x).2.2 a)

omit [∀ a, NeZero (n a)] in
theorem slice_injective : Function.Injective (slice (n := n) (ι := ι)) :=
  Function.LeftInverse.injective (g := assemble) (fun _ => rfl)

def offset (v : Sites n) : Cover n n where
  site x := x + v
  forward a x := by
    funext j
    by_cases hj : j = a
    · subst j
      simp [after, add_right_comm]
    · simp [after, hj]

namespace Cover

theorem eq_at {p r : Cover n l} {x : Sites n} (he : p.site x = r.site x) : p = r := by
  rw [p.translation_formula x, r.translation_formula x] at he
  have h₀ : p.site 0 = r.site 0 := add_right_cancel he
  apply Cover.ext
  intro y
  rw [p.translation_formula y, r.translation_formula y, h₀]

variable (p : Cover n l)

theorem deck {x y : Sites n} (he : p.site x = p.site y) :
    (offset (y - x)).comp p = p := by
  apply eq_at (x := x)
  change p.site (x + (y - x)) = p.site x
  rw [add_comm, sub_add_cancel, he]

def representative (y : Sites l) : Sites n := Classical.choose (p.onto y)

theorem representative_site (y : Sites l) : p.site (p.representative y) = y :=
  Classical.choose_spec (p.onto y)

def restrict (s : World n ι) : World l ι := assemble (slice s ∘ p.representative)

theorem restrict_world (s : World l ι) : p.restrict (p.world s) = s := by
  apply slice_injective
  funext y
  change slice s (p.site (p.representative y)) = slice s y
  rw [p.representative_site]

theorem world_injective : Function.Injective (p.world (ι := ι)) :=
  Function.LeftInverse.injective p.restrict_world

theorem deck_iff (s : World n ι) :
    p.world (p.restrict s) = s ↔ ∀ d : Cover n n, d.comp p = p → d.world s = s := by
  constructor
  · intro hs d hd
    conv_lhs => rw [← hs]
    change (d.comp p).world (p.restrict s) = s
    rw [hd, hs]
  · intro h
    apply slice_injective
    funext x
    let y := p.representative (p.site x)
    have hxy : p.site x = p.site y := (p.representative_site _).symm
    have hh := congrArg (fun w => slice w x) (h _ (p.deck hxy))
    change slice s (x + (y - x)) = slice s x at hh
    rw [add_comm, sub_add_cancel] at hh
    exact hh

variable [Fintype ι]

theorem certified_iff (d : Model ι) (s : World l ι) (t₀ : ℝ) (z : ℝ → World l ι) :
    Certified d (p.world s) t₀ (p.world ∘ z) ↔ Certified d s t₀ z :=
  ⟨fun h => certify (p.world_injective h.start) ((p.motion_iff d z).mp h.evolves)
    (fun t => (p.valid_iff (z t)).mp (h.valid_all t)), p.certified⟩

/-- Only the initial state is assumed to be replicated. The incoming path
need not be constructed by a small solver or satisfy a symmetry ansatz. -/
theorem descend {d : Model ι} {t₀ : ℝ} {w : World l ι} {z : ℝ → World n ι}
    (hz : LocalSystem d z) (hi : z t₀ = p.world w) :
    ∃! y, y t₀ = w ∧ LocalSystem d y ∧ p.world ∘ y = z := by
  have he : p.world ∘ p.restrict ∘ z = z := by
    funext t
    apply (p.deck_iff _).mpr
    intro g hg
    have h₀ : (g.world ∘ z) t₀ = z t₀ := by
      rw [Function.comp_apply, hi]
      change (g.comp p).world w = p.world w
      rw [hg]
    exact congrFun (((g.local_iff d z).mpr hz).equality hz h₀) t
  have hlocal : LocalSystem d (p.restrict ∘ z) := by
    rw [← p.local_iff, he]
    exact hz
  have hr : (p.restrict ∘ z) t₀ = w := by
    rw [Function.comp_apply, hi, p.restrict_world]
  exact ⟨_, ⟨hr, hlocal, he⟩, fun _ hy => hy.2.1.equality hlocal (hy.1.trans hr.symm)⟩

end Cover

end SeedCore.V5.PullGrid
