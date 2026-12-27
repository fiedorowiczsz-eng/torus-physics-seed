import SeedCore.V5.Charge.ChargeCOnsite

/-!
# Klasyfikacja działań bez wstępnej liniowości

Znamy działanie na materii dla stałego parametru cechowania.
Testujemy je przy A = 0, gdy pola U i Φ pozostają niezmienione.
Nie zakładamy liniowości, przemienności z kolorem ani wzoru na
generator. Testujemy obie konwencje Yukawy rzeczywistego modelu.
W tym teście nie da się ustalić wartości sprzężenia z łączem A ≠ 0.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)

abbrev RawAction := ℝ → IsoSpinor → IsoSpinor

/-- R jest tym samym działaniem na wszystkich włóknach.
Warunek kanoniczny dotyczy różniczki w próżni, a nie par stanów. -/
structure CanonicalAction (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (d : Model Unit)
    (R : RawAction) : Prop where
  start : ∀ X, R 0 X = X
  add : ∀ t s X, R (t+s) X = R t (R s X)
  cont : ∀ X, Continuous fun t => R t X
  number : ∀ t X, jrDensity (R t X) = jrDensity X
  area : ∀ t, CanonicalAtZero (R t)
  energy : ∀ t, FibreInvariance (n := n) d (fun _ => R t)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d : Model Unit} {R : RawAction}

theorem CanonicalAction.fibre (h : CanonicalAction n d R) (t : ℝ) :
    FibreSymmetry (n := n) d (fun _ => R t) := by
  refine ⟨fun _ X => ⟨R (-t) X,?_⟩,fun _ => h.number t,fun _ => h.area t,h.energy t⟩
  rw [← h.add,add_neg_cancel,h.start]

theorem CanonicalAction.linear (h : CanonicalAction n d R)
    {x y : Sites n} (hxy : x ≠ y) :
    ∃ S : ℝ → Internal, (∀ t X, S t X = R t X) ∧ RealAction S ∧
      ∀ t, NormalForm d.c.m d.c.r (d.y ()) (S t) := by
  choose T hT hu hs using fun t => (fibre_symmetry_iff hxy).mp (h.fibre t)
  let S := fun t => T t x
  have he (t : ℝ) (X : IsoSpinor) : S t X = R t X := hT t x X
  have ha : RealAction S := by
    refine ⟨fun X => (he 0 X).trans (h.start X),?_,fun t => hu t x,?_⟩
    · intro t s X
      rw [he,he,he,h.add]
    · intro X
      simpa only [he] using h.cont X
  refine ⟨S,he,ha,fun t => ?_⟩
  have ht (z : Sites n) : T t z = S t :=
    LinearMap.ext fun X => (hT t z X).trans (he t X).symm
  have hb : Blocks (massOp d.mode) d.c.m d.c.r (d.y ()) (T t x) :=
    ⟨(hs t).1 x,fun a X => ((hs t).blocks.forward x a X).trans (by rw [ht (after a x)]),
      fun a X => ((hs t).blocks.backward x a X).trans (by rw [ht (before a x)]),
      (hs t).blocks.local_eq x⟩
  exact hb.normal (mass_mixes d.mode)

theorem canonical_weyl (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (d : Model Unit)
    {l p : ℝ} (hc : l = p ∨ (d.c.m = 0 ∧ d.c.r = 0 ∧ d.y () = 0)) :
    CanonicalAction n d (fun t => chiralAction l p t) := by
  have h := chiral_action_real l p
  refine ⟨h.start,h.add,h.cont,?_,fun t => linear_area (h.unitary t),?_⟩
  · intro t X
    exact Complex.ofReal_injective (by rw [← jrInner_self,← jrInner_self,h.unitary])
  · intro t
    let T := fun _ : Sites n => chiralAction l p t
    have hu (z : Sites n) (X Z : IsoSpinor) : jrInner (T z X) (T z Z) = jrInner X Z :=
      h.unitary t X Z
    apply (linear_fibre_iff (fun z => linear_onto (hu z)) hu).mpr
    have hb := (chiral_normal hc t).blocks (mass_linear d.mode)
    exact ⟨fun _ => hb.colour,fun U _ Φ hΦ => hb.full U Φ hΦ⟩

/-- Równoważność dotyczy testu przy zerowym A. W szczególności nie
przypisuje wartości Q zapisanej w modelu do dowolnej jego symetrii. -/
theorem canonical_action_iff {x y : Sites n} (hxy : x ≠ y) :
    CanonicalAction n d R ↔ ∃! q : ℝ × ℝ, (∀ t X, R t X = chiralAction q.1 q.2 t X) ∧
      (q.1 = q.2 ∨ (d.c.m = 0 ∧ d.c.r = 0 ∧ d.y () = 0)) := by
  constructor
  · intro h
    obtain ⟨S,he,ha,hf⟩ := h.linear hxy
    obtain ⟨q,⟨hs,hq⟩,hu⟩ := ha.classify hf
    refine ⟨q,⟨fun t X => (he t X).symm.trans (by rw [hs]),hq⟩,?_⟩
    intro w hw
    exact hu w ⟨funext fun t => LinearMap.ext fun X => (he t X).trans (hw.1 t X),hw.2⟩
  · rintro ⟨q,⟨he,hq⟩,_⟩
    have hr : R = fun t => (chiralAction q.1 q.2 t : IsoSpinor → IsoSpinor) :=
      funext fun t => funext (he t)
    rw [hr]
    exact canonical_weyl n d hq

theorem CanonicalAction.scalar (h : CanonicalAction n d R) {x y : Sites n} (hxy : x ≠ y)
    (hnd : d.c.m ≠ 0 ∨ d.c.r ≠ 0 ∨ d.y () ≠ 0) :
    ∃! q : ℝ, (∀ t X, R t X = phase q t • X) ∧
      ∀ X, HasDerivAt (fun t => R t X) (Complex.I • ((q : ℂ) • X)) 0 := by
  obtain ⟨S,he,ha,hf⟩ := h.linear hxy
  obtain ⟨q,⟨hs,hg⟩,_⟩ := ha.scalar_generator hf hnd
  have hq (t : ℝ) (X : IsoSpinor) : R t X = phase q t • X := by
    rw [← he,hs,chiralAction,chiral_same]
  refine ⟨q,⟨hq,fun X => ?_⟩,fun p hp => ?_⟩
  · simpa only [he,chiral_same] using hg X
  · apply phase_unique
    exact fun t => unit_inner_cancel left_unit ((hp.1 t leftProbe).symm.trans (hq t leftProbe))

end SeedCore.V5.ChargeC
