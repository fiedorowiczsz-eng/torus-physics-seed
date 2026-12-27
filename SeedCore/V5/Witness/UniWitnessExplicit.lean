import SeedCore.V5.Witness.UniWitnessTrain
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

namespace SeedCore.V5.Synthesis

open SeedCore.V5.Product SeedCore.V5.SignLock SeedCore.V5.PullGrid SeedCore.V5.RadialU
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.V5.B1Restrict (densityAligned currentAligned scalarBalanced halfBranch capEnergy capMagnetic)
open SeedCore.V5.B1Bridge (axisPath G)
open Filter hiding join pi
open Topology
open Real (pi)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {h : Even (n 0)} {u : SeedPair} (hu : normSq u = 1)
  {c : Couplings} {b : Mode} {q v lam scale : ℝ} {hl : 0 ≤ lam} {z : ℝ → Duo n}

open SeedCore.V5

/-- On every selected closed time interval the induction is large on
all parallel faces, with both compact actions failing on the full array. -/
structure Programmed (h : Even (n 0)) (c : Couplings) (b : Mode)
    (q M : ℝ) (N : ℕ) (v : ℝ) (w : ℝ → World n Four) : Prop where
  full : Realized hu h c b q v w
  kick : 0 < v ∧ (w 0).2.2 ≠ 0
  response : ∀ t, 0 < t →
    |2 * field (w t) - Real.sin (2*t) * v| ≤ Slab.ceilingJ c.r q * t
  runs : ∀ k, k ≤ N → ∀ t ∈ window k,
    LightU.largeFlux q M ≤ (-1:ℝ)^k * field (w t) ∧ Strong q M (w t) ∧
    ∀ x, |flux (w t).1.2.1 2 0 x| = |field (w t)|
  wilson : ¬ B1Bridge.motion c q (comparePath u q w)
  cap : ¬ B1General.motion c (capEnergy q) q (comparePath u q w)

theorem signed_strong (hq : q ≠ 0) {M : ℝ} {k : ℕ} {s : World n Four}
    (hs : LightU.largeFlux q M ≤ (-1:ℝ)^k * field s) : Strong q M s := by
  have ht : |LightU.largeFlux q M| ≤ |field s| := by
    rw [abs_of_pos (goal_positive q M)]
    exact hs.trans (by simpa using le_abs_self ((-1:ℝ)^k * field s))
  obtain ⟨hl,hr,_⟩ := LightU.large_bounds q M hq
  have hb : max M (2*pi) < |q * field s| := hl.trans_le (by
    rw [abs_mul,abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  refine ⟨hb,hr.trans_le ht,?_⟩
  exact above_full_turn (A := s.1.2.1) (i := 2) (j := 0) (x := 0)
    ((le_max_right M (2*pi)).trans_lt hb)

theorem explicit_launch (h : Even (n 0)) (c : Couplings) (b : Mode)
    (hy : c.gY = 0) (hv : vacuum c) (hq : q ≠ 0)
    (M : ℝ) (N : ℕ) (v : ℝ) (hv₀ : sufficient c.r q M N ≤ v) :
    ∃! w, Programmed hu h c b q M N v w := by
  let z := path h c q v
  let w := put hu c b q ∘ z
  have hz : ReplicatedLaunch h c b q v z := replicated h c b q v hy hv
  have hw : Realized hu h c b q v w := realize hu hy hv hz
  have hp := (speed_positive _ _ _ _).trans_le hv₀
  have hE : (w 0).2.2 ≠ 0 := by
    intro he
    have hr := hw.initial_rate
    rw [he] at hr
    simp [SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux] at hr
    exact hp.ne hr
  have he (t : ℝ) (ht : 0 < t) :
      |2 * field (w t) - Real.sin (2*t) * v| ≤ Slab.ceilingJ c.r q * t := by
    unfold w z
    rw [Function.comp_apply,put_field]
    exact path_estimate h c q v ht
  have hs (k : ℕ) (hk : k ≤ N) (t : ℝ) (ht : t ∈ window k) :
      LightU.largeFlux q M ≤ (-1:ℝ)^k * field (w t) :=
    signed_lower hv₀ hk ht (he t (in_window hk ht).1)
  have ht : pi/4 ∈ window 0 := by
    simp only [window,Set.mem_Icc,Nat.cast_zero,zero_mul,zero_div,add_zero]
    constructor <;> linarith [Real.pi_pos]
  have hl := signed_strong hq (hs 0 (Nat.zero_le _) _ ht)
  have hb : 0 < |field (w (pi/4))| :=
    lt_trans (by positivity : 0 < max M (2*pi)) hl.2.1
  refine ⟨w,⟨hw,⟨hp,hE⟩,he,?_,hw.wilson_fails hy hq (abs_pos.mp hb),
    hw.cap_fails hy hq hl.2.2⟩,fun y hY =>
      hw.certified.unique y hY.full.certified.start hY.full.certified.evolves⟩
  intro k hk t ht
  refine ⟨hs k hk t ht,signed_strong hq (hs k hk t ht),fun x => ?_⟩
  unfold w
  rw [Function.comp_apply,put_field,put_potential]
  exact hz.abs_flux t x

end SeedCore.V5.Synthesis
