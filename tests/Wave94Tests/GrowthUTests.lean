import SeedCore.V5.Unification.GrowthUMatter
import SeedCore.V5.Unification.GrowthUMaxwell
import SeedCore.V5.Unification.GrowthUEnergy
import SeedCore.V5.Unification.GrowthUValidity
import SeedCore.V5.Unification.GrowthUCauchy
import SeedCore.V5.Unification.GrowthUFlow
import SeedCore.V5.Unification.GrowthUCoercive
import SeedCore.V5.Unification.GrowthUFlat
import SeedCore.V5.Unification.GrowthURates
import SeedCore.V5.Unification.GrowthUVacuum
import SeedCore.V5.Unification.GrowthUDrift
import SeedCore.V5.Unification.GrowthUSharp
import SeedCore.V5.Unification.GrowthUAmbient
import SeedCore.V5.Unification.GrowthUContinuation
import SeedCore.V5.Unification.GrowthUCharged
import SeedCore.V5.Unification.GrowthUAccelerationForce
import SeedCore.V5.Unification.GrowthUAcceleration
import SeedCore.V5.Unification.GrowthUSaturation
import SeedCore.V5.YangMills.B1RescaledGauss

/-!
Sharpness checks on every positive grid, with both choices of mass
operator.  On the λ = 0 test family the two fermions cancel both Gauss
charges, while their Yukawa energies add.  These are static states on
energy levels. The separate drift example is a complete trajectory.
-/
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
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.GrowthU

namespace Tests

open Acceleration

def sample (n : Fin 3 → ℕ) (b : Mode) (t e : ℝ) : World n (Fin 2) :=
  ((((fun _ _ => 1),fun _ => t • axis),0,fun i _ => polarised b i),0,fun _ _ => e)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

omit [∀ a, NeZero (n a)] in
theorem sample_valid (b : Mode) (t e : ℝ) : valid (sample n b t e) := by
  intro a x
  simp [sample,IsSU2Mat]

theorem sample_law (b : Mode) (t e : ℝ) : Law (pairModel b) (sample n b t e) := by
  have hc := congrArg Subtype.val (pair_charge b)
  rw [Submodule.coe_add,Submodule.coe_zero] at hc
  constructor
  · intro x
    simp [gaussSU,sample,covDivE,bracket,Fin.sum_univ_two,hc]
  · intro x
    norm_num [gaussR,sample,divergence,diff,spin_density,Fin.sum_univ_two,pairModel]

omit [∀ a, NeZero (n a)] in
theorem sample_count (b : Mode) (t e : ℝ) :
    particles (pairModel b) (sample n b t e) = 8 * (Fintype.card (Sites n) : ℝ) := by
  rw [particles,Fin.sum_univ_two]
  simp only [sample,number,spin_density,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,show (pairModel b).weight = 2 from rfl]
  ring

theorem sample_matter (b : Mode) (t e : ℝ) (i : Fin 2) :
    matterTerm (pairModel b) (sample n b t e).1 i =
      matterTerm (pairModel b) (sample n b 0 0).1 i - 6*t*(Fintype.card (Sites n) : ℝ) := by
  rw [term_eq,term_eq]
  let V := linksAt (pairModel b) (sample n b 0 0).1 i
  let ψ : DoubletField n := fun _ => polarised b i
  change compactTerm (pairModel b) i (V,(fun _ => t • axis),ψ) =
    compactTerm (pairModel b) i (V,(fun _ => (0 : ℝ) • axis),ψ) - _
  simp only [compactTerm,ψ,source_scale,pair_source,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem sample_bosonic (b : Mode) (t e : ℝ) :
    bosonic (pairModel b).c (bare (sample n b t e).1) =
    bosonic (pairModel b).c (bare (sample n b 0 0).1) := by
  simp [bare,bosonic,sample,pairModel,spatial,covariantDiff,trPair,quartic]

theorem sample_maxwell (e : ℝ) : emEnergy (0 : LinkArray n) (fun _ _ => e) =
    3 * (Fintype.card (Sites n) : ℝ) * e^2 / 2 := by
  simp [emEnergy,flux_zero,Finset.sum_const,nsmul_eq_mul]
  ring

theorem sample_energy (b : Mode) (t e : ℝ) :
    energy (pairModel b) (sample n b t e) = energy (pairModel b) (sample n b 0 0) +
      (3 * e^2 / 2 - 24*t) * (Fintype.card (Sites n) : ℝ) := by
  rw [energy,energy,vEnergy,vEnergy,Fin.sum_univ_two,Fin.sum_univ_two,
    sample_matter b t e 0,sample_matter b t e 1,sample_bosonic b t e]
  simp only [sample,sample_maxwell,show (pairModel b).weight = 2 from rfl]
  ring

/-- At fixed nonzero particle number, imposing both Gauss laws does not
supply any lower bound for this zero-quartic Hamiltonian. -/
theorem no_lower_bound (b : Mode) (L : ℝ) :
    ∃ s : World n (Fin 2), valid s ∧ Law (pairModel b) s ∧
      particles (pairModel b) s = 8 * (Fintype.card (Sites n) : ℝ) ∧ energy (pairModel b) s < L := by
  let S : ℝ := Fintype.card (Sites n)
  have hs : 0 < S := by unfold S; exact_mod_cast Fintype.card_pos
  let H := energy (pairModel b) (sample n b 0 0)
  let t := (H-L+1) / (24*S)
  have ht : t * (24*S) = H-L+1 := div_mul_cancel₀ _ (by positivity)
  refine ⟨sample n b t 0,sample_valid _ _ _,sample_law _ _ _,sample_count _ _ _,?_⟩
  rw [sample_energy]
  change H + (3 * (0 : ℝ)^2 / 2 - 24*t) * S < L
  linarith

/-- The compensating Higgs displacement e²/16 keeps the energy fixed
while the electric field exceeds any prescribed threshold. -/
theorem unbounded_electric_level (b : Mode) (R : ℝ) :
    ∃ s : World n (Fin 2), valid s ∧ Law (pairModel b) s ∧
      particles (pairModel b) s = 8 * (Fintype.card (Sites n) : ℝ) ∧
      energy (pairModel b) s = energy (pairModel b) (sample n b 0 0) ∧ R < ‖s.2.2‖ := by
  let e := R + 1
  let s := sample n b (e^2/16) e
  refine ⟨s,sample_valid _ _ _,sample_law _ _ _,sample_count _ _ _,?_,?_⟩
  · unfold s
    rw [sample_energy]
    ring
  · have h : R < ‖e‖ := (lt_add_one R).trans_le ((le_abs_self e).trans_eq (Real.norm_eq_abs e).symm)
    exact h.trans_le ((norm_le_pi_norm (s.2.2 0) (0 : Sites n)).trans (norm_le_pi_norm _ _))

def confined (b : Mode) : Model (Fin 2) :=
  {pairModel b with c := ⟨0,0,3,2,1,by norm_num⟩}

/-- A nonzero fermion population at the minimum of the quartic potential.
Here a is the common spinor amplitude, and E has constant value e. -/
def populated (n : Fin 3 → ℕ) (b : Mode) (a e : ℝ) : World n (Fin 2) :=
  (withPair b a (fun _ _ => 1) (fun _ => axis) 0,0,fun _ _ => e)

theorem populated_law (b : Mode) (a e : ℝ) : Law (confined b) (populated n b a e) := by
  have hc : charge ((a : ℂ) • polarised b 0) + charge ((a : ℂ) • polarised b 1) = 0 := by
    rw [Complex.coe_smul,Complex.coe_smul,SeedCore.V5.B1Bridge.scale_charge,
      SeedCore.V5.B1Bridge.scale_charge,← smul_add,pair_charge,smul_zero]
  have h := congrArg Subtype.val hc
  rw [Submodule.coe_add,Submodule.coe_zero] at h
  constructor
  · intro x
    simp only [gaussSU,populated,withPair,Fin.sum_univ_two,h]
    simp [covDivE,bracket]
  · intro x
    simp only [gaussR,populated,withPair,Fin.sum_univ_two,jrDensity_scale,spin_density]
    norm_num [divergence,diff,confined,pairModel]

omit [∀ a, NeZero (n a)] in
theorem populated_count (b : Mode) (a e : ℝ) :
    particles (confined b) (populated n b a e) = 8 * a^2 * (Fintype.card (Sites n) : ℝ) := by
  rw [particles,Fin.sum_univ_two]
  simp only [populated,withPair,number,jrDensity_scale,spin_density,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,show (confined b).weight = 2 from rfl]
  ring

theorem populated_matter (b : Mode) (a e : ℝ) (i : Fin 2) :
    matterTerm (confined b) (populated n b a e).1 i = -6*a^2*(Fintype.card (Sites n) : ℝ) := by
  have hs (x : Sites n) : spinH (confined b) (populated n b a e).1 i x =
      ((-3 : ℝ) : ℂ) • (a : ℂ) • polarised b i := by
    have hh := spin_term b (a : ℂ) 1 0 i x
    simp only [state,withPair,one_smul,mul_one] at hh
    exact hh
  have hm (x : Sites n) : (jrInner ((populated n b a e).1.2.2 i x)
      (spinH (confined b) (populated n b a e).1 i x)).re = -6*a^2 := by
    rw [hs]
    change (jrInner ((a : ℂ) • polarised b i) (((-3 : ℝ) : ℂ) • (a : ℂ) • polarised b i)).re = _
    rw [jrInner_smul,jrInner_self,jrDensity_scale,spin_density]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  simp only [matterTerm,hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem populated_energy (b : Mode) (a e : ℝ) :
    energy (confined b) (populated n b a e) =
      (3 * e^2 / 2 - 24*a^2) * (Fintype.card (Sites n) : ℝ) := by
  have hw : wilsonActionMat (1 : Mat2) = 0 :=
    (wilsonActionMat_eq_zero_iff (isUnitaryMat_one 2)).mpr rfl
  have ht : trPair 0 0 = 0 := by simp [trPair]
  have hb : bosonic (confined b).c (bare (populated n b a e).1) = 0 := by
    simp [bosonic,bare,populated,withPair,wilson,wilsonPlaquetteAction,plaquette,hw,
      spatial,covariantDiff,ht,quartic,axis_unit,confined]
  have hk : kinetic (0 : Mom n) = 0 := by simp [kinetic]
  rw [energy,vEnergy,Fin.sum_univ_two,populated_matter b a e 0,populated_matter b a e 1,hb]
  simp only [populated,withPair,hk,sample_maxwell,show (confined b).weight = 2 from rfl]
  ring

/-- Even at λ = 2 and energy zero, a bound on the particle population
is essential for uniform electric control. Both Gauss laws hold. -/
theorem energy_alone_insufficient (b : Mode) (R : ℝ) :
    0 < (confined b).c.lam ∧ ∃ s : World n (Fin 2), valid s ∧ Law (confined b) s ∧
      energy (confined b) s = 0 ∧ R < particles (confined b) s ∧ R < ‖s.2.2‖ := by
  let a := |R| + 1
  let s := populated n b a (4*a)
  have ha : 1 ≤ a := le_add_of_nonneg_left (abs_nonneg _)
  have hr : R < a := (le_abs_self R).trans_lt (lt_add_one _)
  have hn : 1 ≤ (Fintype.card (Sites n) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := Sites n))
  refine ⟨by norm_num [confined],s,?_,populated_law _ _ _,?_,?_,?_⟩
  · intro i x
    simp [s,populated,withPair,IsSU2Mat]
  · unfold s
    rw [populated_energy]
    ring
  · unfold s
    rw [populated_count]
    nlinarith only [hr,ha,sq_nonneg (a-1),mul_le_mul_of_nonneg_left hn (sq_nonneg a)]
  · have h : R < ‖s.2.2 0 (0 : Sites n)‖ := by
      rw [Real.norm_eq_abs]
      exact (show R < 4*a by linarith).trans_le (le_abs_self _)
    exact h.trans_le ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _))

def winding (n : Fin 3 → ℕ) (b : Mode) (k : ℤ) : World n (Fin 2) :=
  let s := sample n b 0 0
  ((s.1.1,(fun _ _ => (k : ℝ) * (2*Real.pi)),s.1.2.2),s.2)

theorem integer_phase (k : ℤ) : fourierPhase ((k : ℝ) * (2*Real.pi)) = 1 := by
  unfold fourierPhase
  rw [show ((((k : ℝ) * (2*Real.pi) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2*Real.pi*Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

omit [∀ a, NeZero (n a)] in
theorem winding_links (b : Mode) (k : ℤ) (i : Fin 2) :
    linksAt (confined b) (winding n b k).1 i = linksAt (confined b) (sample n b 0 0).1 i := by
  have hh : fourierPhase ((confined b).Q i * ((k : ℝ) * (2*Real.pi))) = 1 := by
    change fourierPhase ((if i = 0 then 1 else -1) * _) = _
    split
    · rw [one_mul,integer_phase]
    · rw [neg_one_mul,← neg_mul]
      simpa only [Int.cast_neg] using integer_phase (-k)
  funext a x
  change star (fourierPhase ((confined b).Q i * ((k : ℝ) * (2*Real.pi)))) • (1 : Mat2) =
    star (fourierPhase ((confined b).Q i * 0)) • (1 : Mat2)
  rw [hh,mul_zero,fourierPhase,Complex.ofReal_zero,zero_mul,Complex.exp_zero]

theorem winding_energy (b : Mode) (k : ℤ) :
    energy (confined b) (winding n b k) = energy (confined b) (sample n b 0 0) := by
  have hm (i : Fin 2) : matterTerm (confined b) (winding n b k).1 i =
      matterTerm (confined b) (sample n b 0 0).1 i := by
    rw [term_eq,term_eq,winding_links]
    rfl
  simp only [energy,vEnergy,hm]
  simp [winding,sample,bare,emEnergy,constant_flux,flux_zero]

/-- At λ = 2 the zero-flux winding family still has a fixed nonzero
population, two unit charges of opposite signs, and both Gauss laws. -/
theorem unbounded_charged_connection (b : Mode) (R : ℝ) :
    ∃ s : World n (Fin 2), valid s ∧ Law (confined b) s ∧
      particles (confined b) s = 8 * (Fintype.card (Sites n) : ℝ) ∧
      energy (confined b) s = energy (confined b) (sample n b 0 0) ∧
      flux s.1.2.1 = 0 ∧ R < ‖s.1.2.1‖ := by
  obtain ⟨k,hk⟩ := exists_int_gt (R / (2*Real.pi))
  let s := winding n b k
  refine ⟨s,sample_valid (n := n) b 0 0,sample_law (n := n) b 0 0,
    sample_count (n := n) b 0 0,winding_energy b k,constant_flux _,?_⟩
  have h : R < ‖s.1.2.1 0 (0 : Sites n)‖ := by
    rw [Real.norm_eq_abs]
    exact ((div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp hk).trans_le (le_abs_self _)
  exact h.trans_le ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _))

/-- The empty flavour type is included. This example has λ = 2 and
nonzero Maxwell momentum. Its potential is unbounded on a single orbit. -/
def emptyModel (b : Mode) : Model Empty :=
  ⟨⟨1,1,3,2,1,by norm_num⟩,b,Empty.elim,Empty.elim,3,by norm_num⟩

theorem positive_quartic_drift (b : Mode) :
    0 < (emptyModel b).c.lam ∧ Motion (emptyModel b) (drift n Empty) ∧
    ∀ t, valid (drift n Empty t) ∧ Law (emptyModel b) (drift n Empty t) ∧
      energy (emptyModel b) (drift n Empty t) = energy (emptyModel b) (drift n Empty 0) ∧
      ‖(drift n Empty t).1.2.1‖ = |t| := by
  refine ⟨by norm_num [emptyModel],drift_motion _,?_⟩
  intro t
  obtain ⟨hv,hg,_,he,_⟩ := drift_invariants (n := n) (emptyModel b) t
  exact ⟨hv,hg,he,drift_size t⟩

/-- The order of the polynomial upper bound is attained by a single
coupled orbit with fixed energy and both constraints. -/
theorem sharp_growth (b : Mode) :
    ∃ z : ℝ → World n (Fin 2), Motion (pairModel b) z ∧
      (∀ t, valid (z t) ∧ Law (pairModel b) (z t) ∧ energy (pairModel b) (z t) = 0 ∧
        particles (pairModel b) (z t) = 8 * (Fintype.card (Sites n) : ℝ) ∧
        0 < particles (pairModel b) (z t)) ∧
      ∀ C D : ℝ, ∃ t : ℝ, 0 ≤ t ∧ C + D*t < ‖(z t).1.1.2‖ ∧ D < ‖(z t).2‖ :=
  ⟨orbit n b,orbit_motion b,orbit_invariants b,beyond_linear b⟩

section FlowTests

variable {ι : Type} [Fintype ι] (d : Model ι)
  (hs : ContDiff ℝ 1 (speed (n := n) d))
  (he : ∀ {z : ℝ → World n ι} {t η : ℝ}, HasDerivAt z (η • speed d (z t)) t →
    HasDerivAt (fun u => energy d (z u)) 0 t)
  (hn : ∀ {z : ℝ → World n ι} {t η : ℝ}, HasDerivAt z (η • speed d (z t)) t →
    ∀ i, HasDerivAt (fun u => number ((z u).1.2.2 i)) 0 t)

def readLink (n : Fin 3 → ℕ) (ι : Type) [Fintype ι] (a : Fin 3) (x : Sites n) :
    World n ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun s => s.1.2.1 a x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- A single arbitrarily chosen real link already detects a flat
direction. This instantiates the criterion for linear observables. -/
theorem any_link_unbounded (hl : 0 < d.c.lam) (a : Fin 3) (x : Sites n) :
    ¬ ∀ N H : ℝ, ∃ R : ℝ, ∀ s : World n ι, valid s → Law d s →
      particles d s = N → energy d s = H → ‖s.1.2.1 a x‖ ≤ R := by
  intro h
  have hn := (linear_levels_iff d hl (readLink n ι a x)).mp h (fun _ _ => 1) (constant_flux 1)
  exact one_ne_zero (show (1 : ℝ) = 0 from hn)

theorem flow_on_drift (t : ℝ) :
    (GrowthU.flow d hs he hn t ⟨drift n ι 0,(drift_invariants d 0).1⟩).val = drift n ι t := by
  have h := flow_unique d hs he hn ⟨drift n ι 0,(drift_invariants d 0).1⟩
    (z := drift n ι) (u := 0) rfl (drift_motion d) t
  simpa only [add_zero] using h.symm

theorem zero_data_never_valid (t : ℝ) :
    ¬ valid (ambientFlow d hs he hn t 0) := by
  rw [ambient_valid_iff]
  intro h
  have hh := (h 0 0).1
  simp at hh

end FlowTests

end Tests
end SeedCore.V5.GrowthU
