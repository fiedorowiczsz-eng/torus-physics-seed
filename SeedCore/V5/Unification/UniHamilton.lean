import SeedCore.V5.Unification.UniFormsClosed
import SeedCore.V5.Unification.UniSmooth
import SeedCore.V5.Unification.UniWork
import SeedCore.V5.Unification.UniSpinVariation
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

open SeedCore.V5.B1Restrict (linkPair)

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem abelian_partial (d : Model ι) (w : Config n ι) (D : LinkArray n) :
    fderiv ℝ (vEnergy d) w (0,D,0) = -linkPair D (currentR d w) := by
  let c : ℝ → Config n ι := fun s => (w.1,w.2.1 + s • D,w.2.2)
  have he : c 0 = w := by simp [c]
  have hc : HasDerivAt c (0,D,0) 0 :=
    (hasDerivAt_const _ _).prodMk ((affine_path_rate _ _).prodMk (hasDerivAt_const _ _))
  have h := (vEnergy_deriv d (c 0)).comp_hasDerivAt 0 hc
  rw [he] at h
  exact h.unique (abelian_work d w D)

theorem spin_partial (d : Model ι) (w : Config n ι) (v : ι → DoubletField n) :
    fderiv ℝ (vEnergy d) w (0,0,v) =
        d.weight * ∑ i, spinArea ((-Complex.I) • spinH d w i) (v i) := by
  let c : ℝ → Config n ι := fun s => (w.1,w.2.1,w.2.2 + s • v)
  have he : c 0 = w := by simp [c]
  have hc : HasDerivAt c (0,0,v) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (affine_path_rate _ _))
  have h := (vEnergy_deriv d (c 0)).comp_hasDerivAt 0 hc
  rw [he] at h
  exact h.unique (spin_work d w v)

def generator (d : Model ι) (s : World n ι) : Dir n ι :=
  ((s.2.1, forceU d s.1), (-s.2.2, magnetic s.1.2.1 - currentR d s.1),
    fun i => (-Complex.I) • spinH d s.1 i)

theorem realized (d : Model ι) (s : World n ι) :
    embedDir s (generator d s) = speed d s := rfl

theorem directional_vEnergy (d : Model ι) (s : World n ι) (V : Dir n ι) :
    fderiv ℝ (vEnergy d) s.1 (embedDir s V).1 =
      - metric (forceU d s.1) V.1.1 - linkPair V.2.1.1 (currentR d s.1) +
        d.weight * ∑ i, spinArea ((-Complex.I) • spinH d s.1 i) (V.2.2 i) := by
  have he : (embedDir s V).1 = push s.1 V.1.1 + (0,V.2.1.1,0) + (0,0,V.2.2) := by
    simp [embedDir,push_apply,Prod.mk_add_mk]
  rw [he,map_add,map_add,forceU_pair,abelian_partial,spin_partial,neg_neg,sub_eq_add_neg]

/-- Every variable is varied independently. In particular the real electric
current and the nonabelian force are derivatives of the same matter term. -/
theorem directional_energy (d : Model ι) {z : ℝ → World n ι} {t : ℝ} {Y : Dir n ι}
    (hd : HasDerivAt z (embedDir (z t) Y) t) :
    HasDerivAt (fun u => energy d (z u)) (form d (z t) (generator d (z t)) Y) t := by
  obtain ⟨hw,hm⟩ := (derivative_prod_iff _ _ _).mp hd
  obtain ⟨hp,he⟩ := (derivative_prod_iff _ _ _).mp hm
  have ha := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp hw).2).1
  have hr := emEnergy_differential (A := fun u => (z u).1.2.1) (E := fun u => (z u).2.2)
    (dA := Y.2.1.1) (dE := Y.2.1.2) (t := t)
    (fun a x => hasDerivAt_pi.mp (hasDerivAt_pi.mp ha a) x)
    (fun a x => hasDerivAt_pi.mp (hasDerivAt_pi.mp he a) x)
  have hv := (vEnergy_deriv d (z t).1).comp_hasDerivAt t hw
  refine (((kinetic_rate hp).add hv).add hr).congr_deriv ?_
  change metric Y.1.2 (z t).2.1 + fderiv ℝ (vEnergy d) (z t).1 (embedDir (z t) Y).1 +
    (linkPair (z t).2.2 Y.2.1.2 + linkPair Y.2.1.1 (magnetic (z t).1.2.1)) = _
  have sub (A B C : LinkArray n) : linkPair A (B-C) = linkPair A B - linkPair A C := by
    simp only [linkPair,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have neg (A B : LinkArray n) : linkPair A (-B) = -linkPair A B := by
    simp only [linkPair,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  rw [directional_vEnergy,form,generator,metric_comm Y.1.2,pair_swap (z t).2.2]
  simp only [frameBracket_kinetic,sub,neg]
  ring

theorem scaled_energy (d : Model ι) {z : ℝ → World n ι} {t η : ℝ}
    (hd : HasDerivAt z (η • speed d (z t)) t) :
    HasDerivAt (fun u => energy d (z u)) 0 t := by
  rw [← realized,← embedDir_smul] at hd
  exact (directional_energy d hd).congr_deriv (self_work_zero _ _ _ _)

theorem energy_constant (d : Model ι) {z : ℝ → World n ι} (hz : Motion d z) (u v : ℝ) :
    energy d (z u) = energy d (z v) :=
  fixed_on_line (f := fun t => energy d (z t))
    (fun t => scaled_energy d (z := z) (η := 1) (by rw [one_smul]; exact hz t)) u v

/-- An independent variational definition. Its body contains no reference
to the vector field or its equations of motion. -/
def Canonical (d : Model ι) (s : World n ι) (X : Dir n ι) : Prop :=
  ∀ (Y : Dir n ι) (z : ℝ → World n ι), z 0 = s → (∀ u, valid (z u)) →
    HasDerivAt z (embedDir s Y) 0 →
    HasDerivAt (fun u => energy d (z u)) (form d s X Y) 0

theorem canonical_iff (d : Model ι) {s : World n ι} (hs : valid s) (X : Dir n ι) :
    Canonical d s X ↔ X = generator d s := by
  constructor
  · intro h
    apply form_nondegenerate (s := s) (d := d)
    intro Y
    obtain ⟨z,hz,hu,hd⟩ := admissible_curve hs Y
    have hh := h Y z hz hu hd
    have hv : HasDerivAt z (embedDir (z 0) Y) 0 := by rw [hz]; exact hd
    have he := directional_energy d hv
    rw [hz] at he
    exact hh.unique he
  · rintro rfl Y z hz _ hd
    have hv : HasDerivAt z (embedDir (z 0) Y) 0 := by rw [hz]; exact hd
    have he := directional_energy d hv
    rw [hz] at he
    exact he

theorem unique_generator (d : Model ι) {s : World n ι} (hs : valid s) :
    ∃! X : Dir n ι, Canonical d s X :=
  ⟨generator d s, (canonical_iff d hs _).mpr rfl, fun X => (canonical_iff d hs X).mp⟩

def HamiltonPath (d : Model ι) (z : ℝ → World n ι) : Prop :=
  (∀ t, valid (z t)) ∧ ∀ t, ∃ X : Dir n ι, Canonical d (z t) X ∧
    HasDerivAt z (embedDir (z t) X) t

theorem canonical_path (d : Model ι) (z : ℝ → World n ι) :
    HamiltonPath d z ↔ (∀ t, valid (z t)) ∧ Motion d z := by
  refine and_congr_right fun hv => ?_
  constructor
  · intro h t
    obtain ⟨X,hX,hd⟩ := h t
    rw [(canonical_iff d (hv t) X).mp hX,realized] at hd
    exact hd
  · intro h t
    exact ⟨generator d (z t),(canonical_iff d (hv t) _).mpr rfl,h t⟩

end SeedCore.V5.Product
