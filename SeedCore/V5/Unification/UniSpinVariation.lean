import SeedCore.V5.Unification.UniOperator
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Self-adjointness, with no restriction on the magnitude of the real links,
gives the real differential for either Yukawa term. -/
theorem fixed_spin_rate (b : Mode) (m r y : ℝ) (U : Links n) (Φ : Scalar n)
    {X : ℝ → DoubletField n} {v : DoubletField n} {t : ℝ} (hd : HasDerivAt X v t) :
    HasDerivAt (fun s => ∑ x, (jrInner (X s x) (op b m r y U Φ (X s) x)).re)
      (2 * ∑ x, (jrInner (v x) (op b m r y U Φ (X t) x)).re) t := by
  let L := op b m r y U Φ
  have hv (x : Sites n) : IsoDeriv (fun s => X s x) (v x) t :=
    iso_deriv_iff.mpr (hasDerivAt_pi.mp hd x)
  have hs : HasDerivAt (fun s => ∑ x, jrInner (X s x) (L (X s) x))
      (∑ x, (jrInner (v x) (L (X t) x) + jrInner (X t x) (L v x))) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      (hv x).inner (op_fixed_velocity b m r y U Φ hd x)
  have hh : (∑ x, jrInner (X t x) (L v x)) = ∑ x, jrInner (L (X t) x) (v x) :=
    op_hermitian b m r y U Φ (X t) v
  have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hs
  rw [Finset.sum_add_distrib, hh] at he
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.add_re, Complex.re_sum] at he
  refine he.congr_deriv ?_
  rw [two_mul]
  refine congrArg₂ (fun p q : ℝ => p+q) rfl (Finset.sum_congr rfl fun x _ => ?_)
  rw [← jrInner_conj, Complex.star_def, Complex.conj_re]

theorem fixed_particle_rate (b : Mode) (m r y : ℝ) (U : Links n) (Φ : Scalar n)
    {ψ : ℝ → DoubletField n} {η t : ℝ}
    (hd : HasDerivAt ψ (η • (-Complex.I) • op b m r y U Φ (ψ t)) t) :
    HasDerivAt (fun s => number (ψ s)) 0 t := by
  let H := op b m r y U Φ (ψ t)
  let v := η • (-Complex.I) • H
  have hh : (∑ x, jrInner (ψ t x) (H x)) = ∑ x, jrInner (H x) (ψ t x) :=
    op_hermitian b m r y U Φ (ψ t) (ψ t)
  have hv (x : Sites n) : IsoDeriv (fun s => ψ s x) (v x) t :=
    iso_deriv_iff.mpr (hasDerivAt_pi.mp hd x)
  have he : HasDerivAt (fun s => ∑ x, jrInner (ψ s x) (ψ s x))
      (∑ x, (jrInner (v x) (ψ t x) + jrInner (ψ t x) (v x))) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ => (hv x).inner (hv x)
  have hr (x : Sites n) : jrInner (ψ t x) (v x) =
      (η : ℂ) * (-Complex.I * jrInner (ψ t x) (H x)) := by
    simp only [v, Pi.smul_apply, ← Complex.coe_smul η, jrInner_smul]
  have hl (x : Sites n) : jrInner (v x) (ψ t x) =
      (η : ℂ) * (Complex.I * jrInner (H x) (ψ t x)) := by
    rw [← jrInner_conj, hr, star_mul', star_mul', jrInner_conj]
    simp
  have hz : (∑ x, (jrInner (v x) (ψ t x) + jrInner (ψ t x) (v x))) = 0 := by
    simp only [hl, hr, Finset.sum_add_distrib, ← Finset.mul_sum, hh]
    ring
  rw [hz] at he
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.re_sum, jrInner_self,
    Complex.ofReal_re, Complex.zero_re, number] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t he

variable {ι : Type} [Fintype ι]

theorem number_rate (d : Model ι) {z : ℝ → World n ι} {t η : ℝ}
    (hd : HasDerivAt z (η • speed d (z t)) t) (i : ι) :
    HasDerivAt (fun u => number ((z u).1.2.2 i)) 0 t := by
  have hw := ((derivative_prod_iff _ _ _).mp hd).1
  have hx := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp hw).2).2
  exact fixed_particle_rate d.mode d.c.m d.c.r (d.y i) (linksAt d (z t).1 i)
    (z t).1.1.2 (ψ := fun s => (z s).1.2.2 i) (η := η) (hasDerivAt_pi.mp hx i)

theorem each_number (d : Model ι) {z : ℝ → World n ι} (hz : Motion d z) (u v : ℝ) (i : ι) :
    number ((z u).1.2.2 i) = number ((z v).1.2.2 i) :=
  fixed_on_line (f := fun t => number ((z t).1.2.2 i))
    (fun t => number_rate d (z := z) (η := 1) (by rw [one_smul]; exact hz t) i) u v

theorem all_numbers (d : Model ι) {z : ℝ → World n ι} (hz : Motion d z) (u v : ℝ) :
    particles d (z u) = particles d (z v) := by
  simp only [particles,each_number d hz u v]

theorem spin_work (d : Model ι) (w : Config n ι) (v : ι → DoubletField n) :
    HasDerivAt (fun s : ℝ => vEnergy d (w.1,w.2.1,w.2.2 + s • v))
      (d.weight * ∑ i, spinArea ((-Complex.I) • spinH d w i) (v i)) 0 := by
  let X (s : ℝ) := w.2.2 + s • v
  have hX : HasDerivAt X v 0 := by
    refine (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add w.2.2).congr_deriv ?_
    exact one_smul ℝ _
  have hx (i : ι) : HasDerivAt (fun s : ℝ => matterTerm d (w.1,w.2.1,X s) i)
      (spinArea ((-Complex.I) • spinH d w i) (v i)) 0 := by
    have hr := fixed_spin_rate d.mode d.c.m d.c.r (d.y i) (linksAt d w i) w.1.2
      (X := fun s => X s i) (hasDerivAt_pi.mp hX i)
    refine hr.congr_deriv ?_
    rw [show X 0 = w.2.2 by simp [X],spinArea_apply]
    refine congrArg (fun r : ℝ => 2*r) (Finset.sum_congr rfl fun x _ => ?_)
    rw [← jrInner_conj (v i x) _,Pi.smul_apply,jrInner_smul,Complex.star_def,Complex.conj_im]
    change (jrInner _ (spinH d w i x)).re = _
    simp
  exact ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hx i).const_mul d.weight).const_add
    (bosonic d.c (bare w))

end SeedCore.V5.Product
