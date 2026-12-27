import SeedCore.V5.YangMills.B1YMDynamics
import SeedCore.V5.YangMills.B1YMPicard

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Energia, liczba fermionowa i pozostawanie na SU(2) także dla równań
pomnożonych przez tę samą funkcję skalarną. Nie wymaga się, by ta funkcja
była dodatnia ani stała. -/

open Set

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem spin_variation (c : Couplings) (w : Fields n) (v : DoubletField n) :
    fderiv ℝ (potential c) w (spinDir v) =
      2 * ∑ x, (jrInner (v x) (dirac c w x)).re := by
  let ψ : ℝ → DoubletField n := fun t => w.2.2 + t • v
  have hψ : HasDerivAt ψ v 0 := by
    refine (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add w.2.2).congr_deriv ?_
    exact one_smul ℝ _
  have h0 : (w.1,w.2.1,ψ 0) = w := by simp [ψ]
  have hw : HasDerivAt (fun t => (w.1,w.2.1,ψ t)) (spinDir v) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk hψ)
  have he := (potential_deriv c (w.1,w.2.1,ψ 0)).comp_hasDerivAt 0 hw
  have hd := (matter_frozen_rate c w.1 w.2.1 hψ).const_add (bosonic c w)
  have hh := he.unique hd
  rw [h0] at hh
  exact hh

theorem frozen_spin_zero (c : Couplings) (w : Fields n) :
    fderiv ℝ (potential c) w (spinDir ((-Complex.I) • dirac c w)) = 0 := by
  rw [spin_variation]
  have h (x : Sites n) : (jrInner (((-Complex.I) • dirac c w) x) (dirac c w x)).re = 0 := by
    rw [← jrInner_conj, Pi.smul_apply, jrInner_smul, jrInner_self]
    simp
  simp only [h, Finset.sum_const_zero, mul_zero]

theorem fields_work (c : Couplings) (w : Fields n) (p : Mom n) :
    metric (force c w) p + fderiv ℝ (potential c) w (fieldsSpeed c w p) = 0 := by
  rw [force_pair, fieldsSpeed_split, map_add, frozen_spin_zero, add_zero, neg_add_cancel]

theorem fermion_number_rate (c : Couplings) (U : Links n) (Φ : Scalar n)
    {ψ : ℝ → DoubletField n} {η t : ℝ}
    (hd : HasDerivAt ψ (η • (-Complex.I) • dirac c (U,Φ,ψ t)) t) :
    HasDerivAt (fun s => number (ψ s)) 0 t := by
  let H := dirac c (U,Φ,ψ t)
  let v := η • (-Complex.I) • H
  have hh : (∑ x, jrInner (ψ t x) (H x)) = ∑ x, jrInner (H x) (ψ t x) :=
    jrDiracH_hermitian c.m c.r c.gY U (asMatrices Φ) (fun x => herm (Φ x)) (ψ t) (ψ t)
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

variable {c : Couplings} {z : ℝ → Phase n} {t η : ℝ}

theorem scaled_parts (h : HasDerivAt z (η • rhs c (z t)) t) :
    HasDerivAt (fun s => (z s).1) (η • fieldsSpeed c (z t).1 (z t).2) t ∧
    HasDerivAt (fun s => (z s).2) (η • force c (z t).1) t :=
  (derivative_prod_iff _ _ _).mp h

theorem scaled_link (h : HasDerivAt z (η • rhs c (z t)) t) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun s => (z s).1.1 a x)
      (linkSpeed ((z t).1.1 a x) (η • (z t).2.1 a x)) t := by
  rw [linkSpeed_smul]
  have hu := ((derivative_prod_iff _ _ _).mp (scaled_parts h).1).1
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hu a) x

theorem scaled_higgs (h : HasDerivAt z (η • rhs c (z t)) t) :
    HasDerivAt (fun s => (z s).1.2.1) (η • (z t).2.2) t :=
  ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp (scaled_parts h).1).2).1

theorem scaled_spin (h : HasDerivAt z (η • rhs c (z t)) t) :
    HasDerivAt (fun s => (z s).1.2.2) (η • (-Complex.I) • dirac c (z t).1) t :=
  ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp (scaled_parts h).1).2).2

theorem scaled_energy (h : HasDerivAt z (η • rhs c (z t)) t) :
    HasDerivAt (fun s => hamiltonian c (z s)) 0 t := by
  obtain ⟨hw,hp⟩ := scaled_parts h
  have hd := (potential_deriv c (z t).1).comp_hasDerivAt t hw
  refine ((kinetic_rate hp).add hd).congr_deriv ?_
  rw [map_smul, map_smul, _root_.smul_apply, ← smul_add, fields_work, smul_zero]

theorem scaled_number (h : HasDerivAt z (η • rhs c (z t)) t) :
    HasDerivAt (fun s => number (z s).1.2.2) 0 t :=
  fermion_number_rate c (z t).1.1 (z t).1.2.1 (scaled_spin h)

theorem scaled_physical {T : ℝ} {μ : ℝ → ℝ} (hT : 0 ≤ T) (h0 : Physical (z 0))
    (hd : ∀ s ∈ Icc (-T) T, HasDerivAt z (μ s • rhs c (z s)) s)
    (ht : t ∈ Icc (-T) T) : Physical (z t) := by
  have hm : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT,hT⟩
  intro a x
  have hg := fixed_on_interval (f := fun s => ((z s).1.1 a x)ᴴ * (z s).1.1 a x)
    (fun s hs => gram_rate (scaled_link (hd s hs) a x)) ht hm
  have he := fixed_on_interval (f := fun s => ((z s).1.1 a x).det)
    (fun s hs => det_rate (scaled_link (hd s hs) a x)) ht hm
  have hu := hg.trans (h0 a x).1
  exact ⟨hu,mul_eq_one_comm.mp hu,he.trans (h0 a x).2.2⟩

theorem Evolves.energy (h : Evolves c z) (u v : ℝ) :
    hamiltonian c (z u) = hamiltonian c (z v) :=
  fixed_on_line (f := fun t => hamiltonian c (z t))
    (fun t => scaled_energy (η := 1) (by rw [one_smul]; exact h t)) u v

theorem Evolves.number (h : Evolves c z) (u v : ℝ) :
    number (z u).1.2.2 = number (z v).1.2.2 :=
  fixed_on_line (f := fun t => SeedCore.V5.B1YM.number (z t).1.2.2)
    (fun t => scaled_number (c := c) (z := z) (η := 1) (by rw [one_smul]; exact h t)) u v

theorem Evolves.physical (h : Evolves c z) (h0 : Physical (z 0)) (u : ℝ) :
    Physical (z u) :=
  scaled_physical (μ := fun _ => 1) (c := c) (abs_nonneg u) h0
    (fun s _ => by rw [one_smul]; exact h s) (abs_le.mp le_rfl)

end SeedCore.V5.B1YM
