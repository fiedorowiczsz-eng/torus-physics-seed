import SeedCore.V5.YangMills.B1Perturbation

/-! Magnetic work cancels without any gauge assumption on the increment. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1Change

variable {n : Fin 3 → ℕ}

open B1Restrict.Regular (C11 smooth_pair_lip compose_clm_smooth)
open Set Metric
variable [∀ a, NeZero (n a)] {P : Links n → ℝ}

variable {c : Couplings} {z : ℝ → Phase n} {t η : ℝ}

theorem scaled_parts (h : HasDerivAt z (η • vector c P (z t)) t) :
    HasDerivAt (fun s => (z s).1) (η • fieldsSpeed c (z t).1 (z t).2) t ∧
    HasDerivAt (fun s => (z s).2) (η • (force c (z t).1 + delta P (z t).1)) t :=
  (derivative_prod_iff _ _ _).mp h

theorem scaled_link (h : HasDerivAt z (η • vector c P (z t)) t) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun s => (z s).1.1 a x)
      (linkSpeed ((z t).1.1 a x) (η • (z t).2.1 a x)) t := by
  rw [linkSpeed_smul]
  have hu := ((derivative_prod_iff _ _ _).mp (scaled_parts h).1).1
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hu a) x

theorem scaled_higgs (h : HasDerivAt z (η • vector c P (z t)) t) :
    HasDerivAt (fun s => (z s).1.2.1) (η • (z t).2.2) t :=
  ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp (scaled_parts h).1).2).1

theorem scaled_spin (h : HasDerivAt z (η • vector c P (z t)) t) :
    HasDerivAt (fun s => (z s).1.2.2) (η • (-Complex.I) • dirac c (z t).1) t :=
  ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp (scaled_parts h).1).2).2

theorem scaled_energy (hP : C11 P) (h : HasDerivAt z (η • vector c P (z t)) t) :
    HasDerivAt (fun s => energy c P (z s)) 0 t := by
  obtain ⟨hw,hp⟩ := scaled_parts h
  have hd := (potential_deriv c (z t).1).comp_hasDerivAt t hw
  have ht := (hP.derivative (z t).1.1).comp_hasDerivAt t
    ((derivative_prod_iff _ _ _).mp hw).1
  refine (((kinetic_rate hp).add hd).add ht).congr_deriv ?_
  have he : (η • fieldsSpeed c (z t).1 (z t).2).1 = η • vel (z t).1 (z t).2 := rfl
  rw [he,map_smul,map_smul,map_smul,_root_.smul_apply,map_add,_root_.add_apply,delta_pair,
    ← smul_add,← smul_add]
  have hw' := fields_work c (z t).1 (z t).2
  have cancel (x y v : ℝ) (hh : x + v = 0) : η • (x + -y + v + y) = 0 := by
    rw [show x + -y + v + y = x + v by ring,hh,smul_zero]
  exact cancel _ (fderiv ℝ P (z t).1.1 (vel (z t).1 (z t).2)) _ hw'

theorem scaled_number (h : HasDerivAt z (η • vector c P (z t)) t) :
    HasDerivAt (fun s => number (z s).1.2.2) 0 t :=
  fermion_number_rate c (z t).1.1 (z t).1.2.1 (scaled_spin h)

theorem scaled_physical {T : ℝ} {μ : ℝ → ℝ} (hT : 0 ≤ T) (h0 : Physical (z 0))
    (hd : ∀ s ∈ Icc (-T) T, HasDerivAt z (μ s • vector c P (z s)) s)
    (ht : t ∈ Icc (-T) T) : Physical (z t) := by
  have hm : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT,hT⟩
  intro a x
  have hg := fixed_on_interval (f := fun s => ((z s).1.1 a x)ᴴ * (z s).1.1 a x)
    (fun s hs => gram_rate (scaled_link (hd s hs) a x)) ht hm
  have he := fixed_on_interval (f := fun s => ((z s).1.1 a x).det)
    (fun s hs => det_rate (scaled_link (hd s hs) a x)) ht hm
  have hu := hg.trans (h0 a x).1
  exact ⟨hu,mul_eq_one_comm.mp hu,he.trans (h0 a x).2.2⟩

theorem Solves.conservation (h : Solves c P z) (hP : C11 P) (u v : ℝ) :
    energy c P (z u) = energy c P (z v) ∧ number (z u).1.2.2 = number (z v).1.2.2 := by
  have hs (t) : HasDerivAt z ((1:ℝ) • vector c P (z t)) t := by rw [one_smul]; exact h t
  exact ⟨fixed_on_line (f := fun t => energy c P (z t)) (fun t => scaled_energy hP (hs t)) u v,
    fixed_on_line (f := fun t => number (z t).1.2.2) (fun t => scaled_number (hs t)) u v⟩

theorem Solves.physical (h : Solves c P z) (h0 : Physical (z 0)) (u : ℝ) :
    Physical (z u) :=
  scaled_physical (μ := fun _ => 1) (c := c) (P := P) (abs_nonneg u) h0
    (fun s _ => by rw [one_smul]; exact h s) (abs_le.mp le_rfl)

end SeedCore.V5.B1Change
