import SeedCore.V5.FaceFlux.FaceBModel

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.FaceB

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Równości mocy dla każdego stanu oraz ich użycie na trajektoriach.
Wspólny czynnik η pozwala też oszacować dowolne rozwiązania na odcinku
z obcięciem prędkości, potrzebne w argumencie przedłużenia.
-/

open SeedCore.V5
open Set

variable {n : Fin 3 → ℕ}

theorem faceEnergy_rate {B : ℝ → Faces n} {V : Faces n} {t : ℝ} (hd : HasDerivAt B V t) :
    HasDerivAt (fun u => faceEnergy (B u)) (pairing V (B t)) t := by
  have hp : HasDerivAt (fun u => (B u,(0 : Scalar n))) (V,0) t :=
    (derivative_prod_iff _ _ _).mpr ⟨hd,hasDerivAt_const _ _⟩
  exact (kinetic_rate hp).congr_deriv (metric_pairing V (B t,0))

theorem pairing_smul (η : ℝ) (B E : Electric n) :
    pairing (η • B) E = η • pairing B E := by
  simp only [pairing,Pi.smul_apply,Submodule.coe_smul,trPair_smul_left,← Finset.mul_sum,
    smul_eq_mul]

theorem pairing_neg (B E : Electric n) : pairing (-B) E = -pairing B E := by
  simp only [pairing,Pi.neg_apply,Submodule.coe_neg,trPair,Matrix.neg_mul,trace_neg,
    Complex.neg_re,neg_div,Finset.sum_neg_distrib]

variable [∀ a, NeZero (n a)]

theorem exchange (s : Side) (U : Links n) (B : Faces n) (p : Mom n) :
    metric (curlAdj s U B,0) p + pairing (-curl s U p.1) B = 0 := by
  rw [metric_pairing,adjoint_pair,pairing_neg,pairing_comm B,add_neg_cancel]

theorem work (s : Side) (c : Couplings) (w : Fields n) (p : Mom n) (B : Faces n) :
    metric (acceleration s c w B) p + fderiv ℝ (potential c) w (fieldsSpeed c w p) +
    fderiv ℝ removeWilson w.1 (B1Change.vel w p) + pairing (-curl s w.1 p.1) B = 0 := by
  have cancel (x d m y e b : ℝ) (h₁ : x + y = 0) (h₂ : m + b = 0) (h₃ : d = -e) :
      x + d + m + y + e + b = 0 := by linarith
  rw [acceleration,map_add,map_add,_root_.add_apply,_root_.add_apply]
  exact cancel _ _ _ _ _ _ (fields_work c w p) (exchange s w.1 B p)
    (B1Change.delta_pair removeWilson w p)

variable {s : Side} {c : Couplings} {z : ℝ → Extended n} {t η : ℝ}

theorem scaled_parts (h : HasDerivAt z (η • drive s c (z t)) t) :
    HasDerivAt (fun u => (z u).1.1) (η • fieldsSpeed c (z t).1.1 (z t).1.2) t ∧
    HasDerivAt (fun u => (z u).1.2) (η • acceleration s c (z t).1.1 (z t).2) t ∧
    HasDerivAt (fun u => (z u).2) (η • -curl s (z t).1.1.1 (z t).1.2.1) t := by
  obtain ⟨hp,hb⟩ := (derivative_prod_iff _ _ _).mp h
  obtain ⟨hw,hm⟩ := (derivative_prod_iff _ _ _).mp hp
  exact ⟨hw,hm,hb⟩

theorem scaled_link (h : HasDerivAt z (η • drive s c (z t)) t) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun u => (z u).1.1.1 a x)
      (linkSpeed ((z t).1.1.1 a x) (η • (z t).1.2.1 a x)) t := by
  rw [linkSpeed_smul]
  have hu := ((derivative_prod_iff _ _ _).mp (scaled_parts h).1).1
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hu a) x

theorem scaled_higgs (h : HasDerivAt z (η • drive s c (z t)) t) :
    HasDerivAt (fun u => (z u).1.1.2.1) (η • (z t).1.2.2) t :=
  ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp (scaled_parts h).1).2).1

theorem scaled_energy (h : HasDerivAt z (η • drive s c (z t)) t) :
    HasDerivAt (fun u => total c (z u)) 0 t := by
  obtain ⟨hw,hp,hb⟩ := scaled_parts h
  have hd := (potential_deriv c (z t).1.1).comp_hasDerivAt t hw
  have ht := (removeWilson_c11.derivative (z t).1.1.1).comp_hasDerivAt t
    ((derivative_prod_iff _ _ _).mp hw).1
  refine ((((kinetic_rate hp).add hd).add ht).add (faceEnergy_rate hb)).congr_deriv ?_
  have he : (η • fieldsSpeed c (z t).1.1 (z t).1.2).1 = η • B1Change.vel (z t).1.1 (z t).1.2 := rfl
  rw [he,map_smul,map_smul,map_smul,_root_.smul_apply,pairing_smul,← smul_add,
    ← smul_add,← smul_add]
  exact (congrArg (fun r : ℝ => η • r) (work s c (z t).1.1 (z t).1.2 (z t).2)).trans
    (smul_zero η)

theorem scaled_number (h : HasDerivAt z (η • drive s c (z t)) t) :
    HasDerivAt (fun u => number (z u).1.1.2.2) 0 t :=
  fermion_number_rate c (z t).1.1.1 (z t).1.1.2.1
    (((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp (scaled_parts h).1).2).2)

theorem scaled_physical {T : ℝ} {μ : ℝ → ℝ} (hT : 0 ≤ T) (h0 : Physical (z 0).1)
    (hd : ∀ u ∈ Icc (-T) T, HasDerivAt z (μ u • drive s c (z u)) u)
    (ht : t ∈ Icc (-T) T) : Physical (z t).1 := by
  have hm : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT,hT⟩
  intro a x
  have hg := fixed_on_interval (f := fun u => ((z u).1.1.1 a x)ᴴ * (z u).1.1.1 a x)
    (fun u hu => gram_rate (scaled_link (hd u hu) a x)) ht hm
  have he := fixed_on_interval (f := fun u => ((z u).1.1.1 a x).det)
    (fun u hu => det_rate (scaled_link (hd u hu) a x)) ht hm
  have hu := hg.trans (h0 a x).1
  exact ⟨hu,mul_eq_one_comm.mp hu,he.trans (h0 a x).2.2⟩

theorem Solves.conservation (hd : Solves s c z) (u v : ℝ) :
    total c (z u) = total c (z v) ∧ number (z u).1.1.2.2 = number (z v).1.1.2.2 := by
  have hs (t) : HasDerivAt z ((1 : ℝ) • drive s c (z t)) t := by rw [one_smul]; exact hd t
  exact ⟨fixed_on_line (f := fun t => total c (z t)) (fun t => scaled_energy (hs t)) u v,
    fixed_on_line (f := fun t => number (z t).1.1.2.2) (fun t => scaled_number (hs t)) u v⟩

theorem Solves.physical (hd : Solves s c z) (h₀ : Physical (z 0).1) (u : ℝ) :
    Physical (z u).1 :=
  scaled_physical (μ := fun _ => 1) (s := s) (c := c) (abs_nonneg u) h₀
    (fun t _ => by rw [one_smul]; exact hd t) (abs_le.mp le_rfl)

end SeedCore.V5.FaceB
