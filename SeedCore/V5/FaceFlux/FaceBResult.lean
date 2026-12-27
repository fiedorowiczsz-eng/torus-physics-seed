import SeedCore.V5.FaceFlux.FaceBCorrection
import SeedCore.V5.FaceFlux.FaceBStationary
import SeedCore.V5.FaceFlux.FaceBCompatible
import SeedCore.V5.FaceFlux.FaceBLarge
import SeedCore.V5.FaceFlux.FaceBAxisLaw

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
Punkty wejścia dla architektury II. Pierwsze twierdzenie zawiera
jedyność względem samych równań, bez hipotez o prawach zachowania.
Drugie wyklucza zwykły lokalny moment i poprawki zależne wyłącznie
od konfiguracji magnetycznej dla badanych równań.
-/

open Filter
open scoped Topology

theorem unitary_left_norm {P : Mat2} (hp : IsUnitaryMat P) (A : Mat2) :
    ‖P * A‖ = ‖A‖ := by
  have he := trPair_norm (P * A)
  have ha := trPair_norm A
  rw [trPair] at ha
  rw [trPair,conjTranspose_mul,Matrix.mul_assoc,cancel_dagger hp,ha] at he
  nlinarith [norm_nonneg A,norm_nonneg (P * A)]

theorem unitary_right_norm {P : Mat2} (hp : IsUnitaryMat P) (A : Mat2) :
    ‖A * P‖ = ‖A‖ := by
  have he := trPair_norm (A * P)
  have ha := trPair_norm A
  rw [trPair_comm,trPair] at ha
  rw [trPair_comm,trPair,conjTranspose_mul,Matrix.mul_assoc,cancel_unitary hp,ha] at he
  nlinarith [norm_nonneg A,norm_nonneg (A * P)]

/-- W normie Frobeniusa miara defektu jednej ściany jest dokładnie
normą komutatora, niezależnie od trywializacji. -/
theorem defect_norm (s : Side) {P : Mat2} (hp : IsUnitaryMat P) (B : Color) :
    ‖(defect s P B).val‖ = ‖B.val * P - P * B.val‖ := by
  cases s with
  | right =>
    rw [← unitary_left_norm hp (defect .right P B).val,(defect_commutator hp B).1,norm_sub_rev]
  | left =>
    rw [← unitary_right_norm hp (defect .left P B).val,(defect_commutator hp B).2,norm_sub_rev]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem Solves.single_face_norm {s : Side} {c : Couplings} {z : ℝ → Extended n}
    (hd : Solves s c z) (hu : Physical (z 0).1) (t : ℝ) (x : Sites n) (a : Fin 3)
    (h : ∀ b, b ≠ a → (z t).2 b x = 0) :
    ‖deriv (fun u => gauss (z u).1 x) t‖ =
      ‖((z t).2 a x).val * plaquette (z t).1.1.1 a (a+1) x -
        plaquette (z t).1.1.1 a (a+1) x * ((z t).2 a x).val‖ := by
  rw [hd.gauss_deriv hu,source_single s _ _ x a h]
  exact defect_norm s (plaquette_unitary (hd.physical hu t).unitary _ _ _) _

theorem full_system (s : Side) (c : Couplings) (z₀ : Extended n) (hu : Physical z₀.1) :
    ∃ z : ℝ → Extended n, z 0 = z₀ ∧ Equations s c z ∧
      (∀ y : ℝ → Extended n, y 0 = z₀ → Equations s c y → y = z) ∧
      (∀ t, Physical (z t).1) ∧
      (∀ t, total c (z t) = total c z₀) ∧
      (∀ t, number (z t).1.1.2.2 = number z₀.1.1.2.2) ∧
      (∀ g : Gauge n, Equations s c (fun t => transform g (z t))) ∧
      (∀ t x, HasDerivAt (fun v => gauss (z v).1 x) (source s (z t).1.1.1 (z t).2 x).val t) ∧
      ((∀ t x, gauss (z t).1 x = gauss z₀.1 x) ↔
        ∀ t x, source s (z t).1.1.1 (z t).2 x = 0) := by
  obtain ⟨z,⟨h0,hd⟩,huniq⟩ := global_Cauchy s c z₀ hu
  have hp : Physical (z 0).1 := by rw [h0]; exact hu
  refine ⟨z,h0,(equations_iff s c z).mpr hd,?_,hd.physical hp,?_,?_,?_,hd.gauss_rate hp,?_⟩
  · intro y hy he
    exact huniq y ⟨hy,(equations_iff s c y).mp he⟩
  · intro t
    exact (hd.conservation t 0).1.trans (congrArg (total c) h0)
  · intro t
    exact (hd.conservation t 0).2.trans (congrArg (fun w : Extended n => number w.1.1.2.2) h0)
  · intro g
    exact (equations_iff _ _ _).mpr (hd.gauge_transform g)
  · rw [← h0]
    exact hd.gauss_constant_iff hp

theorem obstruction (s : Side) (c : Couplings) (x : Sites n) :
    ∃ z : ℝ → Extended n, z 0 = datum x ∧ Equations s c z ∧ GaussLaw (z 0).1 ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ), gauss (z t).1 x ≠ 0) ∧
      (¬ ∃ op : (Extended n → ℝ) → (Extended n → ℝ) → ℝ,
        (∀ K : Scalar n, op (moment K) (total c) = -op (total c) (moment K)) ∧
        (∀ K : Scalar n, HasDerivAt (fun v => moment K (z v)) (op (moment K) (total c)) 0) ∧
        (∀ K : Scalar n, ∃ g : ℝ → Gauge n, HasDerivAt
          (fun v => total c (transform (g v) (z 0))) (op (total c) (moment K)) 0)) ∧
      (∀ R : Links n × Faces n → Mat2, DifferentiableAt ℝ R ((z 0).1.1.1,(z 0).2) →
        ¬ ∀ v, gauss (z v).1 x + R ((z v).1.1.1,(z v).2) =
          gauss (z 0).1 x + R ((z 0).1.1.1,(z 0).2)) := by
  obtain ⟨z,hz,hd,_,hG,hp,_,_,_,hne⟩ := global_counterexample s c x
  have hn : source s (z 0).1.1.1 (z 0).2 x ≠ 0 := by
    rw [hz,datum_source]
    exact badLoop_nonzero s
  have hE : (z 0).1.2.1 = 0 := by rw [hz]; rfl
  exact ⟨z,hz,(equations_iff s c z).mpr hd,hG,hne,no_gauss_generator hd (hp 0) 0 x hn,
    fun _ hR => no_configuration_repair hd (hp 0) hE x hn hR⟩

end SeedCore.V5.FaceB
