import SeedCore.V5.Charge.ChargeCJoint
import SeedCore.V5.Charge.ChargeCWeighted

/-!
# Wnioski z testu wspólnego działania na Higgsa i fermiony

Dla torusa o co najmniej dwóch punktach odczytujemy pochodną
obu części, zakaz rozszczepienia linii oraz alternatywę z całkowitego
abelowego Gaussa dla jednego smaku i zerowej sumy wartości w próżni.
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
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ b, NeZero (n b)]
variable {d : Model ι} {R : JointAction n ι}

/-- Lokalna niezmienniczość energii względem czynnika addytywnego
przy nieruchomym U. Działania na pozostałe zmienne konfiguracyjne
w węźle dopiero szukamy. -/
structure JointGauge (d : Model ι) (R : JointAction n ι) : Prop where
  start : ∀ z X, R z 0 X = X
  energy : ∀ U : Links n, (∀ a z, IsSU2Mat (U a z)) → ∀ A χ W,
    jointEnergy d U (gaugeLinks χ A) (fun z => R z (χ z) (W z)) = jointEnergy d U A W

theorem JointGauge.test (h : JointGauge d R) : JointGaugeTest d R :=
  ⟨h.start,fun _ _ _ ht => h.energy _ ht.physical _ _⟩

theorem joint_full_iff {x y : Sites n} (hxy : x ≠ y) : JointGauge d R ↔ R = jointPhase d := by
  refine ⟨fun h => h.test.unique hxy,fun he => ?_⟩
  rw [he]
  exact ⟨joint_phase_start d,fun _ _ => joint_phase_energy d _⟩

theorem JointGaugeTest.higgs (h : JointGaugeTest d R) {x y : Sites n} (hxy : x ≠ y)
    (z : Sites n) (t : ℝ) (W : Fibre ι) :
    (R z t W).1 = W.1 ∧ HasDerivAt (fun u => (R z u W).1) 0 t := by
  rw [h.unique hxy]
  exact ⟨rfl,hasDerivAt_const t W.1⟩

theorem JointGaugeTest.matter (h : JointGaugeTest d R) {x y : Sites n} (hxy : x ≠ y)
    (z : Sites n) (W : Fibre ι) (i : ι) :
    HasDerivAt (fun t => (R z t W).2 i) (Complex.I • ((d.Q i : ℂ) • W.2 i)) 0 := by
  rw [h.unique hxy]
  exact (local_phase_test d (0 : Scalar n)).generator hxy z W.2 i

variable {c : Model Unit} {S : JointAction n Unit}

theorem JointGaugeTest.no_split (h : JointGaugeTest c S) {x y : Sites n} (hxy : x ≠ y)
    (Φ : Scalar n) {u : Sites n → SeedPair} (hu : ∀ z, normSq (u z) = 1) {q : ℝ}
    (he : ∀ (χ : Sites n → ℝ) (P D : DiracField n),
      (fun z => (S z (χ z) (Φ z,fun _ => localJoin u P D z)).2 ()) =
        localJoin u (gaugeSpinor (-q) χ P) (gaugeSpinor q χ D)) : q = 0 := by
  rw [h.unique hxy] at he
  exact local_gauge_no_split (local_phase_test c Φ) hxy hu he

theorem JointGaugeTest.total_iff (h : JointGaugeTest c S) {x y : Sites n} (hxy : x ≠ y)
    (Φ : Scalar n) {μ : Sites n → IsoSpinor → ℝ}
    (hm : ∀ z, RayMoment c.weight (fun t X => (S z t (Φ z,fun _ => X)).2 ()) (μ z))
    (hbg : (∑ z, μ z 0) = 0) (Ψ : DoubletField n) (E : LinkArray n) :
    (∑ z, (divergence E z - μ z (Ψ z))) = 0 ↔ c.Q () = 0 ∨ Ψ = 0 := by
  have hd (z : Sites n) (X : IsoSpinor) :
      HasDerivAt (fun t => (S z t (Φ z,fun _ => X)).2 ()) (Complex.I • ((c.Q () : ℂ) • X)) 0 :=
    h.matter hxy z (Φ z,fun _ => X) ()
  have hμ (z : Sites n) := (scalar_moment_iff (hd z)).mp (hm z) (Ψ z)
  have he : (∑ z, (divergence E z - μ z (Ψ z))) =
      c.weight * (∑ z, abelianGauss (chiral (c.Q ()) (c.Q ())) Ψ E z) := by
    rw [scalar_total,Finset.sum_sub_distrib,divergence_sum]
    simp only [hμ,Finset.sum_add_distrib,← Finset.mul_sum,hbg,add_zero,zero_sub,mul_neg]
  rw [he,mul_eq_zero,or_iff_right c.positive.ne',single_total_iff]

end SeedCore.V5.ChargeC
