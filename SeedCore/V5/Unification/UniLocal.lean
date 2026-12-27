import SeedCore.V5.Unification.UniData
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

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Seven equations, each quantified over all components. -/
def LocalSystem (d : Model ι) (z : ℝ → World n ι) : Prop :=
  ∀ t,
    (∀ a x, HasDerivAt (fun u => (z u).1.1.1 a x)
      (linkSpeed ((z t).1.1.1 a x) ((z t).2.1.1 a x)) t) ∧
    (∀ x, HasDerivAt (fun u => (z u).1.1.2 x) ((z t).2.1.2 x) t) ∧
    (∀ a x, HasDerivAt (fun u => (z u).1.2.1 a x) (-(z t).2.2 a x) t) ∧
    (∀ i x, HasDerivAt (fun u => (z u).1.2.2 i x) ((-Complex.I) • spinH d (z t).1 i x) t) ∧
    (∀ a x (K : Color), HasDerivAt (fun u => trPair ((z u).2.1.1 a x).val K.val)
      (colourRHS d (z t).1 a x K) t) ∧
    (∀ x (K : Color), HasDerivAt (fun u => trPair ((z u).2.1.2 x).val K.val)
      (phiRHS d (z t).1 x K) t) ∧
    (∀ a x, HasDerivAt (fun u => (z u).2.2 a x)
      (magnetic (z t).1.2.1 a x - currentR d (z t).1 a x) t)

def Calibrated (d : Model ι) (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : Prop :=
  (∀ (w : Config n ι) a x K, trPair ((forceU d w).1 a x).val K.val = colourRHS d w a x K) ∧
  (∀ (w : Config n ι) x K, trPair ((forceU d w).2 x).val K.val = phiRHS d w x K)

theorem local_iff {d : Model ι} (h : Calibrated d n) (z : ℝ → World n ι) :
    LocalSystem d z ↔ Motion d z := by
  unfold LocalSystem Motion
  simp only [← h.1, ← h.2, ← trPair_deriv_iff]
  constructor
  · intro l t
    obtain ⟨hu,hf,ha,hx,he,hp,hr⟩ := l t
    exact (((hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr (hu a)).prodMk
      (hasDerivAt_pi.mpr hf)).prodMk
      ((hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr (ha a)).prodMk
        (hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hx i)))).prodMk
      (((hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr (he a)).prodMk
        (hasDerivAt_pi.mpr hp)).prodMk (hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr (hr a)))
  · intro m t
    obtain ⟨hw,hm⟩ := (derivative_prod_iff _ _ _).mp (m t)
    obtain ⟨hy,hf⟩ := (derivative_prod_iff _ _ _).mp hw
    obtain ⟨hu,hp⟩ := (derivative_prod_iff _ _ _).mp hy
    obtain ⟨ha,hx⟩ := (derivative_prod_iff _ _ _).mp hf
    obtain ⟨he,hr⟩ := (derivative_prod_iff _ _ _).mp hm
    obtain ⟨hg,hk⟩ := (derivative_prod_iff _ _ _).mp he
    exact ⟨fun a => hasDerivAt_pi.mp (hasDerivAt_pi.mp hu a), hasDerivAt_pi.mp hp,
      fun a => hasDerivAt_pi.mp (hasDerivAt_pi.mp ha a),
      fun i => hasDerivAt_pi.mp (hasDerivAt_pi.mp hx i),
      fun a => hasDerivAt_pi.mp (hasDerivAt_pi.mp hg a), hasDerivAt_pi.mp hk,
      fun a => hasDerivAt_pi.mp (hasDerivAt_pi.mp hr a)⟩

end SeedCore.V5.Product
