import SeedCore.V5.Sector.JetSystem
import SeedCore.V5.Sector.UniLocked
import SeedCore.V5.Sector.JetFiniteData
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

namespace SeedCore.V5.Polynomial

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies

open SeedCore.V5.JetFinite

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem select_rate {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {v : Y × Y}
    {f : ℝ → Y × Y} {t : ℝ} (h : HasDerivAt f v t) (u : Bool) :
    HasDerivAt (fun y => select u (f y)) (select u v) t := by
  cases u
  · exact ((derivative_prod_iff _ _ _).mp h).1
  · exact ((derivative_prod_iff _ _ _).mp h).2

theorem part_rate {v : ℂ} {f : ℝ → ℂ} {t : ℝ} (h : HasDerivAt f v t) (u : Bool) :
    HasDerivAt (fun y => part u (f y)) (part u v) t := by
  cases u
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

theorem circle_rate {v : ℝ} {f : ℝ → ℝ} {t : ℝ} (h : HasDerivAt f v t) (u : ℝ) :
    HasDerivAt (fun y => fourierPhase (u*f y))
      (fourierPhase (u*f t) * (↑(u*v) * Complex.I)) t := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h.const_mul u)
  exact (hc.mul_const Complex.I).cexp

def timeLabel (c : Couplings) (b : Mode) (q : ℝ) : Label n → RadialState n → ℝ
  | .matter d x k j u => fun s =>
    part u (select j (select k (select d (system c b q s).1 x)))
  | .maxwell e i x => fun s => select e (system c b q s).2.1 i x
  | .radius p x => fun s => select p (system c b q s).2.2 x
  | .phase d i x u => fun s => part u
    (gridLink (phaseSign d q) s.2.1.1 i x * (↑(phaseSign d q * -s.2.1.2 i x) * Complex.I))

theorem timeLabel_mem (c : Couplings) (b : Mode) (q : ℝ) (i : Label n) :
    Rg (generated q) (timeLabel c b q i) := by
  cases i with
  | matter d x k j u => exact has_spin (speed_matter c b q d x) k j u
  | maxwell e i x =>
    cases e
    · exact (generated_E q i x).neg
    · exact speed_electric c b q i x
  | radius p x =>
    cases p
    · exact generated_pi q x
    · exact speed_pi c b q x
  | phase d i x u =>
    exact has_part ((generated_phase q d i x).mul
      (((scalar _ (phaseSign d q)).mul (generated_E q i x).neg).cast.mul
        (constantC _ Complex.I))) u

theorem timeLabel_rate (c : Couplings) (b : Mode) (q : ℝ)
    {z : ℝ → RadialState n} {t : ℝ} (h : HasDerivAt z (system c b q (z t)) t) (i : Label n) :
    HasDerivAt (fun y => label q i (z y)) (timeLabel c b q i (z t)) t := by
  obtain ⟨hψ,hw⟩ := (derivative_prod_iff _ _ _).mp h
  obtain ⟨he,hφ⟩ := (derivative_prod_iff _ _ _).mp hw
  cases i with
  | matter d x k j u =>
    exact part_rate (select_rate (select_rate (hasDerivAt_pi.mp (select_rate hψ d) x) k) j) u
  | maxwell e i x =>
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (select_rate he e) i) x
  | radius p x => exact hasDerivAt_pi.mp (select_rate hφ p) x
  | phase d i x u =>
    exact part_rate (circle_rate (hasDerivAt_pi.mp
      (hasDerivAt_pi.mp ((derivative_prod_iff _ _ _).mp he).1 i) x) (phaseSign d q)) u

theorem along_label (c : Couplings) (b : Mode) (q : ℝ) (i : Label n) :
    along (system c b q) (label q i) = timeLabel c b q i := by
  funext s
  obtain ⟨r,⟨hs,hr⟩,_⟩ := radial_global c b q s 0
  have hd := ((label_C1 q i).differentiable one_ne_zero (r 0)).hasFDerivAt.comp_hasDerivAt
    0 (hr 0)
  have he := hd.unique (timeLabel_rate c b q (hr 0) i)
  rw [hs] at he
  exact he

end SeedCore.V5.Polynomial
