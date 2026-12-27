import SeedCore.V5.Sector.JetCoordinates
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem magnetic_mem (q : ℝ) (i : Fin 3) (x : Sites n) :
    Rg (generated q) (fun s : RadialState n => magnetic s.2.1.1 i x) := by
  have hf (j : Fin 3) (y : Sites n) : Rg (generated q) (fun s : RadialState n =>
      SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux s.2.1.1 i j y) :=
    (((generated_A q i y).add (generated_A q j (after i y))).sub
      (generated_A q i (after j y))).sub (generated_A q j y)
  exact Rg.three (v := fun j (s : RadialState n) => diff j
    (SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux s.2.1.1 i j) x)
    fun j => (hf j x).sub (hf j (before j x))

theorem speed_electric (c : Couplings) (b : Mode) (q : ℝ) (i : Fin 3) (x : Sites n) :
    Rg (generated q) (fun s : RadialState n => (system c b q s).2.1.2 i x) := by
  have hd := (generated_phase (n := n) q false).current
    (P := fun s => s.1.2) (generated_spin q true) c.r i x
  have hp := (generated_phase (n := n) q true).current
    (P := fun s => s.1.1) (generated_spin q false) c.r i x
  exact (magnetic_mem q i x).sub ((scalar _ q).mul (hd.sub hp))

theorem speed_pi (c : Couplings) (b : Mode) (q : ℝ) (x : Sites n) :
    Rg (generated q) (fun s : RadialState n => (system c b q s).2.2.2 x) := by
  have hx := generated_phi q x
  have hh : Rg (generated q) (fun s : RadialState n => lap s.2.2.1 x) :=
    Rg.three (v := fun i (s : RadialState n) =>
      s.2.2.1 (after i x) - s.2.2.1 x + (s.2.2.1 (before i x) - s.2.2.1 x))
      fun i => ((generated_phi _ _).sub hx).add ((generated_phi _ _).sub hx)
  have hv := ((scalar _ (4*c.lam)).mul (hx.sq.sub (scalar _ (c.v^2)))).mul hx
  have hy := (scalar _ c.gY).mul (((generated_spin q false x).mean b).sub
    ((generated_spin q true x).mean b))
  exact (hh.sub hv).sub hy

theorem speed_matter (c : Couplings) (b : Mode) (q : ℝ) (d : Bool) (x : Sites n) :
    Dg (generated q) (fun s : RadialState n => select d (system c b q s).1 x) := by
  have hk := (generated_phase (n := n) q (!d)).dirac
    (P := fun s => select d s.1) (generated_spin q d) c.m c.r x
  have hy := ((generated_spin q d x).mass b).scale
    (((scalar _ (phaseSign d c.gY)).mul (generated_phi q x)).cast)
  have he := (hk.add hy).scale (constantC _ (-Complex.I))
  cases d <;> exact he

omit [∀ a, NeZero (n a)] in
theorem label_C1 (q : ℝ) (i : Label n) : ContDiff ℝ 1 (label q i) := by
  have hr : ContDiff ℝ 1 (Complex.re : ℂ → ℝ) := Complex.reCLM.contDiff
  have hi : ContDiff ℝ 1 (Complex.im : ℂ → ℝ) := Complex.imCLM.contDiff
  have hc : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hp (u : Bool) : ContDiff ℝ 1 (part u) := by
    cases u
    · exact hr
    · exact hi
  have hs {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (u : Bool) :
      ContDiff ℝ 1 (select (Y := Z) u) := by
    cases u
    · exact contDiff_fst
    · exact contDiff_snd
  cases i with
  | matter d x k j u =>
    simp only [label]
    fun_prop
  | maxwell e i x =>
    simp only [label]
    fun_prop
  | radius p x =>
    simp only [label]
    fun_prop
  | phase d i x u =>
    simp only [label,gridLink,fourierPhase]
    fun_prop

end SeedCore.V5.Polynomial
