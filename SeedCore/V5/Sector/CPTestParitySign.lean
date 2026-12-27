import SeedCore.V5.Sector.CPTestSymmetries
import SeedCore.V5.YangMills.B1RestrictSources

/-!
# Kiedy parzystość zachowuje pełne równania?

Wystarczający znak Higgsa z obliczenia energii jest również konieczny.
Wyznacza go równanie spinowe na jednym fizycznym stanie próbnym.
Nie zakładamy osiowości trajektorii ani szczególnej postaci jej siły.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open SeedCore.V5.B1Change (delta delta_pair vel Solves vector energy)
open SeedCore.V5.B1Restrict.Regular (C11)
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1General (motion total regular_cap regular_wilson regular_correction
  rescale correction conjugacy scale_total global_zero)
open SeedCore.V5.B1Bridge (units dilate)
open SeedCore.V5.B1Restrict (wilsonEnergy capEnergy faceSum)

open SeedCore.V5.B1Bridge (axisState axis_physical)
open SeedCore.V5.B1Restrict (pole_matrix)
open SeedCore.V5.B1General (spin_iff)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {W : Links n → ℝ} {q : ℝ} {c : Couplings}

theorem spin_rate {z : ℝ → Phase n} (h : motion c W q z) (t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => (z s).1.2.2 x) ((-Complex.I) • dirac c (z t).1 x) t := by
  obtain ⟨w,hw,he⟩ := h.spin t
  rw [(spin_iff W c (z t) w).mp he] at hw
  exact hasDerivAt_pi.mp hw x

namespace YMParity

variable {σ : ℝ}

theorem necessary_dirac (hq : q ≠ 0) (hW : C11 W) {hσ : σ*σ = 1}
    (h : Symmetry c W q (pull hσ).onData) (s : Data n) (x : Sites n) :
    dirac c (cfg σ s.val.1) x = beta (dirac c s.val.1 (paritySite x)) := by
  obtain ⟨z,h₀,hm⟩ := (global_zero hW hq c s.val s.property).exists
  have hp := ((conjugacy hq (regular_correction hW q)).mp hm).1
  let y : ℝ → Data n := fun t => ⟨z t,hp t⟩
  have hd := h.dynamics y hm
  have hh : HasDerivAt (fun t => beta ((z t).1.2.2 (paritySite x)))
      (beta ((-Complex.I) • dirac c (z 0).1 (paritySite x))) 0 :=
    (spinMap betaSpin_linear).hasFDerivAt.comp_hasDerivAt 0 (spin_rate hm 0 (paritySite x))
  rw [beta_smul] at hh
  have he : (-Complex.I) • dirac c (cfg σ (z 0).1) x =
      (-Complex.I) • beta (dirac c (z 0).1 (paritySite x)) :=
    (spin_rate hd 0 x).unique hh
  rw [h₀] at he
  exact smul_right_injective IsoSpinor (neg_ne_zero.mpr Complex.I_ne_zero) he

def probe : IsoSpinor := fun _ => ((1,0),0)

def source : IsoSpinor := isoActSpinor (fromSeed pole).val (onSpin axial (beta probe))

theorem source_ne : source ≠ 0 := by
  intro h
  have he := congrArg (fun X : IsoSpinor => (X 0).1.1) h
  simp [source,fromSeed,pole_matrix,diag₂,actSpinor_apply,onSpin,axial,beta,betaSpin,probe] at he

theorem necessary_sign (hq : q ≠ 0) (hW : C11 W) {hσ : σ*σ = 1}
    (h : Symmetry c W q (pull hσ).onData) : c.gY * σ = -c.gY := by
  let s : Data n := ⟨axisState pole q (fun _ => probe) 0 0,axis_physical pole_unit _ _ _ _⟩
  have hd := (necessary_dirac hq hW h s 0).trans
    (dirac_eq (-1) c (by simp) s.val.1 0).symm
  simp only [dirac,cfg,jrDiracH_hopping,asMatrices] at hd
  have he := add_right_cancel hd
  simp only [onsite,Submodule.coe_smul,← Complex.coe_smul,actSpinor_smul,smul_smul] at he
  have ht : ((c.gY : ℂ) * (σ : ℂ)) • source = ((c.gY : ℂ) * ((-1 : ℝ) : ℂ)) • source :=
    add_left_cancel he
  rw [← sub_eq_zero,← sub_smul] at ht
  have hs := sub_eq_zero.mp ((smul_eq_zero.mp ht).resolve_right source_ne)
  simp only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one] at hs
  exact_mod_cast hs

theorem symmetry_iff (hq : q ≠ 0) (hW : C11 W) (hf : FacesOnly W) (hσ : σ*σ = 1) :
    Symmetry c W q (pull hσ).onData ↔ c.gY * σ = -c.gY :=
  ⟨necessary_sign hq hW,full_parity hq hW hf hσ⟩

end YMParity

theorem spaceH_iff (hq : q ≠ 0) (hW : C11 W) (hf : FacesOnly W)
    {u : SeedPair} (hu : normSq u = 1) : Symmetry c W q (spaceH hu) ↔ c.gY = 0 := by
  refine ⟨fun h => ?_,full_spaceH hq hW hf hu⟩
  let P := (YMParity.pull (n := n) (show (1 : ℝ)*1 = 1 by norm_num)).onData
  have ht : Symmetry c W q (turnH hu) :=
    full_colour hq hW hf c (axis_unitary hu) (blochHiggs_hermitian u)
  have he : turnH hu ∘ spaceH (n := n) hu = P := funext fun s => turnH_twice hu (P s)
  have hp := ht.comp h
  rw [he] at hp
  have hg := YMParity.necessary_sign hq hW hp
  linarith

end SeedCore.V5.CPTest
