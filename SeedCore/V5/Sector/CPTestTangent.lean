import SeedCore.V5.Sector.CPTestGradeAxis
import SeedCore.V5.Sector.CPTestParitySign
import SeedCore.V5.Sector.CPTestDeparture

/-!
# Kiedy Γ Hᵤ jest symetrią całego ruchu?

Zachowanie punktu stałego wymaga styczności prędkości spinora.
Na danych osiowych test sprowadza się do dwóch rzeczywistych bloków
SEED. Już dwa przestrzennie jednorodne, neutralne stany przy łączach
+I i −I rozróżniają wszystkie trzy parametry mieszające chiralności.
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
open SeedCore.V5.B1Bridge (axisState axis_physical G G_iff)
open SeedCore.V5.B1Restrict (axisLinks axisSite axis_square ad_axis_back
  gaussLaw densityAligned currentAligned scalarBalanced constantHiggs)
open SeedCore.L5_DiracMaxwellTwoSpecies (State2)
open scoped Fin.CommRing

open Filter hiding join
open scoped Topology
open SeedCore.V5.B1Restrict (colourDivergence_axis colour_mixed colourPair)

namespace Grade

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {c : Couplings} {W : Links n → ℝ} {q : ℝ} {z : ℝ → Data n}

def spinTangent (u : SeedPair) (c : Couplings) (s : Data n) : Prop :=
  (fun x => isoActSpinor (blochHiggs u) (act (dirac c s.val.1 x))) = dirac c s.val.1

theorem leaves (hu : normSq u = 1) (hz : motion c W q (fun t => (z t).val))
    (h₀ : sigma hu (z 0) = z 0) (hn : ¬spinTangent u c (z 0)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), sigma hu (z t) ≠ z t := by
  let F (v : IsoSpinor) := isoActSpinor (blochHiggs u) (act v)
  obtain ⟨x,hx⟩ : ∃ x, F (dirac c (z 0).val.1 x) ≠ dirac c (z 0).val.1 x := by
    by_contra! h
    exact hn (funext h)
  let ψ := fun t => (z t).val.1.2.2 x
  let v := dirac c (z 0).val.1 x
  have hd : HasDerivAt ψ ((-Complex.I) • v) 0 := spin_rate hz 0 x
  have ht : HasDerivAt (fun t => F (ψ t)) (F ((-Complex.I) • v)) 0 :=
    (isoTensor (blochHiggs u)).hasFDerivAt.comp_hasDerivAt 0
      ((spinMap linear).hasFDerivAt.comp_hasDerivAt 0 hd)
  have he (t : ℝ) (h : sigma hu (z t) = z t) : F (ψ t) = ψ t :=
    congrArg (fun s : Data n => s.val.1.2.2 x) h
  have hv : F ((-Complex.I) • v) - (-Complex.I) • v ≠ 0 := by
    dsimp only [F]
    rw [act_smul,isoAct_complex,← smul_sub]
    exact smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (sub_ne_zero.mpr hx)
  filter_upwards [(hasDerivAt_iff_tendsto_slope_zero.mp (ht.sub hd)).eventually_ne hv] with t hh
  intro h
  apply hh
  simp only [Pi.sub_apply,zero_add,he t h,he 0 h₀,sub_self,smul_zero]

theorem tangent_of_fixed (hu : normSq u = 1) (hz : motion c W q (fun t => (z t).val))
    (hf : ∀ t, sigma hu (z t) = z t) : spinTangent u c (z 0) := by
  by_contra hn
  obtain ⟨t,ht⟩ := (leaves hu hz (hf 0) hn).exists
  exact ht (hf t)

theorem tangent_of_symmetry (hu : normSq u = 1) (hq : q ≠ 0) (hW : C11 W)
    (hs : Symmetry c W q (sigma hu)) {s : Data n} (h : sigma hu s = s) :
    spinTangent u c s := by
  obtain ⟨y,h₀,hm⟩ := (global_zero hW hq c s.val s.property).exists
  have hp := ((conjugacy hq (regular_correction hW q)).mp hm).1
  let w : ℝ → Data n := fun t => ⟨y t,hp t⟩
  have hi : w 0 = s := Subtype.ext h₀
  have hf := hs.fixed (z := w) hW hq hm (by rw [hi,h])
  rw [← hi]
  exact tangent_of_fixed hu hm hf

theorem tangent_iff (hu : normSq u = 1) (q : ℝ) (s : State2 n) :
    spinTangent u c (push hu q s) ↔
      (∀ x, (chiralDW c.m c.r (-c.gY) q s.2.1 s.1.1 x).1 = 0) ∧
      (∀ x, (chiralDW c.m c.r c.gY (-q) s.2.1 s.1.2 x).2 = 0) := by
  have hd : dirac c (push hu q s).val.1 = join u
      (chiralDW c.m c.r c.gY (-q) s.2.1 s.1.2) (chiralDW c.m c.r (-c.gY) q s.2.1 s.1.1) :=
    jrDiracH_join hu _ _ _ _ _ _ _
  rw [spinTangent,hd,fixed_spin hu]
  simp only [funext_iff,Weyl.right,Weyl.left,Prod.ext_iff,true_and,and_true,eq_comm]

def pair (A : LinkArray n) : State2 n := ((fun _ => (0,(1,0)),fun _ => ((1,0),0)),A,0)

omit [∀ a, NeZero (n a)] in
theorem pair_fixed (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) :
    sigma hu (push hu q (pair A)) = push hu q (pair A) :=
  (fixed_push_iff hu q _).mpr ⟨rfl,rfl⟩

theorem pair_gauss (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) (x : Sites n) :
    G q (push hu q (pair A)).val x = 0 := by
  apply (push_gauss hu q (pair A)).mpr _ x
  intro y K hK
  simp only [pair,colourDivergence_axis hu,join,colour_mixed hu hK]
  simp [diracDensity,normSq,diracInner,pairInner,colourPair,divergence,diff]

theorem endpoints (hu : normSq u = 1) (hq : q ≠ 0)
    (h₀ : spinTangent u c (push hu q (pair (n := n) 0)))
    (hπ : spinTangent u c (push hu q (pair (n := n) (fun _ _ => Real.pi / q)))) :
    c.m = 0 ∧ c.r = 0 ∧ c.gY = 0 := by
  have e₀ := congrArg Prod.fst (((tangent_iff hu q _).mp h₀).2 0)
  simp only [pair,chiralDW,const_H,betaSpin,axial,Prod.snd_add,Prod.smul_snd,
    Prod.fst_add,Prod.smul_fst,smul_eq_mul,Prod.fst_zero,mul_one] at e₀
  have hm : c.m = 0 := by simpa using congrArg Complex.re e₀
  have hg : c.gY = 0 := by simpa using congrArg Complex.im e₀
  refine ⟨hm,?_,hg⟩
  have hh (a : Fin 3) (x : Sites n) :
      gridLink (-q) (fun _ _ => Real.pi / q) a x = -1 := by
    rw [gridLink,neg_mul,mul_div_cancel₀ _ hq,fourierPhase_eq]
    simp [rot]
  have eπ := congrArg Prod.fst (((tangent_iff hu q _).mp hπ).2 0)
  simp [pair,chiralDW_explicit,hm,hg,weylKin,covDiff,Weyl.pauli_zero,wilsonLap,hh] at eπ
  exact eπ.resolve_right (by norm_num)

theorem sigma_iff (hu : normSq u = 1) (hq : q ≠ 0) (hW : C11 W) (hf : FacesOnly W) :
    Symmetry (n := n) c W q (sigma hu) ↔ c.m = 0 ∧ c.r = 0 ∧ c.gY = 0 := by
  refine ⟨fun hs => endpoints (n := n) hu hq ?_ ?_,fun h =>
    sigma_symmetry hu hq hW hf h.1 h.2.1 h.2.2⟩
  · exact tangent_of_symmetry hu hq hW hs (pair_fixed hu q _)
  · exact tangent_of_symmetry hu hq hW hs (pair_fixed hu q _)

end Grade
end SeedCore.V5.CPTest
