import SeedCore.V5.Sector.CPTestGradeAxis
import SeedCore.V5.Sector.CPTestRadial
import SeedCore.V5.YangMills.B1RestrictLift

/-!
# Stałość Higgsa z samych danych początkowych w Fix(Γ H_u)

Nie zakładamy małości energii, zerowego strumienia, zerowego G ani
osiowości rozwiązania w żadnej chwili poza początkową. Wynik dotyczy
pełnego ruchu, zarówno dla Wilsona, jak i dla capEnergy. Nie implikuje
równań Maxwella poza gałęzią dokładnego porównania danej energii.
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


open SeedCore.V5.B1Bridge (unpack)
open SeedCore.V5.B1Restrict (axis_self scalarBalanced_zero canonical_scalar onAxis)
open Radial (Parallel Stable Equilibrium freeze solves_freeze)

namespace Grade

variable {n : Fin 3 → ℕ} {u : SeedPair} {c : Couplings} {q : ℝ}

theorem scaled_stable (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) :
    Stable (q • fromSeed u) (embed u q A) := by
  intro a x
  obtain ⟨hs,he⟩ := embed_stabilizes hu q A a x
  refine ⟨adjoint_unitary hs,?_⟩
  rw [Submodule.coe_smul,Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (q • ·) he

theorem scaled_parallel (q : ℝ) {Φ : Scalar n} {f : Sites n → ℝ}
    (h : asMatrices Φ = axisSite u f) :
    Parallel (q • fromSeed u) (q • Φ) := by
  intro x
  have he : Φ x = f x • fromSeed u := by
    apply Subtype.ext
    rw [Submodule.coe_smul,← Complex.coe_smul]
    exact congrFun h x
  exact ⟨f x,by rw [Pi.smul_apply,he,smul_comm]⟩

theorem scaled_equilibrium (hu : normSq u = 1) (q : ℝ) (hv : c.lam = 0 ∨ c.v ^ 2 = 1) :
    Equilibrium (q • fromSeed u) (units q c) := by
  rcases hv with hl|hv
  · left
    exact show c.lam / q^2 = 0 by rw [hl,zero_div]
  · right
    have hh : trPair (fromSeed u).val (fromSeed u).val = 1 := axis_self hu
    change trPair _ _ = (q * c.v) ^ 2
    rw [Submodule.coe_smul,trPair_smul_left,trPair_smul,hh,mul_pow,hv,sq,mul_one,mul_one]

theorem scaled_freeze (q : ℝ) (K : Color) (s : Phase n) :
    freeze (q • K) (dilate q s) = dilate q (freeze K s) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact (smul_zero q).symm

variable [∀ a, NeZero (n a)] {W : Links n → ℝ} {z : ℝ → Data n}

/-- Po wyprowadzeniu symetrii wystarczy gY = 0. Nie narzucamy parametrów
m i r w samym argumencie jednoznaczności. -/
theorem frozen (hu : normSq u = 1) (hq : q ≠ 0) (hW : C11 W)
    (hg : c.gY = 0) (hv : c.lam = 0 ∨ c.v ^ 2 = 1)
    (hz : motion c W q (fun t => (z t).val))
    (hf : ∀ t, sigma hu (z t) = z t)
    (hΦ : (z 0).val.1.2.1 = fun _ => fromSeed u) (hMom : (z 0).val.2.2 = 0) (t : ℝ) :
    (z t).val.1.2.1 = (fun _ => fromSeed u) ∧ (z t).val.2.2 = 0 := by
  have hr := regular_correction hW q
  have hs := (conjugacy hq hr).mp hz
  have hd : motion c W q (fun s => freeze (fromSeed u) (z s).val) := by
    apply (conjugacy hq hr).mpr
    refine ⟨hs.1,?_⟩
    simp only [← scaled_freeze]
    refine solves_freeze (show (units q c).gY = 0 by simp [units,hg])
      (scaled_equilibrium hu q hv) hs.2 ?_ ?_
    · intro s
      obtain ⟨A,hA⟩ := link_axis hu hq (hf s)
      change Stable _ (z s).val.1.1
      rw [hA]
      exact scaled_stable hu q A
    · intro s
      obtain ⟨f,hh⟩ := (consequences hu hq (hf s)).2.2.1
      exact scaled_parallel q hh
  have h₀ : freeze (fromSeed u) (z 0).val = (z 0).val :=
    Prod.ext (Prod.ext rfl (Prod.ext hΦ.symm rfl)) (Prod.ext rfl hMom.symm)
  have he : (fun s => (z s).val) = fun s => freeze (fromSeed u) (z s).val :=
    (global_zero hW hq c _ (z 0).property).unique ⟨rfl,hz⟩ ⟨h₀,hd⟩
  exact ⟨congrArg (fun s => s.1.2.1) (congrFun he t),congrArg (fun s => s.2.2) (congrFun he t)⟩

/-- Dla danych z wybranej klasy równowaga jest konieczna i wystarczająca. -/
theorem frozen_iff (hu : normSq u = 1) (hq : q ≠ 0) (hW : C11 W) (hf : FacesOnly W)
    (hm : c.m = 0) (hr : c.r = 0) (hg : c.gY = 0)
    (hz : motion c W q (fun t => (z t).val)) (h₀ : sigma hu (z 0) = z 0)
    (hΦ : (z 0).val.1.2.1 = fun _ => fromSeed u) (hMom : (z 0).val.2.2 = 0) :
    (∀ t, (z t).val.1.2.1 = (fun _ => fromSeed u) ∧ (z t).val.2.2 = 0) ↔
      c.lam = 0 ∨ c.v ^ 2 = 1 := by
  have hfix := (sigma_symmetry hu hq hW hf hm hr hg).fixed hW hq hz h₀
  refine ⟨?_,fun hv => frozen hu hq hW hg hv hz hfix hΦ hMom⟩
  intro h
  choose A hA using fun t => (consequences hu hq (hfix t)).1
  choose E hE using fun t => (consequences hu hq (hfix t)).2.1
  have ho : onAxis W u c.lam c.v c.m c.r c.gY q (fun t => (z t).val.1.2.2) A E := by
    unfold motion at hz
    simp only [hA,hE,fun t => (h t).1,fun t => (h t).2] at hz
    exact hz
  have hb := canonical_scalar hu ho 0
  rw [hg] at hb
  exact (scalarBalanced_zero hu _ _ _).mp hb

theorem initial_sector (hu : normSq u = 1) (hq : q ≠ 0) (hW : C11 W) (hf : FacesOnly W)
    (hm : c.m = 0) (hr : c.r = 0) (hg : c.gY = 0) (hv : c.lam = 0 ∨ c.v ^ 2 = 1)
    (hz : motion c W q (fun t => (z t).val)) (h₀ : sigma hu (z 0) = z 0)
    (hΦ : (z 0).val.1.2.1 = fun _ => fromSeed u) (hMom : (z 0).val.2.2 = 0) (t : ℝ) :
    sigma hu (z t) = z t ∧
    (∃ A, (z t).val.1.1 = embed u q A) ∧ (∃ E, unpack (z t).val.2.1 = axisLinks u E) ∧
    (z t).val.1.2.1 = (fun _ => fromSeed u) ∧ (z t).val.2.2 = 0 ∧
    densityAligned u (z t).val.1.2.2 ∧ currentAligned u c.r (z t).val.1.1 (z t).val.1.2.2 ∧
    scalarBalanced u c.lam c.v c.gY (z t).val.1.2.2 := by
  have hfix := (sigma_symmetry hu hq hW hf hm hr hg).fixed hW hq hz h₀
  obtain ⟨hA,hE,_,_,hd,hj⟩ := consequences hu hq (hfix t)
  obtain ⟨hφ,hπ⟩ := frozen hu hq hW hg hv hz hfix hΦ hMom t
  rw [hr,hg]
  exact ⟨hfix t,hA,hE,hφ,hπ,hd,hj,(scalarBalanced_zero hu _ _ _).mpr hv⟩

end Grade
end SeedCore.V5.CPTest
