import SeedCore.V5.Sector.CPTestGrade
import SeedCore.V5.Sector.CPTestEmbed
import SeedCore.V5.Sector.CPTestWeyl
import SeedCore.V5.YangMills.B1RestrictRigidity

/-!
# Zbiór punktów stałych Γ H_u

Ta operacja działa w każdym węźle, bez przesunięcia przestrzennego.
Wymusza osiowość wszystkich zmiennych bozonowych oraz dokładnie przeciwne
chiralności P i D. Nie wymusza jednostkowej wartości radialnej Higgsa.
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
open SeedCore.V5.B1Restrict (algebra_centralizer axis scalarBalanced_zero)

namespace Grade

variable {n : Fin 3 → ℕ} {u : SeedPair}

def sigma (hu : normSq u = 1) : Data n → Data n := turnH hu ∘ (pull n).onData

theorem commute (hu : normSq u = 1) (s : Data n) :
    (pull n).onData (turnH hu s) = turnH hu ((pull n).onData s) := by
  apply Subtype.ext
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun _ => act_iso _ _))) rfl

theorem sigma_twice (hu : normSq u = 1) : Function.Involutive (sigma (n := n) hu) := by
  intro s
  rw [sigma,Function.comp_apply,Function.comp_apply,commute,involutive s,turnH_twice hu s]

theorem fixed_spin (hu : normSq u = 1) (P D : DiracField n) :
    (fun x => isoActSpinor (blochHiggs u) (act (join u P D x))) = join u P D ↔
      Weyl.right D = D ∧ Weyl.left P = P := by
  have he : (fun x => isoActSpinor (blochHiggs u) (act (join u P D x))) =
      join u (fun x => sign (P x)) (fun x => -sign (D x)) := by
    funext x
    rw [join,act,onSpin_mix linear,axis_on_mix hu]
    rfl
  rw [he,join_inj hu]
  have hz {v : SeedPair} (hv : -v = v) : v = 0 := by
    have hh := eq_neg_iff_add_eq_zero.mp hv.symm
    rw [← two_smul ℂ] at hh
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  constructor
  · rintro ⟨hp,hd⟩
    exact ⟨funext fun x => Prod.ext (hz (congrArg Prod.fst (congrFun hd x))).symm rfl,
      funext fun x => Prod.ext rfl (hz (congrArg Prod.snd (congrFun hp x))).symm⟩
  · rintro ⟨hd,hp⟩
    constructor
    · funext x
      have hh : 0 = (P x).2 := congrArg Prod.snd (congrFun hp x)
      apply Prod.ext <;> simp [sign,← hh]
    · funext x
      have hh : 0 = (D x).1 := congrArg Prod.fst (congrFun hd x)
      apply Prod.ext <;> simp [sign,← hh]

theorem fixed_push_iff (hu : normSq u = 1) (q : ℝ) (s : State2 n) :
    sigma hu (push hu q s) = push hu q s ↔ Weyl.Opposite s := by
  constructor
  · intro h
    exact (fixed_spin hu _ _).mp (congrArg (fun z => z.val.1.2.2) h)
  · intro h
    apply Subtype.ext
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
    · exact funext fun a => funext (turn_link hu q s.2.1 a)
    · exact funext fun _ => turn_scalar hu
    · exact (fixed_spin hu s.1.2 s.1.1).mpr h
    · exact funext fun a => funext fun x => Subtype.ext (turn_E hu s.2.2 a x)
    · exact funext fun _ => map_zero (adjMap (axis_unitary hu))

theorem commutes (hu : normSq u = 1) {M : Mat2}
    (h : blochHiggs u * M * (blochHiggs u)ᴴ = M) :
    M * blochHiggs u = blochHiggs u * M := by
  have he := congrArg (· * blochHiggs u) h
  rw [blochHiggs_hermitian,Matrix.mul_assoc _ (blochHiggs u) (blochHiggs u),
    axis_square hu,Matrix.mul_one] at he
  exact he.symm

theorem scalar_axis (hu : normSq u = 1) {F : Scalar n}
    (h : (fun x => adj (axis_unitary hu) (F x)) = F) :
    ∃ b, asMatrices F = axisSite u b := by
  refine ⟨fun x => axis u (F x).val,funext fun x => ?_⟩
  exact (algebra_centralizer hu (F x).property).mp
    (commutes hu (congrArg Subtype.val (congrFun h x)))

theorem link_axis (hu : normSq u = 1) {q : ℝ} (hq : q ≠ 0) {s : Data n}
    (h : sigma hu s = s) : ∃ A, s.val.1.1 = embed u q A := by
  have he (a : Fin 3) (x : Sites n) : ∃ θ : ℝ, s.val.1.1 a x = hopfRot θ u := by
    have hc : s.val.1.1 a x * blochHiggs u = blochHiggs u * s.val.1.1 a x :=
      commutes hu (congrArg (fun d => d.val.1.1 a x) h)
    apply (stabilizer_iff hu _).mp
    exact ⟨s.property a x,by rw [hc,Matrix.mul_assoc,(s.property a x).2.1,Matrix.mul_one]⟩
  choose θ hθ using he
  refine ⟨fun a x => θ a x / q,?_⟩
  funext a x
  rw [embed,mul_div_cancel₀ _ hq,hθ]

variable [∀ a, NeZero (n a)] {q : ℝ} {c : Couplings} {W : Links n → ℝ}

/-- Γ i β antykomutują. Do dodatniego przykładu z półokresem nie
można zatem dołożyć parzystości z H bez wyzerowania materii. -/
theorem parity_zero (hu : normSq u = 1) {s : Data n} (hs : sigma hu s = s)
    (hp : spaceH hu s = s) : s.val.1.2.2 = 0 := by
  let f (X : IsoSpinor) := isoActSpinor (blochHiggs u) (act X)
  let b (X : IsoSpinor) := isoActSpinor (blochHiggs u) (YMParity.beta X)
  have hc (X : IsoSpinor) : f (b X) = -b (f X) := by
    simp only [f,b,act_iso,YMParity.beta_act,← actSpinor_mul,axis_square hu,actSpinor_one]
    funext j
    apply Prod.ext <;> simp [act,onSpin,sign,YMParity.beta,betaSpin]
  let Ψ := s.val.1.2.2
  have hf (x : Sites n) : f (Ψ x) = Ψ x :=
    congrArg (fun z => z.val.1.2.2 x) hs
  have hb (x : Sites n) : b (Ψ (paritySite x)) = Ψ x :=
    congrArg (fun z => z.val.1.2.2 x) hp
  funext x
  have he := hc (Ψ (paritySite x))
  rw [hf,hb,hf] at he
  have hh := eq_neg_iff_add_eq_zero.mp he
  rw [← two_smul ℂ] at hh
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

theorem sigma_symmetry (hu : normSq u = 1) (hq : q ≠ 0) (hW : C11 W) (hf : FacesOnly W)
    (hm : c.m = 0) (hr : c.r = 0) (hg : c.gY = 0) : Symmetry c W q (sigma hu) :=
  (full_colour hq hW hf c (axis_unitary hu) (blochHiggs_hermitian u)).comp
    (symmetry hq hW hm hr hg)

theorem spin_tests (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) (Ψ : DoubletField n)
    (hp : (fun x => isoActSpinor (blochHiggs u) (act (Ψ x))) = Ψ) :
    densityAligned u Ψ ∧ currentAligned u 0 (embed u q A) Ψ := by
  obtain ⟨⟨P,D⟩,hd⟩ := (decomposition hu Ψ).exists
  change join u P D = Ψ at hd
  subst Ψ
  let s : State2 n := ((D,P),A,0)
  have ho : Weyl.Opposite s := (fixed_spin hu P D).mp hp
  have hdensity := Weyl.density (s := s) hu ho
  have hj := Weyl.aligned (s := s) hu q ho
  exact ⟨hdensity,hj⟩

/-- Wartości pól radialnych nie muszą być stałe dla ogólnego punktu stałego. -/
theorem consequences (hu : normSq u = 1) (hq : q ≠ 0) {s : Data n} (h : sigma hu s = s) :
    (∃ A, s.val.1.1 = embed u q A) ∧ (∃ E, unpack s.val.2.1 = axisLinks u E) ∧
    (∃ f, asMatrices s.val.1.2.1 = axisSite u f) ∧ (∃ g, asMatrices s.val.2.2 = axisSite u g) ∧
    densityAligned u s.val.1.2.2 ∧ currentAligned u 0 s.val.1.1 s.val.1.2.2 := by
  obtain ⟨A,hA⟩ := link_axis hu hq h
  refine ⟨⟨A,hA⟩,?_,scalar_axis hu (congrArg (fun z => z.val.1.2.1) h),
    scalar_axis hu (congrArg (fun z => z.val.2.2) h),?_⟩
  · refine ⟨fun a x => axis u (s.val.2.1 a x).val,funext fun a => funext fun x => ?_⟩
    exact (algebra_centralizer hu (s.val.2.1 a x).property).mp
      (commutes hu (congrArg (fun z : Data n => (z.val.2.1 a x).val) h))
  · rw [hA]
    exact spin_tests hu q A s.val.1.2.2 (congrArg (fun z => z.val.1.2.2) h)

end Grade
end SeedCore.V5.CPTest
