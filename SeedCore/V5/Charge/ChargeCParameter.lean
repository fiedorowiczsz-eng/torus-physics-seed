import SeedCore.V5.Charge.ChargeCCompensation
import SeedCore.V5.Charge.ChargeCJointLaw

/-!
# Dokładny zakres dozwolonych parametrów przy próbie faz przeciwnych

Wolno dobrać dowolne pole Higgsa i poprawkę energii zależne od całych
pól P,D. Pozostają te same przy porównaniu różnych łączy. Wtedy
cechowanie fazami przeciwnymi może zachować energię dla wszystkich
danych dokładnie przy sin(qt) = 0, gdy obie fazy są jednakowe.
Jako wniosek otrzymujemy zakaz na każdym torusie i przy dowolnym
mieszaniu Higgsa z fermionami w lokalnym działaniu Product.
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
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

omit [∀ a, NeZero (n a)] in
def splitField (u : Sites n → SeedPair) (q t : ℝ) (P D : DiracField n) : DoubletField n :=
  localJoin u (gaugeSpinor (-q) (fun _ => t) P) (gaugeSpinor q (fun _ => t) D)

omit [∀ a, NeZero (n a)] in
theorem splitField_common (u : Sites n → SeedPair)
    {q t : ℝ} (ht : Real.sin (q*t) = 0) (P D : DiracField n) :
    splitField u q t P D = fun x => phase q t • localJoin u P D x := by
  have he : fourierPhase (-q*t) = phase q t := by
    simp [phase,neg_mul,fourierPhase_eq,rot,ht]
  funext z
  change mix (u z) (fourierPhase (-q*t) • P z) (phase q t • D z) =
    phase q t • mix (u z) (P z) (D z)
  rw [he,mix_smul]

theorem uniform_phase_energy (d : Model Unit) (U : Links n) (Φ : Scalar n) (q t : ℝ)
    (Ψ : DoubletField n) :
    vEnergy d ((U,Φ),0,fun _ x => phase q t • Ψ x) = vEnergy d ((U,Φ),0,fun _ => Ψ) := by
  let c : Model Unit := {d with Q := fun _ => q}
  have he (V : DoubletField n) :
      vEnergy d ((U,Φ),0,fun _ => V) = vEnergy c ((U,Φ),0,fun _ => V) := by
    rw [one_flavour_energy,one_flavour_energy]
    rfl
  have hg : gaugeLinks (fun _ : Sites n => t) 0 = 0 := by
    funext a z
    simp [gaugeLinks]
  have hc := local_phase_energy c U Φ 0 (fun _ => t) (fun _ => Ψ)
  rw [hg] at hc
  rw [he,he Ψ]
  exact hc

/-- Nie wymagamy lokalności poprawek. Dowolny dodatkowy składnik
energii niezależny od U może zależeć od P,D. Pole Φ ustalamy przed
badaniem transformacji. -/
def SplitCompensation (d : Model Unit) (u : Sites n → SeedPair) (Φ : Scalar n)
    (q t : ℝ) : Prop :=
  ∃ (V : DiracField n → DiracField n → Scalar n) (C : DiracField n → DiracField n → ℝ),
    ∀ U : Links n, (∀ a x, IsSU2Mat (U a x)) → ∀ P D : DiracField n,
      vEnergy d ((U,V P D),0,fun _ => splitField u q t P D) + C P D =
        vEnergy d ((U,Φ),0,fun _ => localJoin u P D)

theorem split_compensation_iff (d : Model Unit)
    {u : Sites n → SeedPair} (hu : ∀ z, normSq (u z) = 1)
    (Φ : Scalar n) (q t : ℝ) : SplitCompensation d u Φ q t ↔ Real.sin (q*t) = 0 := by
  constructor
  · rintro ⟨V,C,h⟩
    by_contra ht
    obtain ⟨M,hm,P,D,he⟩ := split_energy_gap d 0 hu ht
    have hh := congrArg₂ (· - ·)
      (h _ (probe_su2 n 0 hm.skew.1) P D)
      (h _ (probe_su2 n 0 (negative_su2 hm.skew.1)) P D)
    rw [add_sub_add_right_eq_sub] at hh
    exact he Φ (V P D) hh
  · intro ht
    refine ⟨fun _ _ => Φ,fun _ _ => 0,fun U _ P D => ?_⟩
    rw [add_zero,splitField_common u ht,uniform_phase_energy]

variable {d : Model Unit} {R : JointAction n Unit}

theorem JointGauge.split_parameter (h : JointGauge d R)
    {u : Sites n → SeedPair} (hu : ∀ z, normSq (u z) = 1)
    (Φ : Scalar n) {q t : ℝ}
    (hs : ∀ P D : DiracField n,
      (fun z => (R z t (Φ z,fun _ => localJoin u P D z)).2 ()) = splitField u q t P D) :
    Real.sin (q*t) = 0 := by
  apply (split_compensation_iff d hu Φ q t).mp
  let V (P D : DiracField n) (z : Sites n) := (R z t (Φ z,fun _ => localJoin u P D z)).1
  refine ⟨V,fun _ _ => 0,fun U hu' P D => ?_⟩
  have hg : gaugeLinks (fun _ : Sites n => t) 0 = 0 := by
    funext a z
    simp [gaugeLinks]
  have he := h.energy U hu' 0 (fun _ => t) (fun z => (Φ z,fun _ => localJoin u P D z))
  rw [hg] at he
  rw [add_zero,← hs P D]
  exact he

/-- Wersja bez założenia o dwóch węzłach. Nie wymaga prawa grupowego,
przemienności z kolorem ani regularności. -/
theorem JointGauge.no_split (h : JointGauge d R)
    {u : Sites n → SeedPair} (hu : ∀ z, normSq (u z) = 1)
    (Φ : Scalar n) {q : ℝ}
    (hs : ∀ (χ : Sites n → ℝ) (P D : DiracField n),
      (fun z => (R z (χ z) (Φ z,fun _ => localJoin u P D z)).2 ()) =
        localJoin u (gaugeSpinor (-q) χ P) (gaugeSpinor q χ D)) : q = 0 := by
  by_contra hq
  have he := h.split_parameter hu Φ (q := q) (t := Real.pi / 2 / q)
    (hs (fun _ => Real.pi / 2 / q))
  rw [mul_div_cancel₀ _ hq,Real.sin_pi_div_two] at he
  exact one_ne_zero he

end SeedCore.V5.ChargeC
