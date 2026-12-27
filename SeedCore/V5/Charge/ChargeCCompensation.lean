import SeedCore.V5.Charge.ChargeCResidual

/-!
# Znak łącza eliminuje dowolną kompensację przez Higgsa

Wybieramy jedną z trzech par łączy oraz tę samą parę spinorów P,D
przed wyborem początkowej i końcowej konfiguracji Higgsa. Różnica
dwóch energii jest niewrażliwa na oba pola skalarne. Dotyczy również
kraty jednopunktowej. Do porównania nie trzeba zakładać, że próba
kompensacji jest lokalna, liniowa lub zachowuje długość.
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

theorem probe_spatial (a : Fin 3) (M : Mat2) (Φ : Scalar n) :
    spatial (probeLink n a M) Φ = spatial (probeLink n a (-M)) Φ := by
  have he (b : Fin 3) (z : Sites n) :
      covariantDiff (probeLink n a M) Φ b z = covariantDiff (probeLink n a (-M)) Φ b z := by
    by_cases h : b = a <;> simp [covariantDiff,probeLink,h]
  simp only [spatial,he]

def probeGap (d : Model Unit) (a : Fin 3) (M : Mat2) (Φ : Scalar n)
    (Ψ : DoubletField n) : ℝ :=
  vEnergy d ((probeLink n a M,Φ),0,fun _ => Ψ) -
  vEnergy d ((probeLink n a (-M),Φ),0,fun _ => Ψ)

theorem probeGap_eq (d : Model Unit) (a : Fin 3) (M : Mat2) (Φ : Scalar n)
    (Ψ : DoubletField n) : probeGap d a M Φ Ψ =
    (wilson (probeLink n a M) - wilson (probeLink n a (-M))) +
      d.weight * bondEnergy d.c.r a M Ψ := by
  rw [probeGap,one_flavour_energy,one_flavour_energy,bosonic,bosonic,
    ← energy_gap d.c.m d.c.r 0 a M (asMatrices Φ),probe_spatial]
  ring

theorem probeGap_iff (d : Model Unit) (a : Fin 3) (M : Mat2) (Φ V : Scalar n)
    (Ψ Z : DoubletField n) :
    probeGap d a M Φ Ψ = probeGap d a M V Z ↔
      bondEnergy d.c.r a M Ψ = bondEnergy d.c.r a M Z := by
  rw [probeGap_eq,probeGap_eq,add_right_inj,mul_right_inj' d.positive.ne']

/-- Kontrapozycja twierdzenia o komutowaniu z kolorem, w postaci
świadka niemożliwości kompensacji przy dowolnych polach skalarnych. -/
theorem uncompensated_rotation (d : Model Unit) (a : Fin 3)
    {u : Sites n → SeedPair} (hu : ∀ z, normSq (u z) = 1)
    {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    ∃ M, TestAxis M ∧ ∃ Ψ : DoubletField n, ∀ Φ V : Scalar n,
      probeGap d a M V (fun x => isoActSpinor (hopfRot θ (u x)) (Ψ x)) ≠
        probeGap d a M Φ Ψ := by
  let F (z : Sites n) := isoActSpinor (hopfRot θ (u z))
  have hk (z : Sites n) : IsUnitaryMat (hopfRot θ (u z)) :=
    hopfRot_unitary θ (by rw [hu z]; exact one_ne_zero)
  have ho (z : Sites n) : Function.Surjective (F z) := by
    intro X
    refine ⟨isoActSpinor (hopfRot θ (u z))ᴴ X,?_⟩
    rw [show F z = isoActSpinor (hopfRot θ (u z)) from rfl,← actSpinor_mul,
      (hk z).2,actSpinor_one]
  have hn : ¬ ThreeGaps d.c.r a F := by
    intro h
    have hc := h.colour ho (fun z => jrInner_unitary (hk z)) 0
    have hw := line_weights_eq hc (hu 0) (actSpinor_mix (hopf_in_frame (hu 0) θ))
    have hi := congrArg Complex.im hw
    simp [fourierPhase_eq,rot] at hi
    rw [← Complex.ofReal_sin,Complex.ofReal_re] at hi
    exact hθ (by linarith)
  unfold ThreeGaps at hn
  push Not at hn
  obtain ⟨M,hm,Ψ,he⟩ := hn
  exact ⟨M,hm,Ψ,fun Φ V e => he ((probeGap_iff d a M V Φ _ _).mp e)⟩

omit [∀ a, NeZero (n a)] in
theorem split_as_rotation {u : Sites n → SeedPair} (hu : ∀ z, normSq (u z) = 1)
    (q t : ℝ) (P D : DiracField n) :
    localJoin u (gaugeSpinor (-q) (fun _ => t) P) (gaugeSpinor q (fun _ => t) D) =
      fun z => isoActSpinor (hopfRot (-(q*t)) (u z)) (localJoin u P D z) := by
  funext z
  rw [localJoin,localJoin,actSpinor_mix (hopf_in_frame (hu z) _),
    gaugeSpinor,gaugeSpinor,neg_mul,phase_neg,star_star]
  rfl

/-- Dwie fizyczne konfiguracje łączy ±M przy stałym parametrze t
wystarczą do wykrycia niezgodności. t można wybrać jako π/(2q).
Świadkowie P,D działają dla wszystkich Φ przed i V po transformacji. -/
theorem split_energy_gap (d : Model Unit) (a : Fin 3)
    {u : Sites n → SeedPair} (hu : ∀ z, normSq (u z) = 1)
    {q t : ℝ} (ht : Real.sin (q*t) ≠ 0) :
    ∃ M, TestAxis M ∧ ∃ P D : DiracField n, ∀ Φ V : Scalar n,
      probeGap d a M V
        (localJoin u (gaugeSpinor (-q) (fun _ => t) P) (gaugeSpinor q (fun _ => t) D)) ≠
      probeGap d a M Φ (localJoin u P D) := by
  have hn : Real.sin (-(q*t)) ≠ 0 := by rw [Real.sin_neg]; exact neg_ne_zero.mpr ht
  obtain ⟨M,hm,Ψ,he⟩ := uncompensated_rotation d a hu hn
  obtain ⟨⟨P,D⟩,hp⟩ := (localEquiv hu).surjective Ψ
  change localJoin u P D = Ψ at hp
  refine ⟨M,hm,P,D,fun Φ V => ?_⟩
  rw [split_as_rotation hu,hp]
  exact he Φ V

end SeedCore.V5.ChargeC
