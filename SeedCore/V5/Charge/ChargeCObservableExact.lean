import SeedCore.V5.Charge.ChargeCPairLines

/-!
# Warunek dokładny na liczby smaków wymagane przez obserwable

Dla CurrentLift na jednym węźle wystarczają dwie wagi. Po dodaniu
drugiego węzła potrzebne są po dwie kopie każdej z nich. Są to
twierdzenia o liczbie cząstek, źródle Maxwella oraz obu więzach.
Na jednym węźle sumowanie całkowite pokrywa się z lokalnym i nie
zawiera informacji o rzeczywistym strumieniu magnetycznym.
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
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {ι : Type} [Fintype ι] {d : Model ι} {q : ℝ} {i j : ι}
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem lines_observables (hij : i ≠ j) (hi : d.Q i = -q) (hj : d.Q j = q) (Φ : Scalar n) :
    Observables d q Φ (fun _ => placeLines d i j) := by
  constructor
  · intro P D E _
    rw [particles_local,Finset.mul_sum,pairNumber,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [fibre_self]
    simpa only [one_mul,Matrix.cons_val_zero,Matrix.cons_val_one] using
      lines_weighted d hij ![P x,D x] (fun _ => 1)
  · intro P D E _ A
    funext a x
    have hh := lines_match hij hi hj a ![P x,D x] ![P (after a x),D (after a x)] (A a x)
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,signal_DW] at hh
    rw [dataWorld,signal_JR,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,twoSpeciesCurrent]
    exact hh.trans (by ring)

theorem lines_current_lift [Subsingleton (Sites n)] (hq : q ≠ 0)
    (hi : d.Q i = -q) (hj : d.Q j = q) (Φ : Scalar n) :
    CurrentLift d q Φ (fun _ => placeLines d i j) := by
  have hij : i ≠ j := by
    rintro rfl
    exact hq (by linarith)
  refine ⟨lines_observables hij hi hj Φ,fun P D E hg => ?_⟩
  have he (x : Sites n) : divergence E x = q * (diracDensity (D x) - diracDensity (P x)) :=
    sub_eq_zero.mp (congrFun hg x)
  constructor
  · intro x
    have hz : divergence E x = 0 := by
      have hh (a : Fin 3) : before a x = x := Subsingleton.elim _ _
      simp [divergence,diff,hh]
    have hn := sub_eq_zero.mp ((mul_eq_zero.mp ((he x).symm.trans hz)).resolve_left hq)
    have hc := lines_colour d hij ![P x,D x] hn.symm
    simp [gaussSU,covDivE,bracket,dataWorld,onData,hc]
  · intro x
    simp only [gaussR,dataWorld,onData,lines_weighted d hij _ d.Q,hi,hj,he,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ring

theorem single_current_lift_iff [Subsingleton (Sites n)] (d : Model ι) (hq : q ≠ 0)
    (Φ : Scalar n) :
    (∃ F, CurrentLift d q Φ F) ↔ (∃ i, d.Q i = -q) ∧ (∃ j, d.Q j = q) := by
  exact ⟨fun ⟨_,h⟩ => h.one_pair hq,fun ⟨⟨_,hi⟩,⟨_,hj⟩⟩ => ⟨_,lines_current_lift hq hi hj Φ⟩⟩

theorem observable_lift_iff (d : Model ι) (hq : q ≠ 0) (Φ : Scalar n) :
    (∃ F, CurrentLift d q Φ F) ↔
      (∃ i j, d.Q i = -q ∧ d.Q j = q ∧
        (Subsingleton (Sites n) ∨ ∃ k l, i ≠ k ∧ j ≠ l ∧ d.Q k = -q ∧ d.Q l = q)) := by
  by_cases hn : Subsingleton (Sites n)
  · rw [single_current_lift_iff d hq]
    exact ⟨fun ⟨⟨i,hi⟩,⟨j,hj⟩⟩ => ⟨i,j,hi,hj,Or.inl hn⟩,
      fun ⟨i,j,hi,hj,_⟩ => ⟨⟨i,hi⟩,⟨j,hj⟩⟩⟩
  have he : ∃ x y : Sites n, x ≠ y := by
    by_contra! h
    exact hn ⟨h⟩
  obtain ⟨_,_,hxy⟩ := he
  rw [current_lift_exact d hq hxy]
  constructor
  · rintro ⟨⟨i,k,hik,hi,hk⟩,⟨j,l,hjl,hj,hl⟩⟩
    exact ⟨i,j,hi,hj,Or.inr ⟨k,l,hik,hjl,hk,hl⟩⟩
  · rintro ⟨i,j,hi,hj,h⟩
    obtain ⟨k,l,hik,hjl,hk,hl⟩ := h.resolve_left hn
    exact ⟨⟨i,k,hik,hi,hk⟩,⟨j,l,hjl,hj,hl⟩⟩

end SeedCore.V5.ChargeC
