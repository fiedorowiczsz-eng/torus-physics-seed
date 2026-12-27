import SeedCore.V5.Charge.ChargeCFundamental
import SeedCore.V5.YangMills.B1YMColor

/-!
# Jeden rzeczywisty Higgs w reprezentacji dołączonej

Dla każdego A stabilizator osi A wymusza, że obraz leży na tej samej
prostej. Zachowanie długości zostawia co najwyżej znak. Podzielność
(ℝ,+) wyklucza nawet taki znak. Nie potrzeba liniowości ani ciągłości
działania. Używamy dokładnie Color, adj i trPair z B1YM.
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
open scoped Matrix.Norms.Frobenius

theorem traceless_anticommutator (A B : Color) :
    A.val * B.val + B.val * A.val = (A.val * B.val).trace • (1 : Mat2) := by
  have ha : A.val 1 1 = -A.val 0 0 :=
    eq_neg_of_add_eq_zero_right (by simpa only [trace_fin_two] using traceless A)
  have hb : B.val 1 1 = -B.val 0 0 :=
    eq_neg_of_add_eq_zero_right (by simpa only [trace_fin_two] using traceless B)
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ha, hb] <;> ring

/-- Przemienność z jednostkową osią jest równoważna równoległości. -/
theorem parallel_to_axis (L B : Color) (hL : L.val * L.val = 1)
    (hc : L.val * B.val = B.val * L.val) : B = trPair L.val B.val • L := by
  have ht : star (L.val * B.val).trace = (L.val * B.val).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, herm, herm, hc]
  have he := traceless_anticommutator L B
  rw [← hc, ← two_smul ℂ] at he
  have hp : L.val * B.val = (trPair L.val B.val : ℂ) • (1 : Mat2) := by
    apply (smul_right_inj (two_ne_zero : (2 : ℂ) ≠ 0)).mp
    rw [he, smul_smul, trPair, Complex.ofReal_div, Complex.ofReal_ofNat, star_fixed_real ht,
      mul_div_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)]
  apply Subtype.ext
  change B.val = (trPair L.val B.val) • L.val
  calc
    B.val = L.val * (L.val * B.val) := by rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
    _ = _ := by rw [hp, Matrix.mul_smul, Matrix.mul_one, Complex.coe_smul]

/-- Warunek działania niezależnego czynnika na rzeczywistym tryplecie. -/
def AdjointEquivariant (T : Color → Color) : Prop :=
  ∀ (G : Mat2) (hG : IsSU2Mat G) (A : Color),
    T (adj (adjoint_unitary hG) A) = adj (adjoint_unitary hG) (T A)

/-- Nie wymagamy izometrii odległości między dwiema różnymi konfiguracjami. -/
def PreservesLength (T : Color → Color) : Prop :=
  ∀ A, trPair (T A).val (T A).val = trPair A.val A.val

theorem adjoint_axis_fixed {G : Mat2} (hG : IsSU2Mat G) (A : Color) :
    adj (adjoint_unitary hG) A = A ↔ G * A.val = A.val * G := by
  constructor
  · intro h
    have e : G * A.val * Gᴴ = A.val := congrArg Subtype.val h
    have he := congrArg (fun M => M * G) e
    simpa only [Matrix.mul_assoc, hG.1, Matrix.mul_one] using he
  · intro h
    apply Subtype.ext
    change G * A.val * Gᴴ = A.val
    rw [h, Matrix.mul_assoc, hG.2.1, Matrix.mul_one]

theorem adjoint_parallel {T : Color → Color} (h : AdjointEquivariant T)
    (L : Color) (hL : L.val * L.val = 1) (c : ℝ) :
    T (c • L) = trPair L.val (T (c • L)).val • L := by
  have hg : IsSU2Mat (Complex.I • L.val) := by
    simpa [turn] using turn_su2 L.property hL (Real.pi / 2)
  have ha : adj (adjoint_unitary hg) (c • L) = c • L := by
    apply (adjoint_axis_fixed hg _).mpr
    rw [Submodule.coe_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_comm]
  have he := h _ hg (c • L)
  rw [ha] at he
  have hc := (adjoint_axis_fixed hg _).mp he.symm
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_right_inj Complex.I_ne_zero] at hc
  exact parallel_to_axis _ _ hL hc

theorem adjoint_sign {T : Color → Color} (h : AdjointEquivariant T)
    (hn : PreservesLength T) (A : Color) : T A = A ∨ T A = -A := by
  obtain ⟨c,M,hM,hs,he⟩ := generator_unit_axis (K := A.val) A.property
  let L : Color := ⟨M,hM⟩
  have ha : A = c • L := by
    apply Subtype.ext
    exact he.trans (Complex.coe_smul c L.val)
  have hl : trPair L.val L.val = 1 := by
    change (M * M).trace.re / 2 = 1
    rw [hs, trace_fin_two]
    norm_num
  let d := trPair L.val (T A).val
  have hb : T A = d • L := by
    unfold d
    rw [ha]
    exact adjoint_parallel h L hs c
  have heq := hn A
  rw [hb, ha, Submodule.coe_smul, Submodule.coe_smul, trPair_smul_left, trPair_smul,
    trPair_smul_left, trPair_smul, hl, mul_one, mul_one] at heq
  have e : (d-c)*(d+c) = 0 := by linear_combination heq
  rw [hb, ha]
  rcases mul_eq_zero.mp e with hd | hd
  · left
    rw [sub_eq_zero.mp hd]
  · right
    rw [eq_neg_of_add_eq_zero_left hd]
    exact _root_.neg_smul c L

/-- Dowolne zachowujące długość działanie grupy addytywnej komutujące
z pełną reprezentacją dołączoną jest trywialne. -/
theorem adjoint_neutral {R : ℝ → Color → Color}
    (h0 : ∀ A, R 0 A = A) (ha : ∀ s t A, R (s+t) A = R s (R t A))
    (he : ∀ t, AdjointEquivariant (R t)) (hn : ∀ t, PreservesLength (R t))
    (t : ℝ) (A : Color) : R t A = A := by
  have hi (s : ℝ) : Function.Injective (R s) := by
    intro B C h
    have e := congrArg (R (-s)) h
    rwa [← ha, ← ha, neg_add_cancel, h0, h0] at e
  rw [← add_halves t, ha]
  rcases adjoint_sign (he (t/2)) (hn (t/2)) A with h | h
  · rw [h,h]
  · rw [h]
    rcases adjoint_sign (he (t/2)) (hn (t/2)) (-A) with hb | hb
    · exact hb.trans (hi _ (hb.trans h.symm))
    · exact hb.trans (neg_neg A)

/-- Wkład kanonicznego pędu Higgsa do momentu abelowego jest zerowy. -/
theorem adjoint_moment_zero {R : ℝ → Color → Color}
    (h0 : ∀ A, R 0 A = A) (ha : ∀ s t A, R (s+t) A = R s (R t A))
    (he : ∀ t, AdjointEquivariant (R t)) (hn : ∀ t, PreservesLength (R t))
    (A momentum : Color) {v : Color} (hv : HasDerivAt (fun t => R t A) v 0) :
    v = 0 ∧ trPair momentum.val v.val = 0 := by
  have e : (fun t => R t A) = fun _ => A := funext fun t => adjoint_neutral h0 ha he hn t A
  rw [e] at hv
  have hz := hv.unique (hasDerivAt_const (0 : ℝ) A)
  exact ⟨hz, by simp [hz,trPair]⟩

end SeedCore.V5.ChargeC
