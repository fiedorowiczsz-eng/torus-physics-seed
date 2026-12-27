import SeedCore.V5.Charge.ChargeCSharp
import SeedCore.V5.Unification.UniData

/-!
# Kiedy pełne więzy wspólnego modelu dopuszczają obsadzony ładunek?

Ostry wynik dla dowolnej skończonej liczby smaków i obu rodzajów
Yukawy. Konieczność płynie z samej abelowej części więzu na torusie.
Wystarczalność zachodzi z zerowymi pędami i dowolnie zadanym tłem
pól U, A i Φ. Nie wyprowadzamy stąd własności przepływu.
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

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {d : Model ι} {s : World n ι}

theorem model_net_zero (h : ∀ x, gaussR d s x = 0) :
    (∑ i, d.Q i * number (s.1.2.2 i)) = 0 := by
  have he : (∑ x, gaussR d s x) = 0 := Finset.sum_eq_zero fun x _ => h x
  simp only [gaussR, Finset.sum_sub_distrib, divergence_sum, zero_sub, neg_eq_zero,
    ← Finset.mul_sum, mul_eq_zero, d.positive.ne', false_or] at he
  rw [Finset.sum_comm] at he
  simpa only [number,Finset.mul_sum] using he

/-- Każdy zajęty smak o niezerowym ładunku potrzebuje zajętego smaku
przeciwnego znaku. Sam neutralny smak dodatkowy nie wystarcza. -/
theorem occupied_partner (h : ∀ x, gaussR d s x = 0) {i : ι}
    (hi : d.Q i ≠ 0) (hn : s.1.2.2 i ≠ 0) :
    ∃ j, d.Q i * d.Q j < 0 ∧ s.1.2.2 j ≠ 0 := by
  by_contra he
  have hnn (j : ι) : 0 ≤ d.Q i * d.Q j * number (s.1.2.2 j) := by
    by_cases hz : s.1.2.2 j = 0
    · simp [hz,number,jrDensity,diracDensity,normSq]
    · exact mul_nonneg (le_of_not_gt fun hj => he ⟨j,hj,hz⟩) (number_nonneg _)
  have ht : (∑ j, d.Q i * d.Q j * number (s.1.2.2 j)) = 0 := by
    simp only [mul_assoc, ← Finset.mul_sum,model_net_zero h,mul_zero]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).mp ht i (Finset.mem_univ _)
  exact (mul_pos (mul_self_pos.mpr hi) (jrTotalNorm_pos hn)).ne' hz

theorem balanced_charge (a b : ℝ) : charge (balancedWeyl a b) = 0 := by
  apply color_ext
  intro K
  rw [charge_pair,balanced_colour,traceless]
  simp [trPair]

theorem balanced_number (a : ℝ) : jrDensity (balancedWeyl a 0) = 2*a^2 := by
  have h (X : IsoSpinor) : jrDensity X = leftDensity X + rightDensity X := by
    simp only [jrDensity,diracDensity,leftDensity,rightDensity, Finset.sum_add_distrib]
  rw [h,(balanced_weights a 0).1,(balanced_weights a 0).2]
  ring

/-- Zerowy pęd każdego pola bosonowego. Oba więzy są spełnione
punktowo, również dla niepłaskich łączy. -/
theorem balanced_law (U : Links n) (Φ : Scalar n) (A : LinkArray n) (a : ι → ℝ)
    (ha : (∑ i, d.Q i * (2*(a i)^2)) = 0) :
    Law d ((((U,Φ),A,fun i _ => balancedWeyl (a i) 0)),0,0) := by
  constructor
  · intro x
    simp [gaussSU,covDivE,bracket,balanced_charge]
  · intro x
    simp [gaussR,balanced_number,ha,divergence,diff]

omit [∀ a, NeZero (n a)] in
theorem two_amplitudes {i j : ι} (h : d.Q i * d.Q j < 0) :
    ∃ a : ι → ℝ, (∃ k, d.Q k ≠ 0 ∧ a k ≠ 0) ∧ (∑ k, d.Q k * (2*(a k)^2)) = 0 := by
  classical
  have hn : i ≠ j := by
    rintro rfl
    exact (mul_self_nonneg _).not_gt h
  obtain ⟨a,b,hnz,he⟩ := weight_witness h.le
  let f (k : ι) := if k = i then a else if k = j then b else 0
  refine ⟨f,?_,?_⟩
  · rcases hnz with ha | hb
    · exact ⟨i, left_ne_zero_of_mul h.ne, by simpa [f] using ha⟩
    · exact ⟨j, right_ne_zero_of_mul h.ne, by simpa [f,hn.symm] using hb⟩
  · have hs (k : ι) : d.Q k * (2 * (f k)^2) =
        (if k = i then d.Q i * (2*a^2) else 0) + (if k = j then d.Q j * (2*b^2) else 0) := by
      by_cases hki : k = i
      · subst k
        simp [f, hn]
      · by_cases hkj : k = j
        · subst k
          simp [f, hn.symm]
        · simp [f,hki,hkj]
    simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, he]

/-- Kryterium istnienia naładowanej materii z oboma więzami dla
dowolnych ustalonych pól. Lewa strona wymaga zerowych pędów. -/
theorem model_charged_law_iff (d : Model ι) (U : Links n) (Φ : Scalar n) (A : LinkArray n) :
    (∃ Ψ : ι → DoubletField n, Law d (((U,Φ),A,Ψ),0,0) ∧
      ∃ i, d.Q i ≠ 0 ∧ Ψ i ≠ 0) ↔ ∃ i j, d.Q i * d.Q j < 0 := by
  constructor
  · rintro ⟨Ψ,h,i,hi,hn⟩
    obtain ⟨j,hj,_⟩ := occupied_partner h.2 hi hn
    exact ⟨i,j,hj⟩
  · rintro ⟨i,j,h⟩
    obtain ⟨a,⟨k,hk,hz⟩,ha⟩ := two_amplitudes h
    exact ⟨_,balanced_law U Φ A a ha,k,hk,fun he =>
      balanced_ne (Or.inl hz) (congrFun he 0)⟩

end SeedCore.V5.ChargeC
