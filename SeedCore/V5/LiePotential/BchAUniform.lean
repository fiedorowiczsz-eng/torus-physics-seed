import SeedCore.V5.LiePotential.BchAInfimum

/-!
# Jedna para czystych konfiguracji dla wszystkich niezerowych ładunków

Dla ustalonej zmiany ram g wybieramy świadka przy q = 1. Przeskalowanie
potencjału przez 1/q zachowuje projekcję i przenosi dolną granicę kosztu
na dowolny niezerowy ładunek obu znaków. Obie zwarte ramy i dodatnia
stała w oszacowaniu pozostają te same.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {q : ℝ} {a b : Fin 3} {g : Gauge n}

theorem scale_link (q r : ℝ) (A : Color) : link q (r • A) = link (q*r) A := by
  rw [link,link,Submodule.coe_smul,real_scale,smul_smul,Complex.ofReal_mul,mul_right_comm]

omit [∀ i, NeZero (n i)] in
theorem scale_project (q r : ℝ) (A : Potential n) : project q (r • A) = project (q*r) A :=
  funext fun _ => funext fun _ => scale_link _ _ _

theorem scale_gradient (r : ℝ) (f : Sites n → Color) :
    gradient (r • f) = r • gradient f := by
  funext i x
  simp only [gradient,Pi.smul_apply,smul_sub]

theorem scale_energy (r : ℝ) (A : Potential n) : energy (r • A) = r^2 * energy A := by
  have he (i j : Fin 3) (x : Sites n) : curl (r • A) i j x = r • curl A i j x := by
    simp only [curl,Pi.smul_apply,smul_sub,smul_add]
  simp only [energy,he,Submodule.coe_smul,trPair_smul_left,trPair_smul,
    SeedCore.V5.B1Restrict.faceSum,← Finset.mul_sum,sq,mul_assoc,mul_div_assoc]

theorem lift_scaled (hq : q ≠ 0) {k : Gauge n} {f : Sites n → Color}
    (hk : Lifts 1 k 0 (gradient f)) : Lifts q k 0 (gradient (q⁻¹ • f)) := by
  have hz : project q (0 : Potential n) = project 1 0 := by
    funext i x
    simp [project,link_zero]
  rw [Lifts,scale_gradient,scale_project,mul_inv_cancel₀ hq,hz]
  exact hk

theorem bound_transfer (hq : q ≠ 0) {f : Sites n → Color} {d : ℝ}
    (h : ∀ B, Lifts 1 g (gradient f) B → d ≤ 1^2 * energy B)
    {B : Potential n} (hB : Lifts q g (gradient (q⁻¹ • f)) B) : d ≤ q^2 * energy B := by
  have hl : Lifts 1 g (gradient f) (q • B) := by
    rw [Lifts,scale_project,one_mul]
    rw [Lifts,scale_gradient,scale_project,mul_inv_cancel₀ hq] at hB
    exact hB
  simpa only [one_pow,one_mul,scale_energy] using h _ hl

/-- Dwie czynne osie wystarczają. Nie zakładamy ograniczenia logarytmów,
ciągłości transformacji ani prawa wyboru nowych pędów. -/
theorem uniform_full_flat (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (hn : ¬ ∀ x, g.val x = g.val 0) :
    ∃ (f : Sites n → Color) (k m : Gauge n) (d : ℝ), 0 < d ∧
      (∀ x, m.val x = g.val x * k.val x) ∧ ∀ q : ℝ, q ≠ 0 →
      let A := gradient (q⁻¹ • f)
      energy A = 0 ∧ Lifts q k 0 A ∧ (∃ B, Lifts q g A B) ∧
      ∀ B, Lifts q g A B → Lifts q m 0 B ∧ d ≤ q^2 * energy B ∧
        ∀ (c : Couplings) (Φ : Scalar n) (Ψ : DoubletField n) (r : Mom n),
          d ≤ q^2 * (total q c B (moveHiggs g Φ) (moveSpin g Ψ) r - total q c A Φ Ψ 0) := by
  obtain ⟨f,k,d,hd,hk,hf⟩ := infimum_gap (q := 1) one_ne_zero hab ha hb hn
  let m : Gauge n := ⟨fun x => g.val x * k.val x,fun x => su2_mul (g.property x) (k.property x)⟩
  refine ⟨f,k,m,d,hd,fun _ => rfl,?_⟩
  intro q hq A
  have hA := lift_scaled hq hk
  have he : energy A = 0 := gradient_zero _
  refine ⟨he,hA,lift_exists hq _ _,?_⟩
  intro B hB
  have hl := bound_transfer hq hf hB
  refine ⟨composition (fun _ => rfl) hA hB,hl,?_⟩
  intro c Φ Ψ r
  rw [total_change hB,he,sub_zero,kinetic,kinetic,map_zero,zero_div,sub_zero]
  exact hl.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (div_nonneg (metric_nonneg r) (by norm_num))) (sq_nonneg q))

end SeedCore.V5.BchA
