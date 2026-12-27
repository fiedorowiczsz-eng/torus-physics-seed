import SeedCore.V5.Charge.ChargeCQuadratic

/-!
# Cztery próby o równych różnicach gęstości

Dla s² = t² + 1 bierzemy na jednym końcu amplitudy (s,±t),
a na drugim (t,±s). Przy każdej parze całkowity ładunek jest zero.
Zachowanie parowań między końcami wystarcza do otrzymania wektora
B z kwadratem odległości od 2t razy obrazu czystego stanu co najwyżej
osiem, jednostajnie w parametrze t.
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

variable {ι : Type} [Fintype ι] {w s t : ℝ}

/-- Dwa odpowiednio przeskalowane kwadraty usuwają niewiadome
osobne normy końców. -/
theorem four_bound (hw : 0 < w) (hs : s^2 = t^2 + 1)
    {A B C D : Multiplet ι}
    (hn : magnitude w A + magnitude w B + magnitude w C + magnitude w D ≤ 8*(s^2+t^2))
    (ha : pairing w A B = 4*s*t) (hc : pairing w C D = 4*s*t) :
    magnitude w B + magnitude w C ≤ 8*s^2 := by
  have he := add_nonneg (weighted_square hw s t A B) (weighted_square hw t s C D)
  rw [ha,hc] at he
  have hh := mul_le_mul_of_nonneg_left hn (sq_nonneg s)
  ring_nf at he
  rw [hs] at hh he ⊢
  linarith only [hh,he]

theorem four_sum (hw : 0 < w) (hs : s^2 = t^2 + 1)
    {X Y U V : Multiplet ι}
    (hx : magnitude w X + magnitude w U ≤ 2*(s^2+t^2))
    (hy : magnitude w Y + magnitude w V ≤ 2*(s^2+t^2))
    (hxu : pairing w X U = 2*s*t) (hyv : pairing w Y V = 2*s*t)
    (hxv : pairing w X V = 0) (hyu : pairing w Y U = 0) :
    magnitude w (U+V) + magnitude w (X-Y) ≤ 8*s^2 := by
  apply four_bound hw hs (A := X+Y) (D := U-V)
  · linarith only [parallelogram w X Y,parallelogram w U V,hx,hy]
  · rw [pairing_add,pairing_symm w X,pairing_symm w Y,pairing_add,pairing_add,
      pairing_symm w U X,pairing_symm w U Y,pairing_symm w V X,pairing_symm w V Y]
    linarith only [hxu,hyv,hxv,hyu]
  · rw [pairing_sub,pairing_symm w X,pairing_symm w Y,pairing_sub,pairing_sub,
      pairing_symm w U X,pairing_symm w U Y,pairing_symm w V X,pairing_symm w V Y]
    linarith only [hxu,hyv,hxv,hyu]

theorem four_error (hw : 0 < w) (hs : s^2 = t^2 + 1)
    {B C F G : Multiplet ι}
    (hfg : magnitude w F + magnitude w G ≤ 2)
    (hbc : magnitude w B + magnitude w C ≤ 8*s^2)
    (hb : pairing w B F = 2*t) (hc : pairing w C G = 2*t) :
    magnitude w (B - (2*t) • F) ≤ 8 := by
  have he (P Q : Multiplet ι) : magnitude w (P - (2*t) • Q) =
      magnitude w P + (2*t)^2 * magnitude w Q - 4*t*pairing w P Q := by
    have hh := magnitude_sub w 1 (2*t) P Q
    rw [one_smul] at hh
    linear_combination hh
  have hh := magnitude_nonneg hw (C - (2*t) • G)
  rw [he,hc] at hh
  rw [he,hb]
  rw [hs] at hbc
  linarith only [hbc,hh,mul_le_mul_of_nonneg_left hfg (sq_nonneg (2*t))]

theorem bounded_pairing (hw : 0 < w) {F Z : Multiplet ι} {b : ℝ}
    (h : ∀ t : ℝ, ∃ B, magnitude w (B - (2*t) • F) ≤ 8 ∧ pairing w B Z = 2*t*b) :
    pairing w F Z = b := by
  by_contra hn
  let c := b - pairing w F Z
  have hc : c ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  let t := (9 + magnitude w Z) / (4*c)
  obtain ⟨B,hb,hz⟩ := h t
  have he := (pairing_small hw (B - (2*t) • F) Z).1
  rw [pairing_sub,pairing_mul,hz] at he
  have ht : t * (4*c) = 9 + magnitude w Z := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hc)
  unfold c at ht
  linarith only [he,hb,ht]

end SeedCore.V5.ChargeC
