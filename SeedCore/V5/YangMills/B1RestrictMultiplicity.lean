import SeedCore.V5.YangMills.B1RestrictProjection
import SeedCore.V5.YangMills.B1RestrictBound
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Nieskończenie wiele sił nad każdą konfiguracją osiową

Niemożność odtworzenia siły przetrwa dołączenie dowolnej skończonej
etykiety. Energia w jednym włóknie jest nieograniczona nawet przy
ustalonym pędzie. Dowód działa również dla q = 0.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

theorem infinite_fibre (hu : normSq u = 1) (q : ℝ) {b : Fin 3} (hb : 1 < n b)
    (A E : LinkArray n) :
    ∃ B : ℕ → LinkArray n, (∀ k, embed u q (B k) = embed u q A) ∧
      Function.Injective (fun k => magnetic (B k)) ∧ ∀ R : ℝ, ∃ k, R < emEnergy (B k) E := by
  obtain ⟨a,ha⟩ := other_axis b
  obtain ⟨c,hc,m,hm⟩ := exists_invisible_step q
  let S := fun k : ℕ => spike a (0 : Sites n) (k * c)
  let B := fun k => A - S k
  have hf (k : ℕ) : flux (B k) a b 0 = flux A a b 0 - k * c := by
    simp only [B, S, flux_sub, Pi.sub_apply, spike_flux ha hb]
  refine ⟨B,?_,?_,?_⟩
  · intro k
    have hh : q * (k * c) = 2 * Real.pi * ((k * m : ℤ) : ℝ) := by
      push_cast
      linear_combination (k : ℝ) * hm
    simpa only [sub_zero] using embed_translate hu (spike_invisible hu hh a 0) A
  · intro k l he
    have hs := (magnetic_eq_iff (B k) (B l)).mp he
    have hh := congrFun (congrFun (congrFun hs a) b) 0
    rw [hf, hf, sub_right_inj, mul_left_inj' hc] at hh
    exact_mod_cast hh
  · intro R
    let x := flux A a b 0
    obtain ⟨k,hk⟩ := exists_nat_gt ((|x| + Real.sqrt |2 * R|) / |c|)
    rw [div_lt_iff₀ (abs_pos.mpr hc)] at hk
    have he : |(k : ℝ) * c| ≤ |x| + |x - k * c| := by
      simpa only [sub_sub_cancel] using abs_sub x (x - k * c)
    have hh : Real.sqrt |2 * R| < |x - k * c| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at he
      linarith
    have hs := sq_lt_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _) |>.mpr hh
    rw [Real.sq_sqrt (abs_nonneg _),sq_abs] at hs
    have hb' := flux_square_bound (B k) E a b 0
    rw [hf] at hb'
    refine ⟨k,?_⟩
    unfold x at hs
    linarith [le_abs_self (2 * R)]

theorem no_finite_repair (hu : normSq u = 1) (q : ℝ) {b : Fin 3} (hb : 1 < n b)
    {ι : Type*} [Finite ι] (label : LinkArray n → ι) (A : LinkArray n) :
    ∃ B C, embed u q B = embed u q A ∧ embed u q C = embed u q A ∧
      label B = label C ∧ magnetic B ≠ magnetic C := by
  obtain ⟨B,he,hi,_⟩ := infinite_fibre hu q hb A 0
  obtain ⟨k,l,hn,hkl⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => label (B k))
  exact ⟨B k,B l,he k,he l,hkl,fun hh => hn (hi hh)⟩

end SeedCore.V5.B1Restrict
