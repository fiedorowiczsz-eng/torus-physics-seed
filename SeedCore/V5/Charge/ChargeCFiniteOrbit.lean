import SeedCore.V5.Charge.ChargeCHiggs

/-!
# Działanie grupy addytywnej na skończonej orbicie

Na skończonej orbicie B(t) jest potęgą B(t/k), gdzie k jest rzędem
grupy permutacji orbity. Dla trypletu wystarczy energia na jednej osi
kwadratowa w kwadracie amplitudy, z niezerowym wkładem przestrzennym.
Nie jest potrzebna ciągłość działania ani dodatnia stała potencjału.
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

theorem finite_orbit_fixed {α : Type} {B : ℝ → α → α} (h0 : ∀ X, B 0 X = X)
    (ha : ∀ s t X, B (s+t) X = B s (B t X)) (X : α)
    (hf : (Set.range fun s => B s X).Finite) (t : ℝ) : B t X = X := by
  classical
  let Ω := Set.range fun s => B s X
  let : Fintype Ω := hf.fintype
  let act (s : ℝ) (Y : Ω) : Ω := ⟨B s Y.val,by
    obtain ⟨v,hv⟩ := Y.property
    exact ⟨s+v,(ha s v X).trans (congrArg (B s) hv)⟩⟩
  let p (s : ℝ) : Equiv.Perm Ω :=
    ⟨act s,act (-s),fun Y => Subtype.ext (show B (-s) (B s Y.val) = Y.val by
      rw [← ha,neg_add_cancel,h0]),fun Y => Subtype.ext
        (show B s (B (-s) Y.val) = Y.val by rw [← ha,add_neg_cancel,h0])⟩
  have hp (s : ℝ) (j : ℕ) (Y : Ω) : ((p s ^ j) Y).val = B (j * s) Y.val := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      change B s ((p s ^ j) Y).val = _
      rw [ih,← ha,Nat.cast_succ,add_mul,one_mul,add_comm]
  let k := Fintype.card (Equiv.Perm Ω)
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Equiv.Perm Ω)).ne'
  have e := hp (t / k) k ⟨X,0,h0 X⟩
  have he : p (t / k) ^ k = 1 := pow_card_eq_one
  rw [he,mul_div_cancel₀ _ hk] at e
  exact e.symm

/-- Dwie możliwe wartości kwadratu amplitudy. Również dla λ = 0,
gdy dodatnia energia przestrzenna daje tylko jedną możliwość. -/
theorem quartic_levels {lam v d a : ℝ} (hd : 0 < d) {f : ℝ → ℝ}
    (h : ∀ s, d*(f s)^2 + lam*((f s)^2-v^2)^2 = d*a^2 + lam*(a^2-v^2)^2) :
    ∃ b : ℝ, ∀ s, (f s)^2 = a^2 ∨ (f s)^2 = b^2 := by
  have he (s : ℝ) : (f s)^2 = a^2 ∨ d + lam*((f s)^2 + a^2 - 2*v^2) = 0 := by
    rw [← sub_eq_zero,← mul_eq_zero]
    linear_combination h s
  by_cases hh : ∀ s, (f s)^2 = a^2
  · exact ⟨a,fun s => Or.inl (hh s)⟩
  obtain ⟨t,ht⟩ := not_forall.mp hh
  have hz := (he t).resolve_left ht
  have hl : lam ≠ 0 := by
    intro hn
    rw [hn,zero_mul,add_zero] at hz
    exact hd.ne' hz
  refine ⟨f t,fun s => (he s).imp_right fun hs => ?_⟩
  have hw := mul_left_cancel₀ hl (add_left_cancel (hs.trans hz.symm))
  linarith only [hw]

theorem adjoint_energy_fixed {B : ℝ → Color → Color} (h0 : ∀ A, B 0 A = A)
    (ha : ∀ s t A, B (s+t) A = B s (B t A)) (he : ∀ t, AdjointEquivariant (B t))
    (L : Color) (hL : L.val * L.val = 1) (a : ℝ) {lam v d : ℝ} (hd : 0 < d)
    (h : ∀ s,
      let c := trPair L.val (B s (a • L)).val
      d*c^2 + lam*(c^2-v^2)^2 = d*a^2 + lam*(a^2-v^2)^2)
    (t : ℝ) : B t (a • L) = a • L := by
  let f (s : ℝ) := trPair L.val (B s (a • L)).val
  obtain ⟨b,hb⟩ := quartic_levels (f := f) hd h
  have hf : ({a • L, (-a) • L, b • L, (-b) • L} : Set Color).Finite := by simp
  apply finite_orbit_fixed h0 ha
  apply hf.subset
  rintro _ ⟨s,rfl⟩
  have hs : B s (a • L) = f s • L := adjoint_parallel (he s) L hL a
  simp only [hs]
  have hs' {x y : ℝ} (eq : x^2 = y^2) : x = y ∨ x = -y := by
    rw [← sub_eq_zero,← sub_eq_zero (a := x) (b := -y),← mul_eq_zero]
    linear_combination eq
  rcases (hb s).imp hs' hs' with (e | e) | (e | e) <;> simp [e]

end SeedCore.V5.ChargeC
