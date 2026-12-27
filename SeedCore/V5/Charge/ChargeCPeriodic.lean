import SeedCore.V5.Charge.ChargeCActive

/-!
# Skalarność komutantu lokalnego przy niezerowym Wilsonie

Na dowolnym torusie o samych parzystych okresach budujemy świadka
z naprzemiennym znakiem. Dzięki temu kryterium konieczne i wystarczające
dotyczy wszystkich rozmiarów, nie tylko konkretnej kraty 2×2×2.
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

def WilsonRigid (n : Fin 3 → ℕ) (b : Mode) (m r g : ℝ) : Prop :=
  m + 3*r ≠ 0 ∨ (∃ a, Odd (n a)) ∨ (b = .scalar ∧ g ≠ 0)

def paritySign {n : Fin 3 → ℕ} (x : Sites n) : ℂ :=
  (-1 : ℂ)^(x 0).val * (-1 : ℂ)^(x 1).val * (-1 : ℂ)^(x 2).val

def parityAxial {n : Fin 3 → ℕ} (x : Sites n) : Internal :=
  paritySign x • spinLift axialEnd

theorem parity_apply {n : Fin 3 → ℕ} (x : Sites n) (X : IsoSpinor) :
    parityAxial x X = paritySign x • onSpin axial X := rfl

theorem even_shift {k : ℕ} [NeZero k] (hk : ¬ Odd k) (v : Fin k) :
    (-1 : ℂ)^(v+1).val = -(-1 : ℂ)^v.val := by
  have he : (-1 : ℂ)^k = 1 := by
    obtain ⟨l,hl⟩ := (Nat.even_or_odd k).resolve_right hk
    rw [hl,← two_mul,pow_mul]
    norm_num
  rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
  by_cases hv : v.val + 1 = k
  · rw [hv,Nat.mod_self,pow_zero]
    rw [← hv,pow_succ,mul_neg_one] at he
    exact he.symm
  · rw [Nat.mod_eq_of_lt (by omega : v.val + 1 < k),pow_succ,mul_neg_one]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m r g : ℝ} {b : Mode}

theorem parity_step (he : ∀ a, ¬ Odd (n a)) (x : Sites n) (a : Fin 3) :
    paritySign (after a x) = -paritySign x := by
  fin_cases a <;> simp [paritySign,after,Function.update,even_shift (he _)]

omit [∀ a, NeZero (n a)] in
theorem parity_hermitian (x : Sites n) : HermitianCharge (parityAxial x) := by
  have hs : star (paritySign x) = paritySign x := by simp [paritySign]
  intro X Z
  have he := jrInner_tensor_adj axial_linear axial_hermitian (1 : Mat2) X Z
  rw [actSpinor_one,conjTranspose_one,actSpinor_one] at he
  rw [parity_apply,parity_apply,jrInner_smul,jrInner_smul,star_mul',hs,he]

theorem parity_not_scalar : ¬ GlobalScalar (parityAxial (n := n)) := by
  rintro ⟨c,hc⟩
  have hh := congrArg (fun X : IsoSpinor => (X 0).2.1) (hc 0 leftProbe)
  simp [parity_apply,paritySign,onSpin,axial,leftProbe] at hh

theorem parity_form (he : ∀ a, ¬ Odd (n a)) (hm : m + 3*r = 0) :
    WilsonForm m r (parityAxial (n := n)) :=
  ⟨0,paritySign,fun x X => by rw [zero_smul,zero_add,parity_apply],parity_step he,Or.inl hm⟩

theorem wilson_global (hr : r ≠ 0) (h : WilsonRigid n b m r g) {T : Sites n → Internal}
    (ht : PointwiseCommutant (massOp b) m r g T) : GlobalScalar T := by
  have hs := pointwise_iff.mp ht
  rcases h with hm | ho | ⟨rfl,hg⟩
  · exact hs.wilson_scalar (mass_mixes b) hr (Or.inl hm)
  · exact hs.wilson_scalar (mass_mixes b) hr (Or.inr ho)
  · exact ((scalar_wilson_iff hr).mp hs).resolve_right fun he => hg he.1

theorem wilson_nonscalar (hr : r ≠ 0) (h : ¬ WilsonRigid n b m r g) :
    PointwiseCommutant (massOp b) m r g (parityAxial (n := n)) ∧
      (∀ x : Sites n, HermitianCharge (parityAxial x)) ∧ ¬ GlobalScalar (parityAxial (n := n)) := by
  refine ⟨pointwise_iff.mpr ?_,parity_hermitian,parity_not_scalar⟩
  have hm : m + 3*r = 0 := Classical.byContradiction fun hn => h (Or.inl hn)
  have he (a : Fin 3) : ¬ Odd (n a) := fun ho => h (Or.inr (Or.inl ⟨a,ho⟩))
  cases b
  · exact (site_wilson_iff hr).mpr (parity_form he hm)
  · have hg : g = 0 := Classical.byContradiction fun hn => h (Or.inr (Or.inr ⟨rfl,hn⟩))
    exact (scalar_wilson_iff hr).mpr (Or.inr ⟨hg,parity_form he hm⟩)

end SeedCore.V5.ChargeC
