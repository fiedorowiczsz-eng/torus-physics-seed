import SeedCore.V5.Charge.ChargeCScalarSite

/-!
# Bez Wilsona. Przenoszenie operatora spinu po torusie

Dla r = 0 skok jest odwracalną wielokrotnością α. Na operatorach
spinu sprzężenia przez trzy macierze α komutują i są inwolucjami.
Na osiach parzystych nie ma warunku domknięcia, na nieparzystych
początkowy operator musi komutować z odpowiednią macierzą α.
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

def alphaEnd (a : Fin 3) : SpinEnd where
  toFun := alphaSpin a
  map_add' := alpha_add a
  map_smul' c p := by simp [alphaSpin,pauli_smul]

def spinFlip (a : Fin 3) (F : SpinEnd) : SpinEnd :=
  (alphaEnd a).comp (F.comp (alphaEnd a))

theorem spinFlip_apply (a : Fin 3) (F : SpinEnd) (p : DiracSpinor) :
    spinFlip a F p = alphaSpin a (F (alphaSpin a p)) := rfl

theorem spinFlip_twice (a : Fin 3) (F : SpinEnd) : spinFlip a (spinFlip a F) = F := by
  apply LinearMap.ext
  intro p
  simp only [spinFlip_apply,alpha_involution]

theorem alpha_negate (a : Fin 3) (p : DiracSpinor) :
    alphaSpin a (-p) = -alphaSpin a p := map_neg (alphaEnd a) _

theorem alpha_anti {a b : Fin 3} (hab : a ≠ b) (p : DiracSpinor) :
    alphaSpin a (alphaSpin b p) = -alphaSpin b (alphaSpin a p) := by
  have he (v : SeedPair) : pauli a (pauli b v) = -pauli b (pauli a v) :=
    eq_neg_of_add_eq_zero_left (pauli_anticomm hab v)
  simp [alphaSpin,pauli_neg,he]

theorem spinFlip_commute (a b : Fin 3) : Function.Commute (spinFlip a) (spinFlip b) := by
  intro F
  by_cases h : a = b
  · rw [h]
  apply LinearMap.ext
  intro p
  simp only [spinFlip_apply]
  rw [alpha_anti h (F _),alpha_anti h p,map_neg,alpha_negate,alpha_negate]

theorem spinFlip_fixed_iff (a : Fin 3) (F : SpinEnd) :
    spinFlip a F = F ↔ ∀ p, F (alphaSpin a p) = alphaSpin a (F p) := by
  constructor
  · intro h p
    have e := LinearMap.congr_fun h (alphaSpin a p)
    rw [spinFlip_apply,alpha_involution] at e
    exact e.symm
  · intro h
    apply LinearMap.ext
    intro p
    rw [spinFlip_apply,h,alpha_involution]

theorem spinFlip_even (a : Fin 3) (k : ℕ) (F : SpinEnd) : (spinFlip a)^[2*k] F = F := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,Function.iterate_succ_apply',
      Function.iterate_succ_apply',spinFlip_twice,ih]

theorem spinFlip_wrap {k : ℕ} [NeZero k] (i : Fin k) (a : Fin 3) (F : SpinEnd)
    (h : Odd k → spinFlip a F = F) :
    (spinFlip a)^[(i+1).val] F = spinFlip a ((spinFlip a)^[i.val] F) := by
  rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
  by_cases hk : i.val + 1 = k
  · rw [hk,Nat.mod_self,Function.iterate_zero_apply,← Function.iterate_succ_apply' (spinFlip a),
      Nat.succ_eq_add_one,hk]
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨l,hl⟩ := he
      rw [hl,← two_mul,spinFlip_even]
    · have hF := h ho
      obtain ⟨l,hl⟩ := ho
      rw [hl,← Nat.succ_eq_add_one,Function.iterate_succ_apply',spinFlip_even,hF]
  · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < k),Function.iterate_succ_apply']

variable {n : Fin 3 → ℕ}

def latticeSpin (x : Sites n) (F : SpinEnd) : SpinEnd :=
  (spinFlip 0)^[(x 0).val] ((spinFlip 1)^[(x 1).val] ((spinFlip 2)^[(x 2).val] F))

variable [∀ a, NeZero (n a)]

theorem latticeSpin_origin (F : SpinEnd) : latticeSpin (0 : Sites n) F = F := rfl

theorem latticeSpin_step (F : SpinEnd) (h : ∀ a, Odd (n a) → spinFlip a F = F)
    (x : Sites n) (a : Fin 3) : latticeSpin (after a x) F = spinFlip a (latticeSpin x F) := by
  have e (b c : Fin 3) (k : ℕ) (L : SpinEnd) :
      spinFlip b ((spinFlip c)^[k] L) = (spinFlip c)^[k] (spinFlip b L) :=
    (spinFlip_commute b c).iterate_right k L
  fin_cases a
  · simp [latticeSpin,after,Function.update]
    apply spinFlip_wrap
    intro ho
    rw [e,e,h _ ho]
  · simp [latticeSpin,after,Function.update]
    rw [e]
    congr 1
    apply spinFlip_wrap
    intro ho
    rw [e,h _ ho]
  · simp [latticeSpin,after,Function.update]
    rw [e,e,spinFlip_wrap (x 2) 2 F (h 2)]

/-- Ta sama wartość w początku i te same równania transportu
wyznaczają to samo pole. Nie zakładamy arbitralnego wyboru drogi. -/
theorem latticeSpin_unique {F : Sites n → SpinEnd}
    (hs : ∀ x a, F (after a x) = spinFlip a (F x))
    (hf : ∀ a, Odd (n a) → spinFlip a (F 0) = F 0) (x : Sites n) :
    F x = latticeSpin x (F 0) := by
  let P (z : Sites n) := F z = latticeSpin z (F 0)
  have he (z : Sites n) (a : Fin 3) : P (after a z) = P z := by
    unfold P
    rw [hs,latticeSpin_step _ hf]
    apply propext
    exact (Function.LeftInverse.injective (spinFlip_twice a)).eq_iff
  change P x
  rw [constant_on_torus P he x]
  exact (latticeSpin_origin _).symm

end SeedCore.V5.ChargeC
