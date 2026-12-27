import SeedCore.V5.Charge.ChargeCWilson

/-!
# Kiedy komutowanie samo wymusza jednakowe działanie na kracie

Dla Wilsona poza m + 3r = 0 lub przy choć jednym nieparzystym okresie
nie trzeba z góry zakładać jednego endomorfizmu dla wszystkich węzłów.
Dla r = 0 analogiczny wniosek daje nieparzystość wszystkich okresów.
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
open SeedCore.L3_LatticeHodge (electro no_slope)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem constant_on_torus {α : Type*} (p : Sites n → α)
    (h : ∀ x a, p (after a x) = p x) (x : Sites n) : p x = p 0 := by
  classical
  let f : Sites n → ℝ := fun y => if p y = p 0 then 1 else 0
  have he : electro f = 0 := by
    funext a y
    simp [electro, f, h]
  simpa [f] using no_slope f he x

open scoped Fin.CommRing in
theorem torus_period (a : Fin 3) (x : Sites n) : (after a)^[n a] x = x := by
  have hk (k : ℕ) (i : Fin 3) :
      ((after a)^[k] x) i = x i + if i = a then (k : Fin (n i)) else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : i = a
      · subst i
        simp only [after,Function.update_self,ih,ite_true,Nat.cast_succ,add_assoc]
      · simp [after,h,ih]
  funext i
  by_cases h : i = a
  · subst i
    simp [hk]
  · simp [hk,h]

theorem odd_step {α : Type*} (p : Sites n → α) {a : Fin 3} (ho : Odd (n a))
    (h : ∀ x, p (after a (after a x)) = p x) (x : Sites n) : p (after a x) = p x := by
  have hk (k : ℕ) : p ((after a)^[2*k+1] x) = p (after a x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply', h, ih]
  obtain ⟨k,hk'⟩ := ho
  exact (hk k).symm.trans (congrArg p (by rw [← hk',torus_period]))

variable {Y : DiracSpinor → DiracSpinor} {m r g : ℝ} {T : Sites n → Internal}

theorem SiteBlocks.same_if_mass (h : SiteBlocks Y m r g T) (hr : r ≠ 0)
    (hm : m + 3*r ≠ 0) (x : Sites n) (a : Fin 3) : T (after a x) = T x := by
  apply LinearMap.ext
  intro X
  rw [equivariant_spin (h.colour _),equivariant_spin (h.colour x)]
  funext i
  simp only [onSpin,h.flip hr,h.mass hm]
  rfl

theorem SiteBlocks.same_if_odd (h : SiteBlocks Y m r g T) (hr : r ≠ 0)
    (ho : ∃ a : Fin 3, Odd (n a)) (x : Sites n) (a : Fin 3) : T (after a x) = T x := by
  obtain ⟨b,hb⟩ := ho
  have he := odd_step T hb (fun y => h.double_step hr y b) x
  refine Eq.trans (b := T (after b x)) ?_ he
  apply LinearMap.ext
  intro X
  rw [equivariant_spin (h.colour _),equivariant_spin (h.colour _)]
  funext i
  simp only [onSpin,h.flip hr]

/-- Po wyprowadzeniu stałości wystarcza klasyfikacja jednostajna. -/
theorem SiteBlocks.uniform (h : SiteBlocks Y m r g T)
    (he : ∀ x a, T (after a x) = T x) :
    (∀ x, T x = T 0) ∧ Blocks Y m r g (T 0) := by
  have hc := constant_on_torus T he
  refine ⟨hc,h.colour 0,fun a X => ?_,fun a X => ?_,h.local_eq 0⟩
  · exact (h.forward 0 a X).trans (by rw [hc (after a 0)])
  · exact (h.backward 0 a X).trans (by rw [hc (before a 0)])

theorem SiteSymmetry.wilson_scalar (h : SiteSymmetry Y m r g T) (hy : MixesWeyl Y)
    (hr : r ≠ 0) (hc : m + 3*r ≠ 0 ∨ ∃ a : Fin 3, Odd (n a)) :
    ∃ c : ℂ, ∀ x X, T x X = c • X := by
  obtain ⟨he,hb⟩ := h.blocks.uniform (hc.elim (h.blocks.same_if_mass hr) (h.blocks.same_if_odd hr))
  obtain ⟨c,hc'⟩ := (hb.normal hy).scalar (Or.inr (Or.inl hr))
  exact ⟨c,fun x X => by rw [he x,hc']⟩

theorem SiteBlocks.double_step_no_wilson (h : SiteBlocks Y m 0 g T)
    (x : Sites n) (a : Fin 3) : T (after a (after a x)) = T x := by
  have ha (y : Sites n) (p : DiracSpinor) :
      firstBlock (T y) (alphaSpin a p) = alphaSpin a (firstBlock (T (after a y)) p) := by
    have hh (v : DiracSpinor) : hop 0 1 a v = -Complex.I • alphaSpin a v := by
      apply Prod.ext <;> simp [hop, alphaSpin]
    apply (smul_right_inj (neg_ne_zero.mpr Complex.I_ne_zero)).mp
    rw [← map_smul, ← hh, h.spin_forward, hh]
  have hs (p : DiracSpinor) : alphaSpin a (alphaSpin a p) = p := by
    simp [alphaSpin,pauli_neg,pauli_sq]
  have he (p : DiracSpinor) := ha x (alphaSpin a p)
  apply LinearMap.ext
  intro X
  rw [equivariant_spin (h.colour _),equivariant_spin (h.colour x)]
  funext i
  simpa only [onSpin,hs,ha (after a x)] using (he (X i)).symm

theorem SiteSymmetry.odd_uniform (h : SiteSymmetry Y m r g T)
    (ho : ∀ a : Fin 3, Odd (n a)) :
    (∀ x, T x = T 0) ∧ Blocks Y m r g (T 0) := by
  apply h.blocks.uniform
  intro x a
  apply odd_step T (ho a) _ x
  intro y
  by_cases hr : r = 0
  · subst r
    exact h.blocks.double_step_no_wilson y a
  · exact h.blocks.double_step hr y a

end SeedCore.V5.ChargeC
