import SeedCore.V5.LiePotential.BchACircle
import SeedCore.V5.LiePotential.BchANoAction

/-!
# Pojedyncze cechowanie z niecentralnym skokiem

Nad konfiguracją z łączem jednostkowym i sąsiednią krawędzią równoległą
zbiór energii jest nieprzeliczalny. Cechowanie przenoszące tę konfigurację
na same łącza niecentralne nie może zachować wszystkich tych wartości.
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

open SeedCore.V5.B1Restrict (spike axis_self)
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {q : ℝ} {a b : Fin 3}

theorem displaced (hb : 1 < n b) (x : Sites n) : after b x ≠ x := by
  intro h
  have he := congrFun h b
  rw [after, Function.update_self] at he
  have h₁ : (1 : Fin (n b)) = 0 := add_left_cancel (he.trans (add_zero _).symm)
  have h₂ := congrArg Fin.val h₁
  rw [Fin.val_one', Nat.mod_eq_of_lt hb, Fin.val_zero] at h₂
  exact Nat.one_ne_zero h₂

/-- Na drugim łączu wolno zmienić gałąź o pełny obrót wokół jego osi.
Wybór osi na pierwszym łączu jest swobodny. -/
theorem fibre_many_energies (hq : q ≠ 0) {U : Links n}
    (hu : ∀ i x, IsSU2Mat (U i x)) {x : Sites n} (hx : U a x = 1)
    (hab : b ≠ a) (hb : 1 < n b) : ¬ (fibreEnergies q U).Countable := by
  intro hc
  let y := after b x
  have hy : y ≠ x := displaced hb x
  obtain ⟨u,h,s,hs⟩ := su2_hopf (hu a y)
  let c := 2 * Real.pi / q
  let Z := c • fromSeed u
  have hn : c ≠ 0 := div_ne_zero (by positivity) hq
  have hz : Z ≠ 0 := by
    have hu' : fromSeed u ≠ 0 := by
      intro he
      have hh : trPair (fromSeed u).val (fromSeed u).val = 1 := axis_self h
      simp [he,trPair] at hh
    exact smul_ne_zero hn hu'
  obtain ⟨L,hL⟩ := project_surjective hq hu
  let A : Potential n := fun i z =>
    if i = a ∧ z = x then 0 else if i = a ∧ z = y then (s/q) • fromSeed u else L i z
  have hAx : A a x = 0 := by simp [A]
  have hAy : A a y = (s/q) • fromSeed u := by simp [A,hy]
  have hA : project q A = U := by
    funext i z
    by_cases e : i = a ∧ z = x
    · rcases e with ⟨rfl,rfl⟩
      exact (congrArg (link q) hAx).trans ((link_zero q).trans hx.symm)
    by_cases f : i = a ∧ z = y
    · rcases f with ⟨rfl,rfl⟩
      rw [project,hAy,link_axis h,mul_div_cancel₀ _ hq,hs]
    simpa only [project, A, ite_eq_right e, ite_eq_right f] using congrFun (congrFun hL i) z
  have hBx : (A + pulse a y Z) a x = 0 := by simp [pulse, spike, Ne.symm hy, hAx]
  have hsum (r s : ℝ) : r • fromSeed u + s • fromSeed u = (r+s) • fromSeed u :=
    (add_smul r s (fromSeed u)).symm
  have hB : project q (A + pulse a y Z) = U := by
    funext i z
    by_cases e : i = a ∧ z = y
    · obtain ⟨rfl,rfl⟩ := e
      rw [project, Pi.add_apply, Pi.add_apply, pulse_at, hAy, show Z = c • fromSeed u from rfl, hsum,
        link_axis h, hs]
      apply (hopf_eq_iff_mod h _ _).mpr
      exact ⟨1,by rw [mul_add,mul_div_cancel₀ _ hq,show c = 2 * Real.pi / q from rfl,
        mul_div_cancel₀ _ hq, Int.cast_one]; ring⟩
    simpa [project, pulse, spike, e] using congrFun (congrFun hA i) z
  have h₁ := countable_orthogonal h hq hAx (hA.symm ▸ hc)
  have h₂ := countable_orthogonal h hq hBx (hB.symm ▸ hc)
  rw [curlPair_add, h₁, zero_add] at h₂
  exact pulse_pair_ne hab hy hz h₂

/-- Dokładne znaczenie symetrii energii bez regularności i bez nakazu
odwracalności. Logarytmy mogą zależeć od całych danych wejściowych. -/
def Preserves (q : ℝ) (g : Gauge n) : Prop :=
  ∀ A : Potential n, ∃ B, Lifts q g A B ∧ energy B = energy A

theorem preserves_jump (hq : q ≠ 0) {g : Gauge n} (hg : Preserves q g)
    (hab : b ≠ a) (hb : 1 < n b) (x : Sites n) : jump g a x = 1 ∨ jump g a x = -1 := by
  by_contra! h
  obtain ⟨u,hu,t,ht,hJ⟩ := noncentral_hopf (jump_su2 g a x) h.1 h.2
  obtain ⟨U,hU,hx,he⟩ := source_with_identity g a x
  apply fibre_many_energies hq hU hx hab hb
  apply ((countable_full_fibre (n := n) hu hq ht).image energy).mono
  rintro _ ⟨A,hA,rfl⟩
  change project q A = U at hA
  obtain ⟨B,hB,hE⟩ := hg A
  refine ⟨B,?_,hE⟩
  rw [Lifts,hA,he,hJ] at hB
  exact hB

end SeedCore.V5.BchA
