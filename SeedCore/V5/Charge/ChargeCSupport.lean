import SeedCore.V5.Charge.ChargeCStateBound

/-!
# Widmo dopuszczające wierny obraz całej orbity bez tła

Potrzebujemy podzbioru smaków z oboma znakami, dla którego wspólne
jądro wszystkich faz jest dokładnie jądrem fazy q. W konieczności
podzbiorem są obsadzone smaki jednego stanu. W konstrukcji dzielimy
go na dwie rozłączne grupy o sumach ładunków tego samego znaku
odpowiednio co q i −q.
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
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {ι : Type} {d : Model ι} {q : ℝ}

def PeriodSupport (d : Model ι) (q : ℝ) : Prop :=
  ∃ S : Finset ι, (∃ i ∈ S, ∃ j ∈ S, d.Q i * d.Q j < 0) ∧
    ∀ t, (∀ i ∈ S, phase (d.Q i) t = 1) ↔ phase q t = 1

theorem StateCode.support [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
    {F : State2 n → World n ι} (h : StateCode d q F) (hq : q ≠ 0) :
    PeriodSupport d q := by
  classical
  let s : State2 n := (((fun _ => ((1,0),0)),(fun _ => ((1,0),0))),0,0)
  have hg : twoSpeciesGauss q s.1.1 s.1.2 s.2.2 = 0 := by
    funext z
    simp [s,twoSpeciesGauss,divergence,diff]
  have hn : s.1 ≠ 0 := by
    intro he
    have hh := congrArg (fun p : DiracField n × DiracField n => (p.1 0).1.1) he
    exact one_ne_zero (show (1 : ℂ) = 0 from hh)
  obtain ⟨i,j,hij,hi,hj⟩ := h.charged_pair hq hn hg
  refine ⟨Finset.univ.filter (fun k => (F s).1.2.2 k ≠ 0),
    ⟨i,by simp [hi],j,by simp [hj],hij⟩,fun t => ?_⟩
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using h.period hn t

open scoped Classical

structure SignedGroups (d : Model ι) (q : ℝ) where
  pos : Finset ι
  neg : Finset ι
  disjoint : Disjoint pos neg
  forward : 0 < (∑ i ∈ pos, d.Q i) * q
  backward : 0 < (∑ i ∈ neg, d.Q i) * (-q)
  period : ∀ t, (∀ i ∈ pos ∪ neg, phase (d.Q i) t = 1) ↔ phase q t = 1

theorem PeriodSupport.groups (h : PeriodSupport d q) (hq : q ≠ 0) :
    Nonempty (SignedGroups d q) := by
  obtain ⟨S,⟨i,hi,j,hj,hij⟩,hp⟩ := h
  let A := S.filter fun k => 0 < d.Q k * q
  let B := S.filter fun k => d.Q k * q ≤ 0
  have he : A ∪ B = S := by
    ext k
    simp only [A,B,Finset.mem_union,Finset.mem_filter,← and_or_left]
    exact and_iff_left (lt_or_ge 0 _)
  have hm : d.Q i * q * (d.Q j * q) < 0 := by
    rw [mul_mul_mul_comm]
    exact mul_neg_of_neg_of_pos hij (mul_self_pos.mpr hq)
  have hh : (∃ k ∈ S, 0 < d.Q k * q) ∧ ∃ k ∈ S, d.Q k * q < 0 := by
    rcases mul_neg_iff.mp hm with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact ⟨⟨i,hi,ha⟩,⟨j,hj,hb⟩⟩
    · exact ⟨⟨j,hj,hb⟩,⟨i,hi,ha⟩⟩
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := hh
  refine ⟨⟨A,B,Finset.disjoint_left.mpr ?_,?_,?_,fun t => by rw [he]; exact hp t⟩⟩
  · intro k hk hk'
    exact ((Finset.mem_filter.mp hk).2).not_ge (Finset.mem_filter.mp hk').2
  · rw [Finset.sum_mul]
    exact Finset.sum_pos' (fun k hk => (Finset.mem_filter.mp hk).2.le)
      ⟨a,Finset.mem_filter.mpr ⟨ha,ha'⟩,ha'⟩
  · rw [Finset.sum_mul]
    refine Finset.sum_pos' (fun k hk => ?_) ⟨b,Finset.mem_filter.mpr ⟨hb,hb'.le⟩,?_⟩
    · rw [mul_neg,neg_nonneg]
      exact (Finset.mem_filter.mp hk).2
    · rw [mul_neg,neg_pos]
      exact hb'

variable (G : SignedGroups d q)

theorem SignedGroups.pos_nonempty : G.pos.Nonempty := by
  by_contra hn
  have he := G.forward
  rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty,zero_mul] at he
  exact lt_irrefl _ he

theorem SignedGroups.neg_nonempty : G.neg.Nonempty := by
  by_contra hn
  have he := G.backward
  rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty,zero_mul] at he
  exact lt_irrefl _ he

end SeedCore.V5.ChargeC
