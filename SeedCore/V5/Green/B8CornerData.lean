import SeedCore.V5.Green.B8CriticalSamples
import SeedCore.V5.Green.B8CornerDynamics

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Energy

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_LinearGauss.Fourier SeedCore.V5.B8Time
open Filter Topology
open scoped RealInnerProductSpace

namespace EdgeCFL
open scoped Real

structure Choice (t : ℕ → ℝ) where
  grid : ℕ → ℕ
  grow : StrictMono grid
  apart : StrictMono (fun j => grid j / 2)
  sample : ∀ j, Sample j (grid j) (t (grid j))

namespace Choice
variable {t : ℕ → ℝ} (b : Choice t)

def key (j : ℕ) := corner (b.grid j)

theorem injective : Function.Injective b.key := by
  intro i j he
  apply b.apart.injective
  exact Int.ofNat_inj.mp (congrFun he 0)

theorem outside (j : ℕ) : -b.key j ∉ Set.range b.key := by
  rintro ⟨i,hi⟩
  have he := congrFun hi (0 : Fin 3)
  change (↑(b.grid i/2:ℕ) : ℤ) = -↑(b.grid j/2:ℕ) at he
  have := (b.sample j).large
  omega

def positive : Data3 :=
  Function.extend b.key (fun j => packet (peak (b.grid j)) (size j)) 0

def datum (k : K) := b.positive k + b.positive (-k)

theorem present (j : ℕ) : b.datum (b.key j) = packet (peak (b.grid j)) (size j) := by
  unfold datum positive
  rw [b.injective.extend_apply,Function.extend_apply' _ _ _ (b.outside j),
    Pi.zero_apply,add_zero]

theorem symmetric (k : K) : b.datum (-k) = b.datum k := by
  rw [datum,datum,neg_neg,add_comm]

theorem absent {k : K} (hk : k ∉ Set.range b.key) (hl : -k ∉ Set.range b.key) :
    b.datum k = 0 := by
  simp only [datum,positive,Function.extend_apply' _ _ _ hk,
    Function.extend_apply' _ _ _ hl,Pi.zero_apply,add_zero]

theorem cases_on (k : K) :
    b.datum k = 0 ∨ ∃ j, (k = b.key j ∨ k = -b.key j) ∧
        b.datum k = packet (peak (b.grid j)) (size j) := by
  by_cases hk : k ∈ Set.range b.key
  · obtain ⟨j,rfl⟩ := hk
    exact .inr ⟨j,.inl rfl,b.present j⟩
  by_cases hn : -k ∈ Set.range b.key
  · obtain ⟨j,hj⟩ := hn
    have hu : k = -b.key j := by rw [hj,neg_neg]
    exact .inr ⟨j,.inr hu,by rw [hu,b.symmetric,b.present]⟩
  exact .inl (b.absent hk hn)

theorem real : RealData b.datum := by
  intro k
  rw [b.symmetric]
  rcases b.cases_on k with h|⟨j,_,h⟩
  · simp [h]
  · rw [h]
    symm
    exact Prod.ext (polar_real _) (polar_real _)

theorem transverse : Transverse b.datum := by
  intro k
  have hz : polar 0 = 0 := by ext i; fin_cases i <;> simp [polar]
  rcases b.cases_on k with h|⟨j,_,h⟩ <;> simp [h,packet,pair,hz,longitudinal]

theorem frequency (j : ℕ) : freq (b.key j) = diagonal (peak (b.grid j)) := by
  funext a
  change 2*π*((↑(b.grid j/2:ℕ):ℤ):ℝ) = _
  rw [Int.cast_natCast]
  rfl

theorem raw_bound (j : ℕ) (k : K) (hk : k = b.key j ∨ k = -b.key j) :
    raw b.datum k ≤ 2*size j := by
  let p := peak (b.grid j)
  have hp : 1 ≤ p := peak_lower (b.sample j).large
  have hn : 0 < p := zero_lt_one.trans_le hp
  rcases hk with rfl|rfl
  · rw [raw,b.present,b.frequency]
    simpa only [abs_of_pos hn,abs_of_pos (size_pos j)] using
      packet_norm (p := p) (by rwa [abs_of_pos hn]) (size j)
  · have he : freq (-b.key j) = diagonal (-p) := by
      funext a
      change 2*π*((-(b.key j a):ℤ):ℝ) = -p
      rw [Int.cast_neg,mul_neg]
      exact congrArg Neg.neg (congrFun (b.frequency j) a)
    rw [raw,b.symmetric,b.present,he]
    simpa only [abs_neg,abs_of_pos hn,abs_of_pos (size_pos j)] using
      packet_norm (p := -p) (by rwa [abs_neg,abs_of_pos hn]) (size j)

end Choice

end EdgeCFL
end SeedCore.V5.B8Energy
