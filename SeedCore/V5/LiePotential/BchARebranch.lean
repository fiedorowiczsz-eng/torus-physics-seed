import SeedCore.V5.LiePotential.BchADisplacement
import SeedCore.V5.LiePotential.BchAClosed

/-!
# Jedyność ciągłej zmiany gałęzi na całej algebrze

Jeżeli ponowny wybór logarytmu zachowuje eksponentę dla wszystkich
danych, to jego ciągłość wymusza identyczność. Włókna centralne
rozstrzygają granice z kierunków niecentralnych. Potem ciągłość
i dyskretna długość różnicy wykluczają zmianę numeru gałęzi.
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

namespace ContinuousLift

open Filter
open scoped Topology
open SeedCore.V5.B1Restrict (axis algebra_centralizer)
variable {q : ℝ}

theorem right_regular (s : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Real.sin (s+t) ≠ 0 := by
  by_cases hs : Real.sin s = 0
  · have hc : Real.cos s ≠ 0 := by
      intro h
      have hh := Real.sin_sq_add_cos_sq s
      rw [hs,h] at hh
      norm_num at hh
    have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, t < Real.pi :=
      (gt_mem_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds
    have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
    filter_upwards [hl,hu] with t hp ht
    rw [Real.sin_add,hs,zero_mul,zero_add]
    exact mul_ne_zero hc (Real.sin_pos_of_pos_of_lt_pi hp ht).ne'
  · have hc : Continuous (fun t : ℝ => Real.sin (s+t)) := by fun_prop
    exact (hc.continuousAt.continuousWithinAt.tendsto.eventually
      (eventually_ne_nhds (show Real.sin (s+0) ≠ 0 by simpa using hs)))

variable {F : Color → Color}

theorem preserves_axis (hq : q ≠ 0) (hc : Continuous F)
    (hl : ∀ A, link q (F A) = link q A) {u : SeedPair} (hu : normSq u = 1) (r : ℝ) :
    Commute (F (r • fromSeed u)).val (blochHiggs u) := by
  let Z := fun t : ℝ => (r+t/q) • fromSeed u
  have he : Continuous (fun t => (F (Z t)).val) :=
    continuous_subtypeVal.comp (hc.comp (by unfold Z; fun_prop))
  have ht : Tendsto (fun t => (F (Z t)).val) (𝓝[>] (0 : ℝ)) (𝓝 (F (r • fromSeed u)).val) := by
    have hh := (he.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [Z,zero_div,add_zero] using hh
  change _ * _ = _ * _
  refine tendsto_nhds_unique_of_eventuallyEq (ht.mul tendsto_const_nhds)
    (tendsto_const_nhds.mul ht) ?_
  filter_upwards [right_regular (q*r)] with t h
  have hF := self_commutes_link q (F (Z t))
  rw [hl,show link q (Z t) = hopfRot (q*r+t) u by
    unfold Z; rw [link_axis hu,mul_add,mul_div_cancel₀ _ hq],
    commute_hopf_iff hu h] at hF
  exact hF.eq

theorem fixes_zero (hq : q ≠ 0) (hc : Continuous F)
    (hl : ∀ A, link q (F A) = link q A) : F 0 = 0 := by
  have hn := preserves_axis hq hc hl north_unit 0
  have ht := preserves_axis hq hc hl tilt_unit 0
  rw [zero_smul] at hn ht
  exact common_axis_zero hn ht

theorem difference (hq : q ≠ 0) (hc : Continuous F)
    (hl : ∀ A, link q (F A) = link q A) (A : Color) : link q (F A - A) = 1 := by
  obtain ⟨u,hu,t,rfl⟩ := axis_of_color A
  have he : Commute (F (t • fromSeed u)).val (-(t • fromSeed u)).val := by
    rw [Submodule.coe_neg,Submodule.coe_smul]
    exact ((preserves_axis hq hc hl hu t).smul_right t).neg_right
  rw [sub_eq_add_neg,link_add q he,hl,link_neg_eq,(link_su2 q _).2.1]

theorem period_bound (hq : q ≠ 0) {A : Color} (hl : link q A = 1) (hn : A ≠ 0) :
    4 * Real.pi^2 ≤ q^2 * lengthSq A := by
  obtain ⟨u,hu,r,rfl⟩ := axis_of_color A
  rw [link_axis hu,← show hopfRot 0 u = 1 by simp [hopfRot]] at hl
  obtain ⟨k,hk⟩ := (hopf_eq_iff_mod hu _ _).mp hl
  have hne : k ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero,mul_zero,sub_zero] at hk
    exact hn (by rw [(mul_eq_zero.mp hk).resolve_left hq,zero_smul])
  rw [lengthSq,axial_length hu,← mul_pow]
  rw [sub_zero] at hk
  rw [hk]
  linarith only [mul_le_mul_of_nonneg_right (Displacement.int_square hne) (sq_nonneg Real.pi)]

theorem over_identity (hq : q ≠ 0) (hc : Continuous F)
    (hl : ∀ A, link q (F A) = link q A) (A : Color) : F A = A := by
  let d := fun t : ℝ => q^2 * lengthSq (F (t • A) - t • A)
  have hd : Continuous d := by
    simp only [d,lengthSq,trPair_color]
    fun_prop
  have hz : d 0 = 0 := by simp [d,fixes_zero hq hc hl,lengthSq,trPair]
  have hp := sq_pos_of_pos Real.pi_pos
  by_contra hn
  have hh : Real.pi^2 ≤ d 1 := by
    simp only [d,one_smul]
    exact le_trans (by linarith) (period_bound hq (difference hq hc hl A) (sub_ne_zero.mpr hn))
  obtain ⟨t,ht⟩ := intermediate_value_univ 0 1 hd
    (show Real.pi^2 ∈ Set.Icc (d 0) (d 1) from ⟨by linarith,hh⟩)
  have ht' : F (t • A) - t • A ≠ 0 := by
    intro he
    unfold d at ht
    rw [he,show lengthSq 0 = 0 by simp [lengthSq,trPair],mul_zero] at ht
    exact hp.ne ht
  have hhi : 4 * Real.pi^2 ≤ d t := period_bound hq (difference hq hc hl _) ht'
  linarith

end ContinuousLift

end SeedCore.V5.BchA
