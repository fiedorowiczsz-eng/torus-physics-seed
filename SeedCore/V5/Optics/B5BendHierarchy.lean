import SeedCore.V5.Optics.B5BendResults
import SeedCore.V5.Optics.B5BendPPN
import SeedCore.V5.Optics.B5BendSchwarzschild
import SeedCore.V5.Optics.B5BendWeak

/-!
# Distinct exact predictions at the same impact

The inequality between the three bent trajectories is valid on their
entire common exterior scattering domain. Its proof uses pointwise
order of indices and logarithmic derivatives, independently of any
small-parameter estimate.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_BargmannCounterexampleAndOpticsLink
open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_CFLInstabilityAndNonlinearFermat
open SeedCore.L5_UnifiedEYMHPlebanski

def strength (n dn : ℝ → ℝ) (r : ℝ) : ℝ := -(r * dn r) / n r

namespace Outer

variable {n dn m dm : ℝ → ℝ} {b : ℝ} (A : Outer n dn b) (B : Outer m dm b)

theorem radius_lt (h : ∀ r, A.cut < r → m r < n r) (q : ℝ) : A.radius q < B.radius q := by
  by_cases hr : A.radius q < B.cut
  · exact hr.trans (B.radius_gt q)
  apply (B.opt_strict.lt_iff_lt (le_of_not_gt hr) (B.radius_gt q).le).mp
  rw [B.radial_eq, ← A.radial_eq]
  exact mul_lt_mul_of_pos_left (h _ (A.radius_gt q)) (A.radius_pos q)

theorem strength_eq (q : ℝ) :
    strength n dn (A.radius q) = 1 - slope n dn (A.radius q) / n (A.radius q) := by
  unfold strength slope
  field_simp [(A.n_pos (A.radius_gt q).le).ne']
  ring

theorem angle_order (h : ∀ r, A.cut < r → m r < n r)
    (g : ∀ r R, A.cut < r → r < R → strength m dm R < strength n dn r) :
    B.angle < A.angle := by
  apply strict_integral B.kernel_integrable A.kernel_integrable
  intro q
  apply mul_lt_mul_of_pos_left _ (weight_pos q)
  have he := g _ _ (A.radius_gt q) (A.radius_lt B h q)
  rw [B.strength_eq, A.strength_eq, sub_lt_sub_iff_left] at he
  have hp := div_pos (A.slope_pos (A.radius_gt q).le) (A.n_pos (A.radius_gt q).le)
  have hi := one_div_lt_one_div_of_lt hp he
  rw [one_div_div, one_div_div, ← A.gain_add_one, ← B.gain_add_one] at hi
  linarith

end Outer

namespace Hierarchy

variable {M b r : ℝ}

private theorem reg (hM : 0 < M) (hr : M / 2 < r) :
    0 < r ∧ 0 < M / (2 * r) ∧ M / (2 * r) < 1 := by
  have hp : 0 < r := by linarith
  exact ⟨hp, by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem schw_strength (hM : 0 < M) (hr : M / 2 < r) :
    let t := M / (2 * r)
    strength (schwIndex M) (schwIndexRadialDeriv M) r = 2 * t * (2 - t) / (1 - t ^ 2) := by
  intro t
  obtain ⟨hp, ht, hu⟩ := reg hM hr
  have hh : 0 < 1 - t := sub_pos.mpr hu
  have hn : 0 < 1 + t := by unfold t; positivity
  have hd : 0 < 1 - t ^ 2 := by unfold t; nlinarith
  rw [strength, schwIndex_explicit, schwIndexRadialDeriv,
    show M / r ^ 2 = 2 * t / r by unfold t; ring]
  change -(r * (-(2 * t / r) * (1 + t) ^ 2 * (2 - t) / (1 - t) ^ 2)) /
    ((1 + t) ^ 3 / (1 - t)) = 2 * t * (2 - t) / (1 - t ^ 2)
  field_simp
  ring

theorem weak_strength (hM : 0 < M) (hr : M / 2 < r) :
    let t := M / (2 * r)
    strength (weakOpticalIndex 1 M) (weakGradient 1 M) r = 4 * t / (1 + 4 * t) := by
  intro t
  obtain ⟨hp, ht, _⟩ := reg hM hr
  rw [strength, weakOpticalIndex, weakGradient,
    show (1 + 1) * M / r = 4 * t by unfold t; ring,
    show -((1 + 1) * M) / r ^ 2 = -(4 * t / r) by unfold t; ring,
    mul_neg, mul_div_cancel₀ _ hp.ne', neg_neg]

theorem ppn_strength (hM : 0 < M) (hr : 2 * M < r) :
    let t := M / (2 * r)
    strength (PPN.index M) (PPN.gradient M) r = 4 * t / (1 - 16 * t ^ 2) := by
  intro t
  have hp : 0 < r := by linarith
  have hd : 0 < r - 2 * M := sub_pos.mpr hr
  have ht : 0 < t := by unfold t; positivity
  have hu : t < 1 / 4 := (div_lt_iff₀ (by positivity : 0 < 2 * r)).mpr (by linarith)
  have hh : 0 < 1 - 16 * t ^ 2 := by nlinarith
  have hg : PPN.gradient M r = -(2 * M) / ((r - 2 * M) ^ 2 * PPN.index M r) := by
    change PPN.Family.gradient 1 M r = _
    rw [PPN.Family.gradient_eq hM hr, show (1 : ℝ) + 1 = 2 by norm_num, neg_mul]
  calc
    _ = r * (2 * M) / ((r - 2 * M) ^ 2 * PPN.index M r ^ 2) := by
      have hv : 0 < PPN.index M r := zero_lt_one.trans_le (PPN.index_ge hM hr)
      rw [strength, hg]
      field_simp
    _ = _ := by
      rw [PPN.index_sq hM hr]
      have h : 0 < r + 2 * M := by positivity
      have he : 0 < (r - 2 * M) ^ 2 * ((r + 2 * M) / (r - 2 * M)) := by positivity
      rw [div_eq_div_iff he.ne' hh.ne']
      unfold t
      field_simp
      ring

theorem schw_index_gt (hM : 0 < M) (hr : M / 2 < r) :
    weakOpticalIndex 1 M r < schwIndex M r := by
  obtain ⟨_, ht, hu⟩ := reg hM hr
  rw [weakOpticalIndex, show (1 + 1) * M / r = 4 * (M / (2 * r)) by ring,
    schwIndex_explicit, lt_div_iff₀ (sub_pos.mpr hu)]
  nlinarith [show 0 < (M / (2 * r)) ^ 3 by positivity]

theorem ppn_index_gt (hM : 0 < M) (hr : 2 * M < r) :
    schwIndex M r < PPN.index M r := by
  let t := M / (2 * r)
  have hp : 0 < r := by linarith
  have ht : 0 < t := by unfold t; positivity
  have hu : t < 1 / 4 := (div_lt_iff₀ (by positivity : 0 < 2 * r)).mpr (by linarith)
  have hn : 0 < 1 - t := by linarith
  have hd : 0 < 1 - 4 * t := by linarith
  have he : PPN.index M r ^ 2 = (1 + 4 * t) / (1 - 4 * t) := by
    rw [PPN.index_sq hM hr, div_eq_div_iff (sub_pos.mpr hr).ne' hd.ne']
    unfold t
    field_simp
    ring
  have hh : schwIndex M r ^ 2 < PPN.index M r ^ 2 := by
    rw [he, schwIndex_explicit, div_pow]
    change ( (1 + t) ^ 3 ) ^ 2 / (1 - t) ^ 2 < (1 + 4 * t) / (1 - 4 * t)
    rw [div_lt_div_iff₀ (sq_pos_of_pos hn) hd, ← sub_pos]
    rw [show (1 + 4 * t) * (1 - t) ^ 2 - ((1 + t) ^ 3) ^ 2 * (1 - 4 * t) =
       2 * t ^ 2 + 44 * t ^ 3 + 65 * t ^ 4 + 54 * t ^ 5 + 23 * t ^ 6 + 4 * t ^ 7 by ring]
    positivity
  nlinarith [PPN.index_ge hM hr]

theorem weak_lt_schw (hM : 0 < M) (S : Outer (schwIndex M) (schwIndexRadialDeriv M) b)
    (W : Outer (weakOpticalIndex 1 M) (weakGradient 1 M) b) (hc : M / 2 ≤ S.cut) :
    W.angle < S.angle := by
  apply S.angle_order W (fun _ hr => schw_index_gt hM (hc.trans_lt hr))
  intro r R hr hR
  have h := hc.trans_lt hr
  obtain ⟨hp, ht, hu⟩ := reg hM h
  have he := div_lt_div_of_pos_left hM (show 0 < 2 * r by positivity)
    (show 2 * r < 2 * R by linarith)
  rw [weak_strength hM (h.trans hR), schw_strength hM h]
  let t := M / (2 * r)
  let u := M / (2 * R)
  have hu' : 0 < u := (reg hM (h.trans hR)).2.1
  have ht' : 0 < t := ht
  have ht₁ : t < 1 := hu
  have h₁ : 4 * u / (1 + 4 * u) < 4 * t / (1 + 4 * t) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    change u < t at he
    linarith
  refine h₁.trans ?_
  change 4 * t / (1 + 4 * t) < 2 * t * (2 - t) / (1 - t ^ 2)
  rw [div_lt_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith [mul_pos (sq_pos_of_pos ht') (show 0 < 14 - 4 * t by linarith)]

theorem schw_lt_ppn (hM : 0 < M) (A : Outer (PPN.index M) (PPN.gradient M) b)
    (S : Outer (schwIndex M) (schwIndexRadialDeriv M) b) (hc : 2 * M ≤ A.cut) :
    S.angle < A.angle := by
  apply A.angle_order S (fun _ hr => ppn_index_gt hM (hc.trans_lt hr))
  intro r R hr hR
  have h := hc.trans_lt hr
  have hp : 0 < r := by linarith
  have h' : M / 2 < R := by linarith
  rw [schw_strength hM h', ppn_strength hM h]
  let t := M / (2 * r)
  let u := M / (2 * R)
  have hu : 0 < u := (reg hM h').2.1
  have he : u < t := div_lt_div_of_pos_left hM (by positivity) (by linarith)
  have ht : t < 1 / 4 := (div_lt_iff₀ (by positivity : 0 < 2 * r)).mpr (by linarith)
  change 2 * u * (2 - u) / (1 - u ^ 2) < 4 * t / (1 - 16 * t ^ 2)
  exact div_lt_div₀ (by nlinarith [sq_nonneg u]) (by nlinarith) (by linarith) (by nlinarith)

/-- Strict ordering all the way down to the largest of the three capture
thresholds. No third-order constants enter the proof. -/
theorem ordering (hM : 0 < M) {A : Outer (PPN.index M) (PPN.gradient M) b}
    {S : Outer (schwIndex M) (schwIndexRadialDeriv M) b}
    {W : Outer (weakOpticalIndex 1 M) (weakGradient 1 M) b}
    (hc : 2 * M ≤ A.cut) (hs : M / 2 ≤ S.cut) (P : Ray A) (Q : Ray S) (R : Ray W) :
    (∫ x, deflectionIntegrand 1 M b x) < (∫ s, R.rate s) ∧
    (∫ s, R.rate s) < (∫ s, Q.rate s) ∧ (∫ s, Q.rate s) < (∫ s, P.rate s) := by
  have hk : 0 < (1 + 1) * M := by positivity
  have hw : (1 + 1) * M < b := sub_pos.mp (by rw [← Weak.turn_eq W]; exact W.radius_pos 0)
  have h := (Weak.remainder W hk.le hw R).1
  have hp := div_pos hk W.hb
  refine ⟨?_, ?_, ?_⟩
  · linarith [show 0 < π / 2 * ((1 + 1) * M / b) ^ 2 by positivity,
      show 0 < 4 / 3 * ((1 + 1) * M / b) ^ 3 by positivity]
  · rw [R.rotation_integral.2, Q.rotation_integral.2]
    exact weak_lt_schw hM S W hs
  · rw [Q.rotation_integral.2, P.rotation_integral.2]
    exact schw_lt_ppn hM A S hc

end Hierarchy
end SeedCore.V5.B5Bend
