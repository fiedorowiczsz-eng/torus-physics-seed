import SeedCore.V5.Optics.B5Outgoing
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Stationary.Tests
open SeedCore.V5.B5Ray SeedCore.V5.B5Bend
open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalStabilityAndRemainder SeedCore.L5_CFLInstabilityAndNonlinearFermat
open SeedCore.L5_SUNConfinementAndOpticalMetric SeedCore.L5_UnifiedEYMHPlebanski
open scoped ContDiff

variable {n dn : ℝ → ℝ} {b : ℝ}

def flatRay (hb : 0 < b) : Incidence (schwIndex 0) (schwIndexRadialDeriv 0) b where
  x := id
  y := fun _ => b
  vx := fun _ => 1
  vy := fun _ => 0
  left := tendsto_id
  height := tendsto_const_nhds
  forward := tendsto_const_nhds
  transverse := tendsto_const_nhds
  law := by
    intro s
    simp only [id_eq, schwIndex, isoOpticalIndex, schwPsi, schwAlpha, schwIndexRadialDeriv,
      zero_div,add_zero,sub_zero,one_div, inv_one, one_pow,neg_zero,zero_mul,one_mul]
    exact ⟨by positivity,one_ne_zero,hasDerivAt_id' s,hasDerivAt_const _ _,
      hasDerivAt_const _ _, hasDerivAt_const _ _⟩

theorem exact_straight (hb : 0 < b) :
    let X := fun s : ℝ => (WithLp.toLp 2 ![s,b] : Plane)
    (Incoming (schwIndex 0) b X ∧ AtTurn X) ∧ outputAngle X = 0 ∧
    ∀ x : ℝ → Plane, Incoming (schwIndex 0) b x → AtTurn x → x = X := by
  intro X
  have hw : 16*0 ≤ b := by linarith
  have H := schw_model le_rfl hb hw
  have ht : Incoming (schwIndex 0) b X :=
    (incoming_iff H.outer H.normalized).mpr (to_variation H.outer H.normalized (flatRay hb))
  have hr : AtTurn X := by
    have hd := (((hasDerivAt_id' (0:ℝ)).pow 2).add_const (b^2)).sqrt
      (show (0:ℝ)^2 + b^2 ≠ 0 by positivity)
    change deriv (fun s => ‖X s‖) 0 = 0
    simp only [X,plane_norm]
    simpa using hd.deriv
  have hh := schwarzschild_stationary le_rfl hb hw
  refine ⟨⟨ht,hr⟩,?_,fun x hx hc => hh.1.unique ⟨hx,hc⟩ ⟨ht,hr⟩⟩
  simpa using (hh.2 X ht).angle.2

theorem strict_edge (M : ℝ) (hp : 0 < M) :
    ∃ x y : ℝ → Plane,
      Incoming (schwIndex M) (16*M) x ∧ AtTurn x ∧
      Incoming (PPN.index M) (16*M) y ∧ AtTurn y ∧ outputAngle x < outputAngle y := by
  have hb : 0 < 16 * M := by positivity
  obtain ⟨x, ⟨hx,tx⟩, _⟩ := (schwarzschild_stationary hp.le hb le_rfl).1
  obtain ⟨y, ⟨hy,ty⟩, _⟩ := (ppn_stationary hp.le hb le_rfl).1
  exact ⟨x,y,hx,tx,hy,ty,(comparison hp hb le_rfl hx hy).1⟩

end SeedCore.V5.B5Stationary.Tests
