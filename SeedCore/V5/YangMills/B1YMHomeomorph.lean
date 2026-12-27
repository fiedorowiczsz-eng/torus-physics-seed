import SeedCore.V5.YangMills.B1YMFlow
import SeedCore.V5.YangMills.B1YMStability

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.B1YM

open Set
open scoped Matrix.Norms.Frobenius

/-! Oszacowanie stabilności na zwartych przedziałach czasu i wspólna
ciągłość po czasie i danych. Dla ustalonej chwili przepływ wyznacza
homeomorfizm przestrzeni danych fizycznych. -/

theorem continuous_family {Y : Type} [PseudoMetricSpace Y] (G : ℝ → Y → Y)
    (ht : ∀ s, Continuous (fun t => G t s))
    (hl : ∀ s, ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 1 ≤ C ∧ ∀ u : Y, dist u s * C < 1 →
      ∀ t ∈ Icc (-T) T, dist (G t u) (G t s) ≤ dist u s * C) :
    Continuous (fun p : ℝ × Y => G p.1 p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨t,s⟩ ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp ((ht s).continuousAt (x := t))
    (ε/2) (half_pos hε)
  obtain ⟨C,hC,hs⟩ := hl s (1+|t|) (by positivity)
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨min (min 1 δ) (min 1 (ε/2) / C), by positivity, ?_⟩
  rintro ⟨r,u⟩ hr
  rw [Prod.dist_eq,max_lt_iff] at hr
  obtain ⟨hr1,hrδ⟩ := lt_min_iff.mp (lt_min_iff.mp hr.1).1
  have hu : dist u s * C < min 1 (ε/2) := (lt_div_iff₀ hc).mp (lt_min_iff.mp hr.2).2
  have hm : r ∈ Icc (-(1+|t|)) (1+|t|) := by
    change dist r t < 1 at hr1
    rw [Real.dist_eq] at hr1
    apply abs_le.mp
    calc |r| = |r-t+t| := by rw [sub_add_cancel]
         _ ≤ |r-t|+|t| := abs_add_le _ _
         _ ≤ 1+|t| := add_le_add hr1.le le_rfl
  have hx := lt_of_le_of_lt (hs u (lt_min_iff.mp hu).1 r hm) (lt_min_iff.mp hu).2
  exact lt_of_le_of_lt (dist_triangle (G r u) (G r s) (G t s))
    ((add_lt_add hx (hd hrδ)).trans_eq (add_halves ε))

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem flow_stability (c : Couplings) (s : Data n) (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : Data n, dist u s * C < 1 →
      ∀ t ∈ Icc (-T) T, dist (flow c t u) (flow c t s) ≤ dist u s * C := by
  obtain ⟨C,hC,h⟩ := compare_solution (X := Phase n) (F := rhs c) (rhs_smooth c)
    (z := trajectory c s) (trajectory_spec c s).2 hT
  refine ⟨C,hC,?_⟩
  intro u hu t ht
  have he := h (trajectory c u) (trajectory_spec c u).2
  rw [(trajectory_spec c u).1,(trajectory_spec c s).1,← dist_eq_norm] at he
  change dist (trajectory c u t) (trajectory c s t) ≤ dist u.val s.val * C
  rw [dist_eq_norm]
  exact he hu t ht

theorem flow_time_continuous (c : Couplings) (s : Data n) :
    Continuous (fun t => flow c t s) := by
  have he : Continuous (fun t => (flow c t s).val) :=
    continuous_iff_continuousAt.mpr fun t => (flow_equation c s t).continuousAt
  exact he.subtype_mk (fun t => (flow c t s).property)

theorem flow_joint_continuous (c : Couplings) :
    Continuous (fun p : ℝ × Data n => flow c p.1 p.2) :=
  continuous_family (flow c) (flow_time_continuous c) (flow_stability c)

theorem flow_map_continuous (c : Couplings) (t : ℝ) :
    Continuous (flow c t : Data n → Data n) :=
  (flow_joint_continuous (n := n) c).comp
    (show Continuous (fun s : Data n => (t,s)) from continuous_const.prodMk continuous_id)

def flowHomeomorph (c : Couplings) (t : ℝ) : Data n ≃ₜ Data n where
  toFun := flow c t
  invFun := flow c (-t)
  left_inv := fun s => flow_reverse c s t
  right_inv := fun s => by simpa only [neg_neg] using flow_reverse c s (-t)
  continuous_toFun := flow_map_continuous c t
  continuous_invFun := flow_map_continuous c (-t)

end SeedCore.V5.B1YM
