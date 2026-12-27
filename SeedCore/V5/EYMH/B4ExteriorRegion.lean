import SeedCore.V5.EYMH.B4GlobalOptics
import SeedCore.V5.EYMH.B4MetricSchwarzschild

/-!
The increasing exterior branch of Reissner–Nordström. The parameter
K is the coefficient of r⁻². The same formulas cover extreme and
superextreme metrics. No sign assumption on the mass is needed.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Optics
open SeedCore.V5.B4Metric Set Filter
open scoped Topology

namespace RN
variable {m K q r : ℝ}


def outside (m K : ℝ) : Set ℝ :=
  {r | 0 < r ∧ (m^2 < K ∨ m + Real.sqrt (m^2 - K) < r)}

def isotropic (m K : ℝ) : Set ℝ :=
  {q | 0 < q ∧ 0 < exteriorR m K q ∧ 0 < exteriorSlope m K q}

def radius (m K r : ℝ) : ℝ :=
  (r - m + Real.sqrt ((r-m)^2 - (m^2-K))) / 2

theorem slope_iff (hq : 0 < q) :
    0 < exteriorSlope m K q ↔ m^2 - K < 4*q^2 := by
  rw [exteriorSlope,sub_pos,div_lt_iff₀ (by positivity),one_mul]

theorem outside_iff :
    r ∈ outside m K ↔ 0 < r ∧ m^2 - K < (r - m)^2 ∧ (m^2 < K ∨ m < r) := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro (h|h)
    · exact ⟨by linarith [sq_nonneg (r-m)],Or.inl h⟩
    have hl := Real.sqrt_nonneg (m^2-K)
    have hp : m < r := by linarith
    exact ⟨(Real.sqrt_lt' (sub_pos.mpr hp)).mp (by linarith),Or.inr hp⟩
  rintro ⟨h,h₁|h₁⟩
  · exact Or.inl h₁
  exact Or.inr (by linarith [Real.sqrt_lt' (sub_pos.mpr h₁) |>.mpr h])

theorem increasing {u v : ℝ} (hu : 0 < u) (hs : 0 < exteriorSlope m K u)
    (huv : u < v) : exteriorR m K u < exteriorR m K v := by
  have hv := hu.trans huv
  have h : m^2-K < 4*u*v :=
    lt_trans ((slope_iff hu).mp hs) (by nlinarith [mul_pos hu (sub_pos.mpr huv)])
  have he : exteriorR m K v - exteriorR m K u =
      (v-u)*(4*u*v-(m^2-K))/(4*u*v) := by
    unfold exteriorR
    field_simp
    ring
  exact sub_pos.mp (he.symm ▸ div_pos (mul_pos (sub_pos.mpr huv) (sub_pos.mpr h))
    (by positivity : 0 < 4*u*v))

theorem outer_mono {u v : ℝ} (hu : u ∈ isotropic m K) (hle : u ≤ v) :
    v ∈ isotropic m K := by
  rcases hle.eq_or_lt with rfl|h
  · exact hu
  obtain ⟨hp,hr,hs⟩ := hu
  have hv := hp.trans h
  exact ⟨hv,hr.trans (increasing hp hs h),(slope_iff hv).mpr
    (by nlinarith [(slope_iff hp).mp hs])⟩

theorem inv_radius (h : r ∈ outside m K) :
    radius m K r ∈ isotropic m K ∧ exteriorR m K (radius m K r) = r := by
  obtain ⟨hr,hd,hor⟩ := outside_iff.mp h
  let z := Real.sqrt ((r-m)^2-(m^2-K))
  have hz : 0 < z := Real.sqrt_pos.mpr (sub_pos.mpr hd)
  have he : z ^ 2 = (r-m)^2-(m^2-K) := Real.sq_sqrt (sub_pos.mpr hd).le
  let q := radius m K r
  have hq : 2*q = r-m+z := by unfold q radius z; ring
  have hp : 0 < q := by
    rcases hor with h|h
    · by_contra! hle
      have hh : z ≤ -(r-m) := by linarith
      nlinarith [sq_le_sq' (show -(-(r-m)) ≤ z by linarith) hh]
    linarith
  have ha : 4*q*(r-m-q) = m^2-K := by
    have hsq := congrArg (fun x : ℝ => x^2) (show z = 2*q-(r-m) by linarith)
    nlinarith
  have hh : exteriorR m K q = r := by
    unfold exteriorR
    rw [← ha]
    field_simp
    ring
  refine ⟨⟨hp,hh.symm ▸ hr,(slope_iff hp).mpr ?_⟩,hh⟩
  rw [← ha]
  nlinarith [mul_pos hp (show 0 < 2*q-(r-m) by linarith)]

theorem radius_inv (h : q ∈ isotropic m K) :
    exteriorR m K q ∈ outside m K ∧ radius m K (exteriorR m K q) = q := by
  obtain ⟨hq,hr,hs⟩ := h
  let r := exteriorR m K q
  have ha : 4*q*(r-m-q) = m^2-K := by
    unfold r exteriorR
    field_simp
    ring
  have hz : 0 < 2*q - (r-m) := by
    apply pos_of_mul_pos_right _ hq.le
    nlinarith [(slope_iff hq).mp hs]
  have he : (r-m)^2-(m^2-K) = (2*q-(r-m))^2 := by nlinarith
  refine ⟨outside_iff.mpr ⟨hr,?_,?_⟩,?_⟩
  · exact sub_pos.mp (he.symm ▸ sq_pos_of_pos hz)
  · by_cases hm : m^2 < K
    · exact Or.inl hm
    right
    change m < r
    by_contra! hn
    nlinarith [mul_neg_of_pos_of_neg hq (show r-m-q < 0 by linarith)]
  change (r-m + Real.sqrt ((r-m)^2-(m^2-K)))/2 = q
  rw [he,Real.sqrt_sq hz.le]
  ring

end RN
end SeedCore.V5.B4Optics
