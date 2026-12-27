import SeedCore.V5.Monopole.B3IntAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Rachunek różniczkowy na płaszczyźnie parametrów

Rozdzielamy pochodne wzdłuż krzywych od różniczki Frécheta potrzebnej
w twierdzeniu Greena. Wystarcza regularność klasy C².
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Int

theorem coord_continuous {X : Type*} [TopologicalSpace X] {f : X → Space}
    (h : Continuous f) (i : Fin 3) : Continuous (fun t => f t i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp h

theorem coord_deriv {f : ℝ → Space} {u : Space} {t : ℝ} (h : HasDerivAt f u t)
    (i : Fin 3) : HasDerivAt (fun r => f r i) (u i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h

theorem coord_diff {f : Plane → Space} {p : Plane} (h : DifferentiableAt ℝ f p)
    (i : Fin 3) : DifferentiableAt ℝ (fun r => f r i) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp p h

theorem tangent_of_unit {f : ℝ → Space} {u : Space} {t : ℝ} (h : HasDerivAt f u t)
    (hn : ∀ r, ‖f r‖ = 1) : tangent (f t) u := by
  have hh := h.norm_sq
  have he : (fun r => ‖f r‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext r
    rw [hn, one_pow]
  rw [he] at hh
  have heq := (mul_eq_zero.mp (hh.unique (hasDerivAt_const t (1 : ℝ)))).resolve_left
    (by norm_num)
  simpa [tangent, PiLp.inner_apply, Fin.sum_univ_three, mul_comm] using heq

theorem potential_hasDerivAt {s t : ℝ} {f g : ℝ → Space} {u w : Space}
    (hf : HasDerivAt f u t) (hg : HasDerivAt g w t) (hz : f t 2 + s ≠ 0) :
    HasDerivAt (fun r => potential s (f r) (g r)) (potentialD s (f t) u (g t) w) t := by
  have hd : HasDerivAt (fun r => minorXY (f r) (g r))
      (minorXY u (g t) + minorXY (f t) w) t := by
    convert ((coord_deriv hf 0).mul (coord_deriv hg 1)).sub
      ((coord_deriv hf 1).mul (coord_deriv hg 0)) using 1
    · rfl
    · unfold minorXY
      ring
  exact hd.div ((coord_deriv hf 2).add_const s) hz

variable {n : Plane → Space}

theorem theta_deriv (h : ContDiff ℝ 2 n) (x y : ℝ) :
    HasDerivAt (fun t => n (t, y)) (fderiv ℝ n (x, y) (1, 0)) x :=
  (h.differentiable (by norm_num) (x, y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))

theorem phi_deriv (h : ContDiff ℝ 2 n) (x y : ℝ) :
    HasDerivAt (fun t => n (x, t)) (fderiv ℝ n (x, y) (0, 1)) y :=
  (h.differentiable (by norm_num) (x, y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

theorem density_fderiv (h : ContDiff ℝ 2 n) (p : Plane) :
    density n p = det3 (n p) (fderiv ℝ n p (1, 0)) (fderiv ℝ n p (0, 1)) := by
  rw [density, (theta_deriv h p.1 p.2).deriv, (phi_deriv h p.1 p.2).deriv]

theorem density_continuous (h : ContDiff ℝ 2 n) : Continuous (density n) := by
  have hn := coord_continuous h.continuous
  have hd (v : Plane) := coord_continuous
    ((h.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := v)))
  simp_rw [funext (density_fderiv h), det3]
  exact (((hn 0).mul (((hd (1, 0) 1).mul (hd (0, 1) 2)).sub
    ((hd (1, 0) 2).mul (hd (0, 1) 1)))).add
    ((hn 1).mul (((hd (1, 0) 2).mul (hd (0, 1) 0)).sub
    ((hd (1, 0) 0).mul (hd (0, 1) 2))))).add
    ((hn 2).mul (((hd (1, 0) 0).mul (hd (0, 1) 1)).sub
    ((hd (1, 0) 1).mul (hd (0, 1) 0))))

/-- Współczynnik ściągnięcia potencjału w kierunku v. -/
def pull (s : ℝ) (n : Plane → Space) (v p : Plane) : ℝ :=
  potential s (n p) (fderiv ℝ n p v)

theorem pull_diff {s : ℝ} (h : ContDiff ℝ 2 n) {p : Plane}
    (hz : n p 2 + s ≠ 0) (v : Plane) : DifferentiableAt ℝ (pull s n v) p := by
  have hn := coord_diff (h.differentiable (by norm_num) p)
  have hc : ContDiff ℝ 1 (fderiv ℝ n) := h.fderiv_right (by norm_num)
  have hd := coord_diff ((hc.differentiable one_ne_zero p).clm_apply
    (differentiableAt_const (c := v)))
  unfold pull potential
  simp only [div_eq_mul_inv]
  exact (((hn 0).mul (hd 1)).sub ((hn 1).mul (hd 0))).mul (((hn 2).add_const s).inv hz)

theorem pull_fderiv {s : ℝ} (h : ContDiff ℝ 2 n) {p : Plane}
    (hz : n p 2 + s ≠ 0) (u v : Plane) :
    fderiv ℝ (pull s n v) p u =
      potentialD s (n p) (fderiv ℝ n p u) (fderiv ℝ n p v)
        (fderiv ℝ (fderiv ℝ n) p u v) := by
  let q : ℝ → Plane := fun t => p + t • u
  have hq : HasDerivAt q u 0 := by
    simpa [q] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add p
  have hp : q 0 = p := by simp [q]
  have hc : ContDiff ℝ 1 (fderiv ℝ n) := h.fderiv_right (by norm_num)
  have hf := (h.differentiable (by norm_num) (q 0)).hasFDerivAt.comp_hasDerivAt 0 hq
  have hg := ((hc.differentiable one_ne_zero (q 0)).hasFDerivAt.comp_hasDerivAt 0 hq).clm_apply
    (hasDerivAt_const (0 : ℝ) v)
  have hz' : n (q 0) 2 + s ≠ 0 := hp.symm ▸ hz
  have ha := (pull_diff h hz' v).hasFDerivAt.comp_hasDerivAt 0 hq
  have he := ha.unique (potential_hasDerivAt hf hg hz')
  simpa only [Function.comp_apply, hp, map_zero, add_zero] using he

/-- Różniczka zewnętrzna ściągnięcia. Wyrazy drugiego rzędu znoszą się
dzięki symetrii drugiej różniczki. -/
theorem curl_pull {s : ℝ} (h : ContDiff ℝ 2 n) (hn : ∀ p, ‖n p‖ = 1)
    (hs : s ^ 2 = 1) {p : Plane} (hz : n p 2 + s ≠ 0) :
    fderiv ℝ (pull s n (0, 1)) p (1, 0) - fderiv ℝ (pull s n (1, 0)) p (0, 1) =
      density n p := by
  have hu := tangent_of_unit (theta_deriv h p.1 p.2) (fun t => hn (t, p.2))
  have hv := tangent_of_unit (phi_deriv h p.1 p.2) (fun t => hn (p.1, t))
  have hsym := (h.contDiffAt (x := p)).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField])
  rw [pull_fderiv h hz, pull_fderiv h hz, hsym.eq (0, 1) (1, 0), density_fderiv h]
  exact potentialD_sub _ hs hz (hn p) hu hv

end SeedCore.V5.B3Int
