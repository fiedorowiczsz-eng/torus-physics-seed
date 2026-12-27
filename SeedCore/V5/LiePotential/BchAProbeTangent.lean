import SeedCore.V5.LiePotential.BchAProbePath

/-!
# Przeszkoda nawet dla liniowego równania zmiany łączy

Wymagamy wyłącznie poprawnej pochodnej projekcji w chwili zerowej.
Sam potencjał ma być wtedy ciągły. Nie zakładamy jego pochodnej,
zgodności projekcji w innych chwilach ani zachowania energii.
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

namespace Displacement

open Mirror (X Y X_spec Y_spec)
open SeedCore.V5.B1Restrict (axis algebra_centralizer)
open Filter
open scoped Topology
variable {q : ℝ} {u : SeedPair}

/-- Przejście do granicy w przemienności z ilorazem różnicowym.
Łącze początkowe jest jednostkowe, więc również jego odjęcie
zachowuje przemienność z każdym logarytmem. -/
theorem tangent_axis {a : ℝ → Color} {Z : Color} (hc : ContinuousAt a 0)
    (hi : link q (a 0) = 1)
    (hd : HasDerivAt (fun t => link q (a t)) (Complex.I • Z.val) 0) :
    Commute Z.val (a 0).val := by
  have hp : Tendsto (fun t => (a t).val) (𝓝[≠] (0 : ℝ)) (𝓝 (a 0).val) :=
    (continuous_subtypeVal.continuousAt.comp hc).continuousWithinAt
  have hs : Tendsto (fun t : ℝ => t⁻¹ • (link q (a t) - 1)) (𝓝[≠] 0)
      (𝓝 (Complex.I • Z.val)) := by
    have ht := hd.tendsto_slope_zero
    simp only [zero_add,hi] at ht
    exact ht
  have he : Complex.I • Z.val * (a 0).val = (a 0).val * (Complex.I • Z.val) := by
    refine tendsto_nhds_unique_of_eventuallyEq (hs.mul hp) (hp.mul hs) ?_
    exact Eventually.of_forall fun t =>
      (((self_commutes_link q (a t)).sub_right (Commute.one_right _)).smul_right t⁻¹).symm.eq
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_right_inj Complex.I_ne_zero] at he
  exact he

theorem on_line (hu : normSq u = 1) {Z : Color} (hc : Commute Z.val (fromSeed u).val) :
    Z = axis u Z.val • fromSeed u := by
  apply Subtype.ext
  rw [Submodule.coe_smul,real_scale]
  exact (algebra_centralizer hu Z.property).mp hc

theorem common_axis {Z : Color} (hx : Commute Z.val (fromSeed X).val)
    (hy : Commute Z.val (fromSeed Y).val) : Z = 0 := by
  have he : trPair Z.val Z.val = 0 := by
    calc
      _ = trPair (axis X Z.val • fromSeed X).val (axis Y Z.val • fromSeed Y).val :=
        congrArg₂ trPair (congrArg Subtype.val (on_line X_spec.1 hx))
          (congrArg Subtype.val (on_line Y_spec.1 hy))
      _ = 0 := by rw [Submodule.coe_smul,Submodule.coe_smul,trPair_smul_left,trPair_smul,
        orthogonal_axes,mul_zero,mul_zero]
  by_contra hn
  exact (trPair_pos hn).ne' he

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {K : Sites n → Color}

/-- Prędkość zadaną przez końce łącza wylicza endpoint_rate. -/
def TangentAt (q : ℝ) (K : Sites n → Color) (A : Potential n) : Prop :=
  ∃ P : ℝ → Potential n, P 0 = A ∧ ContinuousAt P 0 ∧
    ∀ i x, HasDerivAt (fun t => link q (P t i x)) (velocity K (project q A) i x) 0

theorem tangent_probe (hu : normSq u = 1) (hq : q ≠ 0)
    (h : TangentAt q K (probe n q u)) (i : Fin 3) (x : Sites n) :
    Commute (K x - K (after i x)).val (fromSeed u).val := by
  by_cases hx : x = after i x
  · rw [← hx,sub_self,Submodule.coe_zero]
    exact Commute.zero_left _
  obtain ⟨P,hP,hc,hd⟩ := h
  have hp : ContinuousAt (fun t => P t i x) 0 :=
    (continuous_apply x).continuousAt.comp ((continuous_apply i).continuousAt.comp hc)
  have he : HasDerivAt (fun t => link q (P t i x))
      (Complex.I • (K x - K (after i x)).val) 0 := by
    simpa only [velocity,project,probe_link hu hq,Matrix.mul_one,Matrix.one_mul,
      Submodule.coe_sub,smul_sub] using hd i x
  have hl : link q (P 0 i x) = 1 := by rw [hP,probe_link hu hq]
  have hr : radius q i x ≠ 0 :=
    div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr (step_ne hx)) (by positivity)) hq
  have hh := (tangent_axis hp hl he).eq
  rw [hP,probe_at,Submodule.coe_smul,Matrix.mul_smul,Matrix.smul_mul,smul_right_inj hr] at hh
  exact hh

theorem tangent_constant (hX : TangentAt q K (probe n q X))
    (hY : TangentAt q K (probe n q Y)) : ∀ x, K x = K 0 := by
  apply constant_of_edges
  intro i x
  apply sub_eq_zero.mp
  by_cases hq : q = 0
  · subst q
    obtain ⟨P,_,_,hd⟩ := hX
    have hh : HasDerivAt (fun _ : ℝ => (1 : Mat2))
        (Complex.I • (K x - K (after i x)).val) 0 := by
      simpa only [velocity,project,link_neutral,Matrix.mul_one,Matrix.one_mul,
        Submodule.coe_sub,smul_sub] using hd i x
    have he := hh.unique (hasDerivAt_const (0 : ℝ) (1 : Mat2))
    exact Subtype.ext ((smul_eq_zero.mp he).resolve_left Complex.I_ne_zero)
  exact common_axis (tangent_probe X_spec.1 hq hX i x) (tangent_probe Y_spec.1 hq hY i x)

theorem tangent_rotation (hK : ∀ x, K x = K 0) (q : ℝ) (A : Potential n) : TangentAt q K A := by
  let P := fun t => rotate (expFrame K t) A
  have hz : P 0 = A := by
    funext i x
    apply Subtype.ext
    change link 0 (K 0) * (A i x).val * (link 0 (K 0))ᴴ = _
    simp [link_neutral]
  have hc : ContinuousAt P 0 := by
    rw [ContinuousAt,hz]
    exact rotate_limit (expFrame_limit K) A
  refine ⟨P,hz,hc,?_⟩
  intro i x
  have he : (fun t => link q (P t i x)) =
      (fun t => nonAbelianGaugeTransform (expFrame K t).val (project q A) i x) := by
    funext t
    have hg : ∀ y, (expFrame K t).val y = (expFrame K t).val 0 := fun y => congrArg (link t) (hK y)
    exact congrFun (congrFun (rotate_lifts hg q A) i) x
  rw [he]
  exact endpoint_rate _ _ _ _

theorem two_tangent_iff (q : ℝ) (K : Sites n → Color) :
    TangentAt q K (probe n q X) ∧ TangentAt q K (probe n q Y) ↔ ∀ x, K x = K 0 :=
  ⟨fun h => tangent_constant h.1 h.2,fun h => ⟨tangent_rotation h _ _,tangent_rotation h _ _⟩⟩

theorem tangent_iff (q : ℝ) (K : Sites n → Color) :
    (∀ A : Potential n, TangentAt q K A) ↔ ∀ x, K x = K 0 :=
  ⟨fun h => tangent_constant (h _) (h _),fun h => tangent_rotation h q⟩

end Displacement

end SeedCore.V5.BchA
