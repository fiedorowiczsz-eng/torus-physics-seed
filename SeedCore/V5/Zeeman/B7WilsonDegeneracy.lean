import SeedCore.V5.Zeeman.B7WilsonOperator
import SeedCore.V5.Zeeman.B7WilsonModes
import SeedCore.L4_DiracKramersAndWilsonSelection

/-!
# B7.2. Krotność i warunek wyboru gałęzi

Przy rzeczywistych łączach działa symetria Kramersa. Chiralny stan zerowy
ma partnera przeciwnego znaku β nawet bez tej symetrii. Przy przecięciu
gałęzi nachylenie energii może zależeć od wybranego wektora granicznego.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B7Wilson

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open scoped BigOperators Topology

open SeedCore.L4_DiracKramersAndWilsonSelection
open Filter

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {m r q E : ℝ} {A : LinkArray n} {U V : DiracField n}

theorem Eigen.eq_energy {F : ℝ} (he : Eigen m r q A E U) (hf : Eigen m r q A F U)
    (hu : U ≠ 0) : E = F :=
  Complex.ofReal_injective ((smul_left_injective ℂ hu) (Eq.trans (Eq.symm he) hf))

theorem rank_of_orthogonal_pair (hu : U ≠ 0) (hv : V ≠ 0)
    (he : Eigen m r q A E U) (hf : Eigen m r q A E V) (ho : innerD U V = 0) :
    2 ≤ Module.finrank ℂ (Module.End.eigenspace (operator m r q A).toLinearMap (E : ℂ)) := by
  let S := Module.End.eigenspace (operator m r q A).toLinearMap (E : ℂ)
  have he' : U ∈ S := (eigen_mem m r q A E _).mpr he
  have hf' : V ∈ S := (eigen_mem m r q A E _).mpr hf
  have hpos : 0 < Module.finrank ℂ S :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨U, he'⟩, fun h => hu (congrArg Subtype.val h)⟩
  have hne : Module.finrank ℂ S ≠ 1 := by
    intro h
    rw [eq_span_singleton_of_mem_of_finrank_eq_one h he' hu] at hf'
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hf'
    rw [← hc, innerD_smul, innerD_self] at ho
    have hc0 := (mul_eq_zero.mp ho).resolve_right (Complex.ofReal_ne_zero.mpr (normD2_pos hu).ne')
    exact hv (by rw [← hc, hc0, zero_smul])
  change 2 ≤ Module.finrank ℂ S
  omega

theorem kramers_rank (ha : ∀ a x, gridLink q A a x = star (gridLink q A a x))
    (hu : U ≠ 0) (he : Eigen m r q A E U) :
    2 ≤ Module.finrank ℂ (Module.End.eigenspace (operator m r q A).toLinearMap (E : ℂ)) := by
  obtain ⟨V, hv, ho, _, hf⟩ := Kramers.degenerate m r q E A ha U hu (fun x => congrFun he x)
  exact rank_of_orthogonal_pair hu hv he (funext hf) (Finset.sum_eq_zero fun x _ => ho x)

theorem free_rank (hu : U ≠ 0) (he : Eigen m r q 0 E U) :
    2 ≤ Module.finrank ℂ (Module.End.eigenspace (operator m r q (0 : LinkArray n)).toLinearMap (E : ℂ)) :=
  kramers_rank (Kramers.free q) hu he

theorem chiral_partner {s : ℝ} (hs : s ^ 2 = 1) (hu : U ≠ 0)
    (hc : Chiral s U) (he : Eigen m r q A E U) :
    ∃ V : DiracField n, V ≠ 0 ∧ Chiral (-s) V ∧ Eigen m r q A (-E) V ∧ innerD U V = 0 := by
  have hn := (pack_ne_zero_iff s _).mp (fun h => hu (hc.eq_pack.trans h))
  have hs' : (-s) ^ 2 = 1 := by rw [neg_sq, hs]
  refine ⟨pack (-s) (left U), (pack_ne_zero_iff _ _).mpr hn, chiral_pack hs' _, ?_, ?_⟩
  · rw [pack_eigen_iff m r q A (-E) hs', neg_mul_neg]
    exact (chiral_eigen_iff m r q A E hs hc).mp he
  · suffices h : innerD (pack s (left U)) (pack (-s) (left U)) = 0 from
      (congrArg (fun Ψ => innerD Ψ (pack (-s) (left U))) hc.eq_pack).trans h
    unfold innerD
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [diracInner, pack, pairInner_smul_left, pairInner_smul_right,
      show star (s : ℂ) = s by simp, Complex.ofReal_neg, ← mul_assoc]
    rw [neg_mul, sign_sq hs, neg_one_mul, add_neg_cancel]

theorem chiral_zero_rank {s : ℝ} (hs : s ^ 2 = 1) (hu : U ≠ 0)
    (hc : Chiral s U) (he : Eigen m r q A 0 U) :
    2 ≤ Module.finrank ℂ (Module.End.eigenspace (operator m r q A).toLinearMap 0) := by
  obtain ⟨V,hv,_,hf,ho⟩ := chiral_partner hs hu hc he
  rw [neg_zero] at hf
  simpa only [Complex.ofReal_zero] using rank_of_orthogonal_pair hu hv he hf ho

section Branches

variable {t e f : ℝ} {P : ℝ → LinkArray n} {D : LinkArray n}
  {X Y : ℝ → DiracField n} {E₁ E₂ : ℝ → ℝ}

/-- Przy różnych pochodnych wektory graniczne są ortogonalne.
Dowód obejmuje też nieznormalizowane gałęzie. -/
theorem split_orthogonal (hP : HasDerivAt P D t)
    (hx : ContinuousAt X t) (hy : ContinuousAt Y t)
    (he : HasDerivAt E₁ e t) (hf : HasDerivAt E₂ f t)
    (hX : ∀ᶠ B in 𝓝 t, Eigen m r q (P B) (E₁ B) (X B))
    (hY : ∀ᶠ B in 𝓝 t, Eigen m r q (P B) (E₂ B) (Y B))
    (h0 : E₁ t = E₂ t) (hne : e ≠ f) : innerD (X t) (Y t) = 0 := by
  have hu := hX.self_of_nhds
  have hv := hY.self_of_nhds
  have h1 := projected_hf hP hx he hX (Y t) (by rwa [h0])
  have h2 := projected_hf hP hy hf hY (X t) (by rwa [← h0])
  have hh := congrArg star h1
  rw [innerD_star, ← dH_hermitian, star_mul, innerD_star,
    show star (e : ℂ) = e by simp, h2] at hh
  have hz : ((e : ℂ) - (f : ℂ)) * innerD (X t) (Y t) = 0 := by
    linear_combination -hh
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fun h => hne (Complex.ofReal_injective h)))

/-- Suma dwóch wektorów o różnych nachyleniach jest wektorem własnym
w punkcie przecięcia, ale nie może być wartością żadnej ciągłej gałęzi. -/
theorem split_sum_no_branch (hP : HasDerivAt P D t)
    (hx : ContinuousAt X t) (hy : ContinuousAt Y t)
    (he : HasDerivAt E₁ e t) (hf : HasDerivAt E₂ f t)
    (hX : ∀ᶠ B in 𝓝 t, Eigen m r q (P B) (E₁ B) (X B))
    (hY : ∀ᶠ B in 𝓝 t, Eigen m r q (P B) (E₂ B) (Y B))
    (h0 : E₁ t = E₂ t) (hne : e ≠ f) (hnx : X t ≠ 0) (hny : Y t ≠ 0) :
    Eigen m r q (P t) (E₁ t) (X t + Y t) ∧ X t + Y t ≠ 0 ∧
      ¬∃ (Z : ℝ → DiracField n) (L : ℝ → ℝ), Z t = X t + Y t ∧ ContinuousAt Z t ∧
        ∀ᶠ B in 𝓝 t, Eigen m r q (P B) (L B) (Z B) := by
  have ho := split_orthogonal hP hx hy he hf hX hY h0 hne
  have ho' : innerD (Y t) (X t) = 0 := by rw [← innerD_star, ho, star_zero]
  have hs : Eigen m r q (P t) (E₁ t) (X t + Y t) :=
    hX.self_of_nhds.add (by rw [h0]; exact hY.self_of_nhds)
  have hu : innerD (X t) (X t + Y t) ≠ 0 := by
    rw [innerD_add, ho, add_zero, innerD_self]
    exact Complex.ofReal_ne_zero.mpr (normD2_pos hnx).ne'
  have hv : innerD (Y t) (X t + Y t) ≠ 0 := by
    rw [innerD_add, ho', zero_add, innerD_self]
    exact Complex.ofReal_ne_zero.mpr (normD2_pos hny).ne'
  have hn : X t + Y t ≠ 0 := by
    intro h
    apply hu
    rw [h]
    simp [innerD, diracInner, pairInner]
  refine ⟨hs, hn, ?_⟩
  rintro ⟨Z,L,hz,hc,hZ⟩
  rw [← hz] at hu hv hn hs
  have hd := hellmann_feynman hP hc hn hZ
  have hL := hs.eq_energy hZ.self_of_nhds hn
  by_cases he' : e = (innerD (Z t) (dH r q (P t) D (Z t))).re / normD2 (Z t)
  · exact hv (split_orthogonal hP hy hc hf hd hY hZ (h0.symm.trans hL)
      (fun hh => hne (he'.trans hh.symm)))
  · exact hu (split_orthogonal hP hx hc he hd hX hZ hL he')

end Branches

end SeedCore.V5.B7Wilson
