import SeedCore.L5_JRChiralReduction

/-!
Scalar and axial couplings are independent parameters. The comparison
operator lives alongside the frozen JR operator. This file quantifies the
consequences of keeping *both* terms. The axis is constant throughout the
spectral statements. They do not exclude localized modes of a monopole.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B2

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation (gridLink_zero)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

/-- Add g β Φ to the original operator, with the original axial strength a. -/
def mixed (m r g a : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) : DoubletField n :=
  scalarYukawaH m r g U Φ Ψ + (jrDiracH m r a U Φ Ψ - jrDiracH m r 0 U Φ Ψ)

theorem scalar_axis (m r g : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) :
    mixed m r g 0 U Φ = scalarYukawaH m r g U Φ := by
  funext Ψ
  rw [mixed, sub_self, add_zero]

theorem axial_axis (m r a : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) :
    mixed m r 0 a U Φ = jrDiracH m r a U Φ := by
  funext Ψ
  have hz : scalarYukawaH m r 0 U Φ Ψ = jrDiracH m r 0 U Φ Ψ := by
    funext x i
    simp [scalarYukawaH]
  rw [mixed, hz]
  abel

theorem scalar_conjugacy (hu : normSq u = 1) (m r g q : ℝ) (A : LinkArray n) :
    (fieldEquiv hu).symm ∘ scalarYukawaH m r g (embed u q A) (fun _ => blochHiggs u) ∘
      fieldEquiv hu = Prod.map (diracWilsonH (m+g) r (-q) A) (diracWilsonH (m-g) r q A) := by
  funext f
  apply (fieldEquiv (n := n) hu).injective
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact scalarYukawaH_join hu m r g q A f.1 f.2

theorem mixed_join (hu : normSq u = 1) (m r g a q : ℝ) (A : LinkArray n) (P D : DiracField n) :
    mixed m r g a (embed u q A) (fun _ => blochHiggs u) (join u P D) =
      join u (chiralDW (m+g) r a (-q) A P) (chiralDW (m-g) r (-a) q A D) := by
  rw [mixed, scalarYukawaH_join hu, jrDiracH_join hu, jrDiracH_zero hu]
  let e := fieldLinearEquiv (n := n) hu
  change e (diracWilsonH (m+g) r (-q) A P, diracWilsonH (m-g) r q A D) +
    (e (chiralDW m r a (-q) A P, chiralDW m r (-a) q A D) -
     e (diracWilsonH m r (-q) A P, diracWilsonH m r q A D)) =
    e (chiralDW (m+g) r a (-q) A P, chiralDW (m-g) r (-a) q A D)
  rw [← map_sub, ← map_add]
  apply congrArg e
  apply Prod.ext <;> funext x <;> simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub,
    Pi.add_apply, Pi.sub_apply, chiralDW] <;> abel

theorem mixed_conjugacy (hu : normSq u = 1) (m r g a q : ℝ) (A : LinkArray n) :
    (fieldEquiv hu).symm ∘ mixed m r g a (embed u q A) (fun _ => blochHiggs u) ∘
      fieldEquiv hu = Prod.map (chiralDW (m+g) r a (-q) A) (chiralDW (m-g) r (-a) q A) := by
  funext f
  apply (fieldEquiv (n := n) hu).injective
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact mixed_join hu m r g a q A f.1 f.2

theorem mixed_square (hu : normSq u = 1) (m r g a q : ℝ) (A : LinkArray n) (Ψ : DoubletField n) :
    let H := mixed m r g a (embed u q A) (fun _ => blochHiggs u)
    let S := scalarYukawaH m r g (embed u q A) (fun _ => blochHiggs u)
    H (H Ψ) = S (S Ψ) + (a : ℂ)^2 • Ψ := by
  dsimp only
  obtain ⟨⟨P,D⟩, h, _⟩ := decomposition hu Ψ
  change join u P D = Ψ at h
  rw [← h, mixed_join hu, mixed_join hu, scalarYukawaH_join hu, scalarYukawaH_join hu,
    chiralDW_sq, chiralDW_sq, Complex.ofReal_neg, neg_sq]
  funext x
  simp only [join, Pi.add_apply, Pi.smul_apply, mix_smul, mix_add]

/-- Every eigenvalue of the mixed operator stays outside the open gap
(−|a|,|a|), even if a scalar effective mass vanishes. -/
theorem mixed_gap (hu : normSq u = 1) (m r g a q E : ℝ) (A : LinkArray n)
    {Ψ : DoubletField n} (hΨ : Ψ ≠ 0)
    (hE : mixed m r g a (embed u q A) (fun _ => blochHiggs u) Ψ = (E : ℂ) • Ψ) :
    a^2 ≤ E^2 := by
  obtain ⟨⟨P,D⟩, he, _⟩ := decomposition hu Ψ
  change join u P D = Ψ at he
  rw [← he, mixed_join hu] at hE
  have hscale (p d : DiracField n) : (E : ℂ) • join u p d =
      join u ((E : ℂ) • p) ((E : ℂ) • d) := funext fun _ => mix_smul u _ _ _
  rw [hscale, join_inj hu] at hE
  have hz : join u (0 : DiracField n) 0 = 0 := (fieldLinearEquiv hu).map_zero
  have hpair : join u P D ≠ 0 := he ▸ hΨ
  by_cases hp : P = 0
  · subst P
    refine jrDiracH_gap hu (m-g) r a q E A hpair ?_
    rw [(pure_branches hu (m-g) r a q A D).2, hE.2, hscale, smul_zero]
  · have hnot : join u P 0 ≠ 0 := fun h => hp ((join_inj hu).mp (h.trans hz.symm)).1
    refine jrDiracH_gap hu (m+g) r a q E A hnot ?_
    rw [(pure_branches hu (m+g) r a q A P).1, hE.1, hscale, smul_zero]

theorem mixed_kernel (hu : normSq u = 1) (m r g a q : ℝ) (A : LinkArray n) (ha : a ≠ 0)
    (Ψ : DoubletField n) :
    mixed m r g a (embed u q A) (fun _ => blochHiggs u) Ψ = 0 ↔ Ψ = 0 := by
  constructor
  · intro h
    by_contra hn
    have hg := mixed_gap hu m r g a q 0 A hn (by rw [h, Complex.ofReal_zero, zero_smul])
    exact (sq_pos_of_ne_zero ha).not_ge (by simpa using hg)
  · intro h
    have hz : join u (0 : DiracField n) 0 = 0 := (fieldLinearEquiv hu).map_zero
    rw [h, ← hz, mixed_join hu, chiralDW_zero_input, chiralDW_zero_input]

/-- Free constant waves solve the massless Wilson equation at every spacing. -/
theorem constant_zero (r q : ℝ) (p : DiracSpinor) :
    diracWilsonH 0 r q (0 : LinkArray n) (fun _ => p) = 0 := by
  have hc (a : Fin 3) (z : SeedPair) (x : Sites n) :
      covDiff q 0 a (fun _ => z) x = 0 := by
    rw [covDiff, gridLink_zero, gridLink_zero, star_one, one_smul, sub_self, smul_zero]
  have hw (z : SeedPair) (x : Sites n) : wilsonLap q 0 (fun _ => z) x = 0 := by
    simp only [wilsonLap, gridLink_zero, star_one, one_smul, two_smul, add_sub_cancel_right,
      sub_self, Finset.sum_const_zero]
  have hp (a : Fin 3) : pauli a 0 = 0 := by fin_cases a <;> simp [pauli, linearStep]
  funext x
  simp only [diracWilsonH, weylKin, hc, hp, smul_zero, Finset.sum_const_zero,
    massWilsonOp, hw, Complex.ofReal_zero, zero_smul, add_zero, Pi.zero_apply, Prod.mk_zero_zero]

/-- Exact saturation at scalar resonance. The first Weyl component is freely
chosen, so the state is nonzero on any nonempty periodic grid. -/
theorem sharp_gap (hu : normSq u = 1) (m r a q : ℝ) (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] :
    ∃ Ψ : DoubletField n, Ψ ≠ 0 ∧
      mixed m r m a (embed u q 0) (fun _ => blochHiggs u) Ψ = ((-a : ℝ) : ℂ) • Ψ := by
  let z : SeedPair := (1,0)
  let p : DiracSpinor := (z, Complex.I • z)
  let D : DiracField n := fun _ => p
  have hz : join u (0 : DiracField n) 0 = 0 := (fieldLinearEquiv hu).map_zero
  have hd : D ≠ 0 := by
    intro h
    have he := congrArg (fun y : DiracField n => (y 0).1.1) h
    exact one_ne_zero (show (1:ℂ) = 0 from he)
  have he : axial p = p := by
    simp only [p, axial, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  refine ⟨join u 0 D, fun h => hd ((join_inj hu).mp (h.trans hz.symm)).2, ?_⟩
  have hD : chiralDW (m-m) r (-a) q 0 D = ((-a : ℝ) : ℂ) • D := by
    rw [sub_self]
    funext x
    simp only [D, chiralDW, constant_zero, Pi.zero_apply, zero_add, he, Pi.smul_apply]
  rw [mixed_join hu, chiralDW_zero_input, hD]
  funext x
  simp only [join, Pi.smul_apply, mix_smul, Pi.zero_apply, smul_zero]

/-- A nonzero scalar coupling can create a genuine zero mode on every grid.
The frozen chiral Hamiltonian with the very same coupling cannot. -/
theorem scalar_not_axial (hu : normSq u = 1) {m : ℝ} (hm : m ≠ 0)
    (r q : ℝ) (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] :
    ∃ Ψ : DoubletField n, Ψ ≠ 0 ∧
      scalarYukawaH m r m (embed u q 0) (fun _ => blochHiggs u) Ψ = 0 ∧
      jrDiracH m r m (embed u q 0) (fun _ => blochHiggs u) Ψ ≠ 0 := by
  obtain ⟨Ψ,hp,he⟩ := sharp_gap hu m r 0 q n
  rw [scalar_axis, neg_zero, Complex.ofReal_zero, zero_smul] at he
  exact ⟨Ψ,hp,he,fun h => hp (jrDiracH_no_zero_mode hu _ _ _ _ hm _ h)⟩

end SeedCore.V5.B2
