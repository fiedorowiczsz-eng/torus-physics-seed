import SeedCore.V5.Rellich.B7RelAction
import SeedCore.L5_SpinorLLLAndChiralHF

/-!
The doublet in the frozen core uses product norms. Switching to the physical
sum of complex inner products is necessary for the spectral theorem. The
encoding below is linear in both directions. No matrix assembly is required.
-/
set_option autoImplicit false
noncomputable section

open scoped InnerProductSpace ContDiff Topology
open Filter
open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_CurvedJRAndLandauG2
open SeedCore.L5_LandauAbsAndHellmannFeynman SeedCore.L5_SpinorLLLAndChiralHF
open SeedCore.V5.B7Rel

namespace SeedCore.V5.B7Field
variable {n : Fin 3 → ℕ}

abbrev Space (n : Fin 3 → ℕ) := EuclideanSpace ℂ (Sites n × Fin 2 × Fin 4)
abbrev FieldOp (n : Fin 3 → ℕ) := DoubletField n → DoubletField n

def pair (u v : DoubletField n) := ∑ x, jrInner (u x) (v x)

def Symmetric (H : FieldOp n) := ∀ u v, pair u (H v) = pair (H u) v

def flatten (ψ : DiracSpinor) : Fin 4 → ℂ := ![ψ.1.1,ψ.1.2,ψ.2.1,ψ.2.2]

def encode : DoubletField n ≃ₗ[ℂ] Space n where
  toFun ψ := WithLp.toLp 2 fun p => flatten (ψ p.1 p.2.1) p.2.2
  invFun v x i := ((v (x,i,0),v (x,i,1)),(v (x,i,2),v (x,i,3)))
  left_inv _ := rfl
  right_inv v := by
    ext ⟨x,i,j⟩
    fin_cases j <;> rfl
  map_add' u v := by
    ext ⟨x,i,j⟩
    fin_cases j <;> rfl
  map_smul' c v := by
    ext ⟨x,i,j⟩
    fin_cases j <;> rfl

theorem inner_eq (u v : DoubletField n) : ⟪encode u,encode v⟫_ℂ = pair u v := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,pair]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type,jrInner]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.sum_univ_four,RCLike.inner_apply,diracInner,pairInner]
  change (v x i).1.1 * star (u x i).1.1 + (v x i).1.2 * star (u x i).1.2 +
     (v x i).2.1 * star (u x i).2.1 + (v x i).2.2 * star (u x i).2.2 = _
  ring

theorem transported {H : FieldOp n} (h : Symmetric H) (u v : Space n) :
    ⟪u,encode (H (encode.symm v))⟫_ℂ = ⟪encode (H (encode.symm u)),v⟫_ℂ := by
  obtain ⟨x,rfl⟩ := encode.surjective u
  obtain ⟨y,rfl⟩ := encode.surjective v
  simp only [LinearEquiv.symm_apply_apply,inner_eq,h x y]

/-- Symmetry against the nondegenerate pairing implies complex linearity. -/
def action (H : FieldOp n) (h : Symmetric H) : Space n →ₗ[ℂ] Space n where
  toFun v := encode (H (encode.symm v))
  map_add' u v := by
    apply ext_inner_left ℂ
    intro w
    rw [inner_add_right,transported h,transported h,transported h,inner_add_right]
  map_smul' c v := by
    apply ext_inner_left ℂ
    intro w
    simp only [RingHom.id_apply,inner_smul_right,transported h]

theorem action_symm (H : FieldOp n) (h : Symmetric H) : (action H h).IsSymmetric :=
  fun u v => (transported h u v).symm

theorem apply_action (H : FieldOp n) (h : Symmetric H) (v : DoubletField n) :
    action H h (encode v) = encode (H v) := by
  change encode (H (encode.symm (encode v))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem unit {u : DoubletField n} (hu : pair u u = 1) : ‖encode u‖ = 1 := by
  rw [← inner_eq,inner_self_eq_norm_sq_to_K] at hu
  change (‖encode u‖ : ℂ)^2 = 1 at hu
  rw [← Complex.ofReal_pow,← Complex.ofReal_one] at hu
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  exact Complex.ofReal_injective hu

/-- Gauge fixing and isolation, stated back in the original product space. -/
structure FieldBranch (k : ℕ∞ω) (H : ℝ → FieldOp n) (a e₀ : ℝ) (u : DoubletField n)
    (e : ℝ → ℝ) (v : ℝ → DoubletField n) : Prop where
  value : e a = e₀
  vector : v a = u
  value_reg : ContDiffAt ℝ k e a
  vector_reg : ContDiffAt ℝ k v a
  eigen : ∀ᶠ s in 𝓝 a, H s (v s) = (e s : ℂ) • v s
  overlap : ∀ᶠ s in 𝓝 a, pair u (v s) = 1
  isolated : ∀ᶠ p in 𝓝 (a, (e₀ : ℂ)), ∀ w : DoubletField n, w ≠ 0 → H p.1 w = p.2 • w →
    p.2 = (e p.1 : ℂ) ∧ w = pair u w • v p.1

theorem rellich {H : ℝ → FieldOp n} {a e₀ : ℝ} {k : ℕ∞ω} {u : DoubletField n}
    (hk : k ≠ 0) (hH : ∀ w, ContDiffAt ℝ k (fun s => H s w) a)
    (h : ∀ s, Symmetric (H s)) (hu : pair u u = 1) (he : H a u = (e₀ : ℂ) • u)
    (hs : ∀ w, H a w = (e₀ : ℂ) • w → ∃ c : ℂ, c • u = w) :
    ∃ e v, FieldBranch k H a e₀ u e v ∧
      HasDerivAt e (pair u (deriv (fun s => H s u) a)).re a ∧
      ((deriv e a : ℝ) : ℂ) = pair u (deriv (fun s => H s u) a) := by
  let A := fun s => action (H s) (h s)
  let L : DoubletField n →L[ℝ] Space n :=
    encode.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  let Q : Space n →L[ℝ] DoubletField n :=
    encode.symm.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  have ha (s : ℝ) (w : DoubletField n) : A s (encode w) = encode (H s w) :=
    apply_action _ _ _
  have hx (w : Space n) : ContDiffAt ℝ k (fun s => A s w) a :=
    L.contDiff.contDiffAt.comp a (hH (encode.symm w))
  have hy : A a (encode u) = (e₀ : ℂ) • encode u := by rw [ha,he,map_smul]
  have hz : ∀ w, A a w = (e₀ : ℂ) • w → ∃ c : ℂ, c • encode u = w := by
    intro w hw
    obtain ⟨y,rfl⟩ := encode.surjective w
    rw [ha,← map_smul] at hw
    obtain ⟨c,hc⟩ := hs y (encode.injective hw)
    exact ⟨c,by rw [← map_smul,hc]⟩
  have hn := unit hu
  obtain ⟨e,v,hb,hf,hg⟩ := rellich_action hk hx
    (.of_forall fun s => action_symm _ (h s)) hn hy
      ((simple_iff_spans (ne_zero_of_overlap (inner_unit hn)) hy).mpr hz)
  have hd : deriv (fun s => A s (encode u)) a = encode (deriv (fun s => H s u) a) := by
    simp_rw [ha]
    exact (L.hasFDerivAt.comp_hasDerivAt a ((hH u).differentiableAt hk).hasDerivAt).deriv
  rw [hd,inner_eq] at hf hg
  refine ⟨e,fun s => encode.symm (v s),?_,hf,hg⟩
  refine ⟨hb.value,by rw [hb.vector,LinearEquiv.symm_apply_apply],hb.value_reg,
    Q.contDiff.contDiffAt.comp a hb.vector_reg,?_,?_,?_⟩
  · filter_upwards [hb.eigen] with s hse
    apply encode.injective
    rw [← ha,map_smul,LinearEquiv.apply_symm_apply,hse]
  · filter_upwards [hb.overlap] with s hso
    rw [← inner_eq,LinearEquiv.apply_symm_apply,hso]
  · filter_upwards [hb.isolated] with p hp w hw hew
    have hw' : encode w ≠ 0 := by simpa using hw
    obtain ⟨hi,hj⟩ := hp _ hw' (by rw [ha,hew,map_smul])
    refine ⟨hi,encode.injective ?_⟩
    rw [map_smul,LinearEquiv.apply_symm_apply,← inner_eq]
    exact hj

end SeedCore.V5.B7Field
