import SeedCore.V5.Fock.B6Diagonal
import SeedCore.V5.Fock.B6CompactCriterion

/-!
One unitary transform intertwines the rotations, the integral, and
the Hamiltonian. This identity concerns the postulated Coulomb
equation, without deriving a microscopic potential.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin

open SeedCore.L5_HydrogenLevels SeedCore.V5.B6Hilbert
open scoped ENNReal


def rotate (R : B6Cover.SO4) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (turn (rotation R).symm) (turn_preserving _)

theorem rotate_ae (R : B6Cover.SO4) (f : H) :
    (rotate R f : S → ℂ) =ᵐ[surface] act R f :=
  Lp.coeFn_compMeasurePreserving f (turn_preserving _)

theorem rotate_shell (R : B6Cover.SO4) {k : ℕ} (u : Block k) :
    rotate R (shell k u) = shell k (rotateBlock R u) := by
  apply Lp.ext
  refine (rotate_ae _ _).trans (EventuallyEq.trans ?_ (shell_ae _).symm)
  rw [image_rotation]
  exact (turn_preserving (rotation R).symm).quasiMeasurePreserving.ae_eq_comp (shell_ae u)

theorem transform_rotation (R : B6Cover.SO4) (x : Hilbert) :
    transform (B6Action.action R x) = rotate R (transform x) := by
  let L : H →L[ℂ] H := (transform.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (B6Action.action R).toContinuousLinearEquiv.toContinuousLinearMap).comp
      transform.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he (f : H) : L f = rotate R f := by
    refine packet_induction (p := fun v => L v = rotate R v)
      (isClosed_eq L.continuous (rotate R).continuous) ?_ ?_ ?_ f
    · intro k A
      obtain ⟨u,rfl⟩ := (scaled k).surjective A
      rw [← shell_def,rotate_shell]
      change transform (B6Action.action R (transform.symm (shell k u))) = _
      rw [← transform_single,LinearIsometryEquiv.symm_apply_apply]
      have ht : B6Action.action R (lp.single (E := Block) 2 k u) =
          lp.single (E := Block) 2 k (rotateBlock R u) :=
        B6Hilbert.liftUnitary_single (fun j => shellUnitaryHom j (B6Action.blockSO j R)) _ _
      rw [ht,transform_single]
    · intro u v hu hv
      rw [map_add,map_add,hu,hv]
    · intro c v hv
      rw [map_smul,map_smul,hv]
  rw [← he]
  change _ = transform (B6Action.action R (transform.symm (transform x)))
  rw [LinearIsometryEquiv.symm_apply_apply]

def diagonal : Hilbert →L[ℂ] Hilbert :=
  transform.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (integralOperator.comp transform.toContinuousLinearEquiv.toContinuousLinearMap)

theorem diagonal_value : B6Action.Diagonal diagonal (fun k => (value k : ℂ)) :=
  diagonalize_integral

theorem integral_compact : IsCompactOperator integralOperator := by
  have ht : Tendsto (fun k => (value k : ℂ)) atTop (𝓝 0) := by
    have hh : Tendsto dim atTop atTop :=
      tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ))
        (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have he := (tendsto_const_nhds (x := area)).div_atTop hh
    simpa only [Function.comp_def,value,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp he
  have hc := (diagonal_value.compact ht).clm_comp transform.toContinuousLinearEquiv.toContinuousLinearMap
  have hb := hc.comp_clm transform.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he : (transform.toContinuousLinearEquiv.toContinuousLinearMap ∘ diagonal) ∘
      transform.symm.toContinuousLinearEquiv.toContinuousLinearMap = integralOperator := by
    funext f
    change transform (transform.symm (integralOperator (transform (transform.symm f)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  exact he ▸ hb

theorem pauli_equals_square (e : ℝ) (x : Hilbert) :
    transform (pauliH_hilbert e x) =
      ((-e / area^2 : ℝ) : ℂ) • integralOperator (integralOperator (transform x)) := by
  apply transform.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply,map_smul]
  change _ = _ • transform.symm (integralOperator (integralOperator (transform x)))
  have he : integralOperator (transform x) = transform (diagonal x) :=
    (transform.apply_symm_apply _).symm
  rw [he]
  refine lp.ext (funext fun k => ?_)
  rw [pauliH_hilbert_apply,lp.coeFn_smul,Pi.smul_apply,diagonalize_integral,diagonal_value,
    smul_smul,smul_smul,← Complex.ofReal_mul,← Complex.ofReal_mul]
  have hn := area_pos.ne'
  have hv := (dim_pos k).ne'
  congr 2
  change -e / dim k ^ 2 = -e / area^2 * value k * value k
  rw [value]
  field_simp

end SeedCore.V5.B6Sphere
