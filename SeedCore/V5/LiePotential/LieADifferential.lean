import SeedCore.V5.LiePotential.LieALinks

/-!
# Różniczka wykładnika bez wyboru gałęzi

Kierunek D w przestrzeni potencjałów wyznacza generator L przez
dU[D] = i L U. Używamy tej mapy także tam, gdzie jej rząd spada.
Nigdzie nie odwracamy różniczki wykładnika.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM

def leftSpeed (U : Mat2) (J : Color) : Mat2 := Complex.I • (J.val * U)

theorem leftSpeed_neg (U : Mat2) (J : Color) : leftSpeed U (-J) = linkSpeed U J := by
  rw [leftSpeed, linkSpeed, Submodule.coe_neg, Matrix.neg_mul, smul_neg, neg_smul]

theorem leftSpeed_injective {U : Mat2} (h : IsUnitaryMat U) :
    Function.Injective (leftSpeed U) := by
  intro X Y e
  apply neg_injective
  apply linkSpeed_injective h
  simpa only [← leftSpeed_neg, neg_neg] using e

theorem transport_deriv (q : ℝ) (K : Color) :
    HasFDerivAt (transport q) (fderiv ℝ (transport q) K) K :=
  ((transport_smooth (k := 1) q).differentiable one_ne_zero K).hasFDerivAt

theorem left_exists (q : ℝ) (K D : Color) :
    ∃ J : Color, leftSpeed (transport q K) J = fderiv ℝ (transport q) K D := by
  let γ := fun t : ℝ => K + t • D
  have h0 : γ 0 = K := by simp [γ]
  have hd := (transport_deriv q (γ 0)).comp_hasDerivAt 0 (affine_path_rate K D)
  obtain ⟨J,hJ⟩ := (link_velocity (U := fun t => transport q (γ t))
    (fun t => transport_su2 q (γ t)) hd).exists
  rw [h0] at hJ
  exact ⟨-J, (leftSpeed_neg _ _).trans hJ⟩

/-- Lewy generator zmiany łącza, liniowy względem D. -/
def dexp (q : ℝ) (K : Color) : Color →L[ℝ] Color :=
  let J := fun D => (left_exists q K D).choose
  have hJ (D) : leftSpeed (transport q K) (J D) = fderiv ℝ (transport q) K D :=
    (left_exists q K D).choose_spec
  LinearMap.toContinuousLinearMap
    { toFun := J
      map_add' := by
        intro X Y
        apply leftSpeed_injective (adjoint_unitary (transport_su2 q K))
        rw [hJ, map_add, ← hJ X, ← hJ Y]
        simp only [leftSpeed, Submodule.coe_add, Matrix.add_mul, smul_add]
      map_smul' := by
        intro c X
        apply leftSpeed_injective (adjoint_unitary (transport_su2 q K))
        rw [hJ, map_smul, ← hJ X, RingHom.id_apply]
        simp only [leftSpeed, Submodule.coe_smul, Matrix.smul_mul, smul_comm c] }

theorem dexp_spec (q : ℝ) (K D : Color) :
    leftSpeed (transport q K) (dexp q K D) = fderiv ℝ (transport q) K D :=
  (left_exists q K D).choose_spec

theorem transport_path (q : ℝ) {A : ℝ → Color} {D : Color} {t : ℝ}
    (hd : HasDerivAt A D t) :
    HasDerivAt (fun s => transport q (A s)) (leftSpeed (transport q (A t)) (dexp q (A t) D)) t := by
  rw [dexp_spec]
  exact (transport_deriv q (A t)).comp_hasDerivAt t hd

theorem dexp_radial (q a : ℝ) (H : Color) : dexp q (a • H) H = q • H := by
  have h₁ := transport_path q ((hasDerivAt_id' a).smul_const H)
  have h₂ := (transport_rate H (q * a)).scomp a ((hasDerivAt_id' a).const_mul q)
  simp only [one_smul, transport_scale] at h₁
  apply leftSpeed_injective (adjoint_unitary (transport_su2 (q * a) H))
  refine h₁.unique (h₂.congr_deriv ?_)
  rw [mul_one, leftSpeed, Submodule.coe_smul, Matrix.smul_mul, smul_comm q]

theorem dexp_origin (q : ℝ) (D : Color) : dexp q 0 D = q • D := by
  simpa only [zero_smul] using dexp_radial q 0 D

theorem dexp_uncoupled (K D : Color) : dexp 0 K D = 0 := by
  have h := transport_path 0 (affine_path_rate K D)
  simp only [zero_smul, add_zero, transport_zero] at h
  apply leftSpeed_injective (adjoint_unitary (transport_su2 0 K))
  rw [transport_zero]
  refine h.unique ?_
  simp only [leftSpeed, Submodule.coe_zero, Matrix.zero_mul, smul_zero]
  exact hasDerivAt_const _ _

variable {G : Mat2}

/-- Kowariancja przez jeden wspólny obrót, bez lokalnego przesunięcia. -/
theorem transport_adj (hg : IsUnitaryMat G) (q : ℝ) (K : Color) :
    transport q (adj hg K) = G * transport q K * Gᴴ := by
  have hi : IsUnit G := ⟨⟨G, Gᴴ, hg.2, hg.1⟩, rfl⟩
  have he := Matrix.exp_conj G (q • (Complex.I • K.val)) hi
  rw [Matrix.inv_eq_right_inv hg.2, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul] at he
  exact he

theorem adj_linear_rate (hg : IsUnitaryMat G) {A : ℝ → Color} {D : Color} {t : ℝ}
    (hd : HasDerivAt A D t) :
    HasDerivAt (fun s => adj hg (A s)) (adj hg D) t :=
  color_deriv_iff.mpr (((color_deriv_iff.mp hd).const_mul G).mul_const Gᴴ)

theorem dexp_adj (hg : IsUnitaryMat G) (q : ℝ) (K D : Color) :
    dexp q (adj hg K) (adj hg D) = adj hg (dexp q K D) := by
  have hd := affine_path_rate K D
  have h := transport_path q (adj_linear_rate hg hd)
  have h' := ((transport_path q hd).const_mul G).mul_const Gᴴ
  simp only [zero_smul, add_zero, transport_adj] at h
  simp only [zero_smul, add_zero] at h'
  apply leftSpeed_injective (adjoint_unitary (transport_su2 q (adj hg K)))
  rw [transport_adj]
  refine h.unique (h'.congr_deriv ?_)
  simp only [leftSpeed, adj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Gᴴ G, hg.1, Matrix.one_mul]

end SeedCore.V5.LieA
