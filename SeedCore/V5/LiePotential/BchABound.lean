import SeedCore.V5.LiePotential.BchARigidity

/-!
# Dolne ograniczenie defektu na jednej ścianie

Nierówność wynika z dopełnienia kwadratu w rzeczywistej metryce 36A.
Pozwala odróżnić dodatniość dla każdego podniesienia od dodatniej
odległości całego włókna od zbioru zerowej energii.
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

/-- Ortogonalne przekształcenie T = Ad(G). Jeśli
⟨X−TX,A⟩ = ⟨A−TA,A⟩, to 2‖X‖² ≥ ⟨A−TA,A⟩. -/
theorem projection_bound {G : Mat2} (hg : IsUnitaryMat G) (X A : Color)
    (he : trPair X.val A.val - trPair (adj hg X).val A.val =
      trPair A.val A.val - trPair (adj hg A).val A.val) :
    trPair A.val A.val - trPair (adj hg A).val A.val ≤ 2 * trPair X.val X.val := by
  let R := adj (isUnitaryMat_conjTranspose hg) A
  have hr (M : Color) : trPair M.val R.val = trPair (adj hg M).val A.val := by
    change trPair M.val (Gᴴ * A.val * Gᴴᴴ) = trPair (G * M.val * Gᴴ) A.val
    rw [trPair_adjoint, conjTranspose_conjTranspose]
  have hrr : trPair R.val R.val = trPair A.val A.val :=
    trPair_conjugate (isUnitaryMat_conjTranspose hg) _ _
  have hn := trPair_nonneg ((X + X) - (A - R))
  simp only [Submodule.coe_sub, Submodule.coe_add, trPair_sub_left,
    trPair_sub, trPair_add_left, trPair_add] at hn
  rw [trPair_comm R.val A.val, trPair_comm R.val X.val, trPair_comm A.val X.val,
    hrr, hr X, hr A] at hn
  linarith

theorem crossing_bound {A B C D : Color} {U V : Mat2}
    (hu : IsUnitaryMat U) (hv : IsUnitaryMat V)
    (ha : Commute A.val U) (hb : Commute B.val V)
    (hc : Commute C.val (U * V)) (hd : Commute D.val (U * V)) :
    trPair A.val A.val - trPair (adj (isUnitaryMat_mul hu hv) A).val A.val ≤
      2 * trPair (A+B-C-D).val (A+B-C-D).val := by
  let hg := isUnitaryMat_mul hu hv
  have hB : (adj hg B).val = (adj hu B).val := by
    have hvB : V * B.val * Vᴴ = B.val :=
      congrArg Subtype.val ((adj_fixed_iff hv B).mpr hb)
    change U * V * B.val * (U * V)ᴴ = U * B.val * Uᴴ
    rw [conjTranspose_mul, Matrix.mul_assoc U V, ← Matrix.mul_assoc _ _ Uᴴ,
      Matrix.mul_assoc U, hvB]
  have hpair : trPair (adj hg B).val A.val = trPair B.val A.val := by
    have ht : trPair (adj hu B).val (adj hu A).val = trPair B.val A.val :=
      trPair_conjugate hu _ _
    rw [(adj_fixed_iff hu A).mpr ha] at ht
    rw [hB, ht]
  have ht : (adj hg (A+B-C-D)).val =
      (adj hg A).val + (adj hg B).val - (adj hg C).val - (adj hg D).val := by
    simp only [adj, Submodule.coe_sub, Submodule.coe_add, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul]
  rw [(adj_fixed_iff hg C).mpr hc, (adj_fixed_iff hg D).mpr hd] at ht
  apply projection_bound
  rw [ht]
  simp only [Submodule.coe_sub, Submodule.coe_add, trPair_sub_left,
    trPair_add_left, hpair]
  ring

/-- Nierówność dla tych samych czterech niezależnych gałęzi co w
`split_obstruction`. -/
theorem split_bound {q : ℝ} {A B C D : Color} {U V W : Mat2}
    (ha : link q A = U) (hb : link q B = V) (hc : link q C = W) (hd : link q D = W)
    (hpath : U * V = W * W) (hw : IsUnitaryMat (W * W)) :
    trPair A.val A.val - trPair (adj hw A).val A.val ≤
      2 * trPair (A+B-C-D).val (A+B-C-D).val := by
  have hu : IsUnitaryMat U := ha ▸ adjoint_unitary (link_su2 q A)
  have hv : IsUnitaryMat V := hb ▸ adjoint_unitary (link_su2 q B)
  have hA : Commute A.val U := ha ▸ self_commutes_link q A
  have hB : Commute B.val V := hb ▸ self_commutes_link q B
  have hC : Commute C.val W := hc ▸ self_commutes_link q C
  have hD : Commute D.val W := hd ▸ self_commutes_link q D
  have he := crossing_bound hu hv hA hB
    (show Commute C.val (U * V) by rw [hpath]; exact hC.mul_right hC)
    (show Commute D.val (U * V) by rw [hpath]; exact hD.mul_right hD)
  simp only [adj, hpath] at he
  exact he

end SeedCore.V5.BchA
