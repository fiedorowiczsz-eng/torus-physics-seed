import SeedCore.V5.LiePotential.BchALower
import SeedCore.V5.LiePotential.BchAClosed

/-!
# Dodatni koszt rozdzielenia dwóch centralizatorów

Przy ustalonej niecentralnej osi U każdy generator komutujący z U
jest jej rzeczywistą wielokrotnością. Jeżeli jego łącze jest z góry
zadane i różne od I, iloczyn współczynnika przez q pozostaje oddalony
od zera. Obrót V nieprzemienny z U wykrywa tę różnicę ilościowo.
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

open Filter
open scoped Topology
open SeedCore.V5.B1Restrict (axis algebra_centralizer hopf_continuous)
variable {U V W : Mat2}

theorem defect_scale (V : Mat2) (t : ℝ) (A : Color) :
    defect V (t • A) = t^2 * defect V A := by
  simp only [defect,Submodule.coe_smul,Matrix.mul_smul,Matrix.smul_mul,trPair_smul_left,trPair_smul]
  ring

theorem defect_pos (hv : IsUnitaryMat V) {A : Color} (hne : ¬ Commute A.val V) :
    0 < defect V A := by
  have hn : adj hv A ≠ A := fun h => hne ((adj_fixed_iff hv A).mp h)
  have he : trPair (adj hv A).val (adj hv A).val = trPair A.val A.val :=
    trPair_conjugate hv _ _
  have hp := trPair_pos (sub_ne_zero.mpr hn)
  rw [Submodule.coe_sub,trPair_sub_left,trPair_sub,trPair_sub,he,
    trPair_comm A.val (adj hv A).val] at hp
  change 0 < trPair A.val A.val - trPair (adj hv A).val A.val
  linarith

theorem separated_turn (u : SeedPair) (hw : W ≠ 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ t, hopfRot t u = W → r ≤ |t| := by
  have h0 : hopfRot 0 u ≠ W := by simpa [hopfRot] using Ne.symm hw
  have he : ∀ᶠ t : ℝ in 𝓝 0, hopfRot t u ≠ W :=
    (hopf_continuous u).continuousAt.eventually (eventually_ne_nhds h0)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r,hr,fun t ht => le_of_not_gt fun hlt => ?_⟩
  exact h (by simpa [Real.dist_eq] using hlt) ht

theorem separated_axis (hu : IsSU2Mat U) (hv : IsUnitaryMat V)
    (hn : ¬ Commute U V) (hw : W ≠ 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ (q : ℝ) (A : Color), Commute A.val U → link q A = W →
      d ≤ q^2 * defect V A := by
  have hp : U ≠ 1 := fun e => hn (e.symm ▸ Commute.one_left V)
  have hm : U ≠ -1 := fun e => hn (e.symm ▸ (Commute.one_left V).neg_left)
  obtain ⟨u,h,t,ht,rfl⟩ := noncentral_hopf hu hp hm
  obtain ⟨r,hr,hs⟩ := separated_turn u hw
  have hx : ¬ Commute (fromSeed u).val V := fun e =>
    hn ((commute_hopf_iff h ht V).mpr e.symm).symm
  have hd := defect_pos hv hx
  refine ⟨r^2 * defect V (fromSeed u),mul_pos (by positivity) hd,?_⟩
  intro q A hA hl
  have ha : A = axis u A.val • fromSeed u := by
    apply Subtype.ext
    rw [Submodule.coe_smul,real_scale]
    exact (algebra_centralizer h A.property).mp ((commute_hopf_iff h ht _).mp hA)
  rw [ha,link_axis h] at hl
  have hl' := pow_le_pow_left₀ hr.le (hs _ hl) 2
  rw [sq_abs,mul_pow] at hl'
  rw [ha,defect_scale,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl' hd.le

/-- Można dodać do A dowolny element komutujący z V. -/
theorem defect_stable (hv : IsUnitaryMat V) (A R : Color) (hc : Commute R.val V) :
    defect V A ≤ 2 * lengthSq (A+R) := by
  apply projection_bound hv
  have he : (adj hv (A+R)).val = (adj hv A).val + R.val := by
    have hr : V * R.val * Vᴴ = R.val := congrArg Subtype.val ((adj_fixed_iff hv R).mpr hc)
    simp only [adj,Submodule.coe_add,Matrix.mul_add,Matrix.add_mul,hr]
  rw [he,Submodule.coe_add,trPair_add_left,trPair_add_left,add_sub_add_right_eq_sub]

end SeedCore.V5.BchA
