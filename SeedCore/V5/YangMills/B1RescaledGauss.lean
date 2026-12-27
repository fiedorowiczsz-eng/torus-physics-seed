import SeedCore.V5.YangMills.B1Units
import SeedCore.V5.YangMills.B1Gauss

/-!
The color charge grows quadratically with the fermion amplitude, as
does the adjoint Higgs torque. The physical Gauss residual is therefore
homogeneous of degree one under the simultaneous change of units.
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1Bridge

variable {n : Fin 3 → ℕ}


theorem scale_number (q : ℝ) (ψ : DoubletField n) :
    number (q • ψ) = q^2 * number ψ := by
  simp only [number,Pi.smul_apply,← Complex.coe_smul,jrDensity_scale,Finset.mul_sum]

theorem scale_charge (q : ℝ) (ψ : IsoSpinor) :
    charge (q • ψ) = q^2 • charge ψ := by
  apply color_ext
  intro K
  rw [Submodule.coe_smul,trPair_smul_left,charge_pair,charge_pair,on_color]
  change -jrReal (q • ψ) (q • _) = q^2 * -jrReal ψ _
  rw [jrReal.map_smul]
  change -(q • jrReal ψ (q • _)) = _
  rw [map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem scale_bracket (q : ℝ) (P Q : Color) :
    bracket (q • P) (q • Q) = q^2 • bracket P Q := by
  apply Subtype.ext
  simp only [bracket,Submodule.coe_smul,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,
    ← mul_smul,sq,smul_comm (q*q) Complex.I]

variable [∀ b, NeZero (n b)]

theorem gauge_dilate (q : ℝ) (g : Gauge n) (s : Phase n) :
    gauge g (dilate q s) = dilate q (gauge g s) := by
  rw [dilate,gauge_apply,gaugeFields_apply,dilate,gauge_apply,gaugeFields_apply]
  have ha (x : Sites n) (K : Color) : adj (g.unitary x) (q • K) = q • adj (g.unitary x) K := by
    apply Subtype.ext
    simp only [adj,Submodule.coe_smul,Matrix.mul_smul,Matrix.smul_mul]
  simp only [map_smul,Pi.smul_apply,on_color,ha]
  rfl

theorem scale_divergence (q : ℝ) (U : Links n) (E : Electric n) (x : Sites n) :
    covDivE U (q • E) x = q • covDivE U E x := by
  simp only [covDivE,Pi.smul_apply,Submodule.coe_smul,Matrix.mul_smul,Matrix.smul_mul,
    Finset.smul_sum,smul_sub]

def G (q : ℝ) (s : Phase n) (x : Sites n) : Mat2 :=
  covDivE s.1.1 s.2.1 x - q • (bracket (s.1.2.1 x) (s.2.2 x)).val -
    q • (charge (s.1.2.2 x)).val

theorem scale_gauss (q : ℝ) (s : Phase n) (x : Sites n) :
    gauss (dilate q s) x = q • G q s x := by
  simp only [gauss,dilate,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,scale_divergence,
    scale_bracket,scale_charge,Submodule.coe_smul,G,smul_sub,← mul_smul,sq]

theorem gauge_G {q : ℝ} (hq : q ≠ 0) (g : Gauge n) (s : Phase n) (x : Sites n) :
    G q (gauge g s) x = g.val x * G q s x * (g.val x)ᴴ := by
  apply (smul_right_injective (Mat2) hq)
  dsimp only
  rw [← scale_gauss,← gauge_dilate,gauss_gauge,scale_gauss,Matrix.mul_smul,Matrix.smul_mul]

def Hq (c : Couplings) (q : ℝ) (s : Phase n) :=
  B1Restrict.fullEnergy c.lam c.v c.m c.r c.gY q s.1.1 (unpack s.2.1)
    (asMatrices s.1.2.1) (asMatrices s.2.2) s.1.2.2

theorem scale_hamiltonian {q : ℝ} (hq : q ≠ 0) (c : Couplings) {s : Phase n}
    (hs : Physical s) : hamiltonian (units q c) (dilate q s) = q^2 * Hq c q s := by
  rw [energy_eq _ (dilate q s) hs]
  have he := unit_full hq q c s.1.1 (unpack s.2.1)
    (asMatrices s.1.2.1) (asMatrices s.2.2) s.1.2.2
  rw [div_self hq] at he
  exact he

theorem G_iff {q : ℝ} (s : Phase n) (hs : Physical s) :
    (∀ x, G q s x = 0) ↔ B1Restrict.gaussLaw q 0 s.1.1 (unpack s.2.1)
      (asMatrices s.1.2.1) (asMatrices s.2.2) s.1.2.2 := by
  have he (K : Mat2) : B1Restrict.colourPair K 0 = 0 := by simp [B1Restrict.colourPair]
  have hc (x : Sites n) : G q s x ∈ colorSpace := by
    have hu : covDivE s.1.1 s.2.1 x ∈ colorSpace := by
      have hw : gauss s x ∈ colorSpace := gauss_color hs x
      have hp := colorSpace.add_mem (colorSpace.add_mem hw (charge (s.1.2.2 x)).property)
        (bracket (s.1.2.1 x) (s.2.2 x)).property
      simpa only [gauss,sub_add_cancel] using hp
    exact colorSpace.sub_mem (colorSpace.sub_mem hu
      (colorSpace.smul_mem q (bracket _ _).property)) (colorSpace.smul_mem q (charge _).property)
  have hk (x : Sites n) (K : Color) :
      trPair (G q s x) K.val =
        B1Restrict.colourDivergence s.1.1 (unpack s.2.1) K.val x -
        q * B1Restrict.colourPair (s.2.2 x).val
          (Complex.I • (K.val * (s.1.2.1 x).val - (s.1.2.1 x).val * K.val)) +
        q * B1Restrict.colourDensity K.val (s.1.2.2 x) := by
    rw [G,trPair_sub_left,trPair_sub_left,divergence_pair,trPair_smul_left,
      trPair_smul_left,trPair_torque,charge_pair,mul_neg,sub_neg_eq_add]
    rfl
  unfold B1Restrict.gaussLaw
  simp only [Pi.zero_apply,he,add_zero]
  constructor
  · intro h x K hK
    have hh := (hk x ⟨K,hK⟩).symm
    rw [h x] at hh
    exact hh.trans (by simp [trPair])
  · intro h x
    let K : Color := ⟨G q s x,hc x⟩
    have hh : trPair K.val K.val = 0 := (hk x K).trans (h x K.val K.property)
    by_contra hn
    have hn' : K ≠ 0 := fun hK => hn (congrArg Subtype.val hK)
    exact (trPair_pos hn').ne' hh

end SeedCore.V5.B1Bridge
