import SeedCore.V5.YangMills.B1RestrictGauge

/-!
# Niezależne od czasu lokalne obroty SU(2)

Transport krzywej testowej obejmuje generator na początku krawędzi,
a prędkość łącza korzysta z obu ram. Nie zakładamy równości ram sąsiadów.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


namespace Gauge

variable {n : Fin 3 → ℕ} {S T : Mat2} {G : GaugeField n 2}

def group (G : GaugeField n 2) : Prop := ∀ x, IsSU2Mat (G x)
def back (G : GaugeField n 2) : GaugeField n 2 := fun x => (G x)ᴴ

theorem group.unitary (hG : group G) (x : Sites n) : IsUnitaryMat (G x) :=
  ⟨(hG x).1,(hG x).2.1⟩

theorem su2_adjoint (hS : IsSU2Mat S) : IsSU2Mat Sᴴ := by
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.conjTranspose_conjTranspose,hS.2.1]
  · rw [Matrix.conjTranspose_conjTranspose,hS.1]
  · rw [Matrix.det_conjTranspose,hS.2.2,star_one]

theorem group.inverse (hG : group G) : group (back G) := fun x => su2_adjoint (hG x)

theorem restore_sites (hG : group G) (H : Sites n → Mat2) :
    sites G (sites (back G) H) = H := funext fun x => ad_inv (hG.unitary x) _

theorem restore_edges (hG : group G) (F : NonAbelianLinks n 2) :
    edges G (edges (back G) F) = F := funext fun _ => funext fun x => ad_inv (hG.unitary x) _

theorem restore_spin (hG : group G) (Ψ : DoubletField n) :
    spin G (spin (back G) Ψ) = Ψ := by
  funext x
  rw [spin,spin,back,← actSpinor_mul,(hG x).2.1,actSpinor_one]

theorem restore_group (G : GaugeField n 2) : back (back G) = G :=
  funext fun x => Matrix.conjTranspose_conjTranspose (G x)

theorem transform_rate {M : ℝ → Mat2} {V : Mat2} {t : ℝ} (h : MRate M V t) (S T : Mat2) :
    MRate (fun s => S * M s * Tᴴ) (S * V * Tᴴ) t := by
  have hh := ((MRate.const S t).mul h).mul_const Tᴴ
  simpa only [Matrix.zero_mul,zero_add] using hh

theorem left_transform (hS : IsUnitaryMat S) (T K A : Mat2) (z : ℂ) :
    S * (z • (K * A)) * Tᴴ = z • (ad S K * (S * A * Tᴴ)) := by
  simp only [ad,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Sᴴ S,hS.1,Matrix.one_mul]

theorem spin_rate {Ψ : ℝ → DoubletField n} {w : DoubletField n} {t : ℝ}
    (h : HasDerivAt Ψ w t) (G : GaugeField n 2) :
    HasDerivAt (fun s => spin G (Ψ s)) (spin G w) t := by
  refine hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mpr fun i => ?_
  have hd := hasDerivAt_pi.mp h x
  simp only [spin,actSpinor_apply]
  exact ((hasDerivAt_pi.mp hd 0).const_smul (G x i 0)).add
    ((hasDerivAt_pi.mp hd 1).const_smul (G x i 1))

theorem spin_scalar (G : GaugeField n 2) (z : ℂ) (Ψ : DoubletField n) :
    spin G (z • Ψ) = z • spin G Ψ := by
  funext x i
  simp only [spin,actSpinor_apply,Pi.smul_apply,smul_add,smul_comm (G x i 0) z,
    smul_comm (G x i 1) z]

theorem preserves_sites (hG : group G) {H : Sites n → Mat2} (hH : AlgSites H) :
    AlgSites (sites G H) := fun x => conjugate_alg (hG.unitary x) (hH x)

theorem preserves_edges (hG : group G) {F : NonAbelianLinks n 2} (hF : AlgLinks F) :
    AlgLinks (edges G F) := fun a x => conjugate_alg (hG.unitary x) (hF a x)

variable [∀ a, NeZero (n a)]

theorem restores (hG : group G) (U : NonAbelianLinks n 2) :
    nonAbelianGaugeTransform G (nonAbelianGaugeTransform (back G) U) = U := by
  funext a x
  simp only [nonAbelianGaugeTransform,back,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [(hG (after a x)).2.1,Matrix.mul_one,← Matrix.mul_assoc,(hG x).2.1,Matrix.one_mul]

theorem preserves_group (hG : group G) {U : NonAbelianLinks n 2} (hU : ∀ a x, IsSU2Mat (U a x))
    (a : Fin 3) (x : Sites n) : IsSU2Mat (nonAbelianGaugeTransform G U a x) :=
  su2_product (su2_product (hG x) (hU a x)) (su2_adjoint (hG (after a x)))

theorem rotate_left (hG : group G) {U K : NonAbelianLinks n 2}
    {γ : ℝ → NonAbelianLinks n 2} (hγ : LeftPath U K γ) :
    LeftPath (nonAbelianGaugeTransform G U) (edges G K)
      (fun s => nonAbelianGaugeTransform G (γ s)) := by
  refine ⟨congrArg (nonAbelianGaugeTransform G) hγ.1,
    fun t => preserves_group hG (hγ.2.1 t),?_⟩
  intro a x
  have hh := transform_rate (hγ.2.2 a x) (G x) (G (after a x))
  rw [left_transform (hG.unitary x)] at hh
  exact hh

end Gauge

end SeedCore.V5.B1Restrict
