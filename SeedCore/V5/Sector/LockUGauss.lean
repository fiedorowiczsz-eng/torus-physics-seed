import SeedCore.V5.Sector.LockUAlignment

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.Product
namespace SeedCore.V5.LockU

/-! The two constraints transform on the unrestricted state space.
At a common fixed point the full SU(2) source vanishes, and the real
constraint is precisely the difference of the two Dirac densities. -/

variable {n : Fin 3 → ℕ} {s : World n Four}

theorem bracket_transform (k : Mirror) (K L : Color) :
    bracket (rotateH k K) (rotateH k L) = rotateC k (bracket K L) := by
  have hp : bracket (rotateC k K) (rotateC k L) = rotateC k (bracket K L) :=
    bracket_gauge (sigma_unitary k) K L
  rw [← hp, rotateH_apply, rotateH_apply]
  cases k
  · simp [parity]
  · rw [parity_x_color, parity_x_color]
    apply Subtype.ext
    simp only [bracket, Submodule.coe_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

theorem charge_sum_transform (k : Mirror) (X : Four → DoubletField n) (x : Sites n) :
    (∑ i, charge (spinMapF k X i x)) = rotateC k (∑ i, charge (X i x)) := by
  simp only [spinMapF_apply, charge_transform, ← map_sum]
  exact congrArg (rotateC k) (Equiv.sum_comp (flavour k) (fun i => charge (X i x)))

theorem charge_sum_val (X : Four → DoubletField n) (x : Sites n) :
    (∑ i, charge (X i x)).val = ∑ i, (charge (X i x)).val :=
  map_sum colorSpace.subtypeL (fun i => charge (X i x)) Finset.univ

theorem Fixed.total_charge_zero (h : Fixed s) (x : Sites n) :
    (∑ i, charge (s.1.2.2 i x)) = 0 := by
  apply zero_of_rotateC
  intro k
  rw [← charge_sum_transform, h.spin]

theorem density_sum_transform (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ)
    (X : Four → DoubletField n) (x : Sites n) :
    (∑ i, (quartet c b q).Q i * jrDensity (spinMapF k X i x)) =
      ∑ i, (quartet c b q).Q i * jrDensity (X i x) := by
  have he := Equiv.sum_comp (flavour k) (fun i => (quartet c b q).Q i * jrDensity (X i x))
  simpa only [spinMapF_apply, density_transform, flavour_Q] using he

theorem lock_density_difference (c : Couplings) (b : Mode) (q : ℝ)
    (P D : DiracField n) (x : Sites n) :
    (quartet c b q).weight * (∑ i, (quartet c b q).Q i * jrDensity (lockSpin P D i x)) =
      q * (diracDensity (D x) - diracDensity (P x)) := by
  have hz : diracDensity 0 = 0 := by simp [diracDensity, normSq]
  simp [quartet, Fintype.sum_prod_type, Fin.sum_univ_two, pol, lockSpin, jrDensity, hz]
  ring

variable [∀ a, NeZero (n a)]

theorem covDivE_transform (k : Mirror) (U : Links n) (E : Electric n) (x : Sites n) :
    covDivE (linksMap k U) (electricMap k E) x = rotate k (covDivE U E x) := by
  rw [covDivE, covDivE, rotate, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [electricMap_apply, linksMap_apply, rotateC_val, rotate, conjugate_dagger,
    conjugate_product (sigma_unitary k), conjugate_difference]

theorem gaussSU_transform (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ)
    (s : World n Four) (x : Sites n) :
    gaussSU (quartet c b q) (symmetry k s) x = rotate k (gaussSU (quartet c b q) s x) := by
  simp only [gaussSU, symmetry_apply, configMap_apply, momMap_apply, covDivE_transform,
    scalarMap_apply, bracket_transform, ← charge_sum_val, charge_sum_transform, rotateC_val]
  simp only [rotate, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem gaussR_transform (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ)
    (s : World n Four) (x : Sites n) :
    gaussR (quartet c b q) (symmetry k s) x = gaussR (quartet c b q) s x := by
  simp only [gaussR, symmetry_apply, configMap_apply, density_sum_transform]

theorem law_transform (k : Mirror) {c : Couplings} {b : Mode} {q : ℝ}
    (h : Law (quartet c b q) s) : Law (quartet c b q) (symmetry k s) := by
  constructor
  · intro x
    rw [gaussSU_transform, h.1, rotate, Matrix.mul_zero, Matrix.zero_mul]
  · intro x
    rw [gaussR_transform, h.2]

theorem law_iff (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ) (s : World n Four) :
    Law (quartet c b q) (symmetry k s) ↔ Law (quartet c b q) s := by
  refine ⟨fun h => ?_, law_transform k⟩
  simpa only [symmetry_involutive k s] using law_transform k h

theorem Fixed.gaussSU_zero (h : Fixed s) (c : Couplings) (b : Mode) (q : ℝ) (x : Sites n) :
    gaussSU (quartet c b q) s x = 0 := by
  rw [gaussSU, h.electric_zero, h.higgs, h.piH, ← charge_sum_val, h.total_charge_zero]
  have hb (u v : ℝ) : bracket (u • fromSeed pole) (v • fromSeed pole) = 0 := by
    apply Subtype.ext
    simp only [bracket, Submodule.coe_smul, Matrix.smul_mul, Matrix.mul_smul, smul_comm u v,
      sub_self, smul_zero, Submodule.coe_zero]
  simp [covDivE, radialField, hb]

theorem Fixed.gaussR_eq (h : Fixed s) (c : Couplings) (b : Mode) (q : ℝ) (x : Sites n) :
    gaussR (quartet c b q) s x = divergence s.2.2 x -
      q * (diracDensity (readD s.1.2.2 x) - diracDensity (readP s.1.2.2 x)) := by
  rw [gaussR, h.spin_eq, lock_density_difference, readD_lockSpin, readP_lockSpin]

theorem Fixed.law_iff (h : Fixed s) (c : Couplings) (b : Mode) (q : ℝ) :
    Law (quartet c b q) s ↔ ∀ x, divergence s.2.2 x =
      q * (diracDensity (readD s.1.2.2 x) - diracDensity (readP s.1.2.2 x)) := by
  constructor
  · intro hl x
    exact sub_eq_zero.mp ((h.gaussR_eq c b q x).symm.trans (hl.2 x))
  · intro he
    exact ⟨h.gaussSU_zero c b q, fun x => (h.gaussR_eq c b q x).trans (sub_eq_zero.mpr (he x))⟩

end SeedCore.V5.LockU
