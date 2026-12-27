import SeedCore.V5.Sector.LockUAlgebra
import SeedCore.V5.Sector.LockUAction
import SeedCore.V5.Sector.LockUMatter
import SeedCore.V5.Sector.LockUEnergy
import SeedCore.V5.Sector.LockUDynamics
import SeedCore.V5.Sector.LockUProjection
import SeedCore.V5.Sector.LockUShape
import SeedCore.V5.Sector.LockUAlignment
import SeedCore.V5.Sector.LockUGauss
import SeedCore.V5.Sector.LockUPropagation
import SeedCore.V5.Sector.LockU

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

/-! Positive and negative tests of the unrestricted fixed sector.
These are algebraic tests at a state, without a claim about a frozen
Higgs field or magnetic excitation along a trajectory. -/

namespace Tests

variable {n : Fin 3 → ℕ}

def coloured (n : Fin 3 → ℕ) (k : Mirror) : World n Four :=
  (((fun _ _ => 1, 0), 0, 0), (fun _ _ => sigma k, 0), 0)

theorem one_reflection_insufficient (k : Mirror) (x : Sites n) :
    valid (coloured n k) ∧ symmetry k (coloured n k) = coloured n k ∧ ¬ Fixed (coloured n k) := by
  have hU : linksMap (n := n) k (fun _ _ => 1) = fun _ _ => 1 :=
    funext fun _ => funext fun _ => rotate_one k
  have hE : electricMap (n := n) k (fun _ _ => sigma k) = fun _ _ => sigma k := by
    funext a y
    apply Subtype.ext
    change rotate k (sigma k).val = (sigma k).val
    rw [rotate, herm, sigma_sq, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro a y
    simp [coloured, IsSU2Mat]
  · simp only [coloured, symmetry_apply, configMap_apply, momMap_apply, hU, hE, map_zero]
  · intro h
    have hz : sigma k = 0 := congrFun (congrFun h.electric_zero 0) x
    have hs := sigma_sq k
    rw [hz, Submodule.coe_zero, Matrix.zero_mul] at hs
    exact zero_ne_one hs

def minusLinks (n : Fin 3 → ℕ) : World n Four :=
  (((fun _ _ => -1, 0), 0, 0), (0,0), 0)

/-- Symmetry fixes both signs. The initial condition U = I matters. -/
theorem negative_centre (x : Sites n) :
    valid (minusLinks n) ∧ Fixed (minusLinks n) ∧
    ¬ ∃ P D A E φ πh, minusLinks n = lock P D A E φ πh := by
  refine ⟨?_, ?_, ?_⟩
  · intro a y
    change IsSU2Mat (-1)
    simp [IsSU2Mat, Matrix.det_fin_two]
  · intro k
    have hU : linksMap (n := n) k (fun _ _ => -1) = fun _ _ => -1 := by
      funext a y
      simpa only [linksMap_apply, neg_one_smul] using rotate_scalar k (-1)
    simp only [minusLinks, symmetry_apply, configMap_apply, momMap_apply, hU, map_zero]
  · rintro ⟨P,D,A,E,φ,πh,he⟩
    have heq : (-1 : Mat2) = 1 := congrArg (fun s : World n Four => s.1.1.1 0 x) he
    have h00 := congrFun (congrFun heq 0) 0
    norm_num at h00

def sample (n : Fin 3 → ℕ) (p d : DiracSpinor) : World n Four :=
  lock (fun _ => p) (fun _ => d) 0 0 1 0

def up : DiracSpinor := ((1,0),0)
def down : DiracSpinor := ((0,1),0)

theorem sample_fixed (p d : DiracSpinor) : Fixed (sample n p d) :=
  lock_fixed _ _ _ _ _ _

/-- In particular, orthogonality does not relate different first flavours. -/
theorem independent_species (x : Sites n) :
    (∀ i, diracInner ((sample n up up).1.2.2 i x 0) ((sample n up up).1.2.2 i x 1) = 0) ∧
    diracInner (readP (sample n up up).1.2.2 x) (readD (sample n up up).1.2.2 x) = 1 := by
  refine ⟨fun i => (sample_fixed up up).orthogonal i x, ?_⟩
  change diracInner up up = 1
  norm_num [diracInner, pairInner, up]

/-- Opposite eigenvectors of either Dirac mass block. -/
def eigenSpin (b : Mode) (j : Fin 2) : DiracSpinor :=
  ((1,0), ((pol j : ℂ) * (match b with | .chiral => Complex.I | .scalar => 1), 0))

theorem eigen_density (b : Mode) (j : Fin 2) : diracDensity (eigenSpin b j) = 2 := by
  cases b <;> fin_cases j <;> norm_num [diracDensity, normSq, eigenSpin, pol]

theorem eigen_mass (b : Mode) (j : Fin 2) :
    massOp b (eigenSpin b j) = (pol j : ℂ) • eigenSpin b j := by
  cases b <;> fin_cases j <;>
    norm_num [massOp, axial, betaSpin, eigenSpin, pol, Complex.I_mul_I]

def line (j : Fin 2) (p : DiracSpinor) : IsoSpinor := fun l => if l = j then p else 0

theorem line_density (j : Fin 2) (p : DiracSpinor) : jrDensity (line j p) = diracDensity p := by
  have hz : diracDensity 0 = 0 := by simp [diracDensity, normSq]
  fin_cases j <;> simp [jrDensity, line, Fin.sum_univ_two, hz]

theorem line_mass (b : Mode) (i : Four) :
    onSpin (massOp b) (line i.2 (eigenSpin b i.1)) =
      (pol i.1 : ℂ) • line i.2 (eigenSpin b i.1) := by
  have h0 : massOp b 0 = 0 := by
    simpa only [zero_smul, add_zero] using massOp_linear b 0 0 0 0
  funext j
  by_cases hj : j = i.2
  · simp only [onSpin, line, ite_eq_left hj, Pi.smul_apply, eigen_mass]
  · simp only [onSpin, line, ite_eq_right hj, Pi.smul_apply, h0, smul_zero]

theorem line_pole (j : Fin 2) (p : DiracSpinor) :
    isoActSpinor (fromSeed pole).val (line j p) = (pol j : ℂ) • line j p := by
  rw [← Tilt.axisZ_seed]
  funext l
  fin_cases j <;> fin_cases l <;> simp [Tilt.axisZ, actSpinor_apply, pol, line]

theorem eigen_sample (b : Mode) (i : Four) (x : Sites n) :
    (sample n (eigenSpin b 0) (eigenSpin b 1)).1.2.2 i x = line i.2 (eigenSpin b i.1) := by
  rcases i with ⟨a,j⟩
  fin_cases a <;> rfl

theorem eigen_source (c : Couplings) (b : Mode) (q : ℝ) (i : Four) (x : Sites n) :
    sourceY b ((quartet c b q).y i) ((sample n (eigenSpin b 0) (eigenSpin b 1)).1.2.2 i x)
      (fromSeed pole) = 2 * c.gY := by
  rw [sourceY, eigen_sample, line_mass, isoAct_complex, line_pole, jrInner_smul,
    jrInner_smul, jrInner_self, line_density, eigen_density]
  rcases i with ⟨a,j⟩
  fin_cases a <;> fin_cases j <;> norm_num [Model.y, quartet, pol] <;> ring

variable [∀ a, NeZero (n a)]

theorem sample_law (c : Couplings) (b : Mode) (q : ℝ) (p d : DiracSpinor)
    (he : diracDensity p = diracDensity d) : Law (quartet c b q) (sample n p d) := by
  apply ((sample_fixed p d).law_iff c b q).mpr
  intro x
  change divergence (0 : LinkArray n) x = q * (diracDensity d - diracDensity p)
  simp [divergence, diff, he]

omit [∀ a, NeZero (n a)] in
theorem sample_links (c : Couplings) (b : Mode) (q : ℝ) (p d : DiracSpinor) (i : Four) :
    linksAt (quartet c b q) (sample n p d).1 i = fun _ _ => 1 := by
  funext a x
  change star (gridLink ((quartet c b q).Q i) (0 : LinkArray n) a x) • (1 : Mat2) = 1
  rw [gridLink_zero, star_one, one_smul]

theorem sample_number_current (r : ℝ) (i : Four) (x : Sites n) :
    jrNumberCurrent r (fun _ _ => 1) ((sample n up down).1.2.2 i) 2 x = pol i.1 := by
  rw [jrNumberCurrent, jrCurrent_eval, Matrix.one_mul, jrBond, actSpinor_one]
  rcases i with ⟨a,j⟩
  fin_cases a <;> fin_cases j <;>
    norm_num [jrInner, Fin.sum_univ_two, diracInner, pairInner, sample, lock, lockSpin,
      up, down, onSpin, hop, pauli, linearStep, pol, Complex.mul_re, Complex.mul_im]

theorem sample_current (c : Couplings) (b : Mode) (q : ℝ) (x : Sites n) :
    currentR (quartet c b q) (sample n up down).1 2 x = -2 * q := by
  simp only [currentR, sample_links, sample_number_current]
  norm_num [quartet, Fintype.sum_prod_type, Fin.sum_univ_two, pol]
  ring

theorem neutral_with_current (c : Couplings) (b : Mode) {q : ℝ} (hq : q ≠ 0) (x : Sites n) :
    valid (sample n up down) ∧ Fixed (sample n up down) ∧
      Law (quartet c b q) (sample n up down) ∧
      readP (sample n up down).1.2.2 ≠ 0 ∧ readD (sample n up down).1.2.2 ≠ 0 ∧
      currentR (quartet c b q) (sample n up down).1 2 x ≠ 0 := by
  refine ⟨?_, sample_fixed _ _, sample_law _ _ _ _ _ ?_, ?_, ?_, ?_⟩
  · intro a y
    simp [sample, lock, IsSU2Mat]
  · norm_num [up, down, diracDensity, normSq]
  · intro hp
    have hp' : up = 0 := congrFun hp x
    norm_num [up] at hp'
  · intro hd
    have hd' : down = 0 := congrFun hd x
    norm_num [down] at hd'
  · rw [sample_current]
    exact mul_ne_zero (by norm_num) hq

/-- Neutrality and the two reflections do not cancel the pole Yukawa source.
This one construction checks the chiral and scalar choices separately by cases. -/
theorem neutral_with_radial_source (c : Couplings) (b : Mode) (q : ℝ) (x : Sites n) :
    Fixed (sample n (eigenSpin b 0) (eigenSpin b 1)) ∧
    Law (quartet c b q) (sample n (eigenSpin b 0) (eigenSpin b 1)) ∧
    (quartet c b q).weight * (∑ i, sourceY b ((quartet c b q).y i)
      ((sample n (eigenSpin b 0) (eigenSpin b 1)).1.2.2 i x) (fromSeed pole)) = 4 * c.gY := by
  refine ⟨sample_fixed _ _,sample_law _ _ _ _ _ (by rw [eigen_density, eigen_density]),?_⟩
  simp only [eigen_source, Fintype.sum_prod_type, Fin.sum_univ_two]
  change (1 / 2 : ℝ) * _ = _
  ring

/-- A fixed state can violate the real constraint even with zero real electric field. -/
theorem real_constraint_independent (c : Couplings) (b : Mode) {q : ℝ}
    (hq : q ≠ 0) (x : Sites n) :
    Fixed (sample n up 0) ∧ ¬ Law (quartet c b q) (sample n up 0) := by
  refine ⟨sample_fixed _ _,fun h => ?_⟩
  have he := ((sample_fixed up 0).law_iff c b q).mp h x
  change divergence (0 : LinkArray n) x = q * (diracDensity 0 - diracDensity up) at he
  norm_num [divergence, diff, diracDensity, normSq, up] at he
  exact hq he

end Tests

end SeedCore.V5.LockU
