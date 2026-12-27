import SeedCore.V5.Witness.PullGridWitness

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.PullGrid

open SeedCore.V5.Slab SeedCore.V5.LightU

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-!
These are real face fluxes. Their sum over one orientation is zero on
the torus, even when the magnitude on each face is large. An energy
estimate separates a fixed kick from the family of arbitrary targets.
-/

theorem sum_flux_zero (A : LinkArray n) (a b : Fin 3) : (∑ x, flux A a b x) = 0 := by
  have ha : (∑ x, A b (after a x)) = ∑ x, A b x := Equiv.sum_comp (translation a) (A b)
  have hb : (∑ x, A a (after b x)) = ∑ x, A a x := Equiv.sum_comp (translation b) (A a)
  simp only [flux, Finset.sum_sub_distrib, Finset.sum_add_distrib, ha, hb]
  ring

theorem kick_energy (m r q v : ℝ) :
    twoSpeciesTotalEnergy m r q (Slab.up (Slab.flip seedMatter)) (Slab.up seedMatter)
      (sheet 0) (sheet (pulse (-v))) = v^2 / 2 := by
  have hD : matterEnergy m r q 0 (Slab.up (Slab.flip seedMatter)) = 0 := by
    simp [matterEnergy, twoSites_hamiltonian, Slab.up, Slab.flip, rev, plus, seedMatter,
      betaSpin, diracInner, pairInner]
  have hP : matterEnergy m r (-q) 0 (Slab.up seedMatter) = 0 := by
    simp [matterEnergy, twoSites_hamiltonian, Slab.up, plus, seedMatter,
      betaSpin, diracInner, pairInner]
  rw [twoSpeciesTotalEnergy, sheet_zero, hD, hP, add_zero, add_zero]
  simp [emEnergy, flux, sheet, pulse, occupied]

theorem start_energy (h : Even (n 0)) (m r q v : ℝ) :
    twoSpeciesTotalEnergy m r q (readD (start h v)) (readP (start h v))
      (start h v).1.2.1 (start h v).2.2 = (parity h).degree * (v^2 / 2) := by
  rw [start, Cover.readD_slab, Cover.readP_slab]
  exact ((parity h).twoEnergy_pull m r q (Slab.up (Slab.flip seedMatter))
    (Slab.up seedMatter) (sheet 0) (sheet (pulse (-v)))).trans
      (congrArg (fun e : ℝ => (parity h).degree * e) (kick_energy m r q v))

theorem magnetic_lower (A E : LinkArray n) :
    (∑ x, flux A 2 0 x ^ 2) / 2 ≤ emEnergy A E := by
  have he : 0 ≤ ∑ a, ∑ x, E a x ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [emEnergy]
  refine le_add_of_nonneg_of_le (div_nonneg he (by norm_num)) ?_
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
  rw [flux_skew A 2 0 x, neg_sq]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)

namespace Launch

variable {h : Even (n 0)} {c : Couplings} {b : Mode} {q v : ℝ} {z : ℝ → Duo n}

theorem flux_square (hz : Launch h c b q v z) (t : ℝ) (x : Sites n) :
    flux (z t).1.2.1 2 0 x ^ 2 = signal (z t) ^ 2 := by
  rw [hz.pattern]
  split
  · rfl
  · exact neg_sq _

theorem initial_energy (hz : Launch h c b q v z) :
    energy (duo c b q) (z 0) = (parity h).degree * (v^2 / 2) := by
  rw [hz.pair.energy_v4, hz.pair.certified.start, start_energy]

theorem scaled_square (hz : Launch h c b q v z) (t : ℝ) :
    (parity h).degree * signal (z t) ^ 2 ≤ emEnergy (z t).1.2.1 (z t).2.2 := by
  have hb := magnetic_lower (z t).1.2.1 (z t).2.2
  simp only [hz.flux_square t, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    (parity h).card, two_card, Nat.cast_mul, Nat.cast_ofNat] at hb
  linarith

/-- Uniform in time and in all three side lengths. At fixed mass and
Wilson coefficient, increasing only the lattice volume or q does not
give an arbitrarily large physical field for a fixed kick velocity. -/
theorem uniform_flux (hz : Launch h c b q v z) (t : ℝ) (x : Sites n) :
    flux (z t).1.2.1 2 0 x ^ 2 ≤ v^2 / 2 + 2 * (|c.m| + 3 + 6 * |c.r|) := by
  have hu := twoSpecies_emEnergy_uniform_bound c.m c.r q (readD ∘ z) (readP ∘ z)
    (fun s => (z s).1.2.1) (fun s => (z s).2.2) hz.pair.v4 t
  simp only [Function.comp_apply, ← hz.pair.energy_v4, hz.initial_energy,
    (hz.pair.populations 0).1, (hz.pair.populations 0).2] at hu
  rw [hz.flux_square]
  have hpos : (0 : ℝ) < (parity h).degree := Nat.cast_pos.mpr (parity h).positive
  apply (mul_le_mul_iff_right₀ hpos).mp
  refine (hz.scaled_square t).trans (hu.trans ?_)
  exact le_of_eq (by ring)

end Launch

theorem Excitation.uniform_flux {h : Even (n 0)} {c : Couplings} {b : Mode} {q : ℝ}
    {z : ℝ → Duo n} (hz : Excitation h c b q z) (t : ℝ) (x : Sites n) :
    flux (z t).1.2.1 2 0 x ^ 2 ≤ 2 * (|c.m| + 3 + 6 * |c.r|) := by
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_add] using hz.launch.uniform_flux t x

end SeedCore.V5.PullGrid
