import SeedCore.V5.Sector.SpinUDefect

/-!
# Ostrość założeń o masie i członie Wilsona

Dwie konfiguracje centralne U = I i U = −I rozróżniają m oraz m+6r.
Test działa również na torusie jednowęzłowym. Badamy pełny hamiltonian,
a konieczność wynika już z jego zachowania na stanach fizycznych.
-/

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
namespace SeedCore.V5.SpinU

/-- Spinor w dodatniej przestrzeni własnej β, o gęstości 2. -/
def testSpin : IsoSpinor := ![(pole, pole), 0]

theorem testSpin_beta : onSpin betaSpin testSpin = testSpin := by
  funext j
  fin_cases j <;> rfl

theorem testSpin_density : jrDensity testSpin = 2 := by
  norm_num [jrDensity, Fin.sum_univ_two, diracDensity, testSpin, pole, normSq]

theorem testSpin_bond (r e : ℝ) (a : Fin 3) :
    (jrBond r a ((e : ℂ) • (1 : Mat2)) testSpin testSpin).re = -(2 * e * r) := by
  rw [jrBond, actSpinor_smul, actSpinor_one, jrInner_smul]
  have he : jrInner testSpin (onSpin (hop r 1 a) testSpin) = -2 * (r : ℂ) := by
    simp [jrInner, Fin.sum_univ_two, testSpin, pole, onSpin, hop, diracInner, pairInner]
    ring
  rw [he]
  simp
  ring

variable {ι : Type} {n : Fin 3 → ℕ}

def uniform (n : Fin 3 → ℕ) (ι : Type) (e : ℝ) : World n ι :=
  (((fun _ _ => (e : ℂ) • (1 : Mat2), 0), 0, fun _ _ => testSpin), (0,0), 0)

theorem uniform_valid {e : ℝ} (he : e = 1 ∨ e = -1) : valid (uniform n ι e) := by
  intro a x
  rcases he with rfl | rfl <;> simp [uniform, IsSU2Mat, Matrix.det_fin_two]

variable [∀ a, NeZero (n a)]

theorem uniform_matter (d : Model ι) (i : ι) (e : ℝ) :
    matterTerm d (uniform n ι e).1 i =
      (Fintype.card (Sites n) : ℝ) * (2 * (d.c.m + 3 * d.c.r - 3 * e * d.c.r)) := by
  have hz (x : Sites n) : sourceY d.mode (d.y i) ((uniform n ι e).1.2.2 i x)
      ((uniform n ι e).1.1.2 x) = 0 := by
    simp [sourceY, uniform, jrInner, diracInner, pairInner, actSpinor_apply]
  have hl (a : Fin 3) (x : Sites n) : linksAt d (uniform n ι e).1 i a x =
      (e : ℂ) • (1 : Mat2) := by simp [linksAt, parallelLink, uniform, gridLink_zero]
  rw [matter_split, jrEnergy_decomp]
  simp only [hz, Finset.sum_const_zero, add_zero, bondAt, hl]
  simp only [uniform, onsite, Complex.ofReal_zero, zero_smul, add_zero, testSpin_beta,
    jrInner_smul, jrInner_self, testSpin_density, testSpin_bond, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Fintype.card_fin]
  push_cast
  ring

variable [Fintype ι] {d : Model ι}

/-- Informacja o prędkości zawiera w szczególności pełny operator spinorowy.
Stąd w każdym stanie komutacja prędkości wymusza równość energii. -/
theorem speed_symmetry_implies_energy {s : World n ι}
    (h : speed d (sigma s) = sigma (speed d s)) : energy d (sigma s) = energy d s := by
  have he : speed (reverseModel d) s = speed d s := by
    apply involution.injective
    rw [← reverse_speed, reverse_sq]
    exact h
  have hh (i : ι) : spinH (reverseModel d) s.1 i = spinH d s.1 i := by
    apply (smul_right_inj (neg_ne_zero.mpr Complex.I_ne_zero)).mp
    exact congrArg (fun w : World n ι => w.1.2.2 i) he
  have hv := reverse_energy (reverseModel d) s
  rw [reverse_sq] at hv
  rw [hv]
  simp only [energy, vEnergy, matterTerm, hh]
  rfl

variable [Nonempty ι]

theorem uniform_necessary (d : Model ι) (e : ℝ)
    (h : energy d (sigma (uniform n ι e)) = energy d (uniform n ι e)) :
    d.c.m + 3 * d.c.r - 3 * e * d.c.r = 0 := by
  have hv := reverse_energy (reverseModel d) (uniform n ι e)
  rw [reverse_sq] at hv
  rw [hv, energy, energy, vEnergy, vEnergy] at h
  have hb : bosonic (reverseModel d).c (bare (uniform n ι e).1) =
      bosonic d.c (bare (uniform n ι e).1) := rfl
  rw [hb, add_left_inj, add_right_inj, add_right_inj] at h
  have hw : (reverseModel d).weight = d.weight := rfl
  rw [hw] at h
  have hsum := mul_left_cancel₀ d.positive.ne' h
  simp only [uniform_matter, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hsum
  have hi : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hn : (Fintype.card (Sites n) : ℝ) ≠ 0 := by positivity
  have hh := mul_left_cancel₀ hn (mul_left_cancel₀ hi hsum)
  simp only [reverseModel] at hh
  linarith

/-- Wersja ostra dla każdego niepustego zbioru smaków. Dla pustego
zbioru parametry fermionowe nie występują w hamiltonianie. -/
theorem energy_parameters_iff (d : Model ι) :
    (∀ s : World n ι, valid s → energy d (sigma s) = energy d s) ↔
      d.c.m = 0 ∧ d.c.r = 0 ∧ ∀ i, d.y i = 0 := by
  constructor
  · intro h
    have h₁ := uniform_necessary d 1 (h _ (uniform_valid (Or.inl rfl)))
    have h₂ := uniform_necessary d (-1) (h _ (uniform_valid (Or.inr rfl)))
    have hm : d.c.m = 0 := by linarith
    have hr : d.c.r = 0 := by linarith
    exact ⟨hm,hr,(energy_symmetry_iff hm hr).mp h⟩
  · rintro ⟨hm,hr,hy⟩ s _
    exact silent_energy hm hr hy s

theorem speed_parameters_iff (d : Model ι) :
    (∀ s : World n ι, valid s → speed d (sigma s) = sigma (speed d s)) ↔
      d.c.m = 0 ∧ d.c.r = 0 ∧ ∀ i, d.y i = 0 := by
  constructor
  · intro h
    exact (energy_parameters_iff d).mp (fun s hs => speed_symmetry_implies_energy (h s hs))
  · rintro ⟨hm,hr,hy⟩ s _
    exact silent_speed hm hr hy s

/-- Odpowiednik dla samych trajektorii. Do konieczności wystarcza
istnienie jednego pełnego ruchu z każdego stanu z łączami SU(2).
Nie trzeba zakładać jego jednoznaczności ani zachowania więzów. -/
theorem motion_parameters_iff (d : Model ι)
    (hex : ∀ s : World n ι, valid s → ∃ z : ℝ → World n ι, z 0 = s ∧ Motion d z) :
    (∀ z : ℝ → World n ι, valid (z 0) → Motion d z → Motion d (fun t => sigma (z t))) ↔
      d.c.m = 0 ∧ d.c.r = 0 ∧ ∀ i, d.y i = 0 := by
  constructor
  · intro h
    apply (speed_parameters_iff d (n := n)).mp
    intro s hs
    obtain ⟨z,h0,hz⟩ := hex s hs
    have hu := h z (by rw [h0]; exact hs) hz
    have he : speed d (sigma (z 0)) = sigma (speed d (z 0)) :=
      (hu 0).unique (transform_deriv sigma (hz 0))
    rw [h0] at he
    exact he
  · rintro ⟨hm,hr,hy⟩ z _ hz t
    rw [silent_speed hm hr hy]
    exact transform_deriv sigma (hz t)

end SeedCore.V5.SpinU
