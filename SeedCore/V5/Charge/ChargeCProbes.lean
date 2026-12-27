import SeedCore.V5.Charge.ChargeCOperator

/-!
# Od całego operatora do pojedynczego skoku

Wystarczają fizyczne, stałe przestrzennie łącza SU(2) i stały spinor.
Różnica wartości dla M i −M na jednej osi wydziela parę skoków.
I oraz diag(i,−i) wyznaczają jej sumę i różnicę. Dowód działa także,
gdy sąsiedzi są tym samym węzłem, nawet na torusie jednopunktowym.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix

theorem negative_su2 {M : Mat2} (hM : IsSU2Mat M) : IsSU2Mat (-M) := by
  refine ⟨by rw [conjTranspose_neg, neg_mul_neg, hM.1],
    by rw [conjTranspose_neg, neg_mul_neg, hM.2.1], ?_⟩
  simpa [Matrix.det_fin_two] using hM.2.2

theorem act_negative (M : Mat2) (X : IsoSpinor) :
    isoActSpinor (-M) X = -isoActSpinor M X := by
  simpa only [neg_one_smul] using actSpinor_smul (-1) M X

theorem act_subtract (M : Mat2) (X Z : IsoSpinor) :
    isoActSpinor M (X-Z) = isoActSpinor M X - isoActSpinor M Z := by
  funext i
  simp only [actSpinor_apply, Pi.sub_apply, smul_sub]
  abel

theorem quarter_dagger : quarterᴴ = -quarter := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [quarter,diag₂,Matrix.conjTranspose_apply]

def hopPair (r : ℝ) (a : Fin 3) (M : Mat2) (X : IsoSpinor) : IsoSpinor :=
  isoActSpinor M (onSpin (hop r 1 a) X) + isoActSpinor Mᴴ (onSpin (hop r (-1) a) X)

theorem hopPair_unit (r : ℝ) (a : Fin 3) (X : IsoSpinor) :
    hopPair r a 1 X = onSpin (hop r 1 a) X + onSpin (hop r (-1) a) X := by
  rw [hopPair, actSpinor_one, conjTranspose_one, actSpinor_one]

theorem hopPair_quarter (r : ℝ) (a : Fin 3) (X : IsoSpinor) :
    hopPair r a quarter X = isoActSpinor quarter
      (onSpin (hop r 1 a) X - onSpin (hop r (-1) a) X) := by
  rw [hopPair, quarter_dagger, act_negative, act_subtract, sub_eq_add_neg]

theorem recover_directions {p q v w : IsoSpinor}
    (hs : p + q = v + w) (hd : p - q = v - w) : p = v ∧ q = w := by
  have hp : p = v := by
    apply (smul_right_inj (two_ne_zero : (2 : ℂ) ≠ 0)).mp
    calc
      (2 : ℂ) • p = (p+q) + (p-q) := by rw [two_smul]; abel
      _ = (v+w) + (v-w) := by rw [hs,hd]
      _ = _ := by rw [two_smul]; abel
  rw [hp] at hs
  exact ⟨hp, add_left_cancel hs⟩

variable {n : Fin 3 → ℕ}

def probeLink (n : Fin 3 → ℕ) (a : Fin 3) (M : Mat2) : NonAbelianLinks n 2 :=
  fun b _ => if b = a then M else 1

theorem probe_su2 (n : Fin 3 → ℕ) (a : Fin 3) {M : Mat2} (hM : IsSU2Mat M) :
    ∀ b x, IsSU2Mat (probeLink n a M b x) := by
  intro b x
  unfold probeLink
  split
  · exact hM
  · exact identity_su2

variable [∀ a, NeZero (n a)] {Y : DiracSpinor → DiracSpinor} {m r g : ℝ} {T : Internal}

/-- Tożsamość dla samej różnicy dwóch operatorów, bez założenia symetrii. -/
theorem probe_difference (Y : DiracSpinor → DiracSpinor) (m r g : ℝ) (a : Fin 3)
    (M : Mat2) (Φ : Sites n → Mat2) (X : IsoSpinor) (x : Sites n) :
    fullH Y m r g (probeLink n a M) Φ (fun _ => X) x -
    fullH Y m r g (probeLink n a (-M)) Φ (fun _ => X) x = hopPair r a M X := by
  rw [full_hopping, full_hopping, add_sub_add_left_eq_sub, ← smul_sub,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · simp only [probeLink, ite_true, conjTranspose_neg, act_negative, ← neg_add,
      sub_neg_eq_add, ← two_smul ℂ]
    exact inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0) (hopPair r a M X)
  · intro b _ hb
    simp [probeLink, hb]
  · simp

theorem InternalSymmetry.pair (h : InternalSymmetry n Y m r g T)
    (a : Fin 3) {M : Mat2} (hM : IsSU2Mat M) (X : IsoSpinor) :
    T (hopPair r a M X) = hopPair r a M (T X) := by
  have hp := h.2 _ (probe_su2 n a hM) (fun _ => 0) (fun _ => zero_alg) (fun _ => X) 0
  have hn := h.2 _ (probe_su2 n a (negative_su2 hM)) (fun _ => 0) (fun _ => zero_alg)
    (fun _ => X) 0
  have e := congrArg₂ (· - ·) hp hn
  rwa [← map_sub, probe_difference, probe_difference] at e

theorem InternalSymmetry.directions (h : InternalSymmetry n Y m r g T)
    (a : Fin 3) (X : IsoSpinor) :
    T (onSpin (hop r 1 a) X) = onSpin (hop r 1 a) (T X) ∧
    T (onSpin (hop r (-1) a) X) = onSpin (hop r (-1) a) (T X) := by
  apply recover_directions
  · simpa only [hopPair_unit, map_add] using h.pair a identity_su2 X
  · have e := h.pair a quarter_su2 X
    rw [hopPair_quarter, hopPair_quarter, h.1 _ quarter_su2, map_sub] at e
    exact act_injective quarter_su2.1 e

theorem InternalSymmetry.blocks (h : InternalSymmetry n Y m r g T) : Blocks Y m r g T := by
  have hf (a X) := (h.directions a X).1
  have hb (a X) := (h.directions a X).2
  refine ⟨h.1,hf,hb,?_⟩
  intro Φ hΦ X
  have e := h.2 (fun _ _ => 1) (fun _ _ => identity_su2) (fun _ => Φ) (fun _ => hΦ)
    (fun _ => X) 0
  simp only [full_hopping, conjTranspose_one, actSpinor_one, map_add, map_smul,
    map_sum, hf, hb] at e
  exact add_right_cancel e

theorem symmetry_iff_blocks :
    InternalSymmetry n Y m r g T ↔ Blocks Y m r g T :=
  ⟨InternalSymmetry.blocks, Blocks.symmetry⟩

theorem symmetry_iff_normal (hY : SpinLinear Y) (hy : MixesWeyl Y) :
    InternalSymmetry n Y m r g T ↔ NormalForm m r g T :=
  symmetry_iff_blocks.trans (blocks_iff_normal hY hy)

end SeedCore.V5.ChargeC
