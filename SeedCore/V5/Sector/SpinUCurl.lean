import SeedCore.V5.Sector.SpinUWitness
import SeedCore.V5.Witness.UniPulse
import SeedCore.V5.YangMills.B1RestrictDeparture

/-!
# Ten sam dublet neutralny wzbudza strumień abelowy

Obliczenie lokalne obejmuje dowolne m, r i oba tryby Yukawy.
Nie wynika z niego, że łącza kolorowe pozostają równe jedynce.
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
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.Product
namespace SeedCore.V5.SpinU

open SeedCore.V5.B1Restrict (zero_left_bond zero_right_bond flux_derivative flux_neg
  magnetic_eq_zero_iff)
open Filter Topology

theorem pair_number2 (r : ℝ) (i : Fin 2) :
    (Complex.I * jrBond r 2 1 (pair i) (pair i)).re = -(2 * pol i) := by
  fin_cases i <;> norm_num [pair, pol, jrBond, jrInner, actSpinor_one, Fin.sum_univ_two,
    diracInner, pairInner, onSpin, hop, pauli, linearStep, Complex.mul_re, Complex.mul_im]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem witness_current (c : Couplings) (b : Mode) (q : ℝ) (K : Color) :
    currentR (duo c b q) (witness n K).1 2 0 = 2 * q := by
  have ha (i : Fin 2) : layer i (after 2 (0 : Sites n)) = pair i := by
    simp [layer, after]
  simp only [currentR, jrNumberCurrent, jrCurrent_eval, linksAt, parallelLink,
    witness, gridLink_zero, star_one, one_smul, Matrix.mul_one, layer_origin, ha, pair_number2]
  norm_num [duo, pol, Fin.sum_univ_two]
  ring

/-- Krawędź w kierunku 2 niesie prąd w warstwie. Pozostałe trzy
krawędzie wskazanej plakietki mają przynajmniej jeden pusty koniec. -/
theorem supported_curl {ι : Type} [Fintype ι] (hn : 1 < n 0) (d : Model ι)
    (w : Config n ι) (h : ∀ i x, x 0 ≠ 0 → w.2.2 i x = 0) :
    flux (currentR d w) 2 0 0 = currentR d w 2 0 := by
  have h1 : (1 : Fin (n 0)) ≠ 0 := by
    intro he
    have hh := congrArg Fin.val he
    rw [Fin.val_one', Nat.mod_eq_of_lt hn, Fin.val_zero] at hh
    exact Nat.one_ne_zero hh
  have hb (i : ι) : w.2.2 i (after 0 (0 : Sites n)) = 0 :=
    h i _ (by simp [after, h1])
  have hc (i : ι) : w.2.2 i (after 0 (after 2 (0 : Sites n))) = 0 :=
    h i _ (by simp [after, h1])
  rw [flux]
  simp only [currentR, jrNumberCurrent, jrCurrent_eval, hb, hc, zero_left_bond,
    zero_right_bond, mul_zero, Complex.zero_re, Finset.sum_const_zero, add_zero, sub_zero]

theorem witness_curl (hn : 1 < n 0) (c : Couplings) (b : Mode) (q : ℝ) (K : Color) :
    flux (currentR (duo c b q) (witness n K).1) 2 0 0 = 2 * q := by
  rw [supported_curl hn, witness_current]
  intro i x hx
  simp [witness, layer, hx]

/-- Obie pochodne abelowe wyciągnięte bezpośrednio z pełnego pola
wektorowego. Żaden warunek ewolucji zredukowanej nie jest potrzebny. -/
theorem maxwell_parts {ι : Type} [Fintype ι] {d : Model ι} {z : ℝ → World n ι}
    (hz : Motion d z) (t : ℝ) :
    (∀ a x, HasDerivAt (fun u => (z u).1.2.1 a x) (-(z t).2.2 a x) t) ∧
    (∀ a x, HasDerivAt (fun u => (z u).2.2 a x)
      (magnetic (z t).1.2.1 a x - currentR d (z t).1 a x) t) := by
  obtain ⟨hw,hp⟩ := (derivative_prod_iff _ _ _).mp (hz t)
  obtain ⟨_,hf⟩ := (derivative_prod_iff _ _ _).mp hw
  obtain ⟨ha,_⟩ := (derivative_prod_iff _ _ _).mp hf
  obtain ⟨_,he⟩ := (derivative_prod_iff _ _ _).mp hp
  exact ⟨fun a => hasDerivAt_pi.mp (hasDerivAt_pi.mp ha a),
    fun a => hasDerivAt_pi.mp (hasDerivAt_pi.mp he a)⟩

/-- Dla każdego pełnego ruchu strumień tej plakietki ma wyraz wiodący
q t², również gdy m, r lub sprzężenie Yukawy są niezerowe. -/
theorem witness_flux_limit {c : Couplings} {b : Mode} {q : ℝ} {K : Color}
    (hn : 1 < n 0) {z : ℝ → World n (Fin 2)} (hz : Motion (duo c b q) z)
    (h0 : z 0 = witness n K) :
    Tendsto (fun t => flux (z t).1.2.1 2 0 0 / t^2) (𝓝[≠] (0 : ℝ)) (𝓝 q) := by
  have hb : flux (z 0).1.2.1 = 0 := by
    rw [h0]
    funext a k x
    exact flux_zero a k x
  refine quadratic_limit (B := fun t => flux (z t).1.2.1 2 0 0)
    (dB := fun t => -flux (z t).2.2 2 0 0) ?_ ?_ ?_ ?_
  · intro t
    have hh := flux_derivative (A := fun s => (z s).1.2.1) (D := -(z t).2.2)
      (maxwell_parts hz t).1 2 0 0
    rw [flux_neg] at hh
    exact hh
  · exact congrFun (congrFun (congrFun hb 2) 0) 0
  · rw [h0]
    change -flux (0 : LinkArray n) 2 0 0 = 0
    rw [flux_zero, neg_zero]
  · have hh := (flux_derivative (A := fun s => (z s).2.2)
        (D := magnetic (z 0).1.2.1 - currentR (duo c b q) (z 0).1)
        (maxwell_parts hz 0).2 2 0 0).neg
    rw [(magnetic_eq_zero_iff _).mpr hb, zero_sub, flux_neg, Pi.neg_apply, Pi.neg_apply,
      Pi.neg_apply, neg_neg, h0, witness_curl hn] at hh
    exact hh

theorem witness_flux {c : Couplings} {b : Mode} {q : ℝ} {K : Color}
    (hn : 1 < n 0) (hq : q ≠ 0) {z : ℝ → World n (Fin 2)} (hz : Motion (duo c b q) z)
    (h0 : z 0 = witness n K) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ flux (z t).1.2.1 2 0 0 ≠ 0 := by
  exact quadratic_immediate (B := fun t => flux (z t).1.2.1 2 0 0) hq
    (witness_flux_limit hn hz h0) ε hε

end SeedCore.V5.SpinU
