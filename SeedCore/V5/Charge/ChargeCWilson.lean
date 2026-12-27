import SeedCore.V5.Charge.ChargeCSite

/-!
# Wilson z operatorami zależnymi od miejsca

Różnica dwóch dróg tam i z powrotem daje 4ir αₐβ. Te iloczyny
komutują z endomorfizmem w każdym węźle. Zastosowanie αᵦβ z b ≠ a
po obu stronach skoku odtwarza jego drugi znak na TEJ SAMEJ krawędzi.
Nie odwracamy macierzy skoku, która dla |r| = 1 jest osobliwa.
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

def crossSpin (a : Fin 3) (p : DiracSpinor) : DiracSpinor := alphaSpin a (betaSpin p)

theorem round_trip (r : ℝ) (a : Fin 3) (p : DiracSpinor) :
    hop r 1 a (hop r (-1) a p) - hop r (-1) a (hop r 1 a p) =
      (4 * (r : ℂ) * Complex.I) • crossSpin a p := by
  apply Prod.ext <;>
    simp only [hop,crossSpin,alphaSpin,betaSpin, Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
      Prod.smul_snd,pauli_smul,pauli_sub,Complex.ofReal_one,Complex.ofReal_neg] <;> module

theorem transverse_swap (r : ℝ) {a b : Fin 3} (hne : b ≠ a) (p : DiracSpinor) :
    crossSpin b (hop r 1 a (crossSpin b p)) = hop r (-1) a p := by
  have hc (v : SeedPair) : pauli b (pauli a (pauli b v)) = -pauli a v := by
    simpa only [pauli_sq] using eq_neg_of_add_eq_zero_left (pauli_anticomm hne (pauli b v))
  apply Prod.ext <;>
    simp only [hop,crossSpin,alphaSpin,betaSpin,pauli_smul,pauli_sub,pauli_neg,pauli_sq,
      hc,Complex.ofReal_one,Complex.ofReal_neg] <;> module

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {Y : DiracSpinor → DiracSpinor}
variable {m r g : ℝ} {T : Sites n → Internal}

theorem SiteBlocks.cross (h : SiteBlocks Y m r g T) (hr : r ≠ 0) (x : Sites n)
    (a : Fin 3) (p : DiracSpinor) :
    firstBlock (T x) (crossSpin a p) = crossSpin a (firstBlock (T x) p) := by
  have hc : 4 * (r : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hr)) Complex.I_ne_zero
  apply (smul_right_inj hc).mp
  rw [← map_smul, ← round_trip, map_sub, h.spin_forward, h.spin_back, h.spin_back,
    h.spin_forward, before_after, after_before, round_trip]

theorem SiteBlocks.second_sign (h : SiteBlocks Y m r g T) (hr : r ≠ 0) (x : Sites n)
    (a : Fin 3) (p : DiracSpinor) :
    firstBlock (T x) (hop r (-1) a p) = hop r (-1) a (firstBlock (T (after a x)) p) := by
  obtain ⟨b,hb⟩ := exists_ne a
  rw [← transverse_swap r hb, h.cross hr, h.spin_forward, h.cross hr, transverse_swap _ hb]

theorem SiteBlocks.transport_beta (h : SiteBlocks Y m r g T) (hr : r ≠ 0) (x : Sites n)
    (a : Fin 3) (p : DiracSpinor) :
    firstBlock (T x) (betaSpin p) = betaSpin (firstBlock (T (after a x)) p) := by
  have hc : -2 * (r : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
    (Complex.ofReal_ne_zero.mpr hr)
  apply (smul_right_inj hc).mp
  rw [← map_smul, ← hop_sum r a, map_add,h.spin_forward,h.second_sign hr,hop_sum]

theorem SiteBlocks.transport_alpha (h : SiteBlocks Y m r g T) (hr : r ≠ 0) (x : Sites n)
    (a : Fin 3) (p : DiracSpinor) :
    firstBlock (T x) (alphaSpin a p) = alphaSpin a (firstBlock (T (after a x)) p) := by
  apply (smul_right_inj (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero)).mp
  rw [← map_smul, ← hop_difference r, map_sub,h.spin_forward,h.second_sign hr,hop_difference]

theorem SiteBlocks.flip (h : SiteBlocks Y m r g T) (hr : r ≠ 0)
    (x : Sites n) (a : Fin 3) (p : DiracSpinor) :
    firstBlock (T (after a x)) p = betaSpin (firstBlock (T x) (betaSpin p)) := by
  rw [h.transport_beta hr]
  rfl

theorem SiteBlocks.double_step (h : SiteBlocks Y m r g T) (hr : r ≠ 0)
    (x : Sites n) (a : Fin 3) :
    T (after a (after a x)) = T x := by
  apply LinearMap.ext
  intro X
  rw [equivariant_spin (h.colour _),equivariant_spin (h.colour x)]
  funext i
  simp only [onSpin,h.flip hr]
  rfl

end SeedCore.V5.ChargeC
