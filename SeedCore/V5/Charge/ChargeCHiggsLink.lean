import SeedCore.V5.Charge.ChargeCHiggsEnergy
import SeedCore.V5.Charge.ChargeCProbes

/-!
# Zmiana energii przestrzennej Higgsa na jednym łączu

Znak −I jest niewidoczny w reprezentacji dołączonej. Pozostałe
dwie próby oddzielają dowolne różne wartości Higgsa na jednym końcu,
jeżeli można niezależnie wybrać wartość na drugim końcu.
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
open SeedCore.V5.B1YM
open scoped Matrix.Norms.Frobenius

def scalarCost (G : Mat2) (A B : Color) : ℝ :=
  trPair (G * B.val * Gᴴ - A.val)ᴴ (G * B.val * Gᴴ - A.val) / 2

def scalarGap (G : Mat2) (A B : Color) : ℝ := scalarCost G A B - scalarCost 1 A B

theorem scalar_gap_flip (A B : Color) : scalarGap (-1) A B = 0 := by
  simp [scalarGap,scalarCost]

theorem scalar_gap_pair {G : Mat2} (hg : IsSU2Mat G) (A B : Color) :
    scalarGap G A B = trPair A.val (B.val - G * B.val * Gᴴ) := by
  have he : (G * B.val * Gᴴ)ᴴ = G * B.val * Gᴴ :=
    herm (adj (adjoint_unitary hg) B)
  simp only [scalarGap,scalarCost,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
    conjTranspose_sub,he,herm,trPair_sub_left,trPair_sub,trPair_conjugate (adjoint_unitary hg)]
  rw [trPair_comm (G * B.val * Gᴴ) A.val,trPair_comm B.val A.val]
  ring

theorem scalar_gap_detect {A B : Color}
    (h : ∀ G, TwoProbes G → scalarGap G A (A-B) = scalarGap G B (A-B)) :
    A = B := by
  let L := A-B
  by_contra hn
  obtain ⟨G,hg,hm⟩ := probe_moves_axis (show L ≠ 0 from sub_ne_zero.mpr hn)
  have he : scalarGap G L L = 0 := by
    have hh := h G hg
    rw [scalar_gap_pair hg.physical,scalar_gap_pair hg.physical] at hh
    rw [scalar_gap_pair hg.physical]
    exact (trPair_sub_left A.val B.val _).trans (sub_eq_zero.mpr hh)
  have hz : scalarCost 1 L L = 0 := by simp [scalarCost,trPair]
  rw [scalarGap,hz,sub_zero,scalarCost,trPair_norm] at he
  have hp := div_pos (div_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hm)) 2)
    (two_pos : (0 : ℝ) < 2)) two_pos
  exact hp.ne' he

variable {n : Fin 3 → ℕ}

def singleLink (a : Fin 3) (z : Sites n) (G : Mat2) : Links n :=
  replaceLink (fun _ _ => 1) a z G

def TrialMatrix (G : Mat2) : Prop := G = -1 ∨ TwoProbes G

def TrialLinks (U : Links n) : Prop :=
  U = (fun _ _ => 1) ∨ ∃ a z G, TrialMatrix G ∧ U = singleLink a z G

theorem TrialLinks.physical {U : Links n} (h : TrialLinks U) (b : Fin 3) (y : Sites n) :
    IsSU2Mat (U b y) := by
  rcases h with rfl | ⟨a,z,G,hg,rfl⟩
  · exact identity_su2
  have ht : IsSU2Mat G := by
    rcases hg with rfl | hp
    · exact negative_su2 identity_su2
    · exact hp.physical
  unfold singleLink replaceLink
  split_ifs <;> first | exact ht | exact identity_su2

variable [∀ b, NeZero (n b)]

theorem spatial_single (a : Fin 3) (z : Sites n) (G : Mat2) (Φ : Scalar n) :
    spatial (singleLink a z G) Φ - spatial (fun _ _ => 1) Φ =
      scalarGap G (Φ z) (Φ (after a z)) := by
  unfold spatial
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single a]
  · rw [← Finset.sum_sub_distrib,Finset.sum_eq_single z]
    · simp only [scalarGap,scalarCost,covariantDiff,singleLink,replaceLink,ite_true]
    · intro y _ hy
      simp [covariantDiff,singleLink,replaceLink,hy]
    · simp
  · intro b _ hb
    simp [covariantDiff,singleLink,replaceLink,hb]
  · simp

end SeedCore.V5.ChargeC
