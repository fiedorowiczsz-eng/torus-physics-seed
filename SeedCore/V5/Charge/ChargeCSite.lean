import SeedCore.V5.Charge.ChargeCProbes

/-!
# Wariant z reprezentacją zależną od węzła

Założenie jednego ustalonego działania wewnętrznego w każdym węźle
jest naturalne dla jednego standardowego gatunku. Tu rozluźniamy je
i wyprowadzamy równania przeplatania na krawędziach bez identyfikacji
endomorfizmów przy różnych końcach. Nadal testujemy wszystkie tła.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def SiteSymmetry (Y : DiracSpinor → DiracSpinor) (m r g : ℝ)
    (T : Sites n → Internal) : Prop :=
  (∀ x, ColourEquivariant (T x)) ∧ ∀ (U : NonAbelianLinks n 2), (∀ a x, IsSU2Mat (U a x)) →
    ∀ Φ : Sites n → Mat2, (∀ x, IsSu2Alg (Φ x)) →
    ∀ (Ψ : DoubletField n) (x : Sites n),
      T x (fullH Y m r g U Φ Ψ x) = fullH Y m r g U Φ (fun y => T y (Ψ y)) x

structure SiteBlocks (Y : DiracSpinor → DiracSpinor) (m r g : ℝ)
    (T : Sites n → Internal) : Prop where
  colour : ∀ x, ColourEquivariant (T x)
  forward : ∀ x a X,
    T x (onSpin (hop r 1 a) X) = onSpin (hop r 1 a) (T (after a x) X)
  backward : ∀ x a X,
    T x (onSpin (hop r (-1) a) X) = onSpin (hop r (-1) a) (T (before a x) X)
  local_eq : ∀ x Φ, IsSu2Alg Φ → ∀ X,
    T x (siteBlock Y m r g Φ X) = siteBlock Y m r g Φ (T x X)

def twoEnds (r : ℝ) (a : Fin 3) (M : Mat2) (Ψ : DoubletField n) (x : Sites n) : IsoSpinor :=
  isoActSpinor M (onSpin (hop r 1 a) (Ψ (after a x))) +
  isoActSpinor Mᴴ (onSpin (hop r (-1) a) (Ψ (before a x)))

theorem variable_probe (Y : DiracSpinor → DiracSpinor) (m r g : ℝ) (a : Fin 3)
    (M : Mat2) (Ψ : DoubletField n) (x : Sites n) :
    fullH Y m r g (probeLink n a M) 0 Ψ x -
    fullH Y m r g (probeLink n a (-M)) 0 Ψ x = twoEnds r a M Ψ x := by
  rw [full_hopping, full_hopping, add_sub_add_left_eq_sub, ← smul_sub,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · simp only [probeLink, ite_true, conjTranspose_neg, act_negative, ← neg_add,
      sub_neg_eq_add, ← two_smul ℂ]
    exact inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0) (twoEnds r a M Ψ x)
  · intro b _ hb
    simp [probeLink, hb]
  · simp

variable {Y : DiracSpinor → DiracSpinor} {m r g : ℝ} {T : Sites n → Internal}

theorem SiteSymmetry.pair (h : SiteSymmetry Y m r g T) (x : Sites n)
    (a : Fin 3) {M : Mat2} (hM : IsSU2Mat M) (X : IsoSpinor) :
    T x (twoEnds r a M (fun _ => X) x) = twoEnds r a M (fun y => T y X) x := by
  have hp := h.2 _ (probe_su2 n a hM) 0 (fun _ => zero_alg) (fun _ => X) x
  have hn := h.2 _ (probe_su2 n a (negative_su2 hM)) 0 (fun _ => zero_alg) (fun _ => X) x
  have e := congrArg₂ (· - ·) hp hn
  rwa [← map_sub, variable_probe, variable_probe] at e

theorem SiteSymmetry.directions (h : SiteSymmetry Y m r g T)
    (x : Sites n) (a : Fin 3) (X : IsoSpinor) :
    T x (onSpin (hop r 1 a) X) = onSpin (hop r 1 a) (T (after a x) X) ∧
    T x (onSpin (hop r (-1) a) X) = onSpin (hop r (-1) a) (T (before a x) X) := by
  apply recover_directions
  · simpa only [twoEnds,conjTranspose_one,actSpinor_one,map_add] using h.pair x a identity_su2 X
  · have e := h.pair x a quarter_su2 X
    simp only [twoEnds,quarter_dagger,act_negative,← sub_eq_add_neg,← act_subtract,
      h.1 x _ quarter_su2,map_sub] at e
    exact act_injective quarter_su2.1 e

theorem SiteSymmetry.blocks (h : SiteSymmetry Y m r g T) : SiteBlocks Y m r g T := by
  have hf (x a X) := (h.directions x a X).1
  have hb (x a X) := (h.directions x a X).2
  refine ⟨h.1,hf,hb,?_⟩
  intro x Φ hΦ X
  have e := h.2 (fun _ _ => 1) (fun _ _ => identity_su2) (fun _ => Φ) (fun _ => hΦ)
    (fun _ => X) x
  simp only [full_hopping, conjTranspose_one, actSpinor_one, map_add, map_smul,
    map_sum, hf, hb] at e
  exact add_right_cancel e

theorem SiteBlocks.symmetry (h : SiteBlocks Y m r g T) : SiteSymmetry Y m r g T := by
  refine ⟨h.colour,fun U _ Φ hΦ Ψ x => ?_⟩
  rw [full_hopping,full_hopping,map_add,h.local_eq x _ (hΦ x),map_smul,map_sum]
  simp only [map_add, equivariant_matrix (h.colour x), h.forward, h.backward]

theorem site_iff_blocks : SiteSymmetry Y m r g T ↔ SiteBlocks Y m r g T :=
  ⟨SiteSymmetry.blocks, SiteBlocks.symmetry⟩

theorem SiteBlocks.spin_forward (h : SiteBlocks Y m r g T) (x : Sites n)
    (a : Fin 3) (p : DiracSpinor) :
    firstBlock (T x) (hop r 1 a p) = hop r 1 a (firstBlock (T (after a x)) p) := by
  have e := h.forward x a ![p,0]
  rw [equivariant_spin (h.colour x),equivariant_spin (h.colour (after a x))] at e
  exact congrFun e 0

theorem SiteBlocks.spin_back (h : SiteBlocks Y m r g T) (x : Sites n)
    (a : Fin 3) (p : DiracSpinor) :
    firstBlock (T x) (hop r (-1) a p) = hop r (-1) a (firstBlock (T (before a x)) p) := by
  have e := h.backward x a ![p,0]
  rw [equivariant_spin (h.colour x),equivariant_spin (h.colour (before a x))] at e
  exact congrFun e 0

theorem SiteBlocks.mass (h : SiteBlocks Y m r g T) (hm : m + 3*r ≠ 0)
    (x : Sites n) (p : DiracSpinor) :
    firstBlock (T x) (betaSpin p) = betaSpin (firstBlock (T x) p) := by
  have e := h.local_eq x _ zero_alg ![p,0]
  rw [equivariant_spin (h.colour x), equivariant_spin (h.colour x)] at e
  apply (smul_right_inj (Complex.ofReal_ne_zero.mpr hm)).mp
  simpa [siteBlock, onSpin, actSpinor_apply] using congrFun e 0

end SeedCore.V5.ChargeC
