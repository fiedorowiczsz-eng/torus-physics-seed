import SeedCore.V5.Charge.ChargeCMissing
import SeedCore.V5.Charge.ChargeCVariation

/-!
# Dokładny warunek skalarności przy r = 0

Wśród pięciu macierzy Clifforda liczymy różne macierze wymuszone
przez okresy, masę i Yukawę. Gdy Yukawa jest skalarna, może wymuszać
tę samą macierz β co masa, dlatego liczymy ją tylko raz.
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
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)

def ActiveGamma (n : Fin 3 → ℕ) (b : Mode) (m g : ℝ) : Fin 5 → Prop
  | 0 => Odd (n 0)
  | 1 => Odd (n 1)
  | 2 => Odd (n 2)
  | 3 => m ≠ 0 ∨ (b = .scalar ∧ g ≠ 0)
  | 4 => b = .chiral ∧ g ≠ 0

/-- Nie istnieją dwie różne niewymuszone macierze. -/
def FourActive (n : Fin 3 → ℕ) (b : Mode) (m g : ℝ) : Prop :=
  ∀ i j, i ≠ j → ActiveGamma n b m g i ∨ ActiveGamma n b m g j

theorem mode_anti (b : Mode) : AntiAlpha (massOp b) := by
  cases b
  · exact axial_alpha
  · exact beta_anti

variable {n : Fin 3 → ℕ} {m g : ℝ} {F : SpinEnd} {b : Mode}

theorem origin_iff_active :
    OriginSpin n (massOp b) m g F ↔ ∀ i, ActiveGamma n b m g i → gammaFlip i F = F := by
  constructor
  · intro h i hi
    fin_cases i
    · exact h.1 0 hi
    · exact h.1 1 hi
    · exact h.1 2 hi
    · apply gammaFlip_fixed.mpr
      change m ≠ 0 ∨ (b = .scalar ∧ g ≠ 0) at hi
      rcases hi with hm | ⟨rfl,hg⟩
      · exact h.2.1 hm
      · exact h.2.2 hg
    · change b = .chiral ∧ g ≠ 0 at hi
      obtain ⟨rfl,hg⟩ := hi
      exact gammaFlip_fixed.mpr (h.2.2 hg)
  · intro h
    refine ⟨fun a ha => ?_,fun hm => gammaFlip_fixed.mp (h 3 (Or.inl hm)),fun hg => ?_⟩
    · fin_cases a
      · exact h 0 ha
      · exact h 1 ha
      · exact h 2 ha
    · cases b
      · exact gammaFlip_fixed.mp (h 4 ⟨rfl,hg⟩)
      · exact gammaFlip_fixed.mp (h 3 (Or.inr ⟨rfl,hg⟩))

theorem FourActive.scalar (hc : FourActive n b m g) (ho : OriginSpin n (massOp b) m g F) :
    SpinScalar F := by
  have ha := origin_iff_active.mp ho
  have hh (i : Fin 5) : SpinCommutes (gamma i) F := by
    apply gammaFlip_fixed.mp
    by_cases hi : ActiveGamma n b m g i
    · exact ha i hi
    · exact four_generate i fun j hj => ha j ((hc j i hj).resolve_right hi)
  apply alpha_beta_scalar (F := F) _ (hh 3)
  intro a
  fin_cases a
  · exact hh 0
  · exact hh 1
  · exact hh 2

theorem missing_origin (h : ¬ FourActive n b m g) :
    ∃ L, OriginSpin n (massOp b) m g L ∧ SpinHermitian L ∧ ¬ SpinScalar L := by
  unfold FourActive at h
  push Not at h
  obtain ⟨i,j,hij,hi,hj⟩ := h
  refine ⟨missingPair i j,origin_iff_active.mpr ?_,missing_hermitian hij,missing_not_scalar hij⟩
  intro k hk
  exact gammaFlip_fixed.mpr (missing_commutes (fun e => hi (e ▸ hk)) (fun e => hj (e ▸ hk)))

def GlobalScalar (T : Sites n → Internal) : Prop :=
  ∃ c : ℂ, ∀ x X, T x X = c • X

variable [∀ a, NeZero (n a)]

theorem extension_scalar_iff :
    GlobalScalar (spinExtension F (n := n)) ↔ SpinScalar F := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,fun p => ?_⟩
    exact congrFun (hc 0 ![p,0]) 0
  · rintro ⟨c,hc⟩
    have hh (a : Fin 3) : spinFlip a F = F := by
      apply (spinFlip_fixed_iff a F).mpr
      intro p
      rw [hc,hc]
      exact (map_smul (alphaEnd a) c p).symm
    refine ⟨c,fun x X => ?_⟩
    have he : F = latticeSpin x F :=
      latticeSpin_unique (F := fun _ => F) (fun _ a => (hh a).symm) (fun a _ => hh a) x
    rw [spinExtension,← he]
    exact funext fun i => hc (X i)

/-- Obie strony klasyfikacji. Niepowodzenie testu daje rzeczywisty
generator hermitowski, a nie tylko dowolny endomorfizm zespolony. -/
theorem naive_scalar (h : FourActive n b m g) {T : Sites n → Internal}
    (ht : PointwiseCommutant (massOp b) m 0 g T) : GlobalScalar T := by
  obtain ⟨L,⟨hl,rfl⟩,_⟩ := (site_no_wilson_iff (mode_anti b)).mp ht
  exact extension_scalar_iff.mpr (h.scalar hl)

theorem naive_nonscalar (h : ¬ FourActive n b m g) :
    ∃ T : Sites n → Internal, PointwiseCommutant (massOp b) m 0 g T ∧
      (∀ x, HermitianCharge (T x)) ∧ ¬ GlobalScalar T := by
  obtain ⟨L,ho,hh,hn⟩ := missing_origin h
  exact ⟨spinExtension L,pointwise_iff.mpr (ho.extend (mode_anti b)),hh.extension,
    fun he => hn (extension_scalar_iff.mp he)⟩

end SeedCore.V5.ChargeC
