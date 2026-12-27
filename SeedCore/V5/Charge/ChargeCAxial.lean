import SeedCore.V5.Charge.ChargeCWilson

/-!
# Rozkład na część jednakową i zmieniającą znak

Jeżeli dwa operatory przeplatają się z każdym α oraz z β, ich suma
komutuje z całą algebrą Diraca. Różnica antykomutuje, więc po
pomnożeniu przez axial również jest skalarem.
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

def axialEnd : SpinEnd where
  toFun := axial
  map_add' p d := by simpa using axial_linear 1 1 p d
  map_smul' c p := by simpa using axial_linear c 0 p 0

theorem axial_involution (p : DiracSpinor) : axial (axial p) = p := by
  simp [axial,smul_smul,Complex.I_mul_I]

theorem alpha_involution (a : Fin 3) (p : DiracSpinor) :
    alphaSpin a (alphaSpin a p) = p := by
  simp [alphaSpin,pauli_neg,pauli_sq]

theorem axial_alpha (a : Fin 3) (p : DiracSpinor) :
    axial (alphaSpin a p) = -alphaSpin a (axial p) := by
  simp [axial,alphaSpin,pauli_smul,pauli_neg]

theorem axial_beta (p : DiracSpinor) :
    axial (betaSpin p) = -betaSpin (axial p) := by
  simp [axial,betaSpin]

theorem axial_hop (r s : ℝ) (a : Fin 3) (p : DiracSpinor) :
    axial (hop r s a p) = -hop r s a (axial p) := by
  apply Prod.ext <;>
    simp only [axial,hop,pauli_smul,Prod.fst_neg,Prod.snd_neg] <;> module

theorem alpha_add (a : Fin 3) (p d : DiracSpinor) :
    alphaSpin a (p+d) = alphaSpin a p + alphaSpin a d := by
  simp [alphaSpin,pauli_add]
  abel

theorem alpha_sub (a : Fin 3) (p d : DiracSpinor) :
    alphaSpin a (p-d) = alphaSpin a p - alphaSpin a d := by
  apply Prod.ext <;> simp only [alphaSpin,Prod.fst_sub,Prod.snd_sub,pauli_sub]
  abel

theorem alpha_beta_scalar {F : SpinEnd}
    (ha : ∀ a p, F (alphaSpin a p) = alphaSpin a (F p))
    (hb : ∀ p, F (betaSpin p) = betaSpin (F p)) : ∃ c : ℂ, ∀ p, F p = c • p := by
  obtain ⟨l,d,he⟩ := alpha_commutant ha
  have hd : l = d := beta_forces_equal (by simpa only [he] using hb)
  subst d
  exact ⟨l,he⟩

/-- Nie wymagamy hermitowskości ani ścisłej unitarności. -/
theorem intertwined_form {F G : SpinEnd}
    (ha : ∀ a p, F (alphaSpin a p) = alphaSpin a (G p))
    (hb : ∀ p, F (betaSpin p) = betaSpin (G p)) :
    ∃ c d : ℂ, ∀ p, F p = c • p + d • axial p := by
  have ha' (a : Fin 3) (p : DiracSpinor) : G (alphaSpin a p) = alphaSpin a (F p) := by
    simpa only [alpha_involution] using congrArg (alphaSpin a) (ha a (alphaSpin a p)).symm
  have hb' (p : DiracSpinor) : G (betaSpin p) = betaSpin (F p) :=
    congrArg betaSpin (hb (betaSpin p)).symm
  obtain ⟨c,hc⟩ := alpha_beta_scalar (F := F+G)
    (by intro a p; simp only [LinearMap.add_apply,ha,ha',alpha_add,add_comm])
    (by
      intro p
      rw [LinearMap.add_apply,LinearMap.add_apply,hb,hb',add_comm]
      rfl)
  obtain ⟨d,hd⟩ := alpha_beta_scalar (F := axialEnd.comp (F-G))
    (by
      intro a p
      change axial (F (alphaSpin a p) - G (alphaSpin a p)) = alphaSpin a (axial (F p - G p))
      rw [ha,ha',← alpha_sub,axial_alpha]
      rw [show G p - F p = -(F p - G p) by abel,
        show axial (-(F p - G p)) = -axial (F p - G p) from
          map_neg axialEnd _, show ∀ v, alphaSpin a (-v) = -alphaSpin a v by
            intro v; simp [alphaSpin,pauli_neg],neg_neg])
    (by
      intro p
      change axial (F (betaSpin p) - G (betaSpin p)) = betaSpin (axial (F p - G p))
      rw [hb,hb']
      change axial (betaSpin (G p - F p)) = _
      rw [axial_beta,show G p - F p = -(F p - G p) by abel,
        show axial (-(F p - G p)) = -axial (F p - G p) from map_neg axialEnd _]
      simp [betaSpin])
  refine ⟨c/2,d/2,fun p => ?_⟩
  have he : F p - G p = d • axial p := by
    have e : axialEnd (F p - G p) = d • p := hd p
    have v := congrArg axialEnd e
    rw [map_smul] at v
    exact (axial_involution _).symm.trans v
  have hs : F p + G p = c • p := hc p
  calc
    F p = (2 : ℂ)⁻¹ • ((F p + G p) + (F p - G p)) := by module
    _ = _ := by rw [he,hs]; module

theorem axial_coefficients {c d c' d' : ℂ}
    (h : ∀ p : DiracSpinor, c • p + d • axial p = c' • p + d' • axial p) :
    c = c' ∧ d = d' := by
  have he := h ((1,0),0)
  constructor
  · simpa [axial] using congrArg (fun p : DiracSpinor => p.1.1) he
  · apply mul_right_cancel₀ Complex.I_ne_zero
    simpa [axial] using congrArg (fun p : DiracSpinor => p.2.1) he

end SeedCore.V5.ChargeC
