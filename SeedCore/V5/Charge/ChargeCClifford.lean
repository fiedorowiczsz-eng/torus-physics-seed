import SeedCore.V5.Charge.ChargeCNaive

/-!
# Pięć macierzy Clifforda w konwencji SEED

Trzy α, β i axial są parami antykomutującymi inwolucjami.
Sprzężenie przez pierwsze trzy jest złożeniem sprzężeń przez dwie
pozostałe. Każde cztery wymuszają skalar. Jeżeli dwu brakuje,
i razy ich iloczyn daje nieskalarny operator komutujący z resztą.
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

def betaEnd : SpinEnd where
  toFun := betaSpin
  map_add' p d := by simpa using betaSpin_linear 1 1 p d
  map_smul' c p := by simpa using betaSpin_linear c 0 p 0

def gamma : Fin 5 → SpinEnd
  | 0 => alphaEnd 0
  | 1 => alphaEnd 1
  | 2 => alphaEnd 2
  | 3 => betaEnd
  | 4 => axialEnd

theorem gamma_twice (i : Fin 5) (p : DiracSpinor) : gamma i (gamma i p) = p := by
  fin_cases i
  · exact alpha_involution 0 p
  · exact alpha_involution 1 p
  · exact alpha_involution 2 p
  · rfl
  · exact axial_involution p

theorem gamma_anti {i j : Fin 5} (h : i ≠ j) (p : DiracSpinor) :
    gamma i (gamma j p) = -gamma j (gamma i p) := by
  have ha (a : Fin 3) : alphaSpin a (axial p) = -axial (alphaSpin a p) := by
    rw [axial_alpha,neg_neg]
  have hb (a : Fin 3) : alphaSpin a (betaSpin p) = -betaSpin (alphaSpin a p) := by
    rw [beta_anti,neg_neg]
  have hd : betaSpin (axial p) = -axial (betaSpin p) := by rw [axial_beta,neg_neg]
  fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | exact alpha_anti (by decide) p
    | exact ha _
    | exact hb _
    | exact axial_alpha _ p
    | exact beta_anti _ p
    | exact hd
    | exact axial_beta p

def gammaFlip (i : Fin 5) (F : SpinEnd) : SpinEnd :=
  (gamma i).comp (F.comp (gamma i))

theorem gammaFlip_fixed {i : Fin 5} {F : SpinEnd} :
    gammaFlip i F = F ↔ SpinCommutes (gamma i) F := by
  constructor
  · intro h p
    have e := LinearMap.congr_fun h (gamma i p)
    change gamma i (F (gamma i (gamma i p))) = _ at e
    rw [gamma_twice] at e
    exact e.symm
  · intro h
    apply LinearMap.ext
    intro p
    change gamma i (F (gamma i p)) = F p
    rw [h,gamma_twice]

theorem gamma_three (p : DiracSpinor) :
    gamma 0 (gamma 1 (gamma 2 p)) = gamma 3 (gamma 4 p) := by
  change alphaSpin 0 (alphaSpin 1 (alphaSpin 2 p)) = betaSpin (axial p)
  rw [alpha_product]
  simp [betaSpin,axial]

theorem gamma_reverse (p : DiracSpinor) :
    gamma 2 (gamma 1 (gamma 0 p)) = gamma 4 (gamma 3 p) := by
  have h := gamma_three (gamma 2 (gamma 1 (gamma 0 p)))
  rw [gamma_twice,gamma_twice,gamma_twice] at h
  conv => rhs; rw [h,gamma_twice,gamma_twice]

theorem gamma_triangle (F : SpinEnd) :
    gammaFlip 0 (gammaFlip 1 (gammaFlip 2 F)) = gammaFlip 3 (gammaFlip 4 F) := by
  apply LinearMap.ext
  intro p
  simp only [gammaFlip,LinearMap.comp_apply,gamma_three,gamma_reverse]

theorem gammaFlip_twice (i : Fin 5) (F : SpinEnd) : gammaFlip i (gammaFlip i F) = F := by
  apply LinearMap.ext
  intro p
  simp only [gammaFlip,LinearMap.comp_apply,gamma_twice]

/-- Relacja między sprzężeniami domyka dowolny brakujący kierunek. -/
theorem four_generate {F : SpinEnd} (k : Fin 5)
    (h : ∀ i, i ≠ k → gammaFlip i F = F) : gammaFlip k F = F := by
  have e := gamma_triangle F
  fin_cases k
  · rwa [h 2 (by decide),h 1 (by decide),h 4 (by decide),h 3 (by decide)] at e
  · change gammaFlip 1 F = F
    have e' := congrArg (gammaFlip 0) e
    simpa only [gammaFlip_twice,h 2 (by decide),h 4 (by decide),h 3 (by decide),h 0 (by decide)]
      using e'
  · change gammaFlip 2 F = F
    have e' := congrArg (gammaFlip 1 ∘ gammaFlip 0) e
    simpa only [Function.comp_apply,gammaFlip_twice,h 4 (by decide),h 3 (by decide),
      h 0 (by decide),h 1 (by decide)] using e'
  · symm
    rwa [h 2 (by decide),h 1 (by decide),h 0 (by decide),h 4 (by decide)] at e
  · change gammaFlip 4 F = F
    have e' := congrArg (gammaFlip 3) e.symm
    simpa only [gammaFlip_twice,h 2 (by decide),h 1 (by decide),h 0 (by decide),h 3 (by decide)] using e'

end SeedCore.V5.ChargeC
