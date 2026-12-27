import SeedCore.V5.Charge.ChargeCPeriodic

/-!
# Dokładny zakres wymuszonej skalarności na wszystkich torusach

Bez hipotezy o jednakowych generatorach w różnych węzłach oraz bez
oddzielnej przemienności z kolorem. Kryterium dotyczy komutowania
z rodziną operatorów dla wszystkich fizycznych łączy i pól Higgsa.
Wystarcza dla wniosku z samej sumy reszt abelowego prawa Gaussa.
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

def ScalarRange (n : Fin 3 → ℕ) (b : Mode) (m r g : ℝ) : Prop :=
  if r = 0 then FourActive n b m g else WilsonRigid n b m r g

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m r g : ℝ} {b : Mode}
variable {T : Sites n → Internal}

theorem site_scalar (h : ScalarRange n b m r g)
    (ht : PointwiseCommutant (massOp b) m r g T) : GlobalScalar T := by
  by_cases hr : r = 0
  · subst r
    exact naive_scalar (by simpa [ScalarRange] using h) ht
  · exact wilson_global hr (by simpa [ScalarRange,hr] using h) ht

theorem site_nonscalar (h : ¬ ScalarRange n b m r g) :
    ∃ Q : Sites n → Internal, PointwiseCommutant (massOp b) m r g Q ∧
      (∀ x, HermitianCharge (Q x)) ∧ ¬ GlobalScalar Q := by
  by_cases hr : r = 0
  · subst r
    exact naive_nonscalar (by simpa [ScalarRange] using h)
  · exact ⟨_,wilson_nonscalar hr (by simpa [ScalarRange,hr] using h)⟩

theorem site_scalar_iff :
    (∀ Q : Sites n → Internal, PointwiseCommutant (massOp b) m r g Q →
      GlobalScalar Q) ↔ ScalarRange n b m r g := by
  refine ⟨fun h => ?_,fun h _ => site_scalar h⟩
  by_contra hn
  obtain ⟨Q,hq,_,hk⟩ := site_nonscalar hn
  exact hk (h Q hq)

theorem site_real_generator (h : ScalarRange n b m r g)
    (ht : PointwiseCommutant (massOp b) m r g T) (hh : ∀ x, HermitianCharge (T x)) :
    ∃! q : ℝ, ∀ x X, T x X = (q : ℂ) • X := by
  obtain ⟨c,hc⟩ := site_scalar h ht
  have he := hh 0 leftProbe leftProbe
  rw [hc,jrInner_smul,left_unit,mul_one] at he
  refine ⟨c.re,fun x X => by rw [star_fixed_real he,hc],fun q hq => ?_⟩
  apply Complex.ofReal_injective
  rw [star_fixed_real he]
  exact unit_inner_cancel left_unit ((hq 0 leftProbe).symm.trans (hc 0 leftProbe))

theorem site_real_iff :
    (∀ Q : Sites n → Internal, PointwiseCommutant (massOp b) m r g Q →
      (∀ x, HermitianCharge (Q x)) → ∃! q : ℝ, ∀ x X, Q x X = (q : ℂ) • X) ↔
      ScalarRange n b m r g := by
  refine ⟨fun h => ?_,fun h _ => site_real_generator h⟩
  by_contra hn
  obtain ⟨Q,hq,hh,hk⟩ := site_nonscalar hn
  obtain ⟨q,he,_⟩ := h Q hq hh
  exact hk ⟨q,he⟩

/-- Suma reszt, bez tła. Nie trzeba zakładać zgodnych znaków Q(x). -/
theorem site_total_iff (h : ScalarRange n b m r g)
    (ht : PointwiseCommutant (massOp b) m r g T) (hh : ∀ x, HermitianCharge (T x))
    (Ψ : DoubletField n) (E : LinkArray n) :
    (∑ x, (divergence E x - chargeDensity (T x) (Ψ x))) = 0 ↔ T = 0 ∨ Ψ = 0 := by
  obtain ⟨q,hq,_⟩ := site_real_generator h ht hh
  have he (x : Sites n) : T x = chiral (q : ℂ) (q : ℂ) := LinearMap.ext (hq x)
  have hz : T = 0 ↔ q = 0 := by
    constructor
    · intro h0
      have hh' : (q : ℂ) • leftProbe = (0 : ℂ) • leftProbe := by rw [← hq 0,h0]; simp
      exact Complex.ofReal_eq_zero.mp (unit_inner_cancel left_unit hh')
    · intro h0
      funext x
      exact LinearMap.ext fun X => by simp [hq,h0]
  simp only [he,hz]
  exact single_total_iff q Ψ E

end SeedCore.V5.ChargeC
