import SeedCore.V5.Charge.ChargeCRegular
import SeedCore.V5.Charge.ChargeCMoment

/-!
# Całkowity Gauss bez założonej postaci działania lub generatora

Uwzględniamy rzeczywistą dodatnią wagę modelu w formie symplektycznej.
Dla funkcji momentu wystarcza równanie pochodnej w kierunku radialnym.
Nie przyjmujemy zerowej stałej w każdym węźle, jedynie ich zerową sumę.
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

/-- Wystarczy sprawdzić różniczkę wzdłuż s ↦ s X. Prędkość działania
jest wyznaczana odrębnie z klasyfikacji, więc nie jest tu postulowana. -/
def RayMoment (w : ℝ) (R : RawAction) (ρ : IsoSpinor → ℝ) : Prop :=
  ∀ (X : IsoSpinor) (t : ℝ) (v : IsoSpinor), HasDerivAt (fun u => R u (t • X)) v 0 →
    HasDerivAt (fun s : ℝ => ρ (s • X)) (w * (2 * (jrInner X v).im)) t

variable {w q : ℝ} {ρ : IsoSpinor → ℝ} {R : RawAction}

theorem scalar_moment_iff
    (hd : ∀ X, HasDerivAt (fun t => R t X) (Complex.I • ((q : ℂ) • X)) 0) :
    RayMoment w R ρ ↔ ∀ X, ρ X = w * (q * jrDensity X) + ρ 0 := by
  let Q := chiral (q : ℂ) (q : ℂ)
  have he (X : IsoSpinor) (t : ℝ) :
      HasDerivAt (fun s : ℝ => w * chargeDensity Q (s • X))
        (w * (2 * (jrInner X (Complex.I • ((q : ℂ) • (t • X)))).im)) t := by
    have hp : HasDerivAt (fun s : ℝ => s • X) X t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const X
    exact (charge_moment (chiral_hermitian q q) hp).const_mul w
  constructor
  · intro hm X
    have hz (t : ℝ) : HasDerivAt
        (fun s : ℝ => ρ (s • X) - w * chargeDensity Q (s • X)) 0 t :=
      ((hm X t _ (hd _)).sub (he X t)).congr_deriv (sub_self _)
    have h := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
      (fun t => (hz t).deriv) 1 0
    simp only [one_smul,zero_smul,charge_at_zero,mul_zero,sub_zero,Q,scalar_density] at h
    linarith only [h]
  · intro hf X t v hv
    rw [hv.unique (hd _)]
    have hh : (fun s : ℝ => ρ (s • X)) = fun s : ℝ =>
        w * chargeDensity Q (s • X) + ρ 0 :=
      funext fun s => (hf _).trans (by rw [show Q = chiral (q : ℂ) (q : ℂ) from rfl,scalar_density])
    rw [hh]
    exact (he X t).add_const (ρ 0)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d : Model Unit}

/-- Tylko suma reszt Gaussa. Równanie punktowe jest oczywiście
warunkiem wystarczającym, lecz nie jest potrzebne do przeszkody. -/
theorem CanonicalAction.total_gauss_iff (h : CanonicalAction n d R)
    {x y : Sites n} (hxy : x ≠ y) (hnd : d.c.m ≠ 0 ∨ d.c.r ≠ 0 ∨ d.y () ≠ 0)
    {μ : Sites n → IsoSpinor → ℝ} (hm : ∀ z, RayMoment d.weight R (μ z))
    (hbg : (∑ z, μ z 0) = 0) (Ψ : DoubletField n) (E : LinkArray n) :
    (∑ z, (divergence E z - μ z (Ψ z))) = 0 ↔ (∀ t X, R t X = X) ∨ Ψ = 0 := by
  obtain ⟨p,⟨hp,hd⟩,_⟩ := h.scalar hxy hnd
  have he : (∀ t X, R t X = X) ↔ p = 0 := by
    constructor
    · intro hr
      apply phase_unique
      intro t
      apply unit_inner_cancel left_unit
      rw [← hp,hr,phase_zero,one_smul]
    · intro hz t X
      rw [hp,hz,phase_zero,one_smul]
  have hμ (z : Sites n) := (scalar_moment_iff hd).mp (hm z) (Ψ z)
  have hh : (∑ z, (divergence E z - μ z (Ψ z))) =
      d.weight * (∑ z, abelianGauss (chiral (p : ℂ) (p : ℂ)) Ψ E z) := by
    rw [scalar_total,Finset.sum_sub_distrib,divergence_sum]
    simp only [hμ,Finset.sum_add_distrib,← Finset.mul_sum,hbg,add_zero,zero_sub,mul_neg]
  rw [hh,mul_eq_zero,or_iff_right d.positive.ne',single_total_iff,he]

end SeedCore.V5.ChargeC
