import SeedCore.V5.YangMills.B1RestrictGauss
import SeedCore.V5.YangMills.B1RestrictTangent

/-!
# Konsekwencje pozostawania w stabilizatorze

Hipotezy o równaniach kinematycznych i ścieżce łączy wystarczają do
wyznaczenia postaci pędu elektrycznego. Nie wybieramy kątów dla U(t),
nie zakładamy osiowości F(t) ani zerowania pędu Higgsa.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


variable {n : Fin 3 → ℕ} {u : SeedPair} {K : Mat2} {q : ℝ}

theorem inFrame_injective (hu : normSq u = 1) : Function.Injective (inFrame u) := by
  have he (M : Mat2) : frame u * inFrame u M * (frame u)ᴴ = M := by
    rw [inFrame, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (frame_su2 hu).2.1, Matrix.one_mul,
      Matrix.mul_assoc, (frame_su2 hu).2.1, Matrix.mul_one]
  intro M N h
  exact (he M).symm.trans ((congrArg (fun Z => frame u * Z * (frame u)ᴴ) h).trans (he N))

/-- Centralizator w algebrze hermitowskiej jest jednowymiarowy. -/
theorem algebra_centralizer (hu : normSq u = 1) (hK : IsSu2Alg K) :
    K * blochHiggs u = blochHiggs u * K ↔ K = (axis u K : ℂ) • blochHiggs u := by
  constructor
  · intro h
    let C := inFrame u K
    have hc : C * diag₂ 1 (-1) = diag₂ 1 (-1) * C := by
      rw [← inFrame_axis_right hu, h]
      simp only [C, inFrame, ← Matrix.mul_assoc, adj_higgs_frame hu]
    have h01 := congrFun (congrFun hc 0) 1
    have h10 := congrFun (congrFun hc 1) 0
    simp [diag₂, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
    have h₁ : C 0 1 = 0 := by linear_combination -(1 / 2 : ℂ) * h01
    have h₂ : C 1 0 = 0 := by linear_combination (1 / 2 : ℂ) * h10
    have he : inFrame u ((axis u K : ℂ) • blochHiggs u) =
        (axis u K : ℂ) • diag₂ 1 (-1) := by
      rw [inFrame, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, higgs_in_frame hu,
        ← Matrix.mul_assoc, (frame_su2 hu).1, Matrix.one_mul]
    apply inFrame_injective hu
    rw [he]
    change C = _
    have hd : C 0 0 = (axis u K : ℂ) ∧ C 1 1 = -(axis u K : ℂ) := inFrame_diagonal hu hK
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [h₁,h₂,hd.1,hd.2,diag₂]
  · intro h
    exact (congrArg (· * blochHiggs u) h).trans
      ((by rw [Matrix.smul_mul, Matrix.mul_smul] :
        ((axis u K : ℂ) • blochHiggs u) * blochHiggs u =
          blochHiggs u * ((axis u K : ℂ) • blochHiggs u)).trans
            (congrArg (blochHiggs u * ·) h.symm))

theorem commutes_of_stabilizes {U H : Mat2} (hU : IsSU2Mat U) (h : U * H * Uᴴ = H) :
    U * H = H * U := by
  have hh := congrArg (· * U) h
  change U * H * Uᴴ * U = H * U at hh
  rwa [Matrix.mul_assoc, hU.1, Matrix.mul_one] at hh

theorem velocity_commutes {U : ℝ → Mat2} {H F : Mat2} {t : ℝ} {c : ℂ}
    (hc : c ≠ 0) (hU : IsSU2Mat (U t)) (h : ∀ s, U s * H = H * U s)
    (hd : MRate U (c • (F * U t)) t) : F * H = H * F := by
  have h₁ := hd.mul_const H
  have h₂ := (MRate.const H t).mul hd
  simp only [h] at h₁
  simp only [Matrix.zero_mul, zero_add] at h₂
  have he := h₁.unique h₂
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_right_inj hc, Matrix.mul_assoc, h t,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc] at he
  have hr := congrArg (· * (U t)ᴴ) he
  change F * H * U t * (U t)ᴴ = H * F * U t * (U t)ᴴ at hr
  simpa only [Matrix.mul_assoc, hU.2.1, Matrix.mul_one] using hr

theorem electric_axis_forced (hu : normSq u = 1) (hq : q ≠ 0)
    {U F : ℝ → NonAbelianLinks n 2}
    (hU : ∀ t a x, IsSU2Mat (U t a x)) (hF : ∀ t, AlgLinks (F t))
    (hs : ∀ t a x, U t a x * blochHiggs u * (U t a x)ᴴ = blochHiggs u)
    (hd : ∀ t a x, MRate (fun s => U s a x)
      ((((-q : ℝ) : ℂ) * Complex.I) • (F t a x * U t a x)) t) :
    F = fun t => axisLinks u (fun a x => axis u (F t a x)) := by
  have hc : (((-q : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hq)) Complex.I_ne_zero
  funext t a x
  exact (algebra_centralizer hu (hF t a x)).mp
    (velocity_commutes (U := fun s => U s a x) (F := F t a x) hc (hU t a x)
      (fun s => commutes_of_stabilizes (hU s a x) (hs s a x)) (hd t a x))

theorem higgs_momentum_forced {PiH : ℝ → Sites n → Mat2}
    (hd : ∀ t x, MRate (fun _ => blochHiggs u) (PiH t x) t) :
    PiH = fun _ => 0 := by
  funext t x
  exact (hd t x).unique (MRate.const _ _)

end SeedCore.V5.B1Restrict
