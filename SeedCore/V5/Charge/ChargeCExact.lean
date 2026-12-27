import SeedCore.V5.Charge.ChargeCExtension
import SeedCore.V5.Charge.ChargeCPartners

/-!
# Ostre kryterium przy dowolnym lokalnym sprzężeniu materii

Ustalamy kanoniczną część energii fermionowej przy A = 0 i pozwalamy
zmieniać reprezentację pomiędzy węzłami. Pytamy o obsadzony ładunek
przy obu punktowych więzach bez zewnętrznego tła. Konieczność korzysta
z samej sumy Gaussa. Wystarczalność daje jawny transport na obu
podprzestrzeniach własnych oraz stan ze wszystkimi pędami równymi zero.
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

variable {Q : Internal} {q : ℝ}

theorem Grading.scaled (h : Grading Q) (q : ℝ) : HermitianCharge ((q : ℂ) • Q) := by
  intro X Z
  rw [LinearMap.smul_apply,LinearMap.smul_apply,jrInner_smul,jrInner_smul,star_mul',h.adj]
  simp

theorem graded_ray (h : Grading Q) (w q : ℝ) :
    RayMoment w (fun t => gradedRep Q q 1 t)
      (fun X => w * chargeDensity ((q : ℂ) • Q) X) := by
  intro X t v hv
  rw [hv.unique (graded_rate Q q _)]
  have hp : HasDerivAt (fun s : ℝ => s • X) X t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const X
  exact (charge_moment (h.scaled q) hp).const_mul w

theorem graded_changes (hb : BalancedInvolution Q) (hq : q ≠ 0) :
    ∃ t, gradedRep Q q 1 t (balancedWeyl 1 1) ≠ balancedWeyl 1 1 := by
  by_contra! hf
  have hd := graded_rate Q q (balancedWeyl 1 1)
  rw [funext hf] at hd
  have he := hd.unique (hasDerivAt_const (0 : ℝ) (balancedWeyl 1 1))
  rw [LinearMap.smul_apply,smul_eq_zero_iff_right Complex.I_ne_zero,
    smul_eq_zero_iff_right (Complex.ofReal_ne_zero.mpr hq)] at he
  exact hb.active he

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d : Model Unit} {T : Sites n → Internal}

theorem graded_extension
    (h : PointwiseCommutant (massOp d.mode) d.c.m d.c.r (d.y ()) T)
    (hg : ∀ x, Grading (T x)) (q : ℝ) :
    SiteExtension d (fun x => gradedRep (T x) q)
      (fun U A Φ Ψ => d.weight * gradedEnergy (massOp d.mode) d.c.m d.c.r (d.y ()) q T U A Φ Ψ) := by
  have hb := (pointwise_iff.mp h).blocks
  refine ⟨fun x => (hg x).product q,?_,?_⟩
  · intro U _ Φ
    refine ⟨0,fun Ψ => ?_⟩
    have he : gradedH (massOp d.mode) d.c.m d.c.r (d.y ()) q T U 0 (asMatrices Φ) Ψ =
        op d.mode d.c.m d.c.r (d.y ()) U Φ Ψ :=
      funext (graded_origin hb (mass_linear d.mode) q U (asMatrices Φ)
        (fun x => (Φ x).property) Ψ)
    rw [zero_add,gradedEnergy,he]
  · intro G hG χ U _ A Φ hΦ Ψ
    rw [graded_energy_gauge hb (mass_linear d.mode) hg q G hG χ U A Φ hΦ]

/-- Węzeł ze zmienionym spinorem musi być rzeczywiście zajęty.
Więz SU(2) jest dosłownie więzem Product. Dla czynnika addytywnego
badamy moment dowolnego badanego działania w węźle. -/
def ChargedExtension (d : Model Unit) (U : Links n) (Φ : Scalar n) (A : LinkArray n) : Prop :=
  ∃ (R : Sites n → ProductRep) (F : ExtendedEnergy n) (μ : Sites n → IsoSpinor → ℝ)
    (Ψ : DoubletField n) (E : LinkArray n),
    SiteExtension d R F ∧ (∀ x, RayMoment d.weight (fun t => R x 1 t) (μ x)) ∧
    (∀ x, μ x 0 = 0) ∧ (∀ x, divergence E x = μ x (Ψ x)) ∧
    (∀ x, gaussSU d (((U,Φ),A,fun _ => Ψ),0,E) x = 0) ∧
    ∃ x t, R x 1 t (Ψ x) ≠ Ψ x

theorem charged_graded (d : Model Unit) (U : Links n) (Φ : Scalar n) (A : LinkArray n)
    (h : PointwiseCommutant (massOp d.mode) d.c.m d.c.r (d.y ()) T)
    (hh : ∀ x, HermitianCharge (T x)) (hb : ∀ x, BalancedInvolution (T x))
    (hq : q ≠ 0) : ChargedExtension d U Φ A := by
  have hg (x : Sites n) : Grading (T x) := ⟨(pointwise_iff.mp h).1 x,hh x,(hb x).1⟩
  refine ⟨_,_,fun x X => d.weight * chargeDensity ((q : ℂ) • T x) X,
    fun _ => balancedWeyl 1 1,0,graded_extension h hg q,fun x => graded_ray (hg x) _ q,
    fun x => by simp only [charge_at_zero,mul_zero],?_,?_,0,graded_changes (hb 0) hq⟩
  · intro x
    obtain ⟨hp,hn⟩ := (hg x).both_occupied (hb x)
    simp [divergence,diff,graded_moment (hg x),hp,hn]
  · intro x
    simp [gaussSU,covDivE,bracket,balanced_charge]

/-- Dwa kierunki dla każdego rozmiaru torusa i obu macierzy Yukawy.
Ta klasa zezwala na transport zależny od spinu przy A ≠ 0. -/
theorem charged_extension_iff (d : Model Unit) (U : Links n) (Φ : Scalar n) (A : LinkArray n) :
    ChargedExtension d U Φ A ↔ ¬ ScalarRange n d.mode d.c.m d.c.r (d.y ()) := by
  constructor
  · rintro ⟨R,F,μ,Ψ,E,h,hm,hz,hg,_,x,t,hn⟩ hs
    have he := (h.total_gauss_iff hs hm (by simp [hz]) Ψ E).mp (by simp [hg])
    apply hn
    rcases he with hi | hi
    · exact hi x t _
    · simp [hi]
  · intro hn
    obtain ⟨T,ht,hh,hb⟩ := balanced_generator hn
    exact charged_graded d U Φ A ht hh hb one_ne_zero

end SeedCore.V5.ChargeC
