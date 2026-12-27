import SeedCore.V5.Sector.AxisFSharp

/-!
# Ostry test energii na powierzchni G = 0

Dwie prostopadłe polaryzacje o równych normach mają zerową gęstość
koloru. Dobierając amplitudę drugiej chiralności do parametru mieszania
otrzymujemy ściśle dodatnią różnicę energii nawet przy więzie bez tła.
-/

set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open SeedCore.V5 SeedCore.V5.B1YM SeedCore.V5.B1Restrict
open SeedCore.V5.B1Bridge (unpack scalar_alg unpack_alg axisState axisPath axis_physical)
open SeedCore.V5.B1General (motion total)
open SeedCore.V5.B1Restrict.Regular (C11)
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

variable {u : SeedPair} {c : Couplings} {W : Links n → ℝ} {ε : ℝ}

def polarized (u : SeedPair) (z : ℂ) : IsoSpinor :=
  mix u (pole,(z,0)) ((0,1),(0,star z))

theorem polarized_neutral (hu : normSq u = 1) (z : ℂ) {K : Mat2} (hK : IsSu2Alg K) :
    colourDensity K (polarized u z) = 0 := by
  rw [polarized, colour_mixed hu hK]
  simp [diracDensity, normSq, pole, diracInner, pairInner]

def neutralState (n : Fin 3 → ℕ) (u : SeedPair) (ε : ℝ) (z : ℂ) : Phase n :=
  ((centralLinks n ε, fun _ => fromSeed u, fun _ => polarized u z), 0, 0)

variable [∀ b, NeZero (n b)]

theorem polarized_gauss (hu : normSq u = 1) (hε : ε = 1 ∨ ε = -1)
    (q : ℝ) (z : ℂ) : ∀ x, B1Bridge.G q (neutralState n u ε z) x = 0 := by
  have hp : Physical (neutralState n u ε z) := central_group hε
  refine (B1Bridge.G_iff (q := q) (neutralState n u ε z) hp).mpr ?_
  intro x K hK
  simp [neutralState, colourDivergence, unpack, asMatrices, colourPair, polarized_neutral hu z hK]

theorem polarized_site (hu : normSq u = 1) (ε : ℝ) (z : ℂ) (c : Couplings) (x : Sites n) :
    (jrInner (polarized u z) (jrDiracH c.m c.r c.gY (centralLinks n ε)
      (constantHiggs u) (fun _ => polarized u z) x)).re =
      4 * ((mixing c ε).re * z.re + (mixing c ε).im * z.im) := by
  change (jrInner _ (jrDiracH _ _ _ _ (fun _ => blochHiggs u)
    (fun _ => polarized u z) x)).re = _
  rw [central_operator, polarized, jrInner_add, jrInner_smul, jrInner_smul,
    onSpin_mix betaSpin_linear, onSpin_mix axial_linear, actSpinor_mix (higgs_in_frame hu),
    jrInner_mix hu, jrInner_mix hu]
  simp [mixing,diracInner,pairInner,axial,betaSpin,pole]
  ring

theorem polarized_gap (hu : normSq u = 1) (hg : B1Restrict.Gauge.invariant W)
    (ε : ℝ) (z : ℂ) (c : Couplings) :
    total c W (neutralState n u ε z) - total c W (sigma hu (neutralState n u ε z)) =
      (Fintype.card (Sites n) : ℝ) * (8 * ((mixing c ε).re * z.re + (mixing c ε).im * z.im)) := by
  have he (d : Couplings) :
      jrEnergy d.m d.r d.gY (centralLinks n ε) (constantHiggs u) (fun _ => polarized u z) =
        (Fintype.card (Sites n) : ℝ) *
          (4 * ((mixing d ε).re * z.re + (mixing d ε).im * z.im)) := by
    simp only [jrEnergy, polarized_site hu ε z d, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sigma_dual hu hg]
  have hh : asMatrices (n := n) (fun _ => fromSeed u) = constantHiggs u := rfl
  simp only [total,B1General.H,fullEnergyWith,higgsMatter,neutralState,hh,he,mixing_neg,
    Complex.neg_re,Complex.neg_im]
  unfold reverseCouplings
  ring

/-- Precyzyjny kontrprzykład także po ograniczeniu do neutralnych stanów. -/
theorem energy_gap (hu : normSq u = 1) (hg : B1Restrict.Gauge.invariant W)
    (q : ℝ) (hc : ¬Chiral c) :
    ∃ s : Phase n, Physical s ∧ (∀ x, B1Bridge.G q s x = 0) ∧
      total c W (sigma hu s) < total c W s := by
  obtain ⟨e,he,hb⟩ := bad_center hc
  let z := mixing c e
  have hpos : 0 < z.re * z.re + z.im * z.im := by
    by_cases hr : z.re = 0
    · have hne : z.im ≠ 0 := fun hi => hb (Complex.ext hr hi)
      rw [hr,zero_mul,zero_add]
      exact mul_self_pos.mpr hne
    exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hr) (mul_self_nonneg _)
  refine ⟨neutralState n u e z,central_group he,polarized_gauss hu he q z,?_⟩
  apply sub_pos.mp
  rw [polarized_gap hu hg]
  exact mul_pos (by exact_mod_cast Fintype.card_pos) (mul_pos (by norm_num) hpos)

theorem constrained_energy_iff (hu : normSq u = 1) (hg : B1Restrict.Gauge.invariant W)
    (q : ℝ) : (∀ s : Phase n, Physical s → (∀ x, B1Bridge.G q s x = 0) →
      total c W (sigma hu s) = total c W s) ↔ Chiral c := by
  refine ⟨fun h => ?_,fun hc s _ _ => sigma_total hu hg hc s⟩
  by_contra hc
  obtain ⟨s,hp,hn,he⟩ := energy_gap hu hg q hc
  exact he.ne (h s hp hn)


end SeedCore.V5.AxisF
