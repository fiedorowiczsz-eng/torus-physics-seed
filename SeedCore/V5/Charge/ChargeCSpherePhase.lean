import SeedCore.V5.Charge.ChargeCSphereTest
import SeedCore.V5.Charge.ChargeCShiftedPair
import SeedCore.V5.Charge.ChargeCOrbitBase

/-!
# Odtworzenie iloczynu i cechowania na czystej sferze

Nie przechodzimy do podciągu w przestrzeni obrazów. Jednostajne
oszacowanie błędu i dowolnie duże rzeczywiste parametry wymuszają
dokładną równość każdego badanego współczynnika.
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
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {ι : Type} [Fintype ι] {w : ℝ} {F G : PairMap ι} {p v : DiracSpinor}

theorem SphereTest.read (h : SphereTest w F G) (hw : 0 < w) (hp : diracDensity p = 1)
    {Z : Multiplet ι} {b : ℝ}
    (hz : ∀ t s : ℝ, s^2 = t^2 + 1 → pairing w Z (G (t • p) (s • p)) = t*b) :
    pairing w (F p 0) Z = b := by
  apply bounded_pairing hw
  intro t
  let s := Real.sqrt (t^2+1)
  have he : s^2 = t^2 + 1 := Real.sq_sqrt (by positivity)
  have hn : (-s)^2 = t^2 + 1 := by rw [neg_sq,he]
  refine ⟨_,h.approx hw hp he,?_⟩
  rw [pairing_add,pairing_symm _ _ Z,pairing_symm _ _ Z,hz _ _ he,hz _ _ hn]
  ring

theorem real_inner_scale_right (p v : DiracSpinor) (c : ℝ) :
    (diracInner p (c • v)).re = c * (diracInner p v).re := by
  simpa only [one_smul,one_mul] using scaled_real_inner 1 c p v

theorem SphereTest.isometry (h : SphereTest w F G) (hw : 0 < w) (hp : diracDensity p = 1)
    (hv : diracDensity v = 1) : pairing w (F p 0) (F v 0) = (diracInner p v).re := by
  apply h.read hw hp
  intro t s hs
  have he : diracDensity (s • p) - diracDensity (t • p) = 1 := by
    rw [scaled_real_density,scaled_real_density,hp,hs]
    ring
  have hc : star (diracInner p v) = diracInner v p := by
    simp only [diracInner,pairInner,star_add,star_mul,star_star]
  rw [h.cross _ _ _ _ (by rw [hv,(spin_zero_iff _).mpr rfl,sub_zero]) he,
    real_inner_scale_right,← hc,Complex.star_def,Complex.conj_re]
  simp [diracInner,pairInner]

theorem SphereTest.norm (h : SphereTest w F G) (hw : 0 < w) (hp : diracDensity p = 1) :
    magnitude w (F p 0) = 1 := by
  rw [magnitude,h.isometry hw hp hp,diracInner_self,hp,Complex.ofReal_one,Complex.one_re]

theorem turnFamily_norm (w : ℝ) (Q : ι → ℝ) (t : ℝ) (U : Multiplet ι) :
    magnitude w (turnFamily Q t U) = magnitude w U := by
  simp only [magnitude,pairing,fibre_self,turnFamily,phase_jr_density]

theorem SphereTest.phase_eq (h : SphereTest w F G) (hw : 0 < w) (hp : diracDensity p = 1)
    {Q : ι → ℝ} {a u : ℝ}
    (hz : ∀ v z, diracDensity z - diracDensity v = 1 →
      pairing w (turnFamily Q u (F p 0)) (G v z) = (diracInner (phase a u • p) v).re) :
    F (phase a u • p) 0 = turnFamily Q u (F p 0) := by
  let x := phase a u • p
  have hx : diracDensity x = 1 := (unit_spin_density ((phase_character _).unitary _) p).trans hp
  have he : pairing w (F x 0) (turnFamily Q u (F p 0)) = 1 := by
    apply h.read hw hx
    intro t s hs
    have hv : diracDensity (s • x) - diracDensity (t • x) = 1 := by
      rw [scaled_real_density,scaled_real_density,hx,hs]
      ring
    rw [hz _ _ hv,real_inner_scale_right]
    change t * (diracInner x x).re = _
    rw [diracInner_self,Complex.ofReal_re,hx]
  have hh := magnitude_sub w 1 1 (F x 0) (turnFamily Q u (F p 0))
  rw [one_smul,one_smul,he,turnFamily_norm,h.norm hw hp,h.norm hw hx] at hh
  norm_num at hh
  exact sub_eq_zero.mp ((fibre_zero _).mp ((mul_eq_zero.mp hh).resolve_left hw.ne'))

end SeedCore.V5.ChargeC
