import SeedCore.V5.Charge.ChargeCFourVectors
import SeedCore.V5.Charge.ChargeCCopies

/-!
# Izometria na sferze przy przeciwnych różnicach gęstości

Badamy przekroje ρ₁ − ρ₂ = 1 na pierwszym końcu oraz ρ₁ − ρ₂ = −1
na drugim. Dopuszczalne pary testują dowolny spinor jednostkowy
zamiast niezależnej od warunku Gaussa drugiej amplitudy.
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

variable {ι : Type} [Fintype ι] {w : ℝ}

abbrev PairMap (ι : Type) := DiracSpinor → DiracSpinor → Multiplet ι

structure SphereTest (w : ℝ) (F G : PairMap ι) : Prop where
  bound : ∀ p u v z, diracDensity p - diracDensity u = 1 →
    diracDensity z - diracDensity v = 1 →
    magnitude w (F p u) + magnitude w (G v z) ≤
      diracDensity p + diracDensity u + (diracDensity v + diracDensity z)
  cross : ∀ p u v z, diracDensity p - diracDensity u = 1 →
    diracDensity z - diracDensity v = 1 →
    pairing w (F p u) (G v z) = (diracInner p v).re + (diracInner u z).re

variable {F G : PairMap ι} {p v : DiracSpinor}

theorem scaled_real_density (c : ℝ) (p : DiracSpinor) :
    diracDensity (c • p) = c^2 * diracDensity p := by
  rw [← Complex.coe_smul,scaled_spin_density]

theorem scaled_real_inner (s t : ℝ) (p v : DiracSpinor) :
    (diracInner (s • p) (t • v)).re = s*t*(diracInner p v).re := by
  rw [← Complex.coe_smul,← Complex.coe_smul,spin_scale_left,spin_scale_right,
    Complex.star_def,Complex.conj_ofReal]
  simp
  ring

theorem SphereTest.mixed (h : SphereTest w F G) (hp : diracDensity p = 1)
    {s t a b : ℝ} (ha : s^2 = a^2 + 1) (hb : b^2 = t^2 + 1) :
    magnitude w (F (s • p) (a • p)) + magnitude w (G (t • p) (b • p)) ≤
      (s^2+a^2) + (t^2+b^2) ∧
    pairing w (F (s • p) (a • p)) (G (t • p) (b • p)) = s*t+a*b := by
  have hx : diracDensity (s • p) - diracDensity (a • p) = 1 := by
    rw [scaled_real_density,scaled_real_density,hp,ha]
    ring
  have hy : diracDensity (b • p) - diracDensity (t • p) = 1 := by
    rw [scaled_real_density,scaled_real_density,hp,hb]
    ring
  exact ⟨by simpa only [scaled_real_density,hp,mul_one] using h.bound _ _ _ _ hx hy,
    by simpa only [scaled_real_inner,diracInner_self,hp,Complex.ofReal_one,Complex.one_re,mul_one]
      using h.cross _ _ _ _ hx hy⟩

theorem SphereTest.approx (h : SphereTest w F G) (hw : 0 < w) (hp : diracDensity p = 1)
    {s t : ℝ} (hs : s^2 = t^2 + 1) :
    magnitude w (G (t • p) (s • p) + G (t • p) ((-s) • p) - (2*t) • F p 0) ≤ 8 := by
  have hn : (-s)^2 = t^2 + 1 := by rw [neg_sq,hs]
  have hm : s^2 = (-t)^2 + 1 := by rw [neg_sq,hs]
  have he : (1 : ℝ)^2 = 0^2 + 1 := by norm_num
  have hpp := h.mixed hp hs hs
  have hpm := h.mixed hp hs hn
  have hmp := h.mixed hp hm hs
  have hmm := h.mixed hp hm hn
  have hfg := (h.mixed hp he he).1
  norm_num at hfg
  apply four_error hw hs (C := F (s • p) (t • p) - F (s • p) ((-t) • p)) hfg
  · apply four_sum hw hs
    · linarith only [hpp.1]
    · linarith only [hmm.1]
    · linarith only [hpp.2]
    · linarith only [hmm.2]
    · linarith only [hpm.2]
    · linarith only [hmp.2]
  · have h₁ := (h.mixed hp he hs).2
    have h₂ := (h.mixed hp he hn).2
    simp only [one_smul,zero_smul] at h₁ h₂
    rw [pairing_add,pairing_symm _ _ (F p 0),pairing_symm _ _ (F p 0)]
    linarith only [h₁,h₂]
  · have h₁ := (h.mixed hp hs he).2
    have h₂ := (h.mixed hp hm he).2
    simp only [one_smul,zero_smul] at h₁ h₂
    rw [pairing_sub]
    linarith only [h₁,h₂]

end SeedCore.V5.ChargeC
