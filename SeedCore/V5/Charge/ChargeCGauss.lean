import SeedCore.V5.Charge.ChargeCGenerator

/-!
# Abelowy Gauss jednego gatunku na periodycznym torusie

Używamy dywergencji SEED i klasycznej materii JR, z zerowym tłem.
Q to generator w konwencji działania exp(i t Q). Znak w więzie jest
taki jak w twoSpeciesGauss dla pierwszego gatunku o ładunku +q.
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

/-- Rzeczywista gęstość momentu, umożliwiająca też badanie luk chiralnych. -/
def chargeDensity (Q : Internal) (X : IsoSpinor) : ℝ := (jrInner X (Q X)).re

theorem scalar_density (q : ℝ) (X : IsoSpinor) :
    chargeDensity (chiral (q : ℂ) (q : ℂ)) X = q * jrDensity X := by
  rw [chargeDensity, chiral_same, jrInner_smul, jrInner_self, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- Ładunek wspólny sumuje gęstości, podczas gdy jrChargeDensity w L5
jest ładunkiem podgrupy stabilizatora i daje ich różnicę. -/
theorem density_in_frame {u : SeedPair} (hu : normSq u = 1) (q : ℝ) (P D : DiracSpinor) :
    chargeDensity (chiral (q : ℂ) (q : ℂ)) (mix u P D) =
      q * (diracDensity P + diracDensity D) ∧
    jrChargeDensity u q (mix u P D) = q * (diracDensity D - diracDensity P) := by
  rw [scalar_density, jrDensity_mix hu]
  exact ⟨rfl,jrChargeDensity_mix hu q P D⟩

/-- Niezależne gęstości połówkowe w granicy chiralnej. -/
def leftDensity (X : IsoSpinor) : ℝ := ∑ i, normSq (X i).1
def rightDensity (X : IsoSpinor) : ℝ := ∑ i, normSq (X i).2

theorem weyl_density (l d : ℝ) (X : IsoSpinor) :
    chargeDensity (chiral (l : ℂ) (d : ℂ)) X = l * leftDensity X + d * rightDensity X := by
  simp only [chargeDensity, chiral_apply, onSpin, weylScale, jrInner, diracInner,
    pairInner_smul_right, pairInner_self, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.re_sum, Complex.ofReal_re, Finset.sum_add_distrib, ← Finset.mul_sum,
    leftDensity, rightDensity]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def abelianGauss (Q : Internal) (Ψ : DoubletField n) (E : LinkArray n) : Sites n → ℝ :=
  fun x => divergence E x - chargeDensity Q (Ψ x)

theorem gauss_total (Q : Internal) (Ψ : DoubletField n) (E : LinkArray n) :
    (∑ x, abelianGauss Q Ψ E x) = -∑ x, chargeDensity Q (Ψ x) := by
  simp only [abelianGauss, Finset.sum_sub_distrib, divergence_sum, zero_sub]

theorem scalar_total (q : ℝ) (Ψ : DoubletField n) (E : LinkArray n) :
    (∑ x, abelianGauss (chiral (q : ℂ) (q : ℂ)) Ψ E x) = -(q * ∑ x, jrDensity (Ψ x)) := by
  simp only [gauss_total, scalar_density, Finset.mul_sum]

/-- Ostry warunek już z samej sumy. W szczególności nie wystarcza
lokalnie zrównoważona para P,D o niezerowych normach. -/
theorem single_total_iff (q : ℝ) (Ψ : DoubletField n) (E : LinkArray n) :
    (∑ x, abelianGauss (chiral (q : ℂ) (q : ℂ)) Ψ E x) = 0 ↔ q = 0 ∨ Ψ = 0 := by
  rw [scalar_total, neg_eq_zero, mul_eq_zero]
  apply or_congr_right
  constructor
  · intro he
    by_contra hn
    exact (ne_of_gt (jrTotalNorm_pos hn)) he
  · rintro rfl
    simp [jrDensity, diracDensity, normSq]

theorem single_gauss_iff (q : ℝ) (Ψ : DoubletField n) (E : LinkArray n) :
    abelianGauss (chiral (q : ℂ) (q : ℂ)) Ψ E = 0 ↔
      divergence E = 0 ∧ (q = 0 ∨ Ψ = 0) := by
  have he (h : q = 0 ∨ Ψ = 0) :
      abelianGauss (chiral (q : ℂ) (q : ℂ)) Ψ E = divergence E := by
    funext x
    rw [abelianGauss, scalar_density]
    rcases h with rfl | rfl <;> simp [jrDensity, diracDensity, normSq]
  constructor
  · intro hg
    have h := (single_total_iff q Ψ E).mp (by simp only [hg, Pi.zero_apply, Finset.sum_const_zero])
    exact ⟨(he h).symm.trans hg,h⟩
  · rintro ⟨hE,h⟩
    exact (he h).trans hE

variable {m r g : ℝ} {Q : Internal} {R : ℝ → Internal}

theorem generator_gauss_iff (hf : NormalForm m r g Q) (hh : HermitianCharge Q)
    (hnd : m ≠ 0 ∨ r ≠ 0 ∨ g ≠ 0) (Ψ : DoubletField n) (E : LinkArray n) :
    abelianGauss Q Ψ E = 0 ↔ divergence E = 0 ∧ (Q = 0 ∨ Ψ = 0) := by
  obtain ⟨q,hq,_⟩ := real_scalar_generator hf hh hnd
  have he : Q = chiral (q : ℂ) (q : ℂ) := LinearMap.ext hq
  have hz : Q = 0 ↔ q = 0 := by
    constructor
    · intro h
      have hh' : (q : ℂ) • leftProbe = (0 : ℂ) • leftProbe := by rw [← hq, h]; simp
      exact Complex.ofReal_eq_zero.mp (unit_inner_cancel left_unit hh')
    · intro h
      apply LinearMap.ext
      intro X
      simp [hq, h]
  rw [hz, he, single_gauss_iff]

/-- Przy dopuszczonym ładunku i pełnym więzie występuje alternatywa
„brak materii lub działanie abelowe na materii jest trywialne”. -/
theorem gauss_dichotomy (h : RealAction R) (hf : ∀ t, NormalForm m r g (R t))
    (hnd : m ≠ 0 ∨ r ≠ 0 ∨ g ≠ 0) (hg : Generates R Q)
    {Ψ : DoubletField n} {E : LinkArray n} (hG : abelianGauss Q Ψ E = 0) :
    Ψ = 0 ∨ (Q = 0 ∧ ∀ t X, R t X = X) := by
  obtain ⟨q,⟨he,hq⟩,_⟩ := h.scalar_generator hf hnd
  have e := hg.unique hq
  rw [e, single_gauss_iff] at hG
  rcases hG.2 with hz | hz
  · right
    rw [e, he, hz]
    exact ⟨LinearMap.ext (by intro X; simp [chiral_same]), chiral_trivial⟩
  · exact Or.inl hz

end SeedCore.V5.ChargeC
