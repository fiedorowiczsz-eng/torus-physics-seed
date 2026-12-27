import SeedCore.V5.Charge.ChargeCStagger
import SeedCore.V5.Charge.ChargeCLocalGauss
import SeedCore.V5.Charge.ChargeCBackground

/-!
# Kiedy skalarna Yukawa wyklucza naprzemienną składową Wilsona

Dla macierzy β i dowolnego niezerowego sprzężenia nie ma wyjątku
nawet na torusie parzystym przy m + 3r = 0. Łączymy obie klasyfikacje
komutantu z operatorem bez założenia komutowania z SU(2).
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m r g : ℝ} {Y : DiracSpinor → DiracSpinor}
variable {T : Sites n → Internal}

theorem SiteBlocks.spin_yukawa (h : SiteBlocks Y m r g T) (hg : g ≠ 0)
    (x : Sites n) (p : DiracSpinor) :
    firstBlock (T x) (Y p) = Y (firstBlock (T x) p) := by
  have he (A : Mat2) (ha : IsSu2Alg A) := h.local_eq x A ha ![p,0]
  have h0 := he _ zero_alg
  have hz := he _ z_alg
  rw [equivariant_spin (h.colour x),equivariant_spin (h.colour x)] at h0 hz
  have hm := congrFun h0 0
  have h1 := congrFun hz 0
  simp [siteBlock,onSpin,actSpinor_apply] at hm
  simp [siteBlock,onSpin,actSpinor_apply,diag₂] at h1
  rw [hm] at h1
  exact (smul_right_inj hg).mp (add_left_cancel h1)

theorem SiteBlocks.scalar_uniform (h : SiteBlocks betaSpin m r g T) (hr : r ≠ 0)
    (hg : g ≠ 0) : (∀ x, T x = T 0) ∧ Blocks betaSpin m r g (T 0) := by
  apply h.uniform
  intro x a
  apply LinearMap.ext
  intro X
  rw [equivariant_spin (h.colour _),equivariant_spin (h.colour x)]
  funext i
  simp only [onSpin,h.flip hr,h.spin_yukawa hg]
  rfl

theorem scalar_wilson_iff (hr : r ≠ 0) :
    SiteSymmetry betaSpin m r g T ↔
      (∃ c : ℂ, ∀ x X, T x X = c • X) ∨ (g = 0 ∧ WilsonForm m r T) := by
  constructor
  · intro h
    by_cases hg : g = 0
    · subst g
      right
      refine ⟨rfl, (site_wilson_iff (g := 0) hr).mp ?_⟩
      simpa only [SiteSymmetry,fullH,Complex.ofReal_zero,zero_smul,add_zero] using h
    · obtain ⟨he,hb⟩ := h.blocks.scalar_uniform hr hg
      obtain ⟨c,hc⟩ := (hb.normal beta_mixes).scalar (Or.inr (Or.inl hr))
      exact Or.inl ⟨c,fun x X => by rw [he x,hc]⟩
  · rintro (⟨c,hc⟩ | ⟨rfl,h⟩)
    · have he : T = fun _ => chiral c c :=
        funext fun x => LinearMap.ext (hc x)
      rw [he]
      have hb := scalar_blocks betaSpin_linear m r g c
      exact ⟨fun _ => hb.colour,fun U _ Φ hΦ => hb.full U Φ hΦ⟩
    · simpa only [SiteSymmetry,fullH,Complex.ofReal_zero,zero_smul,add_zero] using
        (site_wilson_iff (g := 0) hr).mpr h

/-- Operator w całej rodzinie teł, bez osobnej hipotezy o kolorze. -/
def PointwiseCommutant (Y : DiracSpinor → DiracSpinor) (m r g : ℝ)
    (T : Sites n → Internal) : Prop :=
  ∀ U : NonAbelianLinks n 2, (∀ a x, IsSU2Mat (U a x)) →
    ∀ Φ : Sites n → Mat2, (∀ x, IsSu2Alg (Φ x)) →
    ∀ (Ψ : DoubletField n) (x : Sites n),
      T x (fullH Y m r g U Φ Ψ x) = fullH Y m r g U Φ (fun z => T z (Ψ z)) x

theorem pointwise_iff : PointwiseCommutant Y m r g T ↔ SiteSymmetry Y m r g T := by
  refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
  exact fixed_background_colour (Y := Y) (m := m) (r := r) (g := g)
    (T := T) (Φ := 0) (fun U hu => h U hu 0 (fun _ => zero_alg))

theorem scalar_site_gauss (hr : r ≠ 0) (hg : g ≠ 0)
    (h : PointwiseCommutant betaSpin m r g T) (hh : ∀ x, HermitianCharge (T x))
    {E : LinkArray n} {Ψ : DoubletField n}
    (hG : ∀ x, divergence E x = chargeDensity (T x) (Ψ x)) :
    Ψ = 0 ∨ T = 0 := by
  obtain ⟨he,hb⟩ := (pointwise_iff.mp h).blocks.scalar_uniform hr hg
  have hc : abelianGauss (T 0) Ψ E = 0 := by
    funext x
    rw [abelianGauss,hG,he x,sub_self,Pi.zero_apply]
  rcases ((generator_gauss_iff (hb.normal beta_mixes) (hh 0)
    (Or.inr (Or.inl hr)) Ψ E).mp hc).2 with hz | hz
  · exact Or.inr (funext fun x => (he x).trans hz)
  · exact Or.inl hz

end SeedCore.V5.ChargeC
