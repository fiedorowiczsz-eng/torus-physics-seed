import SeedCore.V5.Charge.ChargeCGradedGauge
import SeedCore.V5.Charge.ChargeCWeighted

/-!
# Niejednakowe działania w węzłach i nieznany transport przy A ≠ 0

Dla jednego włókna JR w węźle dopuszczamy dowolną energię, która
przy A = 0 ma tę samą część fermionową co Product i jest niezmiennicza
przy pełnym cechowaniu lokalnym. Obie macierze Yukawy są uwzględnione.
Nie narzucamy żadnego wzoru na transport ani hermitowskiego generatora.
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

abbrev ExtendedEnergy (n : Fin 3 → ℕ) :=
  Links n → LinkArray n → (Sites n → Mat2) → DoubletField n → ℝ

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d : Model Unit}
variable {R : Sites n → ProductRep} {F : ExtendedEnergy n}

/-- Addytywna symetria działa trywialnie na pojedynczym tryplecie.
Wartości energii dla macierzy Higgsa spoza algebry są nieistotne. -/
structure SiteExtension (d : Model Unit) (R : Sites n → ProductRep)
    (F : ExtendedEnergy n) : Prop where
  action : ∀ x, ProductAction (R x)
  origin : ∀ U : Links n, (∀ a x, IsSU2Mat (U a x)) → ∀ Φ : Scalar n, ∃ k : ℝ,
    ∀ Ψ : DoubletField n, F U 0 (asMatrices Φ) Ψ =
      k + d.weight * spinPair Ψ (op d.mode d.c.m d.c.r (d.y ()) U Φ Ψ)
  gauge : ∀ G : GaugeField n 2, (∀ x, IsSU2Mat (G x)) → ∀ (χ : Sites n → ℝ)
    (U : Links n), (∀ a x, IsSU2Mat (U a x)) → ∀ (A : LinkArray n) (Φ : Sites n → Mat2),
    (∀ x, IsSu2Alg (Φ x)) → ∀ Ψ : DoubletField n,
    F (nonAbelianGaugeTransform G U) (gaugeLinks χ A)
      (fun z => G z * Φ z * (G z)ᴴ) (fun z => R z (G z) (χ z) (Ψ z)) = F U A Φ Ψ

theorem SiteExtension.constant (h : SiteExtension d R F) (t : ℝ) :
    PointwiseCommutant (massOp d.mode) d.c.m d.c.r (d.y ()) (fun z => R z 1 t) := by
  have he (z : Sites n) := (h.action z).unitary t
  apply pointwise_iff.mpr
  apply (linear_fibre_iff (fun z => linear_onto (he z)) he).mp
  intro Φ U hu Ψ
  have ht := h.gauge (fun _ => 1) (fun _ => identity_su2) (fun _ => t) U hu 0
    (asMatrices Φ) (fun z => (Φ z).property) Ψ
  have hz : gaugeLinks (fun _ : Sites n => t) 0 = 0 := by
    funext a z
    simp [gaugeLinks]
  have hid : nonAbelianGaugeTransform (fun _ => 1) U = U := by
    funext a z
    simp [nonAbelianGaugeTransform]
  obtain ⟨k,hk⟩ := h.origin U hu Φ
  simp only [hid,hz,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,hk] at ht
  rw [single_energy_op,single_energy_op]
  exact congrArg (_ + ·) (add_left_cancel ht)

/-- Jeden wspólny ładunek jest wnioskiem nawet wtedy, gdy początkowo
zezwala się na inne działanie R w każdym węźle. -/
theorem SiteExtension.unique_charge (h : SiteExtension d R F)
    (hs : ScalarRange n d.mode d.c.m d.c.r (d.y ())) :
    ∃! q : ℝ, ∀ z, (∀ G, IsSU2Mat G → ∀ t X, R z G t X = phase q t • isoActSpinor G X) ∧
      Generates (R z 1) (chiral (q : ℂ) (q : ℂ)) := by
  choose c hc using fun t => site_scalar hs (h.constant t)
  obtain ⟨q,hq,_⟩ := ((h.action 0).real.character left_unit (c := c)
    (fun t => hc t 0 leftProbe)).classify
  refine ⟨q,fun z => ⟨fun G hg t X => ?_,?_⟩,fun p hp => ?_⟩
  · rw [(h.action z).factor hg,hc,hq]
  · have he : R z 1 = chiralAction q q := by
      funext t
      apply LinearMap.ext
      intro X
      rw [hc,hq,chiralAction,chiral_same]
    rw [he]
    exact chiral_generator q q
  · apply phase_unique
    intro t
    apply unit_inner_cancel left_unit
    have e := (hp 0).1 1 identity_su2 t leftProbe
    rw [actSpinor_one,hc,hq] at e
    exact e.symm

theorem SiteExtension.total_gauss_iff (h : SiteExtension d R F)
    (hs : ScalarRange n d.mode d.c.m d.c.r (d.y ()))
    {μ : Sites n → IsoSpinor → ℝ}
    (hm : ∀ z, RayMoment d.weight (fun t => R z 1 t) (μ z))
    (hbg : (∑ z, μ z 0) = 0) (Ψ : DoubletField n) (E : LinkArray n) :
    (∑ z, (divergence E z - μ z (Ψ z))) = 0 ↔ (∀ z t X, R z 1 t X = X) ∨ Ψ = 0 := by
  obtain ⟨p,hp,_⟩ := h.unique_charge hs
  have he : (∀ z t X, R z 1 t X = X) ↔ p = 0 := by
    constructor
    · intro hr
      apply phase_unique
      intro t
      apply unit_inner_cancel left_unit
      rw [phase_zero,one_smul,← actSpinor_one leftProbe,← (hp 0).1 1 identity_su2,hr]
      exact (actSpinor_one _).symm
    · intro hz z t X
      rw [(hp z).1 1 identity_su2,hz,phase_zero,one_smul,actSpinor_one]
  have hμ (z : Sites n) :=
    (scalar_moment_iff (q := p) (R := fun t => R z 1 t) (hp z).2).mp (hm z) (Ψ z)
  have hh : (∑ z, (divergence E z - μ z (Ψ z))) =
      d.weight * (∑ z, abelianGauss (chiral (p : ℂ) (p : ℂ)) Ψ E z) := by
    rw [scalar_total,Finset.sum_sub_distrib,divergence_sum]
    simp only [hμ,Finset.sum_add_distrib,← Finset.mul_sum,hbg,add_zero,zero_sub,mul_neg]
  rw [hh,mul_eq_zero,or_iff_right d.positive.ne',single_total_iff,he]

end SeedCore.V5.ChargeC
