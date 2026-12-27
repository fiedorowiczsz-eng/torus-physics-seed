import SeedCore.V5.LiePotential.BchAAxes
import SeedCore.V5.LiePotential.BchAPrincipal
import SeedCore.V5.YangMills.B1RestrictCompact
import SeedCore.V5.YangMills.B1YMGauge

/-!
# Lokalna przeszkoda nad −I i dokładny warunek ciągłego podniesienia

Dwie rodziny obrotów zbiegają do tej samej macierzy −I. Każdy ich
logarytm leży na odpowiedniej osi. Ciągły wspólny wybór miałby w granicy
wartość zero, a ta daje +I. Przenosimy przeszkodę na dowolną stałą parę
obrotów na końcach jednego łącza.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

open Filter
open scoped Topology
open SeedCore.V5.B1Restrict (hopf_continuous)

theorem hopf_pi (u : SeedPair) : hopfRot Real.pi u = -1 := by
  simp [hopfRot]

theorem minus_one_su2 : IsSU2Mat (-1 : Mat2) :=
  (su2_iff _).mp SeedCore.V5.B6Cover.negId.property

theorem limit_axis {q : ℝ} {f : Mat2 → Color}
    (hc : ContinuousWithinAt f {U | IsSU2Mat U} (-1))
    (hs : ∀ᶠ U in 𝓝[{U | IsSU2Mat U}] (-1), link q (f U) = U)
    {u : SeedPair} (hu : normSq u = 1) :
    Commute (f (-1)).val (blochHiggs u) := by
  have ht : Tendsto (fun t => hopfRot t u) (𝓝[<] Real.pi) (𝓝[{U | IsSU2Mat U}] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun t => hopf_su2 hu t)⟩
    rw [← hopf_pi u]
    exact (hopf_continuous u).continuousAt.continuousWithinAt
  have he : Tendsto (fun t => (f (hopfRot t u)).val) (𝓝[<] Real.pi) (𝓝 (f (-1)).val) :=
    continuous_subtypeVal.continuousAt.tendsto.comp (hc.tendsto.comp ht)
  have hlo : ∀ᶠ t in 𝓝[<] Real.pi, 0 < t :=
    (lt_mem_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds
  have hhi : ∀ᶠ t in 𝓝[<] Real.pi, t < Real.pi := eventually_mem_nhdsWithin
  change (f (-1)).val * blochHiggs u = blochHiggs u * (f (-1)).val
  refine tendsto_nhds_unique_of_eventuallyEq (he.mul tendsto_const_nhds)
    (tendsto_const_nhds.mul he) ?_
  filter_upwards [ht.eventually hs, hlo, hhi] with t h ht0 htπ
  have hcom := self_commutes_link q (f (hopfRot t u))
  rw [h, commute_hopf_iff hu (Real.sin_pos_of_pos_of_lt_pi ht0 htπ).ne'] at hcom
  exact hcom.eq

/-- Nie istnieje nawet lokalna sekcja ciągła w punkcie −I. -/
theorem no_local_log (q : ℝ) (f : Mat2 → Color)
    (hc : ContinuousWithinAt f {U | IsSU2Mat U} (-1)) :
    ¬ ∀ᶠ U in 𝓝[{U | IsSU2Mat U}] (-1), link q (f U) = U := by
  intro hs
  have hz := common_axis_zero (limit_axis hc hs north_unit) (limit_axis hc hs tilt_unit)
  have he : link q (f (-1)) = -1 := hs.self_of_nhdsWithin minus_one_su2
  rw [hz, link_zero] at he
  have h := congrFun (congrFun he 0) 0
  norm_num at h

theorem undo_endpoint {G H : Mat2} (hg : IsSU2Mat G) (hh : IsSU2Mat H)
    (U : Mat2) : G * (Gᴴ * U * H) * Hᴴ = U := by
  rw [← Matrix.mul_assoc G, ← Matrix.mul_assoc G, hg.2.1, Matrix.one_mul,
    Matrix.mul_assoc, hh.2.1, Matrix.mul_one]

theorem unequal_endpoint {G H : Mat2} (hg : IsSU2Mat G) (hn : G ≠ H) :
    Gᴴ * (-1) * H ≠ -1 := by
  intro he
  have h := congrArg (fun M => G * M) he
  simp only [← Matrix.mul_assoc, hg.2.1, Matrix.one_mul, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.mul_one, neg_inj] at h
  exact hn h.symm

theorem sandwich_cont (G H : Mat2) : Continuous (fun X : Mat2 => G * X * H) := by
  have ha : Continuous (fun _ : Mat2 => G) := continuous_const
  have hb : Continuous (fun X : Mat2 => X) := continuous_id
  have hc : Continuous (fun _ : Mat2 => H) := continuous_const
  exact (ha.matrix_mul hb).matrix_mul hc

theorem section_composed {G H : Mat2} (hg : IsSU2Mat G) (hh : IsSU2Mat H)
    (hn : G ≠ H) (q : ℝ) (hq : q ≠ 0) (F : Color → Color) (hF : Continuous F)
    (h : ∀ A, link q (F A) = G * link q A * Hᴴ) : False := by
  let P : Mat2 → Mat2 := fun M => Gᴴ * M * H
  have hu (M : Mat2) (hm : IsSU2Mat M) : IsSU2Mat (P M) :=
    su2_mul (su2_mul (su2_dagger hg) hm) hh
  have hp : Continuous P := sandwich_cont Gᴴ H
  have hne : P (-1) ≠ -1 := unequal_endpoint hg hn
  let f : Mat2 → Color := fun M => F (principal q (P M))
  have hs : ContinuousAt (principal q) (P (-1)) :=
    principal_continuous q (hu (-1) minus_one_su2) hne
  have hc : ContinuousAt f (-1) := hF.continuousAt.comp (hs.comp hp.continuousAt)
  apply no_local_log q f hc.continuousWithinAt
  have hn' : ∀ᶠ M in 𝓝[{U | IsSU2Mat U}] (-1), P M ≠ -1 :=
    (hp.continuousAt : ContinuousAt P (-1)).continuousWithinAt.tendsto.eventually
      (eventually_ne_nhds hne)
  filter_upwards [hn', eventually_mem_nhdsWithin] with M hm hM
  rw [show f M = F (principal q (P M)) from rfl, h, principal_link hq (hu M hM) hm]
  exact undo_endpoint hg hh M

/-- Nawet dla pojedynczej ustalonej transformacji G,H nie wystarczy
ciągłość jedynie względem potencjału, jeżeli G i H są różne. -/
theorem endpoint_lift_iff (q : ℝ) {G H : Mat2} (hg : IsSU2Mat G) (hh : IsSU2Mat H) :
    (∃ F : Color → Color, Continuous F ∧ ∀ A, link q (F A) = G * link q A * Hᴴ) ↔ G = H := by
  constructor
  · rintro ⟨F,hF,h⟩
    by_cases hq : q = 0
    · have he := h 0
      rw [hq, link_neutral, link_neutral, Matrix.mul_one] at he
      have hh' := congrArg (fun M => M * H) he
      simpa only [Matrix.one_mul, Matrix.mul_assoc, hh.1, Matrix.mul_one] using hh'.symm
    by_contra hn
    exact section_composed hg hh hn q hq F hF h
  · rintro rfl
    exact ⟨adjMap (adjoint_unitary hg), (adjMap (adjoint_unitary hg)).continuous,
      fun A => link_conjugate (adjoint_unitary hg) q A⟩

end SeedCore.V5.BchA
