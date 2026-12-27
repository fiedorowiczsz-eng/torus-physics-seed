import SeedCore.V5.Witness.PairNExcitation
import SeedCore.V5.YangMills.B1RestrictCapLip

/-!
# Wzbudzenie kwadratowe, obustronne

Przy E(0)=0 pierwsza pochodna strumienia znika. Twierdzenie o wartości
średniej zastosowane do różnicy z parabolą wyznaczoną przez chwilę t
daje dokładny współczynnik kwadratowy, bez założenia analityczności.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.PairN

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies
open Filter
open scoped Topology

theorem parabola_point {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hf₀ : f 0 = 0) {t : ℝ} (ht : t ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ |c| < |t| ∧ f t / t ^ 2 = g c / c / 2 := by
  let k := f t / t ^ 2
  let F := fun s : ℝ => f s - k * s ^ 2
  let G := fun s : ℝ => g s - k * (2 * s)
  have h (s : ℝ) : HasDerivAt F (G s) s := by
    refine ((hf s).sub (((hasDerivAt_id' s).fun_pow 2).const_mul k)).congr_deriv ?_
    simp [G]
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun s => (h s).continuousAt
  have ha : F 0 = 0 := by simp [F, hf₀]
  have hb : F t = 0 := by simp [F, k, div_mul_cancel₀ _ (pow_ne_zero 2 ht)]
  have he (c : ℝ) (hz : c ≠ 0) (hg : G c = 0) : f t / t ^ 2 = g c / c / 2 := by
    have hg' : g c = k * (2 * c) := sub_eq_zero.mp hg
    change k = _
    rw [hg']
    field_simp
  rcases lt_or_gt_of_ne ht with hn | hp
  · obtain ⟨c,⟨hl,hr⟩,hs⟩ := exists_hasDerivAt_eq_slope F G hn hc.continuousOn (fun s _ => h s)
    rw [ha,hb,sub_self,zero_div] at hs
    exact ⟨c,hr.ne,by rw [abs_of_neg hr, abs_of_neg hn]; linarith, he c hr.ne hs⟩
  · obtain ⟨c,⟨hl,hr⟩,hs⟩ := exists_hasDerivAt_eq_slope F G hp hc.continuousOn (fun s _ => h s)
    rw [ha,hb,sub_self,zero_div] at hs
    exact ⟨c,hl.ne',by rw [abs_of_pos hl, abs_of_pos hp]; exact hr, he c hl.ne' hs⟩

theorem quadratic_limit {f g : ℝ → ℝ} {a : ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (hg : HasDerivAt g a 0) :
    Tendsto (fun t => f t / t ^ 2) (𝓝[≠] 0) (𝓝 (a / 2)) := by
  have hs : Tendsto (fun t => g t / t / 2) (𝓝[≠] 0) (𝓝 (a / 2)) := by
    refine (hg.tendsto_slope.div_const 2).congr fun t => ?_
    rw [slope_def_field, hg₀, sub_zero, sub_zero]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hi : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → dist (g t / t / 2) (a / 2) < ε :=
    eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hs ε hε)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hi
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)]
    with t ht ht'
  obtain ⟨c,hc,hct,he⟩ := parabola_point hf hf₀ ht
  rw [he]
  have hc' : c ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht' ⊢
    exact hct.trans ht'
  exact hd hc' hc

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q : ℝ}
variable {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}

theorem Excitation.quadratic (h : Excitation u q P D A E) (he : E 0 = 0) :
    Tendsto (fun t => flux (A t) 2 0 0 / t ^ 2) (𝓝[≠] 0) (𝓝 (-q)) := by
  have hf : flux (A 0) 2 0 0 = 0 := by rw [h.flat]; rfl
  have hg : -flux (E 0) 2 0 0 = 0 := by rw [he, flux_zero, neg_zero]
  rw [show -q = -2 * q / 2 by ring]
  exact quadratic_limit h.rate hf hg h.acceleration

theorem Excitation.signed (h : Excitation u q P D A E) (he : E 0 = 0) (hq : q ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), q * flux (A t) 2 0 0 < 0 := by
  have hs : q * -q < 0 := by nlinarith [sq_pos_of_ne_zero hq]
  filter_upwards [self_mem_nhdsWithin, ((h.quadratic he).const_mul q).eventually
    (gt_mem_nhds hs)] with t ht hh
  change q * (flux (A t) 2 0 0 / t ^ 2) < 0 at hh
  rw [← mul_div_assoc, div_lt_iff₀ (sq_pos_of_ne_zero (show t ≠ 0 from ht)), zero_mul] at hh
  exact hh

end SeedCore.V5.PairN
