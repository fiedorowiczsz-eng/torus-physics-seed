import SeedCore.V5.Sector.CPTestCounter
import SeedCore.V5.YangMills.B1RestrictEscape
import SeedCore.V5.YangMills.B1RestrictCapEnergy

/-!
# Chwila wyjścia w pełnym Hamiltonianie

Dla wspólnego kontrprzykładu symetrii C, β H i translacji w chwili 0
prąd poprzeczny w kierunku σ₁ jest równy 4. Wyznacza to pochodną pędu
w tym kierunku dla obu energii 36A. Dowód działa ogólniej dla każdego
działania mającego osiowy gradient przy zerowym potencjale.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed
open SID_Canonical.Act0_UnifiedPrimitives (kramersAntipode)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L0_SpinorLorentz SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1Restrict
open Matrix

open Filter hiding join
open Set
open scoped Topology

namespace Escape

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def spin : IsoSpinor := mix pole (chargeConj (down 1)) (down 1)

omit [∀ a, NeZero (n a)] in
theorem initial_spin (m : ℝ) :
    join pole (C (restD (n := n) m 0)) (restD m 0) = fun _ => spin := by
  funext x
  simp [join,C,restD_apply,rot,spin]

theorem transverse_four (r q : ℝ) (x : Sites n) :
    jrCurrent transverse r (embed pole q 0) (fun _ => spin) 0 x = 4 := by
  let D : DiracField n := fun _ => down 1
  change jrCurrent transverse r (embed pole q 0) (join pole (C D) D) 0 x = 4
  rw [C_generators pole_unit transverse_alg,gridLink_zero]
  have hx : inFrame pole transverse 0 1 = 1 := by
    rw [inFrame,frame_pole,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    rfl
  simp only [hx,C,D,down_bond]
  norm_num

variable {lam v m r gY q : ℝ} {W : GaugeAction n} {Z : LinkArray n}
variable {U F : ℝ → NonAbelianLinks n 2} {Φ PiH : ℝ → Sites n → Mat2}
variable {Ψ : ℝ → DoubletField n}

variable {u : SeedPair} {A E : LinkArray n}

theorem projected_speed (hu : normSq u = 1) (hw : ActionGradient u q W A Z)
    (h : CanonicalFor W lam v m r gY q U F Φ PiH Ψ)
    (hU : U 0 = embed u q A) (hΦ : Φ 0 = constantHiggs u)
    (a : Fin 3) (x : Sites n) {K : Mat2} (hK : IsSu2Alg K) :
    HasDerivAt (fun s => edgePair (edgeTest a x K) (F s))
      (q * (axis u K * Z a x / q + jrCurrent K r (U 0) (Ψ 0) a x)) 0 := by
  have hk := edgeTest_alg a x hK
  obtain ⟨γ,hγ⟩ := leftPath_exists (h.group 0) hk
  obtain ⟨d,hd,he⟩ := h.force 0 _ hk γ hγ
  rw [hU] at hγ
  rw [hΦ] at hd
  have hh := hd.unique (full_left_rate hu hw lam v m r gY (F 0) (PiH 0) (Ψ 0) hk hγ)
  rw [edgeTest_pair,edgeTest_current,← hU] at hh
  rwa [hh] at he

/-- Ogólne kryterium ucieczki. Wystarczy jeden poprzeczny defekt JR,
nawet przy niezerowych danych pola i dowolnym początkowym pędzie Higgsa. -/
theorem breaks_axis (hu : normSq u = 1) (hq : q ≠ 0) (hw : ActionGradient u q W A Z)
    (h : CanonicalFor W lam v m r gY q U F Φ PiH Ψ)
    (hU : U 0 = embed u q A) (hF : F 0 = axisLinks u E) (hΦ : Φ 0 = constantHiggs u)
    (hj : ¬currentAligned u r (U 0) (Ψ 0)) :
    (∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬∃ D : LinkArray n, F t = axisLinks u D) ∧
    ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ ¬∃ B : LinkArray n, U t = embed u q B := by
  unfold currentAligned at hj
  push Not at hj
  obtain ⟨a,x,K,hK,hne⟩ := hj
  let f (M : NonAbelianLinks n 2) := edgePair (edgeTest a x K) M -
    axis u K * edgePair (edgeTest a x (blochHiggs u)) M
  have hvan (D : LinkArray n) : f (axisLinks u D) = 0 := by
    simp only [f,edgePair_axis,edgeTest_pair,axis_self hu,one_mul,sub_self]
  have hz : f (F 0) = 0 := (congrArg f hF).trans (hvan E)
  let J := fun K => jrCurrent K r (U 0) (Ψ 0) a x
  have hn : q * (J K - axis u K * J (blochHiggs u)) ≠ 0 :=
    mul_ne_zero hq (sub_ne_zero.mpr hne)
  have hd : HasDerivAt (fun t => f (F t)) (q * (J K - axis u K * J (blochHiggs u))) 0 := by
    have hc := projected_speed hu hw h hU hΦ a x hK
    have ha := projected_speed hu hw h hU hΦ a x (axis_alg u)
    refine (hc.sub (ha.const_mul (axis u K))).congr_deriv ?_
    dsimp only [J]
    rw [axis_self hu]
    ring
  constructor
  · have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hd).eventually_ne hn
    filter_upwards [ht] with t ht'
    rintro ⟨D,hD⟩
    apply ht'
    rw [zero_add,hD,hvan,hz,sub_self,smul_zero]
  · intro ε hε
    obtain ⟨t,ht,ht',hout⟩ := speed_departure hz hd hn hε
    by_contra! hstay
    have he : F t = axisLinks u (fun i y => axis u (F t i y)) := by
      funext i y
      have hc : (((-q : ℝ) : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hq)) Complex.I_ne_zero
      apply (algebra_centralizer hu (h.electric t i y)).mp
      refine local_centralizer (U := fun s => U s i y) hc (h.group t i y) ?_ (h.linkVelocity t i y)
      refine Filter.eventually_of_mem (Ioo_mem_nhds ht ht') fun s hs => ?_
      obtain ⟨B,hB⟩ := hstay s hs.1 hs.2
      exact commutes_of_stabilizes (h.group s i y) (by
        rw [hB]
        exact (embed_stabilizes hu q B i y).2)
    exact hout ((congrArg f he).trans (hvan _))

theorem transverse_speed (hw : ActionGradient pole q W 0 Z)
    (h : CanonicalFor W lam v m r gY q U F Φ PiH Ψ)
    (h₀ : startsAtPole q spin U F Φ PiH Ψ) (x : Sites n) :
    HasDerivAt (fun s => edgePair (edgeTest 0 x transverse) (F s)) (q * 4) 0 := by
  obtain ⟨hU,_,hΦ,_,hψ⟩ := h₀
  have hd := projected_speed pole_unit hw h hU hΦ 0 x transverse_alg
  rwa [hU,hψ,transverse_axis,zero_mul,zero_div,zero_add,transverse_four] at hd

theorem pair_leaves (hq : q ≠ 0) (hw : ActionGradient pole q W 0 Z)
    (h : CanonicalFor W lam v m r gY q U F Φ PiH Ψ)
    (h₀ : startsAtPole q spin U F Φ PiH Ψ) :
    (∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬∃ E : LinkArray n, F t = axisLinks pole E) ∧
    ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ ¬∃ A : LinkArray n, U t = embed pole q A := by
  obtain ⟨hU,hF,hΦ,_,hψ⟩ := h₀
  have hf : F 0 = axisLinks pole 0 := by
    rw [hF]
    funext a x
    simp [axisLinks,axisSite]
  apply breaks_axis pole_unit hq hw h hU hf hΦ
  intro hal
  have he := hal 0 0 transverse transverse_alg
  rw [hU,hψ,transverse_four,transverse_axis,zero_mul] at he
  norm_num at he

end Escape
end SeedCore.V5.CPTest
