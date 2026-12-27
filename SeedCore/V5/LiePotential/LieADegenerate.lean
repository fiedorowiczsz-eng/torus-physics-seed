import SeedCore.V5.LiePotential.LieAExtension
import SeedCore.V5.YangMills.B1RestrictDelay

/-!
# Rzeczywiste znaczenie spadku rzędu

Bierzemy neutralną oscylację z 36A. Dla gY = 0 odpowiadający jej
ruch na osi nie podnosi się z potencjału zerowego. Przesuwamy ten
potencjał o gradient całkowitych okresów, zachowując wszystkie macierze
i sam dublet. Nowy ruch podnosi się globalnie, mimo prądu poprzecznego
pojawiającego się dowolnie blisko chwili początkowej.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.V5.B1Restrict (axis currentAligned scalarBalanced gaussLaw axisLinks constantHiggs)
open scoped Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {c : Couplings} {q : ℝ}

def siteLabel (x : Sites n) : ℤ := ((Fintype.equivFin (Sites n)) x).val

omit [∀ a, NeZero (n a)] in
theorem siteLabel_injective : Function.Injective (siteLabel (n := n)) := by
  intro x y he
  apply (Fintype.equivFin (Sites n)).injective
  apply Fin.ext
  unfold siteLabel at he
  exact_mod_cast he

def periodGauge (q : ℝ) (x : Sites n) : ℝ := 2 * Real.pi * (siteLabel x : ℝ) / q

omit [∀ a, NeZero (n a)] in
theorem periodGauge_value (hq : q ≠ 0) (x : Sites n) :
    q * periodGauge q x = 2 * Real.pi * (siteLabel x : ℝ) := by
  rw [periodGauge,mul_div_cancel₀ _ hq]

omit [∀ a, NeZero (n a)] in
theorem periodGauge_identity (hu : normSq u = 1) (hq : q ≠ 0) (x : Sites n) :
    SeedCore.L5_HopfEmbedding.residual u q (periodGauge q) x = 1 := by
  rw [SeedCore.L5_HopfEmbedding.residual,periodGauge_value hq,← turn_zero (blochHiggs u),
    turn_hopf hu]
  apply (hopf_eq_iff_mod hu _ _).mpr
  exact ⟨-siteLabel x,by rw [Int.cast_neg,sub_zero,mul_neg]⟩

def periodField (q : ℝ) : LinkArray n := gaugeLinks (periodGauge q) 0

theorem periodField_singular (hq : q ≠ 0) (hn : ∀ a, 1 < n a) (a : Fin 3) (x : Sites n) :
    periodField q a x ≠ 0 ∧ Real.sin (q * periodField q a x) = 0 := by
  have he : q * periodField q a x =
      ((2 * (siteLabel (after a x) - siteLabel x) : ℤ) : ℝ) * Real.pi := by
    rw [periodField,gaugeLinks,Pi.zero_apply,Pi.zero_apply,zero_add,mul_sub,
      periodGauge_value hq,periodGauge_value hq]
    push_cast
    ring
  constructor
  · intro h
    have hh : (2 * (siteLabel (after a x) - siteLabel x) : ℤ) ≠ 0 :=
      mul_ne_zero two_ne_zero (sub_ne_zero.mpr (siteLabel_injective.ne (after_distinct hn a x)))
    rw [h,mul_zero] at he
    exact mul_ne_zero (Int.cast_ne_zero.mpr hh) Real.pi_ne_zero he.symm
  · rw [he,Real.sin_int_mul_pi]

theorem periodField_invisible (hu : normSq u = 1) (hq : q ≠ 0) :
    embed (n := n) u q (periodField q) = embed u q 0 := by
  rw [periodField,← embed_gauge hu]
  funext a x
  rw [nonAbelianGaugeTransform,periodGauge_identity hu hq,periodGauge_identity hu hq,
    Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

theorem periodGauge_action (hu : normSq u = 1) (hq : q ≠ 0) (Ψ : DoubletField n) :
    axisGauge u q (periodGauge q) (Ψ,0,0) = (Ψ,periodField q,0) := by
  refine Prod.ext ?_ rfl
  funext x
  change isoActSpinor (SeedCore.L5_HopfEmbedding.residual u q (periodGauge q) x) (Ψ x) = Ψ x
  rw [periodGauge_identity hu hq,actSpinor_one]

theorem period_lift (hu : normSq u = 1) (hq : q ≠ 0) (hn : ∀ a, 1 < n a)
    (Ψ : ℝ → DoubletField n)
    (hd : embeddedJRMaxwell u c.m c.r c.gY q Ψ 0 0)
    (hs : ∀ t, scalarBalanced u c.lam c.v c.gY (Ψ t)) :
    orbit c q (axisState u (Ψ 0) (periodField q) 0) =
      fun t => axisState u (Ψ t) (periodField q) 0 := by
  have hd₀ : Reduced c u q (fun t => (Ψ t,0,0)) := hd
  have hd' := hd₀.gauge hu (periodGauge q)
  simp only [periodGauge_action hu hq] at hd'
  apply (orbit_lift_iff hu hd').mpr
  refine ⟨fun _ => Or.inr ?_,hs⟩
  intro a x hr
  have he := periodField_singular hq hn a x
  exact False.elim (hr.elim he.1 (fun h => h he.2))

theorem zero_lift_departs (hu : normSq u = 1) (c : Couplings) (hq : q ≠ 0)
    (Ψ : ℝ → DoubletField n)
    (hj : ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧
      ¬ currentAligned u c.r (embed u q 0) (Ψ t)) (ε : ℝ) (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ orbit c q (axisState u (Ψ 0) 0 0) t ≠ axisState u (Ψ t) 0 0 := by
  obtain ⟨t,ht,hl,hn⟩ := hj ε hε
  let z := orbit c q (axisState u (Ψ 0) 0 0)
  by_contra! h
  apply hn
  intro a x
  apply (along_force_iff hu c hq (Ψ t,0,0) a x).mp _ (Or.inl rfl)
  have he := (orbit_spec c q (axisState u (Ψ 0) 0 0)).2.electric_rate t a x
  rw [h t ht hl] at he
  have hz : (fun r => electric (z r) a x) =ᶠ[𝓝 t] (fun _ => (0 : Color)) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds ht hl) fun r hr => ?_
    change electric (orbit c q (axisState u (Ψ 0) 0 0) r) a x = _
    rw [h r hr.1 hr.2,axisState,electric_state,paint,Pi.zero_apply,Pi.zero_apply,zero_smul]
  have h0 := he.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hz)
  change Along u (electricRate c q (axisState u (Ψ t) 0 0).1 a x)
  rw [h0]
  simp [Along,axis,SeedCore.V5.B1Restrict.colourPair]

/-- Dwie reprezentacje tego samego rozwiązania Maxwella z identycznymi
łączami, dubletem, E, Φ i Π. Jedynie przesunięta daje pełną trajektorię.
Także trzy testy Gaussa z zerowym tłem zachodzą przez cały czas. -/
theorem singular_lift_separation (hu : normSq u = 1) (hq : q ≠ 0) (hn : ∀ a, 1 < n a)
    (hm : c.m ≠ 0) (hg : c.gY = 0) (hv : c.v = 1) :
    ∃ Ψ : ℝ → DoubletField n,
      embeddedJRMaxwell u c.m c.r c.gY q Ψ 0 0 ∧
      (∀ t, gaussLaw q 0 (embed u q (periodField q)) 0 (constantHiggs u) 0 (Ψ t)) ∧
      (∀ t, jrChargeCurrent u c.r q (embed u q (periodField q)) (Ψ t) = 0) ∧
      (∀ t, scalarBalanced u c.lam c.v c.gY (Ψ t)) ∧
      currentAligned u c.r (embed u q (periodField q)) (Ψ 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧
        ¬currentAligned u c.r (embed u q (periodField q)) (Ψ t)) ∧
      orbit c q (axisState u (Ψ 0) (periodField q) 0) =
        (fun t => axisState u (Ψ t) (periodField q) 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧
        orbit c q (axisState u (Ψ 0) 0 0) t ≠ axisState u (Ψ t) 0 0) := by
  obtain ⟨Ψ,hd,_,hG,hJ,hj,_,hl,_⟩ :=
    SeedCore.V5.B1Restrict.Oscillation.initial_tests_insufficient (n := n) hu hq hm c.lam c.r c.gY
  have hs (t : ℝ) := balance_at_minimum (c := c) hu hg (Or.inr (by rw [hv,one_pow])) (Ψ t)
  have hx (ε : ℝ) (hε : 0 < ε) : ∃ t, 0 < t ∧ t < ε ∧
      ¬currentAligned u c.r (embed u q 0) (Ψ t) := by
    obtain ⟨t,ht,ht',ht'',_⟩ := hl ε hε
    exact ⟨t,ht,ht',ht''⟩
  rw [periodField_invisible hu hq]
  exact ⟨Ψ,hd,hG,hJ,hs,hj,hx,period_lift (c := c) hu hq hn Ψ hd hs,
    zero_lift_departs hu c hq Ψ hx⟩

end SeedCore.V5.LieA
