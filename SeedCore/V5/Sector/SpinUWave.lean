import SeedCore.V5.Unification.UniData
import SeedCore.V5.YangMills.B1YMPicard

/-!
# Jednoznaczność wymuszonej nieliniowej fali skalarnej

Różnica sił zewnętrznych znika w oszacowaniu odległości. Wystarcza
lokalna regularność pola wektorowego względem danych skalarnych.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.Product
namespace SeedCore.V5.SpinU

open Set Metric

/-- Dwa rozwiązania z tą samą siłą zewnętrzną. Nie wymaga się, by siła
była autonomiczna ani by trajektorie miały wspólne ograniczenie na całej ℝ.
Promień i stała Lipschitza są dobierane na każdym zwartym przedziale. -/
theorem forced_unique {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {V : X → X} (hV : ContDiff ℝ 1 V)
    {F u v : ℝ → X} (hu : ∀ t, HasDerivAt u (V (u t) + F t) t)
    (hv : ∀ t, HasDerivAt v (V (v t) + F t) t) (h0 : u 0 = v 0) : u = v := by
  funext t
  let T := |t| + 1
  have ht : 0 < T := by unfold T; positivity
  have hcu : ContinuousOn u (Icc (-T) T) := fun r _ =>
    (hu r).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v (Icc (-T) T) := fun r _ =>
    (hv r).continuousAt.continuousWithinAt
  have hc := (isCompact_Icc.image_of_continuousOn hcu).union
    (isCompact_Icc.image_of_continuousOn hcv)
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : X)
  obtain ⟨K,hK⟩ := hV.contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0 : X) R) (isCompact_closedBall _ _)
  have hl (r : ℝ) : LipschitzOnWith K (fun x => V x + F r) (closedBall 0 R) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    intro x hx y hy
    rw [dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm]
    exact hK.dist_le_mul x hx y hy
  exact ODE_solution_unique_of_mem_Icc (v := fun r x => V x + F r)
    (s := fun _ => closedBall (0 : X) R) (t₀ := 0)
    (fun r _ => hl r) ⟨neg_lt_zero.mpr ht,ht⟩ hcu
    (fun r _ => hu r) (fun r hr => hR (Or.inl ⟨r,Ioo_subset_Icc_self hr,rfl⟩))
    hcv (fun r _ => hv r) (fun r hr => hR (Or.inr ⟨r,Ioo_subset_Icc_self hr,rfl⟩))
    h0 (abs_le.mp (by unfold T; linarith))

abbrev Profile (n : Fin 3 → ℕ) := Sites n → ℝ
abbrev Wave (n : Fin 3 → ℕ) := Profile n × Profile n

variable {n : Fin 3 → ℕ}

/-- Wartość siły potrzebna do zrównoważenia pochodnej potencjału w r. -/
def restoring (c : Couplings) (r : ℝ) : ℝ := 4 * c.lam * (r ^ 2 - c.v ^ 2) * r

theorem restoring_one_iff (c : Couplings) :
    restoring c 1 = 0 ↔ c.lam = 0 ∨ c.v ^ 2 = 1 := by
  rw [restoring, one_pow, mul_one, mul_eq_zero, mul_eq_zero, sub_eq_zero]
  rw [or_iff_right (by norm_num : (4 : ℝ) ≠ 0)]
  exact or_congr Iff.rfl eq_comm

def atRest (n : Fin 3 → ℕ) (r : ℝ) : Wave n := (fun _ => r, 0)

variable [∀ a, NeZero (n a)]

def latticeDelta (u : Profile n) (x : Sites n) : ℝ :=
  ∑ a, ((u (after a x) - u x) - (u x - u (before a x)))

/-- Prędkość w równaniu fali bez wymuszenia. -/
def waveSpeed (c : Couplings) (w : Wave n) : Wave n :=
  (w.2, fun x => latticeDelta w.1 x - restoring c (w.1 x))

theorem wave_smooth (c : Couplings) : ContDiff ℝ 1 (waveSpeed (n := n) c) := by
  unfold waveSpeed latticeDelta restoring
  refine ContDiff.prodMk contDiff_snd (contDiff_pi.mpr fun x => ContDiff.sub ?_ ?_)
  · exact ContDiff.sum fun _ _ => by fun_prop
  · fun_prop

def Driven (c : Couplings) (F : ℝ → Profile n) (w : ℝ → Wave n) : Prop :=
  ∀ t, HasDerivAt w (waveSpeed c (w t) + (0,F t)) t

theorem driven_unique {c : Couplings} {F : ℝ → Profile n} {u v : ℝ → Wave n}
    (hu : Driven c F u) (hv : Driven c F v) (h0 : u 0 = v 0) : u = v :=
  forced_unique (wave_smooth c) (F := fun t => (0,F t)) hu hv h0

theorem drive_atRest_iff (c : Couplings) (F : ℝ → Profile n) (r : ℝ) :
    Driven c F (fun _ => atRest n r) ↔ ∀ t x, F t x = restoring c r := by
  constructor
  · intro h t x
    have he := congrArg (fun z : Wave n => z.2 x)
      ((h t).unique (hasDerivAt_const t (atRest n r)))
    simp only [waveSpeed, atRest, latticeDelta, Prod.snd_add, Prod.snd_zero, Pi.add_apply,
      Pi.zero_apply,
      sub_self, Finset.sum_const_zero] at he
    linarith
  · intro h t
    have he : waveSpeed c (atRest n r) + (0,F t) = 0 := by
      apply Prod.ext
      · simp [waveSpeed, atRest]
      · funext x
        simp [waveSpeed, atRest, latticeDelta, h t x]
    rw [he]
    exact hasDerivAt_const _ _

/-- Dokładne kryterium stałości dla dowolnego początkowego promienia r.
Po stronie prawej występuje tylko wymuszenie i parametry modelu. -/
theorem driven_rigid_iff {c : Couplings} {F : ℝ → Profile n} {w : ℝ → Wave n} {r : ℝ}
    (hw : Driven c F w) (h0 : w 0 = atRest n r) :
    (∀ t, w t = atRest n r) ↔ ∀ t x, F t x = restoring c r := by
  rw [← drive_atRest_iff]
  constructor
  · intro h
    rw [← show w = fun _ => atRest n r from funext h]
    exact hw
  · intro hc
    exact fun t => congrFun (driven_unique hw hc h0) t

end SeedCore.V5.SpinU
