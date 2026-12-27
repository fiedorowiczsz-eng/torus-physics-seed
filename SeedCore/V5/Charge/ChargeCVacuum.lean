import SeedCore.V5.Charge.ChargeCPartners
import SeedCore.V5.Unification.UniLocal

/-!
# Brak źródła Maxwella w modelu bez przeciwnych ładunków

To konsekwencja reprezentacyjnej przeszkody dla lokalnych równań
wspólnego modelu. Posługujemy się prawem Gaussa w rozpatrywanym
stanie lub na danym rozwiązaniu. Jego propagacja jest osobnym
wynikiem pełnej dynamiki. Nie zakładamy osiowości żadnego z pól.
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
open SeedCore.L4_DiracWilsonConservation

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {d : Model ι} {s : World n ι} {z : ℝ → World n ι}

/-- Warunek znaków obejmuje dowolną liczbę nieaktywnych smaków i
w szczególności jeden smak o dowolnym ładunku. -/
theorem source_free (hs : ∀ i j, 0 ≤ d.Q i * d.Q j) (h : ∀ x, gaussR d s x = 0) :
    currentR d s.1 = 0 := by
  funext a x
  have he (i : ι) :
      d.Q i * jrNumberCurrent d.c.r (linksAt d s.1 i) (s.1.2.2 i) a x = 0 := by
    by_cases hq : d.Q i = 0
    · rw [hq,zero_mul]
    have hn : s.1.2.2 i = 0 := by
      by_contra hn
      obtain ⟨j,hj,_⟩ := occupied_partner h hq hn
      exact (hs i j).not_gt hj
    rw [hn,jrNumberCurrent,jrCurrent_eval]
    simp [jrBond,jrInner,diracInner,pairInner]
  simp only [currentR,he,Finset.sum_const_zero,mul_zero,Pi.zero_apply]

theorem single_source_free {c : Model Unit} {w : World n Unit} (h : ∀ x, gaussR c w x = 0) :
    currentR c w.1 = 0 :=
  source_free (fun _ _ => mul_self_nonneg (c.Q ())) h

/-- Używamy równań SEED próżniowych pól A,E z zerowym próbnym
spinorem Diraca. Nie narzuca to zera neutralnej materii modelu. -/
theorem free_maxwell (hz : LocalSystem d z) (hj : ∀ t, currentR d (z t).1 = 0) :
    DiracMaxwellDynamics 0 0 0 (fun _ _ => (0,0))
      (fun t => (z t).1.2.1) (fun t => (z t).2.2) := by
  refine ⟨?_,fun t => (hz t).2.2.1,?_⟩
  · intro t x
    have hp (a : Fin 3) : pauli a (0 : SeedPair) = 0 := by
      fin_cases a <;> simp [pauli,linearStep]
    have he : diracWilsonH 0 0 0 (z t).1.2.1 (fun _ => (0,0)) x = (0,0) := by
      apply Prod.ext <;> simp [diracWilsonH, massWilsonOp, weylKin, covDiff, hp]
    rw [he]
    simp only [Prod.fst_zero,Prod.snd_zero,mul_zero]
    exact ⟨hasDerivAt_const t 0,hasDerivAt_const t 0,hasDerivAt_const t 0,hasDerivAt_const t 0⟩
  · intro t a x
    simpa only [hj t, Pi.zero_apply, zero_mul] using (hz t).2.2.2.2.2.2 a x

/-- Żadne drgania pól koloru, Higgsa ani neutralnych fermionów nie
przekazują energii do sektora Maxwella w tej klasie ładunków. -/
theorem no_em_work (hs : ∀ i j, 0 ≤ d.Q i * d.Q j) (hz : LocalSystem d z)
    (hg : ∀ t x, gaussR d (z t) x = 0) (t : ℝ) :
    emEnergy (z t).1.2.1 (z t).2.2 = emEnergy (z 0).1.2.1 (z 0).2.2 := by
  have he := free_maxwell hz fun u => source_free hs (hg u)
  have hr (u : ℝ) : HasDerivAt (fun v => emEnergy (z v).1.2.1 (z v).2.2) 0 u := by
    simpa only [zero_mul,neg_zero] using emEnergy_rate 0 0 0 _ _ _ he u
  exact is_const_of_deriv_eq_zero (fun u => (hr u).differentiableAt)
    (fun u => (hr u).deriv) t 0

/-- Wariant z zerową energią początkową, dopuszczający również płaskie
potencjały A różne od zera. Zapisujemy trzy niezależne składowe strumienia. -/
theorem no_em_excitation (hs : ∀ i j, 0 ≤ d.Q i * d.Q j) (hz : LocalSystem d z)
    (hg : ∀ t x, gaussR d (z t) x = 0)
    (h0 : emEnergy (z 0).1.2.1 (z 0).2.2 = 0) (t : ℝ) (x : Sites n) :
    flux (z t).1.2.1 0 1 x = 0 ∧ flux (z t).1.2.1 0 2 x = 0 ∧
      flux (z t).1.2.1 1 2 x = 0 := by
  have he := (no_em_work hs hz hg t).trans h0
  let A := (z t).1.2.1
  let f (y : Sites n) := flux A 0 1 y ^ 2 + flux A 0 2 y ^ 2 + flux A 1 2 y ^ 2
  have hp (y : Sites n) : 0 ≤ f y := by unfold f; positivity
  have hb : (∑ y, f y) = 0 := by
    have hE : 0 ≤ ∑ a : Fin 3, ∑ y : Sites n, ((z t).2.2 a y)^2 := by positivity
    change (∑ a : Fin 3, ∑ y : Sites n, ((z t).2.2 a y)^2) / 2 + (∑ y, f y) / 2 = 0 at he
    linarith [Finset.sum_nonneg (s := Finset.univ) fun y _ => hp y]
  have hx := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hp y).mp hb x (Finset.mem_univ _)
  unfold f A at hx
  refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (flux (z t).1.2.1 0 1 x),
    sq_nonneg (flux (z t).1.2.1 0 2 x),sq_nonneg (flux (z t).1.2.1 1 2 x)]

end SeedCore.V5.ChargeC
