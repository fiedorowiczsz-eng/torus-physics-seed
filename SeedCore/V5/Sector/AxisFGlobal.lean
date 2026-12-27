import SeedCore.V5.Sector.AxisFVacuum

/-!
# Pełny problem Cauchy'ego z danymi w Fix

Dla Wilsona i capEnergy zachowujemy prawa pełnego ruchu, dowolne
cechowania i jednoznaczność wśród wszystkich trajektorii. Dane na osi
współpracują bezpośrednio z axisState z 36A. Dopuszczamy q obu znaków.
-/

set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open SeedCore.V5 SeedCore.V5.B1YM SeedCore.V5.B1Restrict
open SeedCore.V5.B1Bridge (unpack scalar_alg unpack_alg axisState axisPath axis_physical)
open SeedCore.V5.B1General (motion total)
open SeedCore.V5.B1Restrict.Regular (C11)
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

variable [∀ a, NeZero (n a)] {u : SeedPair} {hu : normSq u = 1}
variable {c : Couplings} {W : Links n → ℝ} {q : ℝ} {s : Phase n}

/-- Równość dwóch pełnych przepływów przy danych związanych przez Σ.
Nie postulujemy, że którakolwiek z trajektorii jest osiowa. -/
theorem commutes (hu : normSq u = 1) (hW : C11 W) (hg : B1Restrict.Gauge.invariant W)
    (hq : q ≠ 0) (hc : Chiral c) {y z : ℝ → Phase n} {t₀ : ℝ}
    (hy : motion c W q y) (hz : motion c W q z) (hi : y t₀ = sigma hu (z t₀)) :
    y = fun t => sigma hu (z t) :=
  (B1General.global hW hq c t₀ (y t₀) (hy.group t₀)).unique
    ⟨rfl, hy⟩ ⟨hi.symm, sigma_motion hu hg hc hz⟩

theorem axisState_fixed_iff (hu : normSq u = 1) (q : ℝ) (P D : DiracField n)
    (A E : LinkArray n) :
    Fix hu (axisState u q (join u P D) A E) ↔ Separated P D := by
  rw [fix_iff, ← reflectSpin_join_iff hu]
  refine ⟨fun h => h.spin, fun h => ⟨?_, ?_, ?_, ?_, h⟩⟩
  · intro a x
    exact commutes_of_stabilizes (embed_stabilizes hu q A a x).1
      (embed_stabilizes hu q A a x).2
  · intro a x
    change axisSite u (E a) x = (axis u (axisSite u (E a) x) : ℂ) • blochHiggs u
    rw [axis, colourPair_symm, pair_axisSite, axis_self hu, mul_one]
    rfl
  · intro x
    change blochHiggs u = (axis u (blochHiggs u) : ℂ) • blochHiggs u
    rw [axis_self hu, Complex.ofReal_one, one_smul]
  · intro x
    simp [B1Bridge.axisState, axis, colourPair]

theorem Separated.initial_gauss {P D : DiracField n} (hs : Separated P D)
    (hu : normSq u = 1) (hq : q ≠ 0) (A E : LinkArray n) :
    (∀ x, B1Bridge.G q (axisState u q (join u P D) A E) x = 0) ↔
      ∀ x, divergence E x = q * (diracDensity (D x) - diracDensity (P x)) := by
  rw [B1Bridge.G_iff _ (axis_physical hu _ _ _ _)]
  have he : axisSite (n := n) u 0 = 0 := by funext x; simp [axisSite]
  have hh := gauss_components hu hq 0 P D A E
  rw [he, and_iff_left (fun x => hs.orthogonal x x)] at hh
  simpa only [Pi.zero_apply, sub_zero] using! hh

/-- Wszystkie własności wyprowadzane poniżej są wnioskami. Jedynymi
warunkami na trajektorię konkurencyjną pozostają ruch i wartość początkowa. -/
structure FullSector (hu : normSq u = 1) (c : Couplings) (W : Links n → ℝ)
    (q : ℝ) (s : Phase n) (z : ℝ → Phase n) : Prop where
  start : z 0 = s
  solves : motion c W q z
  unique : ∀ y : ℝ → Phase n, y 0 = s → motion c W q y → y = z
  sector : ∀ t, Sector hu c (z t)
  energy : ∀ t, total c W (z t) = total c W s
  number : ∀ t, B1YM.number (z t).1.2.2 = B1YM.number s.1.2.2
  gauss : ∀ t x, B1Bridge.G q (z t) x = B1Bridge.G q s x
  covariant : ∀ g : B1YM.Gauge n, motion c W q (fun t => gauge g (z t))

theorem global_sector (hW : C11 W) (hg : B1Restrict.Gauge.invariant W)
    (hq : q ≠ 0) (hc : Chiral c) (hv : c.lam = 0 ∨ c.v ^ 2 = 1)
    (hs : Physical s) (h₀ : Fix hu s)
    (hΦ : s.1.2.1 = fun _ => fromSeed u) (hπ : s.2.2 = 0) :
    ∃ z, FullSector hu c W q s z := by
  have hig : B1Change.Invariant W := fun g => hg g.val g.unitary
  obtain ⟨z, hi, hm, hy, he, hn, hG, hcov⟩ := B1General.full_dynamics hW hig hq c 0 s hs
  refine ⟨z, hi, hm, hy, ?_, he, hn, hG, hcov⟩
  exact sector_of_initial hW hg hq hc hv hm (t₀ := 0)
    (by rwa [hi]) (by rwa [hi]) (by rwa [hi])

theorem wilson_sector (hq : q ≠ 0) (hc : Chiral c) (hv : c.lam = 0 ∨ c.v ^ 2 = 1)
    (hs : Physical s) (h₀ : Fix hu s)
    (hΦ : s.1.2.1 = fun _ => fromSeed u) (hπ : s.2.2 = 0) :
    ∃ z, FullSector hu c (wilsonEnergy q) q s z :=
  global_sector (B1General.regular_wilson q) (B1Restrict.Gauge.wilson_invariant q)
    hq hc hv hs h₀ hΦ hπ

theorem cap_sector (hq : q ≠ 0) (hc : Chiral c) (hv : c.lam = 0 ∨ c.v ^ 2 = 1)
    (hs : Physical s) (h₀ : Fix hu s)
    (hΦ : s.1.2.1 = fun _ => fromSeed u) (hπ : s.2.2 = 0) :
    ∃ z, FullSector hu c (capEnergy q) q s z :=
  global_sector (B1General.regular_cap q) (B1Restrict.Gauge.cap_invariant q)
    hq hc hv hs h₀ hΦ hπ

/-- Dane wprost z dwóch pól Diraca. Żadnego ograniczenia na flux A. -/
theorem axis_initial (hu : normSq u = 1) (hW : C11 W) (hg : B1Restrict.Gauge.invariant W)
    (hq : q ≠ 0) (hc : Chiral c) (hv : c.lam = 0 ∨ c.v ^ 2 = 1)
    {P D : DiracField n} (h : Separated P D) (A E : LinkArray n) :
    ∃ z, FullSector hu c W q (axisState u q (join u P D) A E) z :=
  global_sector hW hg hq hc hv (axis_physical hu _ _ _ _)
    ((axisState_fixed_iff hu _ _ _ _ _).mpr h) rfl rfl

theorem FullSector.zero_gauss {z : ℝ → Phase n} (h : FullSector hu c W q s z)
    (hg : ∀ x, B1Bridge.G q s x = 0) (t : ℝ) (x : Sites n) :
    B1Bridge.G q (z t) x = 0 := (h.gauss t x).trans (hg x)

end SeedCore.V5.AxisF
