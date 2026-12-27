import SeedCore.V5.Sector.AxisFGeometry
import SeedCore.V5.Sector.AxisFProbe

/-!
# Dokładny zakres symetrii

Jeżeli którykolwiek z trzech parametrów jest niezerowy, na jednej
z dwóch konfiguracji centralnych prędkość dubletu różni się od prędkości
obrazu. Neutralne dane początkowe z G = 0 opuszczają Fix po obu stronach
zera. Wniosek dotyczy tej konkretnej inwolucji, nie wszystkich możliwych
symetrii modelu.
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

open Filter Topology
variable {u : SeedPair} {c : Couplings} {W : Links n → ℝ} {q ε : ℝ}

def probe (n : Fin 3 → ℕ) (u : SeedPair) (ε : ℝ) : Phase n :=
  ((centralLinks n ε, fun _ => fromSeed u, fun _ => testSpin u), 0, 0)

theorem probe_physical (hε : ε = 1 ∨ ε = -1) (u : SeedPair) :
    Physical (probe n u ε) := central_group hε

variable [∀ a, NeZero (n a)]

theorem probe_fixed (hu : normSq u = 1) (ε : ℝ) : Fix hu (probe n u ε) := by
  apply (fix_iff hu _).mpr
  refine ⟨?_, ?_, ?_, ?_, fun _ => testSpin_fixed hu⟩
  · intro a x
    simp [probe, centralLinks]
  · intro a x
    simp [probe, axis, colourPair]
  · intro x
    change blochHiggs u = (axis u (blochHiggs u) : ℂ) • blochHiggs u
    rw [axis_self hu, Complex.ofReal_one, one_smul]
  · intro x
    simp [probe, axis, colourPair]

theorem testSpin_neutral (hu : normSq u = 1) {K : Mat2} (hK : IsSu2Alg K) :
    colourDensity K (testSpin u) = 0 := by
  rw [testSpin, colour_mixed hu hK]
  simp [diracDensity, diracInner, pairInner, add_comm]

theorem probe_gauss (hu : normSq u = 1) (hε : ε = 1 ∨ ε = -1)
    (q : ℝ) (x : Sites n) : B1Bridge.G q (probe n u ε) x = 0 := by
  refine (B1Bridge.G_iff (q := q) (probe n u ε) (probe_physical hε u)).mpr ?_ x
  intro y K hK
  simp [probe, colourDivergence, unpack, asMatrices, colourPair, testSpin_neutral hu hK]

theorem probe_density (hu : normSq u = 1) :
    jrDensity (testSpin u) = 2 := by
  rw [testSpin, jrDensity_mix hu]
  norm_num [diracDensity, pole, normSq]

theorem sigma_dual (hu : normSq u = 1) (hg : B1Restrict.Gauge.invariant W)
    (c : Couplings) (s : Phase n) :
    total c W (sigma hu s) = total (reverseCouplings c) W s := by
  have hh : total (reverseCouplings c) W (sigma hu (sigma hu s)) =
      total c W (sigma hu s) :=
    localSigma_total (w := fun _ => u) (fun _ => hu) hg c (sigma hu s)
  rw [sigma_involutive hu s] at hh
  exact hh.symm

/-- Niezmienniczość na całej fizycznej przestrzeni fazowej wymusza
równość pochodnych we wszystkich zespolonych kierunkach fermionowych. -/
theorem sigma_energy_iff (hu : normSq u = 1) (hg : B1Restrict.Gauge.invariant W) :
    (∀ s : Phase n, Physical s → total c W (sigma hu s) = total c W s) ↔ Chiral c := by
  refine ⟨fun h => ?_, fun hc s _ => sigma_total hu hg hc s⟩
  by_contra hc
  obtain ⟨e, he, hb⟩ := bad_center hc
  let U := centralLinks n e
  let Φ : Sites n → Mat2 := constantHiggs u
  let Y : DoubletField n := fun _ => testSpin u
  have hΦ : AlgSites Φ := fun _ => axis_alg u
  have hf : B1General.H (reverseCouplings c) W U 0 Φ 0 = B1General.H c W U 0 Φ 0 := by
    funext X
    let s : Phase n := ((U, fun _ => fromSeed u, X), 0, 0)
    exact (sigma_dual hu hg c s).symm.trans (h s (central_group he))
  let v := (-Complex.I) • jrDiracH c.m c.r c.gY U Φ Y
  have hv : spinHamilton (B1General.H c W U 0 Φ 0) Y v :=
    (full_spin_iff W c.lam c.v c.m c.r c.gY U 0 Φ 0 hΦ Y v).mpr rfl
  rw [← hf] at hv
  have ha := (full_spin_iff W (reverseCouplings c).lam (reverseCouplings c).v
    (reverseCouplings c).m (reverseCouplings c).r (reverseCouplings c).gY U 0 Φ 0 hΦ Y v).mp hv
  exact probe_distinguishes (n := n) hu hb
    ((smul_right_injective (DoubletField n) (neg_ne_zero.mpr Complex.I_ne_zero)) ha.symm)

theorem motion_spin_rate {z : ℝ → Phase n} (h : motion c W q z) (t : ℝ) :
    HasDerivAt (fun s => (z s).1.2.2)
      ((-Complex.I) • jrDiracH c.m c.r c.gY (z t).1.1 (asMatrices (z t).1.2.1)
        (z t).1.2.2) t := by
  obtain ⟨v, hd, he⟩ := h.spin t
  rw [(B1General.spin_iff W c (z t) v).mp he] at hd
  exact hd

omit [∀ a, NeZero (n a)] in
/-- Jeżeli prędkości spinowe są różne, t = 0 jest izolowanym zerem
różnicy pól. Używamy granicy ilorazu różnicowego w normie całego dubletu. -/
theorem isolated_spin {Y Z : ℝ → DoubletField n} {v w : DoubletField n}
    (hy : HasDerivAt Y v 0) (hz : HasDerivAt Z w 0) (he : Y 0 = Z 0) (hn : v ≠ w) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), Y t ≠ Z t := by
  filter_upwards [(hy.sub hz).tendsto_slope.eventually_ne (sub_ne_zero.mpr hn)] with t ht h
  apply ht
  simp [slope, h, he]

theorem probe_departure (hu : normSq u = 1) (hg : B1Restrict.Gauge.invariant W)
    (hb : mixing c ε ≠ 0) {z : ℝ → Phase n} (hi : z 0 = probe n u ε)
    (h : motion c W q z) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), (sigma hu (z t)).1.2.2 ≠ (z t).1.2.2 := by
  have hm : motion (reverseCouplings c) W q (fun t => sigma hu (z t)) :=
    localSigma_motion (w := fun _ => u) (fun _ => hu) hg h
  have h₀ : sigma hu (z 0) = z 0 := by rw [hi]; exact probe_fixed hu ε
  refine isolated_spin (motion_spin_rate hm 0) (motion_spin_rate h 0)
    (congrArg (fun s : Phase n => s.1.2.2) h₀) ?_
  rw [h₀, hi]
  exact fun he => probe_distinguishes (n := n) hu hb
    (smul_right_injective (DoubletField n) (neg_ne_zero.mpr Complex.I_ne_zero) he)

theorem escape (hu : normSq u = 1) (hW : C11 W) (hg : B1Restrict.Gauge.invariant W)
    (hq : q ≠ 0) (hc : ¬Chiral c) :
    ∃ (e : ℝ) (z : ℝ → Phase n), (e = 1 ∨ e = -1) ∧ z 0 = probe n u e ∧
      motion c W q z ∧ Fix hu (z 0) ∧ (∀ t x, B1Bridge.G q (z t) x = 0) ∧
      (∀ x, jrDensity ((z 0).1.2.2 x) = 2) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬Fix hu (z t)) := by
  obtain ⟨e, he, hb⟩ := bad_center hc
  have hg' : B1Change.Invariant W := fun g => hg g.val g.unitary
  obtain ⟨z, hi, hm, _, _, _, hG, _⟩ :=
    B1General.full_dynamics hW hg' hq c 0 _ (probe_physical he u)
  refine ⟨e, z, he, hi, hm, by rw [hi]; exact probe_fixed hu e, ?_, ?_, ?_⟩
  · intro t x
    rw [hG, probe_gauss hu he]
  · intro x
    rw [hi]
    exact probe_density hu
  · filter_upwards [probe_departure hu hg hb hi hm] with t ht h
    exact ht (congrArg (fun s : Phase n => s.1.2.2) h)

theorem propagation_iff (hu : normSq u = 1) (hW : C11 W) (hg : B1Restrict.Gauge.invariant W)
    (hq : q ≠ 0) :
    (∀ z : ℝ → Phase n, motion c W q z → Fix hu (z 0) → ∀ t, Fix hu (z t)) ↔ Chiral c := by
  refine ⟨fun h => ?_, fun hc _ hm hi => hi.propagates hW hg hq hc hm⟩
  by_contra hc
  obtain ⟨_, z, _, _, hm, hi, _, _, hd⟩ := escape hu hW hg hq hc
  obtain ⟨t, ht⟩ := hd.exists
  exact ht (h z hm hi t)

/-- Dla odwracalnej Σ wystarcza jeden kierunek kowariancji. -/
theorem sigma_covariance_iff (hu : normSq u = 1) (hW : C11 W)
    (hg : B1Restrict.Gauge.invariant W) (hq : q ≠ 0) :
    (∀ z : ℝ → Phase n, motion c W q z → motion c W q (fun t => sigma hu (z t))) ↔
      Chiral c := by
  refine ⟨fun h => ?_, fun hc _ hm => sigma_motion hu hg hc hm⟩
  apply (propagation_iff hu hW hg hq).mp
  intro z hm hi t
  have he : (fun t => sigma hu (z t)) = z :=
    (B1General.global hW hq c 0 (z 0) (hm.group 0)).unique
      ⟨hi,h z hm⟩ ⟨rfl,hm⟩
  exact congrFun he t

/-- Trzy równoważne testy symetrii przy ustalonym działaniu fizycznym. -/
theorem symmetry_criteria (hu : normSq u = 1) (hW : C11 W)
    (hg : B1Restrict.Gauge.invariant W) (hq : q ≠ 0) (c : Couplings) :
    ((∀ s : Phase n, Physical s → total c W (sigma hu s) = total c W s) ↔ Chiral c) ∧
    ((∀ z, motion c W q z → motion c W q (fun t => sigma hu (z t))) ↔ Chiral c) ∧
    ((∀ z, motion c W q z → Fix hu (z 0) → ∀ t, Fix hu (z t)) ↔ Chiral c) :=
  ⟨sigma_energy_iff hu hg, sigma_covariance_iff hu hW hg hq, propagation_iff hu hW hg hq⟩


end SeedCore.V5.AxisF
