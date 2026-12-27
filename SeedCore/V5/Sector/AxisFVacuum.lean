import SeedCore.V5.Sector.AxisFGeometry
import SeedCore.V5.Sector.AxisFParity
import SeedCore.V5.Sector.AxisFParallel

/-!
# Stałość Higgsa z danych w jednej chwili

Wyłączamy tylko dane początkowe pary skalarnej i rozwiązujemy ten sam
pełny problem Cauchy'ego. Parzystość utrzymuje parę w zerze, a Σ wymusza
transport osi. Nakładamy pole równoległe o zerowej sile potencjału.
Otrzymujemy pełne rozwiązanie dla pierwotnych danych. Jednoznaczność
obejmuje także konkurentów niewspółliniowych.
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

variable {w : Sites n → SeedPair} {u : SeedPair} {hu : normSq u = 1}
variable {c : Couplings} {W : Links n → ℝ} {q : ℝ} {z : ℝ → Phase n}

def withHiggs (Φ : Scalar n) (s : Phase n) : Phase n :=
  ((s.1.1, Φ, s.1.2.2), s.2.1, 0)

def vacuum (w : Sites n → SeedPair) : Scalar n := fun x => fromSeed (w x)

structure AtVacuum (w : Sites n → SeedPair) (s : Phase n) : Prop where
  higgs : s.1.2.1 = vacuum w
  momentum : s.2.2 = 0

theorem AtVacuum.restore {s : Phase n} (h : AtVacuum w s) :
    withHiggs (vacuum w) (withHiggs 0 s) = s :=
  Prod.ext (Prod.ext rfl (Prod.ext h.higgs.symm rfl)) (Prod.ext rfl h.momentum.symm)

variable [∀ a, NeZero (n a)]

theorem LocalData.remove {s : Phase n} (h : LocalData w s) :
    LocalData w (withHiggs 0 s) := by
  refine ⟨h.link, h.electric, ?_, ?_, h.spin⟩ <;> intro x <;>
    simp [withHiggs, axis, colourPair]

theorem local_propagation (hw : ∀ x, normSq (w x) = 1) (hW : C11 W)
    (hg : B1Restrict.Gauge.invariant W) (hq : q ≠ 0) (hc : Chiral c)
    (h : motion c W q z) {t₀ : ℝ} (h₀ : LocalData w (z t₀)) (t : ℝ) :
    LocalData w (z t) :=
  (localSigma_fixed_iff hw _).mp (localSigma_propagates hw hW hg hq hc h
    ((localSigma_fixed_iff hw _).mpr h₀) t)

theorem restore_motion (hw : ∀ x, normSq (w x) = 1)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v ^ 2 = 1)
    (h : motion c W q z) (hp : ∀ t, LocalData w (z t))
    (hz : ∀ t, (z t).1.2.1 = 0 ∧ (z t).2.2 = 0) :
    motion c W q (fun t => withHiggs (vacuum w) (z t)) := by
  have hf : (fun t => asMatrices (z t).1.2.1) = fun _ => 0 := by
    funext t
    rw [(hz t).1]
    rfl
  have hπ : (fun t => asMatrices (z t).2.2) = fun _ => 0 := by
    funext t
    rw [(hz t).2]
    rfl
  have hU (t) : Parallel w (z t).1.1 := (hp t).parallel (h.group t)
  unfold motion at h ⊢
  rw [hy, hf, hπ] at h
  rw [hy]
  exact install_parallel hw hv hU h

theorem frozen_local (hw : ∀ x, normSq (w x) = 1) (hW : C11 W)
    (hg : B1Restrict.Gauge.invariant W) (hq : q ≠ 0) (hc : Chiral c)
    (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (h : motion c W q z) {t₀ : ℝ}
    (h₀ : LocalData w (z t₀)) (hV : AtVacuum w (z t₀)) (t : ℝ) :
    AtVacuum w (z t) := by
  obtain ⟨y, ⟨hi, hm⟩, _⟩ :=
    B1General.global hW hq c t₀ (withHiggs 0 (z t₀)) (h.group t₀)
  have hz := zero_higgs hW hq hc.yukawa hm (t₀ := t₀)
    (by rw [hi]; rfl) (by rw [hi]; rfl)
  have hp := local_propagation hw hW hg hq hc hm (t₀ := t₀) (by rw [hi]; exact h₀.remove)
  have hr := restore_motion hw hc.yukawa hv hm hp hz
  have he : z = fun s => withHiggs (vacuum w) (y s) :=
    (B1General.global hW hq c t₀ (z t₀) (h.group t₀)).unique ⟨rfl, h⟩
      ⟨by rw [hi, hV.restore], hr⟩
  rw [he]
  exact ⟨rfl, rfl⟩

/-- Sformułowanie bez pomocniczego pola ram. -/
theorem Fix.frozen (hW : C11 W) (hg : B1Restrict.Gauge.invariant W)
    (hq : q ≠ 0) (hc : Chiral c) (hv : c.lam = 0 ∨ c.v ^ 2 = 1)
    (h : motion c W q z) {t₀ : ℝ} (h₀ : Fix hu (z t₀))
    (hΦ : (z t₀).1.2.1 = fun _ => fromSeed u) (hπ : (z t₀).2.2 = 0) (t : ℝ) :
    (z t).1.2.1 = (fun _ => fromSeed u) ∧ (z t).2.2 = 0 := by
  have hV := frozen_local (w := fun _ => u) (fun _ => hu) hW hg hq hc hv h
    h₀.data ⟨hΦ, hπ⟩ t
  exact ⟨hV.higgs, hV.momentum⟩

/-- Te same warunki wystarczają na każdej kracie i dla dowolnej
amplitudy pól. Łącznie z wyrównaniem gęstości i bilansem źródła. -/
structure Sector (hu : normSq u = 1) (c : Couplings) (s : Phase n) : Prop where
  fixed : Fix hu s
  higgs : s.1.2.1 = fun _ => fromSeed u
  momentum : s.2.2 = 0
  links : ∀ a x, s.1.1 a x * blochHiggs u * (s.1.1 a x)ᴴ = blochHiggs u
  electric : unpack s.2.1 = axisLinks u (axisField u (unpack s.2.1))
  spin : ∃ P D, s.1.2.2 = join u P D ∧ Separated P D
  current : currentAligned u c.r s.1.1 s.1.2.2
  density : densityAligned u s.1.2.2
  balanced : scalarBalanced u c.lam c.v c.gY s.1.2.2

theorem sector_of_initial (hW : C11 W) (hg : B1Restrict.Gauge.invariant W)
    (hq : q ≠ 0) (hc : Chiral c) (hv : c.lam = 0 ∨ c.v ^ 2 = 1)
    (h : motion c W q z) {t₀ : ℝ} (h₀ : Fix hu (z t₀))
    (hΦ : (z t₀).1.2.1 = fun _ => fromSeed u) (hπ : (z t₀).2.2 = 0) (t : ℝ) :
    Sector hu c (z t) := by
  have hf := h₀.propagates hW hg hq hc h t
  obtain ⟨h₁, h₂⟩ := h₀.frozen hW hg hq hc hv h hΦ hπ t
  refine ⟨hf, h₁, h₂, hf.stabilizes (h.group t), hf.electric, hf.spin, ?_, hf.density, ?_⟩
  · rw [hc.wilson]
    exact hf.current
  · rw [hc.yukawa]
    exact (scalarBalanced_zero hu _ _ _).mpr hv

end SeedCore.V5.AxisF
