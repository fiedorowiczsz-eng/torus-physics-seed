import SeedCore.V5.Sector.AxisFCanonical
import SeedCore.V5.YangMills.B1GeneralFlow

/-!
# Inwolucja na pełnej przestrzeni fazowej

Oś może zależeć od węzła. Dla stałej osi i u = pole otrzymujemy
sprzężenie przez σ₃ i działanie σ₃ ⊗ diag(+1,−1). Łącze transformuje
się z osobnym czynnikiem na każdym końcu. Niezmienniczość energii
nie wymaga równań ruchu ani fizyczności łączy.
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

def reverseCouplings (c : Couplings) : Couplings :=
  { c with m := -c.m, r := -c.r, gY := -c.gY }

structure Chiral (c : Couplings) : Prop where
  mass : c.m = 0
  wilson : c.r = 0
  yukawa : c.gY = 0

theorem Chiral.reverse {c : Couplings} (hc : Chiral c) : reverseCouplings c = c := by
  rcases c with ⟨m, r, gY, lam, v, hl⟩
  obtain ⟨hm, hr, hy⟩ := hc
  change m = 0 at hm
  change r = 0 at hr
  change gY = 0 at hy
  simp only [reverseCouplings, hm, hr, hy, neg_zero]

theorem pole_matrix : blochHiggs pole = diag₂ 1 (-1) := by
  have hh := higgs_in_frame pole_unit
  rwa [frame_pole, Matrix.mul_one, Matrix.one_mul] at hh

variable [∀ a, NeZero (n a)] {w : Sites n → SeedPair} {u : SeedPair}
variable {c : Couplings} {W : Links n → ℝ} {q : ℝ} {z : ℝ → Phase n}

/-- Σ w lokalnych ramach Hopfa. Obrót w SU(2) powstaje z i H, a
przemnożenie spinu przez −i usuwa jego fazę centralną. -/
def localSigma (hw : ∀ x, normSq (w x) = 1) (s : Phase n) : Phase n :=
  ((nonAbelianGaugeTransform (rotation w) s.1.1,
    (fun x => adj ((rotation_group hw).unitary x) (s.1.2.1 x)),
    B1Restrict.Gauge.spin (rotation w) (twistSpin (-Complex.I) s.1.2.2)),
    (fun a x => adj ((rotation_group hw).unitary x) (s.2.1 a x)),
    (fun x => adj ((rotation_group hw).unitary x) (s.2.2 x)))

theorem localSigma_link (hw : ∀ x, normSq (w x) = 1) (s : Phase n) (a : Fin 3)
    (x : Sites n) : (localSigma hw s).1.1 a x =
      blochHiggs (w x) * s.1.1 a x * blochHiggs (w (after a x)) :=
  rotation_pair _ _ _

theorem localSigma_electric (hw : ∀ x, normSq (w x) = 1) (s : Phase n) (a : Fin 3)
    (x : Sites n) : ((localSigma hw s).2.1 a x).val =
      blochHiggs (w x) * (s.2.1 a x).val * blochHiggs (w x) :=
  rotation_pair _ _ _

theorem localSigma_higgs (hw : ∀ x, normSq (w x) = 1) (s : Phase n) (x : Sites n) :
    ((localSigma hw s).1.2.1 x).val =
      blochHiggs (w x) * (s.1.2.1 x).val * blochHiggs (w x) :=
  rotation_pair _ _ _

theorem localSigma_momentum (hw : ∀ x, normSq (w x) = 1) (s : Phase n) (x : Sites n) :
    ((localSigma hw s).2.2 x).val =
      blochHiggs (w x) * (s.2.2 x).val * blochHiggs (w x) :=
  rotation_pair _ _ _

theorem localSigma_spin (hw : ∀ x, normSq (w x) = 1) (s : Phase n) (x : Sites n) :
    (localSigma hw s).1.2.2 x = reflectSpin (w x) (s.1.2.2 x) := spin_rotation w _ x

theorem localSigma_physical (hw : ∀ x, normSq (w x) = 1) {s : Phase n} (hs : Physical s) :
    Physical (localSigma hw s) := B1Restrict.Gauge.preserves_group (rotation_group hw) hs

theorem mirror_twice {p d : SeedPair} (hp : normSq p = 1) (hd : normSq d = 1) (K : Mat2) :
    blochHiggs p * (blochHiggs p * K * blochHiggs d) * blochHiggs d = K := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, axis_square hp, Matrix.one_mul,
    Matrix.mul_assoc, axis_square hd, Matrix.mul_one]

theorem localSigma_involutive (hw : ∀ x, normSq (w x) = 1) :
    Function.Involutive (localSigma hw) := by
  intro s
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · funext a x
    rw [localSigma_link, localSigma_link, mirror_twice (hw x) (hw _)]
  · funext x
    apply Subtype.ext
    rw [localSigma_higgs, localSigma_higgs, mirror_twice (hw x) (hw x)]
  · funext x
    rw [localSigma_spin, localSigma_spin, reflectSpin_sq (hw x)]
  · funext a x
    apply Subtype.ext
    rw [localSigma_electric, localSigma_electric, mirror_twice (hw x) (hw x)]
  · funext x
    apply Subtype.ext
    rw [localSigma_momentum, localSigma_momentum, mirror_twice (hw x) (hw x)]

theorem localSigma_total (hw : ∀ x, normSq (w x) = 1) (hW : B1Restrict.Gauge.invariant W)
    (c : Couplings) (s : Phase n) :
    total (reverseCouplings c) W (localSigma hw s) = total c W s :=
  energy_reflection hW hw c.lam c.v c.m c.r c.gY s.1.1 (unpack s.2.1)
    (asMatrices s.1.2.1) (asMatrices s.2.2) s.1.2.2

theorem localSigma_motion (hw : ∀ x, normSq (w x) = 1) (hW : B1Restrict.Gauge.invariant W)
    (h : motion c W q z) : motion (reverseCouplings c) W q (fun t => localSigma hw (z t)) :=
  canonical_reflection hW hw h

theorem localSigma_propagates (hw : ∀ x, normSq (w x) = 1)
    (hW : C11 W) (hg : B1Restrict.Gauge.invariant W) (hq : q ≠ 0) (hc : Chiral c)
    (h : motion c W q z) {t₀ : ℝ} (h₀ : localSigma hw (z t₀) = z t₀) (t : ℝ) :
    localSigma hw (z t) = z t := by
  have hs := localSigma_motion hw hg h
  rw [hc.reverse] at hs
  have he : (fun t => localSigma hw (z t)) = z :=
    (B1General.global hW hq c t₀ (z t₀) (h.group t₀)).unique ⟨h₀, hs⟩ ⟨rfl, h⟩
  exact congrFun he t

/-- Dla osi stałej korzystamy z nazwy Σ i jawnego zbioru punktów stałych. -/
def sigma (hu : normSq u = 1) : Phase n → Phase n :=
  localSigma (w := fun _ => u) (fun _ => hu)

def Fix (hu : normSq u = 1) (s : Phase n) : Prop := sigma hu s = s

theorem sigma_involutive (hu : normSq u = 1) : Function.Involutive (sigma (n := n) hu) :=
  localSigma_involutive (w := fun _ => u) (fun _ => hu)

theorem sigma_total (hu : normSq u = 1) (hg : B1Restrict.Gauge.invariant W)
    (hc : Chiral c) (s : Phase n) : total c W (sigma hu s) = total c W s := by
  have hh := localSigma_total (w := fun _ => u) (fun _ => hu) hg c s
  rw [hc.reverse] at hh
  exact hh

theorem sigma_motion (hu : normSq u = 1) (hg : B1Restrict.Gauge.invariant W)
    (hc : Chiral c) (h : motion c W q z) : motion c W q (fun t => sigma hu (z t)) := by
  have hh := localSigma_motion (w := fun _ => u) (fun _ => hu) hg h
  rw [hc.reverse] at hh
  exact hh

theorem sigma_motion_iff (hu : normSq u = 1) (hg : B1Restrict.Gauge.invariant W)
    (hc : Chiral c) : motion c W q (fun t => sigma hu (z t)) ↔ motion c W q z := by
  refine ⟨fun h => ?_, sigma_motion hu hg hc⟩
  simpa only [show ∀ s : Phase n, sigma hu (sigma hu s) = s from sigma_involutive hu] using sigma_motion hu hg hc h

theorem Fix.propagates {hu : normSq u = 1} (hW : C11 W) (hg : B1Restrict.Gauge.invariant W)
    (hq : q ≠ 0) (hc : Chiral c) (h : motion c W q z) {t₀ : ℝ} (h₀ : Fix hu (z t₀))
    (t : ℝ) : Fix hu (z t) :=
  localSigma_propagates (w := fun _ => u) (fun _ => hu) hW hg hq hc h h₀ t

end SeedCore.V5.AxisF
