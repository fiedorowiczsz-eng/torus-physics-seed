import SeedCore.V5.LiePotential.LieAUniform
import SeedCore.V5.LiePotential.LieAGlobal
import SeedCore.V5.YangMills.B1YMMomentumMap

/-!
# Twierdzenie Noether dla wspólnego obrotu

Na liniowej przestrzeni fazowej całkowity moment koloru zawiera pary
(A,−E) i (Φ,Π) oraz obserwablę dubletu. Generator K jest jeden dla
całego torusa. W szczególności nie wnioskujemy stąd o zachowaniu trzech
niezależnych lokalnych więzów na trajektoriach poza osią.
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

variable {n : Fin 3 → ℕ}

def totalColour (K : Color) (s : Space n) : ℝ :=
  metric s.2 (gaugeMomentumRate (fun _ => K) s.1.1) -
    ∑ x, (jrInner (s.1.2 x) (isoActSpinor K.val (s.1.2 x))).re

def colourGenerator (K : Color) (s : Space n) : Space n :=
  ((gaugeMomentumRate (fun _ => K) s.1.1, Complex.I • spinAction (fun _ => K) s.1.2),
    gaugeMomentumRate (fun _ => K) s.2)

def rotationPath (K : Color) (s : Space n) (t : ℝ) : Space n :=
  rotate (adjoint_unitary (transport_su2 t K)) s

theorem rotation_start (K : Color) (s : Space n) : rotationPath K s 0 = s := by
  have hw (p : Mom n) : rotateMom (adjoint_unitary (transport_su2 0 K)) p = p := by
    have h (D : Color) : adj (adjoint_unitary (transport_su2 0 K)) D = D := by
      apply Subtype.ext
      change transport 0 K * D.val * (transport 0 K)ᴴ = _
      rw [transport_zero,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
    simp only [rotateMom_apply,h]
  rw [rotationPath,rotate_apply,hw,hw]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change rotateSpin (transport 0 K) s.1.2 = s.1.2
  funext x
  rw [rotateSpin_apply,transport_zero,actSpinor_one]

theorem rotation_rate (K : Color) (s : Space n) :
    HasDerivAt (rotationPath K s) (colourGenerator K s) 0 := by
  let G := fun t => transport t K
  have hU (t : ℝ) := adjoint_unitary (transport_su2 t K)
  have hd : HasDerivAt G (Complex.I • K.val) 0 := by
    simpa only [transport_zero, Matrix.mul_one] using transport_rate K 0
  have hm (p : Mom n) :
      HasDerivAt (fun t => rotateMom (hU t) p) (gaugeMomentumRate (fun _ => K) p) 0 :=
    (derivative_prod_iff _ _ _).mpr
      ⟨hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
        adj_rate hU (transport_zero K) hd (p.1 a x),
       hasDerivAt_pi.mpr fun x => adj_rate hU (transport_zero K) hd (p.2 x)⟩
  have hs : HasDerivAt (fun t => rotateSpin (G t) s.1.2)
      (Complex.I • spinAction (fun _ => K) s.1.2) 0 :=
    hasDerivAt_pi.mpr fun x => orbit_spin_rate hd (s.1.2 x)
  exact ((hm s.1.1).prodMk hs).prodMk (hm s.2)

theorem rotation_momentum (K : Color) {z : ℝ → Space n} {Y : Space n} {t : ℝ}
    (hd : HasDerivAt z Y t) :
    HasDerivAt (fun a => totalColour K (z a)) (symp (colourGenerator K (z t)) Y) t := by
  obtain ⟨hw,hp⟩ := (derivative_prod_iff _ _ _).mp hd
  obtain ⟨hQ,hψ⟩ := (derivative_prod_iff _ _ _).mp hw
  obtain ⟨ha,hφ⟩ := (derivative_prod_iff _ _ _).mp hQ
  let L : Scalar n := fun _ => K
  have hx : HasDerivAt (fun a => gaugeMomentumRate L (z a).1.1)
      (gaugeMomentumRate L Y.1.1) t := by
    refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
    · exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
        bracket_right_rate (hasDerivAt_pi.mp (hasDerivAt_pi.mp ha a) x) K
    · exact hasDerivAt_pi.mpr fun x => bracket_right_rate (hasDerivAt_pi.mp hφ x) K
  refine ((paired_path_rate metric hp hx).sub (field_observable_rate hψ L)).congr_deriv ?_
  change metric Y.2 (gaugeMomentumRate L (z t).1.1) +
    metric (z t).2 (gaugeMomentumRate L Y.1.1) -
    spinArea Y.1.2 (Complex.I • spinAction L (z t).1.2) =
    metric (gaugeMomentumRate L (z t).1.1) Y.2 -
    metric (gaugeMomentumRate L (z t).2) Y.1.1 +
    spinArea (Complex.I • spinAction L (z t).1.2) Y.1.2
  rw [metric_comm Y.2, gauge_metric_skew (z t).2, metric_comm Y.1.1, spinArea_skew Y.1.2]
  ring

variable [∀ a, NeZero (n a)] {c : Couplings} {q : ℝ}

theorem rotation_work (c : Couplings) (q : ℝ) (K : Color) (s : Space n) :
    symp (colourGenerator K s) (vector c q s) = 0 := by
  have h := energy_rate c q (rotation_rate K s)
  rw [rotation_start] at h
  have he (t : ℝ) : energy c q (rotationPath K s t) = energy c q s :=
    energy_rotate _ c q s
  simp only [he] at h
  rw [symp_skew,h.unique (hasDerivAt_const _ _),neg_zero]

theorem Dynamics.totalColour_eq {z : ℝ → Space n} (hd : Dynamics c q z)
    (K : Color) (s t : ℝ) : totalColour K (z s) = totalColour K (z t) :=
  fixed_on_line (f := fun a => totalColour K (z a))
    (fun a => (rotation_momentum K (hd a)).congr_deriv (rotation_work c q K _)) s t

end SeedCore.V5.LieA
