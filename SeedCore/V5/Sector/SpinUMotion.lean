import SeedCore.V5.Sector.SpinUEnergy
import SeedCore.V5.Unification.UniLocal
import SeedCore.V5.Unification.UniVelocity
import SeedCore.V5.YangMills.B1YMPicard

/-!
# Symetria prędkości i przepływu

W szczególności przekształcamy również siłę z pełnej różniczki energii,
obejmującą pędy elektryczne i skalarne we wszystkich kierunkach algebry.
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

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {d : Model ι} {z : ℝ → World n ι}

/-- Kierunek różniczkowania zmienia się razem z argumentem energii. -/
theorem refl_differential (d : Model ι) (w v : Config n ι) :
    fderiv ℝ (vEnergy (reverseModel d)) (reflConfig w) (reflConfig v) =
      fderiv ℝ (vEnergy d) w v := by
  have he : vEnergy (reverseModel d) ∘ reflConfig = vEnergy (n := n) d :=
    funext (refl_vEnergy d)
  have hd := (vEnergy_deriv (reverseModel d) (reflConfig w)).comp w reflConfig.hasFDerivAt
  rw [he] at hd
  exact DFunLike.congr_fun (hd.unique (vEnergy_deriv d w)) v

theorem refl_forceU (d : Model ι) (w : Config n ι) :
    forceU (reverseModel d) (reflConfig w) = reflMom (forceU d w) := by
  apply metric_ext
  intro v
  obtain ⟨p,rfl⟩ := Function.Involutive.surjective reflMom_sq v
  rw [reflMom_metric, forceU_pair, forceU_pair, reflConfig_push, refl_differential]

theorem reverse_speed (d : Model ι) (s : World n ι) :
    speed (reverseModel d) (sigma s) = sigma (speed d s) := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl ?_))
    (Prod.ext (refl_forceU d s.1) ?_)
  · exact funext fun a => funext fun x => reflect_speed (s.1.1.1 a x) (s.2.1.1 a x)
  · funext i x
    change (-Complex.I) • spinH (reverseModel d) (reflConfig s.1) i x =
      twist ((-Complex.I) • spinH d s.1 i x)
    rw [refl_spinH, twist_smul]
    rfl
  · exact congrArg (fun J => magnetic s.1.2.1 - J) (refl_currentR d s.1)

theorem sigma_speed (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0) (s : World n ι) :
    speed d (sigma s) = sigma (speed d s) := by
  simpa only [reverse_eq hm hr hy] using reverse_speed d s

theorem reverse_motion (hz : Motion d z) :
    Motion (reverseModel d) (fun t => sigma (z t)) := by
  intro t
  rw [reverse_speed]
  exact transform_deriv sigma (hz t)

/-- Każda trajektoria w przestrzeni nieograniczonej przechodzi w trajektorię. -/
theorem sigma_motion (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    (hz : Motion d z) : Motion d (fun t => sigma (z t)) := by
  simpa only [reverse_eq hm hr hy] using reverse_motion hz

theorem sigma_motion_iff (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0) :
    Motion d (fun t => sigma (z t)) ↔ Motion d z := by
  refine ⟨fun h => ?_, sigma_motion hm hr hy⟩
  simpa only [sigma_sq] using sigma_motion hm hr hy h

theorem sigma_local_iff (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    (hc : Calibrated d n) :
    LocalSystem d (fun t => sigma (z t)) ↔ LocalSystem d z := by
  rw [local_iff hc, local_iff hc, sigma_motion_iff hm hr hy]

/-- Wersja przyjmująca wprost jednoznaczność rozwiązania pełnego zagadnienia
początkowego. Nie ma założeń o prądach ani rozwiązaniach zredukowanych. -/
theorem propagate_by_unique (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    (hz : Motion d z)
    (hu : ∃! y : ℝ → World n ι, y 0 = z 0 ∧ Motion d y)
    (h0 : sigma (z 0) = z 0) (t : ℝ) : sigma (z t) = z t :=
  congrFun (show (fun u => sigma (z u)) = z from
    hu.unique ⟨h0, sigma_motion hm hr hy hz⟩ ⟨rfl,hz⟩) t

/-- Równoważna wersja z gładkością prędkości. Ten dowód działa nawet
na trajektoriach spoza podrozmaitości łączy unitarnych. -/
theorem propagate (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    (hz : Motion d z)
    (h0 : sigma (z 0) = z 0) (t : ℝ) : sigma (z t) = z t := by
  exact unique_on_window (speed_smooth d) (T := |t| + 1) (by positivity)
    (s := fun u => sigma (z u)) (z := z) h0 (fun u _ => sigma_motion hm hr hy hz u)
    (fun u _ => hz u) (abs_le.mp (by linarith))

/-- Kowariancja całego przepływu dla każdego stanu początkowego, jeśli
dana rodzina reprezentuje rozwiązania pełnych równań. -/
theorem flow_commutes (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    {s : World n ι} {y : ℝ → World n ι} (hz : Motion d z) (hz0 : z 0 = s)
    (hy' : Motion d y) (hy0 : y 0 = sigma s) (t : ℝ) : y t = sigma (z t) := by
  exact unique_on_window (speed_smooth d) (T := |t| + 1) (by positivity)
    (s := y) (z := fun u => sigma (z u)) (hy0.trans (congrArg sigma hz0.symm))
    (fun u _ => hy' u) (fun u _ => sigma_motion hm hr hy hz u) (abs_le.mp (by linarith))

end SeedCore.V5.SpinU
