import SeedCore.V5.Optics.B5ShapiroBridge
import SeedCore.V5.Optics.B5ShapiroPackets

/-!
Cztery odczyty składowej A w początku torusa po jednym kroku. W każdej
próbie startujemy od rzeczywistego profilu SEED z polem E równym zeru.
Dodatnia gałąź pierwiastka służy wyłącznie modom o dodatniej częstości.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_DiscreteOpticalInvariants

def probeFrequency (N : ℕ) [NeZero N] (m : ℤ) (dt ν : ℝ) : ℝ :=
  let v := (opticalYeeStep dt (fun _ _ => ν) (fun _ _ _ => ν)
    (planeCosMode (n := fun _ => N) m, 0)).1 1 0
  √(2 * (1 - v)) / |dt|

theorem probeFrequency_eq {N : ℕ} [NeZero N] (m : ℤ) {dt ν : ℝ}
    (hd : dt ≠ 0) (hn : 0 < ν) (hs : 0 ≤ omega ν (waveNumber N m)) :
    probeFrequency N m dt ν = omega ν (waveNumber N m) := by
  rw [probeFrequency]
  dsimp only
  rw [seed_probe hn, show waveOmega0 (fun _ => N) m / ν = omega ν (waveNumber N m) by rfl,
    show 2 * (1 - (1 - dt ^ 2 * omega ν (waveNumber N m) ^ 2 / 2)) =
      (dt * omega ν (waveNumber N m)) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_nonneg hs, mul_div_cancel_left₀ _ (abs_pos.mpr hd).ne']

structure ProbeData where
  spacing : ℝ
  index : ℝ
  vacuum : ℝ × ℝ
  medium : ℝ × ℝ

/-- Dwa mody próżniowe i dwa mody materiałowe. Indeks materiału jest
wyznaczony ilorazem odczytów próżniowych, a nie rozwiązaniem zadanym
przez dodatkowe równanie. -/
def probes (N : ℕ) [NeZero N] (m : ℤ) (dt : ℝ) (q : ℕ) : ProbeData :=
  let M := N * (q + 1)
  let r := multipleMode m q
  let a := probeFrequency M r dt 1
  let b := probeFrequency M (r + 1) dt 1
  let ν := b / a
  ⟨waveNumber M (r + 1) - waveNumber M r, ν, (a, b),
   (probeFrequency M (r + 1) dt ν, probeFrequency M (r + 2) dt ν)⟩

def ProbeData.left (z : ProbeData) (F : ℝ → ℝ) : ℝ :=
  (F z.vacuum.2 - F z.vacuum.1) / z.spacing

def ProbeData.right (z : ProbeData) (F : ℝ → ℝ) : ℝ :=
  (F z.medium.2 - F z.medium.1) / z.spacing

def ProbeData.delay (z : ProbeData) (F : ℝ → ℝ) : ℝ :=
  ((z.right F)⁻¹ - (z.left F)⁻¹) / (z.index - 1)

theorem third_waveNumber (N : ℕ) (m : ℤ) (q : ℕ) :
    waveNumber (N * (q + 1)) (multipleMode m q + 2) = 2 * adjacent N m q - waveNumber N m := by
  rw [← multiple_waveNumber N m q, adjacent]
  unfold waveNumber
  push_cast
  ring

end SeedCore.V5.B5Shapiro
