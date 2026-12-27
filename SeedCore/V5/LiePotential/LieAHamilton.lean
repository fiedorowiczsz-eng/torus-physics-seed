import SeedCore.V5.LiePotential.LieAEnergy

/-!
# Postać kanoniczna i równania Hamiltona

Położenia i pędy są liniowe. Nie ma członu od nawiasu ramy grupowej.
W części zespolonej zachowujemy normalizację 2 Im ⟨·,·⟩ z 36A.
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

def symp (X Y : Space n) : ℝ :=
  metric X.1.1 Y.2 - metric X.2 Y.1.1 + spinArea X.1.2 Y.1.2

theorem symp_skew (X Y : Space n) : symp X Y = -symp Y X := by
  rw [symp, symp, metric_comm X.1.1, metric_comm X.2, spinArea_skew X.1.2]
  ring

theorem symp_self (X : Space n) : symp X X = 0 := by
  linarith [symp_skew X X]

theorem symp_add (X Y Z : Space n) : symp X (Y + Z) = symp X Y + symp X Z := by
  simp only [symp, Prod.fst_add, Prod.snd_add, map_add]
  ring

theorem symp_smul (X Y : Space n) (r : ℝ) : symp X (r • Y) = r * symp X Y := by
  simp only [symp, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
  ring

theorem symp_nondegenerate {X Y : Space n} (h : ∀ Z, symp X Z = symp Y Z) : X = Y := by
  refine Prod.ext (Prod.ext (metric_ext ?_) (spinArea_ext ?_)) (metric_ext ?_)
  · intro p
    simpa [symp] using h ((0, 0), p)
  · intro v
    simpa [symp] using h ((0, v), 0)
  · intro p
    simpa [symp] using h ((p, 0), 0)

/-- Potencjał symplektyczny oraz jawny rachunek −dθ na stałych wektorach. -/
def theta (s Y : Space n) : ℝ := metric s.2 Y.1.1 + spinArea Y.1.2 s.1.2 / 2

theorem theta_rate {z : ℝ → Space n} {X : Space n} {t : ℝ}
    (hd : HasDerivAt z X t) (Y : Space n) :
    HasDerivAt (fun a => theta (z a) Y) (theta X Y) t := by
  obtain ⟨hw,hp⟩ := (derivative_prod_iff _ _ _).mp hd
  have hψ := ((derivative_prod_iff _ _ _).mp hw).2
  have he : HasDerivAt (fun a => metric (z a).2 Y.1.1) (metric X.2 Y.1.1) t := by
    simp only [metric_comm _ Y.1.1]
    exact (metric Y.1.1).hasFDerivAt.comp_hasDerivAt t hp
  exact he.add (((spinArea Y.1.2).hasFDerivAt.comp_hasDerivAt t hψ).div_const 2)

theorem symp_exact (X Y : Space n) : symp X Y = theta Y X - theta X Y := by
  rw [symp, theta, theta, metric_comm Y.2, spinArea_skew Y.1.2]
  ring

variable [∀ a, NeZero (n a)]

theorem spin_work (c : Couplings) (q : ℝ) (w : Config n) (v : DoubletField n) :
    fderiv ℝ (potentialEnergy c q) w (0, v) = spinArea (spinRate c q w) v := by
  let ψ := fun t : ℝ => w.2 + t • v
  have hd : HasDerivAt ψ v 0 := affine_path_rate _ _
  have hw : HasDerivAt (fun t => (w.1, ψ t)) (0, v) 0 :=
    (hasDerivAt_const _ _).prodMk hd
  have he := (potentialEnergy_deriv c q (w.1, ψ 0)).comp_hasDerivAt 0 hw
  have h := (matter_frozen_rate c (links q w.1.1) w.1.2 hd).const_add
    (spatial (links q w.1.1) w.1.2 + quartic c w.1.2)
  have e := he.unique (h.const_add (magEnergy w.1.1))
  have h0 : ψ 0 = w.2 := by simp [ψ]
  rw [h0] at e
  rw [spinRate, spinArea_dirac, spin_variation]
  exact e

/-- Różniczka całego Hamiltonianu, także w kierunkach nieosiowych. -/
theorem energy_rate (c : Couplings) (q : ℝ) {z : ℝ → Space n} {Y : Space n} {t : ℝ}
    (hd : HasDerivAt z Y t) :
    HasDerivAt (fun a => energy c q (z a)) (symp (vector c q (z t)) Y) t := by
  obtain ⟨hw,hp⟩ := (derivative_prod_iff _ _ _).mp hd
  have he := (potentialEnergy_deriv c q (z t).1).comp_hasDerivAt t hw
  refine ((kinetic_rate hp).add he).congr_deriv ?_
  change metric Y.2 (z t).2 + fderiv ℝ (potentialEnergy c q) (z t).1 Y.1 = _
  have hY : Y.1 = (Y.1.1, (0 : DoubletField n)) + (0, Y.1.2) := by simp
  rw [hY, map_add, spin_work, symp, vector, momentumRate_pair, metric_comm Y.2]
  ring

/-- Zasada wariacyjna podana niezależnie od pola prędkości. -/
def Hamilton (c : Couplings) (q : ℝ) (s X : Space n) : Prop :=
  ∀ Y : Space n, HasDerivAt (fun a : ℝ => energy c q (s + a • Y)) (symp X Y) 0

theorem hamilton_iff (c : Couplings) (q : ℝ) (s X : Space n) :
    Hamilton c q s X ↔ X = vector c q s := by
  have he (Y : Space n) : HasDerivAt (fun a : ℝ => energy c q (s + a • Y))
      (symp (vector c q s) Y) 0 := by
    simpa only [zero_smul, add_zero] using energy_rate c q (affine_path_rate s Y)
  constructor
  · intro h
    exact symp_nondegenerate fun Y => (h Y).unique (he Y)
  · rintro rfl
    exact he

theorem hamilton_unique (c : Couplings) (q : ℝ) (s : Space n) :
    ∃! X, Hamilton c q s X :=
  ⟨vector c q s, (hamilton_iff c q s _).mpr rfl, fun X => (hamilton_iff c q s X).mp⟩

def HamiltonTrajectory (c : Couplings) (q : ℝ) (z : ℝ → Space n) : Prop :=
  ∀ t, ∃ X, Hamilton c q (z t) X ∧ HasDerivAt z X t

theorem hamiltonTrajectory_iff (c : Couplings) (q : ℝ) (z : ℝ → Space n) :
    HamiltonTrajectory c q z ↔ Dynamics c q z := by
  constructor
  · intro h t
    obtain ⟨X,hX,hd⟩ := h t
    exact hd.congr_deriv ((hamilton_iff _ _ _ _).mp hX)
  · intro hd t
    exact ⟨_, (hamilton_iff _ _ _ _).mpr rfl, hd t⟩

end SeedCore.V5.LieA
