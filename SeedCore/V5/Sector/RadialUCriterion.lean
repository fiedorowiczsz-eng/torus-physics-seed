import SeedCore.V5.Sector.RadialUFrozen
import SeedCore.V5.YangMills.B1YMPicard

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.RadialU

/-! The static test also characterizes actual solutions with prescribed
initial Higgs data. Only the finite-dimensional scalar subsystem with
a fixed external source is compared here. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

abbrev HiggsData (n : Fin 3 → ℕ) := (Sites n → ℝ) × (Sites n → ℝ)

def higgsSpeed (c : Couplings) (S : Sites n → ℝ) (w : HiggsData n) : HiggsData n :=
  (w.2, fun x => lap w.1 x - slope c (w.1 x) - S x)

theorem higgsSpeed_smooth (c : Couplings) (S : Sites n → ℝ) :
    ContDiff ℝ 1 (higgsSpeed c S) := by
  unfold higgsSpeed
  refine contDiff_snd.prodMk (contDiff_pi.mpr fun x => ?_)
  simp only [lap, slope, Fin.sum_univ_three]
  fun_prop

variable {c : Couplings} {b : Mode} {q : ℝ} {P D : ℝ → DiracField n}
  {A E : ℝ → LinkArray n} {φ πh : ℝ → Sites n → ℝ}

theorem RadialSystem.static_iff (hs : RadialSystem c b q P D A E φ πh)
    {ψ : Sites n → ℝ} (hφ : φ 0 = ψ) (hπ : πh 0 = 0) :
    (φ = (fun _ => ψ) ∧ πh = 0) ↔
      ∀ t x, source c b (P t x) (D t x) = lap ψ x - slope c (ψ x) := by
  constructor
  · rintro ⟨hf, hk⟩
    rw [hf, hk] at hs
    intro t x
    have hd := (hs.2.2 t x).unique (hasDerivAt_const t (0 : ℝ))
    exact (sub_eq_zero.mp hd).symm
  · intro h
    let S : Sites n → ℝ := fun x => lap ψ x - slope c (ψ x)
    let w : ℝ → HiggsData n := fun t => (φ t, πh t)
    let z : ℝ → HiggsData n := fun _ => (ψ, 0)
    have hw (t : ℝ) : HasDerivAt w (higgsSpeed c S (w t)) t := by
      have hf : HasDerivAt φ (πh t) t := hasDerivAt_pi.mpr (hs.2.1 t)
      refine hf.prodMk (hasDerivAt_pi.mpr fun x => ?_)
      change HasDerivAt (fun s => πh s x) (lap (φ t) x - slope c (φ t x) - S x) t
      have hd := hs.2.2 t x
      rw [kg, h] at hd
      exact hd
    have hz (t : ℝ) : HasDerivAt z (higgsSpeed c S (z t)) t := by
      have he : higgsSpeed c S (z t) = 0 := by
        apply Prod.ext
        · rfl
        · funext x
          exact sub_self _
      rw [he]
      exact hasDerivAt_const _ _
    have he (t : ℝ) : w t = z t := by
      have h₀ : w 0 = z 0 := Prod.ext hφ hπ
      exact unique_on_window (higgsSpeed_smooth c S) (T := |t| + 1) (by positivity)
        h₀ (fun s _ => hw s) (fun s _ => hz s)
        (abs_le.mp (by linarith : |t| ≤ |t| + 1))
    exact ⟨funext fun t => congrArg Prod.fst (he t), funext fun t => congrArg Prod.snd (he t)⟩

/-- No condition on the time derivative of the source is necessary. -/
theorem RadialSystem.frozen_iff (hs : RadialSystem c b q P D A E φ πh)
    (hφ : φ 0 = 1) (hπ : πh 0 = 0) :
    (φ = 1 ∧ πh = 0) ↔ Balance c b P D := by
  refine (hs.static_iff hφ hπ).trans ?_
  refine forall_congr' fun t => forall_congr' fun x => ?_
  change source c b (P t x) (D t x) = lap (fun _ => 1) x - slope c 1 ↔
    slope c 1 + source c b (P t x) (D t x) = 0
  rw [lap_const, zero_sub, eq_neg_iff_add_eq_zero, add_comm]

theorem RadialSystem.frozen_of_zeroY (hs : RadialSystem c b q P D A E φ πh)
    (hφ : φ 0 = 1) (hπ : πh 0 = 0) (hg : c.gY = 0) (hv : vacuum c) :
    φ = 1 ∧ πh = 0 := by
  rw [hs.frozen_iff hφ hπ, balance_vacuum_iff hv]
  exact Or.inl hg

/-- Endpoint form, needed to rule out even a short interval of constant radius. -/
theorem derivative_of_constant_interval {f : ℝ → ℝ} {a d ε t : ℝ}
    (hε : 0 < ε) (ht : t ∈ Set.Icc 0 ε) (hd : HasDerivAt f d t)
    (hf : ∀ s ∈ Set.Icc 0 ε, f s = a) : d = 0 := by
  have ha : HasDerivWithinAt (fun _ : ℝ => a) d (Set.Icc 0 ε) t :=
    hd.hasDerivWithinAt.congr_of_mem (fun s hs => (hf s hs).symm) ht
  exact (uniqueDiffOn_Icc hε t ht).eq_deriv _ ha (hasDerivAt_const t a).hasDerivWithinAt

theorem RadialSystem.departure (hs : RadialSystem c b q P D A E φ πh)
    {x : Sites n} (hn : kg c b (P 0) (D 0) (φ 0) x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ φ t x ≠ φ 0 x := by
  by_contra! h
  have he : 0 < ε / 2 := by positivity
  have hf (s : ℝ) (hs' : s ∈ Set.Icc 0 (ε / 2)) : φ s x = φ 0 x := by
    rcases hs'.1.eq_or_lt with h₀ | hp
    · rw [← h₀]
    · exact h s hp (by linarith [hs'.2])
  have hp (s : ℝ) (hs' : s ∈ Set.Icc 0 (ε / 2)) : πh s x = 0 :=
    derivative_of_constant_interval he hs' (hs.2.1 s x) hf
  exact hn (derivative_of_constant_interval he ⟨le_rfl, he.le⟩ (hs.2.2 0 x) hp)

end SeedCore.V5.RadialU
