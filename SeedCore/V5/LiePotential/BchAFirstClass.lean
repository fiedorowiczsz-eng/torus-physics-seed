import SeedCore.V5.LiePotential.BchAMoment

/-!
# Więzy osiowe są pierwszej klasy

Sprawdzamy pochodną Frécheta samego momentu, wzajemne zerowanie
nawiasów jego składowych i działanie cechowania jako całkowitą rodzinę
krzywych hamiltonowskich tego momentu. Parametr jest tu parametrem
cechowania, niezależnym od czasu ewolucji fizycznej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace Axis

open scoped ENat
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1Restrict (affine_derivative)
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {u : SeedPair}

theorem constraint_smooth {k : WithTop ℕ∞} (u : SeedPair) (q : ℝ)
    (b : Sites n → ℝ) (x : Sites n) :
    ContDiff ℝ k (fun z : State n => constraint u q b z x) := by
  have he (i : Fin 3) (y : Sites n) :
      ContDiff ℝ k (fun z : State n => z.2.2.1 i y) := by fun_prop
  have hd : ContDiff ℝ k (fun z : State n => divergence z.2.2.1 x) :=
    ContDiff.sum fun i _ => (he i x).sub (he i (before i x))
  have hs : ContDiff ℝ k (fun z : State n => z.2.1 x) := by fun_prop
  have hj : ContDiff ℝ k (fun z : State n => jrChargeDensity u q (z.2.1 x)) :=
    contDiff_const.mul ((jrReal.contDiff.comp hs).clm_apply
      ((isoTensor (blochHiggs u)).contDiff.comp hs))
  have hΦ : ContDiff ℝ k (fun z : State n => (z.1.2 x).val) :=
    colorSpace.subtypeL.contDiff.comp (show ContDiff ℝ k (fun z : State n => z.1.2 x) by fun_prop)
  have hP : ContDiff ℝ k (fun z : State n => (z.2.2.2 x).val) :=
    colorSpace.subtypeL.contDiff.comp (show ContDiff ℝ k (fun z : State n => z.2.2.2 x) by fun_prop)
  have ht : ContDiff ℝ k (fun z : State n => torque u z.1.2 z.2.2.2 x) :=
    pair_smooth (((hΦ.mul hP).sub (hP.mul hΦ)).const_smul Complex.I) contDiff_const
  exact (hd.sub (hj.sub contDiff_const)).sub (contDiff_const.mul ht)

def moment (u : SeedPair) (q : ℝ) (h b : Sites n → ℝ) (z : State n) : ℝ :=
  ∑ x, h x * constraint u q b z x

theorem moment_smooth {k : WithTop ℕ∞} (u : SeedPair) (q : ℝ) (h b : Sites n → ℝ) :
    ContDiff ℝ k (moment u q h b) :=
  ContDiff.sum fun x _ => contDiff_const.mul (constraint_smooth u q b x)

theorem moment_hamiltonian (u : SeedPair) (q : ℝ) (h b : Sites n → ℝ) (z : State n) :
    HamiltonAt (moment u q h b) z (generator u q h z) := by
  have hd := ((moment_smooth u q h b (k := 1)).differentiable one_ne_zero z).hasFDerivAt
  refine ⟨_,hd,?_⟩
  intro Y
  have he := hd.comp_hasDerivAt_of_eq 0 (affine_derivative z Y 0) (by simp)
  have hh := moment_rate u q h b (affine_derivative z Y 0)
  rw [zero_smul,add_zero] at hh
  exact he.unique hh

/-- Dwa dowolne lokalne więzy mają nawias Poissona równy zero,
także poza powierzchnią więzów. -/
theorem first_class (hu : normSq u = 1) (q : ℝ) (h k : Sites n → ℝ) (z : State n) :
    form (generator u q h z) (generator u q k z) = 0 := by
  have he := moment_rate u q h 0 (generator_rate hu q k z)
  simp only [zero_smul,act_zero,act_constraint] at he
  exact he.unique (hasDerivAt_const _ _)

theorem gauge_orbit (hu : normSq u = 1) (q : ℝ) (h b : Sites n → ℝ) (z : State n) (t : ℝ) :
    let w := fun r : ℝ => act hu q (r • h) z
    HasDerivAt w (generator u q h (w t)) t ∧
      HamiltonAt (moment u q h b) (w t) (generator u q h (w t)) := by
  intro w
  refine ⟨?_,moment_hamiltonian _ _ _ _ _⟩
  have he : HasDerivAt (fun s : ℝ => act hu q (s • h) (w t))
      (generator u q h (w t)) (t - t) := by
    rw [sub_self]
    exact generator_rate hu q h (w t)
  have hm : w = fun r : ℝ => act hu q ((r-t) • h) (w t) := by
    funext r
    simp only [w,← act_add,← add_smul,sub_add_cancel]
  have hr : HasDerivAt (fun r : ℝ => act hu q ((r-t) • h) (w t))
      ((1 : ℝ) • generator u q h (w t)) t :=
    he.scomp (h := fun r : ℝ => r-t) t ((hasDerivAt_id' t).sub_const t)
  rwa [← hm,one_smul] at hr

end Axis

end SeedCore.V5.BchA
