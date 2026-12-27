import SeedCore.V5.LiePotential.BchAMoment

/-!
# Kowariancja pełnego równania Hamiltona na osi

Dla ustalonych, dowolnie dużych kątów węzłowych działanie na stanie
ma stałą pochodną Frécheta. Przenosi każdą krzywą hamiltonowską na
krzywą tego samego Hamiltonianu. Nie wybieramy tu rozwiązań równania.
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

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {u : SeedPair}

theorem act_increment (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (z X : State n) :
    act hu q h (z+X) = act hu q h z + push (axialGauge hu q h) X := by
  simpa only [one_smul] using act_affine hu q h z X 1

def differential (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) : State n →L[ℝ] State n :=
  LinearMap.toContinuousLinearMap
    { toFun := push (axialGauge hu q h)
      map_add' := by
        intro X Y
        apply add_left_cancel (a := act hu q h 0)
        rw [← add_assoc (act hu q h 0),← act_increment hu q h 0 X,
          ← act_increment hu q h (0+X) Y,← act_increment hu q h 0 (X+Y),add_assoc]
      map_smul' := by
        intro t X
        change push (axialGauge hu q h) (t • X) = t • push (axialGauge hu q h) X
        apply add_left_cancel (a := act hu q h 0)
        rw [← act_increment,← act_affine] }

theorem act_fderiv (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (z : State n) :
    HasFDerivAt (act hu q h) (differential hu q h) z := by
  have he : act hu q h = fun X => act hu q h 0 + differential hu q h X := by
    funext X
    change act hu q h X = act hu q h 0 + push (axialGauge hu q h) X
    simpa only [zero_add] using act_increment hu q h 0 X
  rw [he]
  exact (differential hu q h).hasFDerivAt.const_add _

theorem act_inverse (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (z : State n) :
    act hu q (-h) (act hu q h z) = z := by
  rw [← act_add,neg_add_cancel,act_zero]

theorem push_inverse (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (Y : State n) :
    push (axialGauge hu q (-h)) (push (axialGauge hu q h) Y) = Y := by
  have he := act_inverse hu q h (0+Y)
  rw [act_increment,act_increment,act_inverse,zero_add,zero_add] at he
  exact he

theorem hamilton_forward (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (c : Couplings)
    {z Z : State n} (hh : HamiltonAt (hamiltonian u q c) z Z) :
    HamiltonAt (hamiltonian u q c) (act hu q h z) (push (axialGauge hu q h) Z) := by
  obtain ⟨D,hD,he⟩ := hh
  have heq : hamiltonian u q c ∘ act hu q (-h) = hamiltonian u q c :=
    funext fun X => act_energy hu q (-h) X c
  have hd : HasFDerivAt (hamiltonian u q c) D (act hu q (-h) (act hu q h z)) := by
    rw [act_inverse]
    exact hD
  have hc := hd.comp (act hu q h z) (act_fderiv hu q (-h) (act hu q h z))
  rw [heq] at hc
  refine ⟨_,hc,?_⟩
  intro Y
  change D (push (axialGauge hu q (-h)) Y) = _
  rw [he,← form_preserved (axialGauge hu q (-h)) (push (axialGauge hu q h) Z) Y,push_inverse]

theorem hamilton_iff (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (c : Couplings)
    (z Z : State n) :
    HamiltonAt (hamiltonian u q c) (act hu q h z) (push (axialGauge hu q h) Z) ↔
      HamiltonAt (hamiltonian u q c) z Z := by
  refine ⟨fun h₀ => ?_,hamilton_forward hu q h c⟩
  have h₁ := hamilton_forward hu q (-h) c h₀
  rwa [act_inverse,push_inverse] at h₁

theorem curve_transform (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (c : Couplings)
    {z : ℝ → State n} {Z : State n} {t : ℝ} (hd : HasDerivAt z Z t)
    (hh : HamiltonAt (hamiltonian u q c) (z t) Z) :
    HasDerivAt (fun r => act hu q h (z r)) (push (axialGauge hu q h) Z) t ∧
      HamiltonAt (hamiltonian u q c) (act hu q h (z t)) (push (axialGauge hu q h) Z) :=
  ⟨(act_fderiv hu q h (z t)).comp_hasDerivAt t hd,hamilton_forward hu q h c hh⟩

end Axis

end SeedCore.V5.BchA
