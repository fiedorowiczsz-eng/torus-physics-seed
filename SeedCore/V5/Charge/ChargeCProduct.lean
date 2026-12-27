import SeedCore.V5.Charge.ChargeCGenerator

/-!
# Lokalne działanie iloczynu prostego

Równanie mnożenia grupowego daje komutowanie w jednym węźle.
Dopuszczamy dowolne pola ram Hopfa. Transformacje SEED z przeciwnymi
fazami na P i D nie realizują niezależnego czynnika addytywnego.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix

abbrev ProductRep := Mat2 → ℝ → Internal

/-- Wartości poza SU(2) nie są używane. -/
structure ProductAction (A : ProductRep) : Prop where
  fundamental : ∀ G, IsSU2Mat G → ∀ X, A G 0 X = isoActSpinor G X
  mul : ∀ G H, IsSU2Mat G → IsSU2Mat H → ∀ s t X,
    A (G * H) (s+t) X = A G s (A H t X)
  unitary : ∀ t X Y, jrInner (A 1 t X) (A 1 t Y) = jrInner X Y
  cont : ∀ X, Continuous fun t => A 1 t X

variable {A : ProductRep}

theorem ProductAction.real (h : ProductAction A) : RealAction (A 1) := by
  refine ⟨fun X => ?_,fun t s X => ?_,h.unitary,h.cont⟩
  · rw [h.fundamental 1 identity_su2, actSpinor_one]
  · simpa only [Matrix.one_mul] using h.mul _ _ identity_su2 identity_su2 t s X

theorem ProductAction.factor (h : ProductAction A) {G : Mat2} (hg : IsSU2Mat G)
    (t : ℝ) (X : IsoSpinor) : A G t X = A 1 t (isoActSpinor G X) := by
  simpa only [Matrix.one_mul, add_zero, h.fundamental G hg] using
    h.mul _ _ identity_su2 hg t 0 X

theorem ProductAction.commute (h : ProductAction A) (t : ℝ) : ColourEquivariant (A 1 t) := by
  intro G hg X
  rw [← h.factor hg]
  simpa only [Matrix.mul_one, zero_add, h.fundamental G hg] using
    h.mul _ _ hg identity_su2 0 t X

/-- Rozszczepienie na całej kracie, ze swobodną ramą w każdym węźle,
w konwencji SEED P ma znak minus, D ma znak plus. -/
theorem ProductAction.no_local_split {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
    (h : ProductAction A) {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1)
    {q : ℝ} (hs : ∀ (χ : Sites n → ℝ) (P D : DiracField n),
      (fun x => A 1 (χ x) (localJoin u P D x)) =
        localJoin u (gaugeSpinor (-q) χ P) (gaugeSpinor q χ D)) :
    q = 0 := by
  apply no_opposite_action (T := fun t => A 1 t) h.commute (hu 0)
  intro t P D
  exact congrFun (hs (fun _ => t) (fun _ => P) (fun _ => D)) 0

/-- Osadzone działanie resztkowe jest legalne wewnątrz SU(2), lecz dla
q ≠ 0 nie może być drugim czynnikiem pełnego iloczynu prostego. -/
theorem residual_not_independent {u : SeedPair} (hu : normSq u = 1) {q : ℝ} (hq : q ≠ 0) :
    ¬ ∀ t : ℝ, ColourEquivariant (isoActSpinor (hopfRot (-(q*t)) u)) := by
  intro h
  apply hq
  apply no_opposite_action h hu
  intro t P D
  rw [actSpinor_mix (hopf_in_frame hu _), neg_mul, phase_neg, star_star]

/-- Endomorfizm pochodzący z macierzy na kolorze. -/
def colourLinear (G : Mat2) : Internal where
  toFun := isoActSpinor G
  map_add' X Z := by
    funext i
    simp only [actSpinor_apply, Pi.add_apply, smul_add]
    abel
  map_smul' c X := act_scale G c X

def vectorRep (q : ℝ) : ProductRep :=
  fun G t => phase q t • colourLinear G

theorem vector_formula (q : ℝ) (G : Mat2) (t : ℝ) (X : IsoSpinor) :
    vectorRep q G t X = phase q t • isoActSpinor G X := rfl

theorem vector_part (q : ℝ) : vectorRep q 1 = chiralAction q q := by
  funext t
  apply LinearMap.ext
  intro X
  rw [vector_formula, actSpinor_one, chiralAction, chiral_same]

theorem vector_product (q : ℝ) : ProductAction (vectorRep q) := by
  have hr : RealAction (vectorRep q 1) := by rw [vector_part]; exact chiral_action_real q q
  refine ⟨fun G _ X => ?_, fun G H _ _ s t X => ?_, hr.unitary, hr.cont⟩
  · rw [vector_formula, (phase_character q).start, one_smul]
  · simp only [vector_formula, actSpinor_mul, act_scale, smul_smul, (phase_character q).add]

end SeedCore.V5.ChargeC
