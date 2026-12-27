import SeedCore.V5.LiePotential.BchAAbstract
import SeedCore.V5.LiePotential.BchAAffine
import SeedCore.V5.LiePotential.BchACanonical
import SeedCore.V5.LiePotential.BchAContinuity
import SeedCore.V5.LiePotential.BchAFirstClass
import SeedCore.V5.LiePotential.BchAOrthogonalMatter
import SeedCore.V5.LiePotential.BchAProbeTangent
import SeedCore.V5.LiePotential.BchASignedState
import SeedCore.V5.LiePotential.BchASlope
import SeedCore.V5.LiePotential.BchATorsion
import SeedCore.V5.LiePotential.BchAWeyl

/-!
# Architektura I(b) — zakres niezmienniczości

Wspólny import wszystkich wyników produkcyjnych. Jeden warunek
UniformWitness obejmuje dodatni koszt dla każdej gałęzi, całą materię,
pędy końcowe i wybrany neutralny dublet na obu zwartych rzutach.
Twierdzenie axial_and_full_gap porównuje to samo cechowanie na osi
i w pełnej przestrzeni przy co najmniej dwóch czynnych kierunkach.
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

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {g : Gauge n}
  {q : ℝ} {a b : Fin 3} {u : SeedPair}

/-- Wybór funkcji f, ram k,m, neutralnego dubletu Ψ oraz dodatniej
stałej d jest wspólny dla wszystkich q ≠ 0. Osobno kwantyfikujemy
dodatkowy dowolny dublet Ξ w oszacowaniu zmiany Hamiltonianu. -/
def UniformWitness (g : Gauge n) : Prop :=
  ∃ (f : Sites n → Color) (k m : Gauge n) (Ψ : DoubletField n) (d : ℝ), 0 < d ∧
    (∀ x, m.val x = g.val x * k.val x) ∧ ∀ q : ℝ, q ≠ 0 →
    let A := gradient (q⁻¹ • f)
    energy A = 0 ∧ Lifts q k 0 A ∧ NeutralCurrent q A Ψ ∧ (∃ B, Lifts q g A B) ∧
    ∀ B, Lifts q g A B → Lifts q m 0 B ∧ NeutralCurrent q B (moveSpin g Ψ) ∧
      d ≤ q^2 * energy B ∧ ∀ (c : Couplings) (Φ : Scalar n) (Ξ : DoubletField n) (r : Mom n),
        d ≤ q^2 * (total q c B (moveHiggs g Φ) (moveSpin g Ξ) r - total q c A Φ Ξ 0)

theorem uniform_witness (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (hn : ¬ ∀ x, g.val x = g.val 0) : UniformWitness g := by
  obtain ⟨f,k,m,d,hd,hm,hf⟩ := uniform_full_flat hab ha hb hn
  refine ⟨f,k,m,population k,d,hd,hm,?_⟩
  intro q hq A
  obtain ⟨he,hk,hex,hgap⟩ := hf q hq
  refine ⟨he,hk,neutral_on_pure hk,hex,?_⟩
  intro B hl
  obtain ⟨hb',hmin⟩ := hgap B hl
  refine ⟨hb',?_,hmin⟩
  rw [population_move hm]
  exact neutral_on_pure hb'

theorem UniformWitness.not_near (h : UniformWitness g) (hq : q ≠ 0) : ¬ NearFlat q g := by
  obtain ⟨f,k,_,_,d,hd,_,hf⟩ := h
  obtain ⟨_,hk,_,_,hgap⟩ := hf q hq
  intro hn
  obtain ⟨B,hB,he⟩ := hn _ ⟨k,hk⟩ d hd
  exact he.not_ge (hgap B hB).2.2.1

theorem FlatTest.near (h : FlatTest q g) : NearFlat q g := by
  intro f hk d hd
  obtain ⟨B,hB,he⟩ := h f hk
  exact ⟨B,hB,by rw [he,mul_zero]; exact hd⟩

theorem uniform_witness_iff (g : Gauge n) :
    UniformWitness g ↔ ¬ Thin n ∧ ¬ ∀ x, g.val x = g.val 0 := by
  constructor
  · intro h
    have hh : ¬ FlatTest 1 g := fun ht => h.not_near one_ne_zero ht.near
    exact ⟨fun ht => hh (flat_thin one_ne_zero ht g),
      fun hg => hh ((flat_iff 1 g).mpr (Or.inl hg))⟩
  · rintro ⟨ht,hg⟩
    unfold Thin at ht
    push Not at ht
    obtain ⟨i,j,hi,hj,hij⟩ := ht
    exact uniform_witness hij hi hj hg

/-- Dopuszczenie dowolnie małego kosztu zamiast zera niczego nie
zmienia w próbie wszystkimi gradientami o czystej projekcji. -/
theorem near_flat_iff (q : ℝ) (g : Gauge n) : NearFlat q g ↔ FlatTest q g := by
  refine ⟨?_,FlatTest.near⟩
  intro h
  by_cases hq : q = 0
  · subst q
    obtain ⟨B,hB,_⟩ := h 0 (pure_gradient 0 0 (by simp)) 1 one_pos
    have hp : Lifts 0 g 0 0 := by
      funext i x
      simpa only [project,link_neutral,nonAbelianGaugeTransform] using congrFun (congrFun hB i) x
    exact (flat_iff _ _).mpr (Or.inl (ContinuousLift.zero_lift hp))
  by_contra ht
  have hn : ¬ Thin n := fun h' => ht (flat_thin hq h' g)
  have hg : ¬ ∀ x, g.val x = g.val 0 := fun h' => ht ((flat_iff _ _).mpr (Or.inl h'))
  exact ((uniform_witness_iff g).mpr ⟨hn,hg⟩).not_near hq h

/-- Każda niestała zmiana ram z lokalnego U(1) zachowuje osiową
rotację, energię i więz. To samo g daje jednostajną przeszkodę
w nieograniczonej przestrzeni potencjałów. -/
theorem axial_and_full_gap (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ)
    (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (hn : ¬ ∀ x, (axialGauge hu q h).val x = (axialGauge hu q h).val 0) :
    let G := axialGauge hu q h
    (∀ A : LinkArray n, Lifts q G (axialField u A) (axialField u (gaugeLinks h A)) ∧
      curl (axialField u (gaugeLinks h A)) = curl (axialField u A) ∧
      energy (axialField u (gaugeLinks h A)) = energy (axialField u A)) ∧
    (∀ (z : Axis.State n) (c : Couplings) (b₀ : Sites n → ℝ),
      Axis.hamiltonian u q c (Axis.act hu q h z) = Axis.hamiltonian u q c z ∧
      Axis.constraint u q b₀ (Axis.act hu q h z) = Axis.constraint u q b₀ z) ∧
    UniformWitness G :=
  ⟨axial_symmetry hu q h,fun z c b₀ =>
    ⟨Axis.act_energy hu q h z c,Axis.act_constraint hu q h b₀ z⟩,uniform_witness hab ha hb hn⟩

end SeedCore.V5.BchA
