import SeedCore.V5.LiePotential.BchAUnique
import SeedCore.V5.LiePotential.BchAProbeSharp

/-!
# Podgrupy zawierające wszystkie obroty globalne

Zapisujemy jawnie mnożenie, domknięcie i równania działania. Na
obrotach globalnych wymagamy ciągłości względem potencjałów. Dla
pozostałych elementów nie wymagamy żadnej regularności ani zachowania
energii. Wartości rodziny T poza badaną podgrupą nie są używane.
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

namespace ContinuousLift

open Displacement (rotate)
variable {n : Fin 3 → ℕ} {q : ℝ}

def product (g k : Gauge n) : Gauge n :=
  ⟨fun x => g.val x * k.val x,fun x => su2_mul (g.property x) (k.property x)⟩

def diagonal (n : Fin 3 → ℕ) {U : Mat2} (hu : IsSU2Mat U) : Gauge n :=
  ⟨fun _ => U,fun _ => hu⟩

theorem inverse_product (g : Gauge n) : product g.dagger g = identityGauge n :=
  Subtype.ext (funext fun x => (g.unitary x).1)

variable [∀ i, NeZero (n i)]

def globalSet (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] : Set (Gauge n) :=
  {g | ∀ x, g.val x = g.val 0}

structure ContainsGlobal (S : Set (Gauge n)) : Prop where
  contains : globalSet n ⊆ S
  multiply : ∀ g ∈ S, ∀ k ∈ S, product g k ∈ S
  inverse : ∀ g ∈ S, g.dagger ∈ S

def Accepts (q : ℝ) (S : Set (Gauge n)) : Prop :=
  ∃ T : Gauge n → Potential n → Potential n,
    (∀ g ∈ S, ∀ A, Lifts q g A (T g A)) ∧
    (∀ g ∈ globalSet n, Continuous (T g)) ∧
    (∀ A, T (identityGauge n) A = A) ∧
    ∀ g ∈ S, ∀ k ∈ S, ∀ A, T (product g k) A = T g (T k A)

theorem global_subgroup (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] :
    ContainsGlobal (globalSet n) := by
  refine ⟨Set.Subset.rfl,?_,?_⟩
  · intro g hg k hk x
    exact congrArg₂ (· * ·) (hg x) (hk x)
  · intro g hg x
    exact congrArg Matrix.conjTranspose (hg x)

theorem rotate_continuous (g : Gauge n) : Continuous (rotate g) :=
  continuous_pi fun i => continuous_pi fun x =>
    (adjMap (g.unitary 0)).continuous.comp ((continuous_apply x).comp (continuous_apply i))

theorem rotate_identity (A : Potential n) : rotate (identityGauge n) A = A := by
  funext i x
  apply Subtype.ext
  change (1 : Mat2) * (A i x).val * (1 : Mat2)ᴴ = _
  simp

theorem rotate_product (g k : Gauge n) (A : Potential n) :
    rotate (product g k) A = rotate g (rotate k A) := by
  funext i x
  apply Subtype.ext
  change g.val 0 * k.val 0 * (A i x).val * (g.val 0 * k.val 0)ᴴ =
    g.val 0 * (k.val 0 * (A i x).val * (k.val 0)ᴴ) * (g.val 0)ᴴ
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem global_action (q : ℝ) (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] :
    Accepts q (globalSet n) :=
  ⟨rotate,fun _ hg => Displacement.rotate_lifts hg q,
    fun g _ => rotate_continuous g,rotate_identity,fun g _ k _ => rotate_product g k⟩

theorem fixed_zero {A : Potential n} (h : ∀ g ∈ globalSet n, rotate g A = A) : A = 0 := by
  funext i x
  have he {u : SeedPair} (hu : normSq u = 1) :
      Commute (A i x).val (blochHiggs u) := by
    let g := diagonal n (hopf_su2 hu (Real.pi/2))
    have hg : g ∈ globalSet n := fun _ => rfl
    have hh := congrFun (congrFun (h g hg) i) x
    apply (commute_hopf_iff hu (by simp : Real.sin (Real.pi/2) ≠ 0) _).mp
    exact (adj_fixed_iff (g.unitary 0) _).mp hh
  exact common_axis_zero (he north_unit) (he tilt_unit)

theorem relative_sign {g : Gauge n} (hc : CentralJumps g) (x : Sites n) :
    IsSign ((product g (diagonal n (su2_dagger (g.property 0)))).val x) := by
  change IsSign (g.val x * (g.val 0)ᴴ)
  rcases Displacement.signs hc x with h | h
  · exact Or.inl (by rw [h,(g.unitary 0).2])
  · exact Or.inr (by rw [h,Matrix.neg_mul,(g.unitary 0).2])

omit [∀ i, NeZero (n i)] in
theorem sign_commutes {s : Gauge n} (hs : ∀ x, IsSign (s.val x)) (g : Gauge n) :
    product s g = product g s := by
  apply Subtype.ext
  funext x
  change s.val x * g.val x = g.val x * s.val x
  rcases hs x with h | h <;> simp [h]

theorem zero_lift {g : Gauge n} (h : Lifts q g 0 0) : g ∈ globalSet n := by
  apply constant_of_edges
  intro i x
  have he : jump g i x = 1 := by
    simpa [jump,project,nonAbelianGaugeTransform,link_zero] using (congrFun (congrFun h i) x).symm
  have hh := jump_cancel g i x
  rw [he,Matrix.one_mul] at hh
  exact hh.symm

end ContinuousLift

end SeedCore.V5.BchA
