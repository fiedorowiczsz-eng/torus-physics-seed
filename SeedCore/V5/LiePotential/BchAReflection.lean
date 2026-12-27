import SeedCore.V5.LiePotential.BchANormalizer
import SeedCore.V5.LiePotential.BchAOffAxis
import SeedCore.V5.YangMills.B1RestrictCut

/-!
# Wystarczalność jednego wspólnego znaku

Każda zmiana ram dopuszczalna na osi jest złożeniem obrotu stałego
na kracie oraz lokalnej zmiany kąta. Na potencjałach rzeczywistych
otrzymujemy jedno afiniczne odwzorowanie dla wszystkich pól.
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

open SeedCore.V5.B1Restrict (flux_scale magnetic_energy_scale)
open SeedCore.L4_DiracWilsonMaxwell SeedCore.L4_DiracWilsonConservation
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {u : SeedPair} {g : Gauge n} {q s : ℝ}

def relativeGauge (g : Gauge n) : Gauge n :=
  ⟨fun x => g.val x * (g.val 0)ᴴ,fun x => su2_mul (g.property x) (su2_dagger (g.property 0))⟩

theorem relative_stabilizes (hs : s^2 = 1) (hg : AxisSign u g s) :
    AxisSign u (relativeGauge g) 1 := by
  intro x
  have he : adj ((relativeGauge g).unitary x) (fromSeed u) =
      adjMap (g.unitary x) (backAxis u g 0) := by
    apply Subtype.ext
    change g.val x * (g.val 0)ᴴ * (fromSeed u).val * (g.val x * (g.val 0)ᴴ)ᴴ =
      g.val x * ((g.val 0)ᴴ * (fromSeed u).val * (g.val 0)ᴴᴴ) * (g.val x)ᴴ
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  have hf : adjMap (g.unitary x) (fromSeed u) = s • fromSeed u := hg x
  rw [he,(axis_sign_iff hs u g).mp hg 0,map_smul,hf,smul_smul,← sq,hs]

theorem normalizer_factor (hu : normSq u = 1) (hq : q ≠ 0)
    (hs : s^2 = 1) (hg : AxisSign u g s) :
    ∃ h : Sites n → ℝ, ∀ x, (axialGauge hu q h).val x * g.val 0 = g.val x := by
  obtain ⟨h,hh⟩ := (axis_plus_iff hu hq _).mp (relative_stabilizes hs hg)
  refine ⟨h,fun x => ?_⟩
  rw [hh]
  simp only [relativeGauge,Matrix.mul_assoc,(g.unitary 0).1,Matrix.mul_one]

theorem global_signed (hg : AxisSign u g s) (q : ℝ) (A : LinkArray n) :
    Lifts q (⟨fun _ => g.val 0,fun _ => g.property 0⟩ : Gauge n)
      (axialField u A) (axialField u (s • A)) := by
  funext i x
  have he : adjMap (g.unitary 0) (fromSeed u) = s • fromSeed u := hg 0
  have hf : (s • A) i x • fromSeed u = adj (g.unitary 0) (A i x • fromSeed u) := by
    change (s * A i x) • fromSeed u = adjMap (g.unitary 0) (A i x • fromSeed u)
    rw [map_smul,he,smul_smul,mul_comm]
  change link q ((s • A) i x • fromSeed u) = g.val 0 * link q (A i x • fromSeed u) * (g.val 0)ᴴ
  rw [hf,link_conjugate]

theorem signed_composition (hu : normSq u = 1) (hg : AxisSign u g s)
    {h : Sites n → ℝ} (hh : ∀ x, (axialGauge hu q h).val x * g.val 0 = g.val x)
    (A : LinkArray n) :
    Lifts q g (axialField u A) (axialField u (gaugeLinks h (s • A))) :=
  composition (g := axialGauge hu q h) (h := ⟨fun _ => g.val 0,fun _ => g.property 0⟩)
    (k := g) hh (global_signed hg q A) (axial_symmetry hu q h (s • A)).1

theorem normalizer_lift (hu : normSq u = 1) (hq : q ≠ 0)
    (hs : s^2 = 1) (hg : AxisSign u g s) :
    ∃ h : Sites n → ℝ, ∀ A : LinkArray n,
      Lifts q g (axialField u A) (axialField u (gaugeLinks h (s • A))) ∧
      flux (gaugeLinks h (s • A)) = s • flux A ∧
      energy (axialField u (gaugeLinks h (s • A))) = energy (axialField u A) := by
  obtain ⟨h,hh⟩ := normalizer_factor hu hq hs hg
  refine ⟨h,fun A => ?_⟩
  refine ⟨signed_composition hu hg hh A,?_,?_⟩
  · funext i j x
    rw [flux_gauge_invariant,flux_scale]
    rfl
  · rw [(axial_symmetry hu q h (s • A)).2.2,energy_axis hu,energy_axis hu,
      magnetic_energy_scale,hs,one_mul]

/-- Żądanie wyłącznie osiowego wyniku dla pól o koszcie zero wystarcza,
by wszystkie pola dopuszczały podniesienie zachowujące energię. -/
theorem normalizer_iff (hu : normSq u = 1) (hq : q ≠ 0) (g : Gauge n) :
    (∀ A : LinkArray n, ∃ B, Lifts q g (axialField u A) (axialField u B) ∧
      energy (axialField u B) = energy (axialField u A)) ↔
      ∃ s : ℝ, s^2 = 1 ∧ AxisSign u g s := by
  constructor
  · intro h
    apply normalizer_necessary hu hq
    intro A _
    obtain ⟨B,hB,_⟩ := h A
    exact ⟨B,hB⟩
  · rintro ⟨s,hs,hg⟩
    obtain ⟨h,hh⟩ := normalizer_lift hu hq hs hg
    exact fun A => ⟨_,(hh A).1,(hh A).2.2⟩

end SeedCore.V5.BchA
