import SeedCore.V5.LiePotential.BchAAxial
import SeedCore.V5.LiePotential.BchAConnectivity

/-!
# Kiedy wszystkie potencjały osiowe pozostają na tej samej prostej?

Wystarczą dwa pola próbne o zerowej rotacji. Pierwsze jest zerowe,
drugie ma każde łącze równe obrotowi o kąt π/2. Na całym torusie
cechowanie albo zachowuje zwrot osi, albo odwraca go w każdym węźle.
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

open SeedCore.V5.B1Restrict (axis algebra_centralizer axis_self)
variable {n : Fin 3 → ℕ} {u : SeedPair} {g : Gauge n} {q s : ℝ}

def AxisSign (u : SeedPair) (g : Gauge n) (s : ℝ) : Prop :=
  ∀ x, adj (g.unitary x) (fromSeed u) = s • fromSeed u

def backAxis (u : SeedPair) (g : Gauge n) (x : Sites n) : Color :=
  adj (isUnitaryMat_conjTranspose (g.unitary x)) (fromSeed u)

theorem axis_sign_iff (hs : s^2 = 1) (u : SeedPair) (g : Gauge n) :
    AxisSign u g s ↔ ∀ x, backAxis u g x = s • fromSeed u := by
  unfold AxisSign
  apply forall_congr'
  intro x
  let T := adjMap (g.unitary x)
  let S := adjMap (isUnitaryMat_conjTranspose (g.unitary x))
  have he : S (T (fromSeed u)) = fromSeed u := adj_inverse (g.unitary x) _
  have hf : T (S (fromSeed u)) = fromSeed u := by
    apply Subtype.ext
    change g.val x * ((g.val x)ᴴ * _ * (g.val x)ᴴᴴ) * (g.val x)ᴴ = _
    rw [conjTranspose_conjTranspose,undo_endpoint (g.property x) (g.property x)]
  change T (fromSeed u) = s • fromSeed u ↔ S (fromSeed u) = s • fromSeed u
  constructor
  · intro h
    calc S (fromSeed u) = S (s • T (fromSeed u)) := by rw [h,smul_smul,← sq,hs,one_smul]
         _ = _ := by rw [map_smul,he]
  · intro h
    calc T (fromSeed u) = T (s • S (fromSeed u)) := by rw [h,smul_smul,← sq,hs,one_smul]
         _ = _ := by rw [map_smul,hf]

theorem axis_plus_iff (hu : normSq u = 1) (hq : q ≠ 0) (g : Gauge n) :
    AxisSign u g 1 ↔ ∃ h : Sites n → ℝ, axialGauge hu q h = g := by
  rw [axial_gauge_range hu hq]
  simp only [AxisSign,one_smul,Subtype.ext_iff,adj,fromSeed]

variable [∀ i, NeZero (n i)]

theorem transport_axis {A B : LinkArray n}
    (hl : Lifts q g (axialField u A) (axialField u B)) (i : Fin 3) (x : Sites n) :
    (backAxis u g x).val * link q (A i x • fromSeed u) =
      link q (A i x • fromSeed u) * (backAxis u g (after i x)).val := by
  have hc : Commute (fromSeed u).val (project q (axialField u B) i x) :=
    (link_commutes (A := B i x • fromSeed u) q
      ((Commute.refl (fromSeed u).val).smul_left (B i x))).symm
  rw [show project q (axialField u B) = _ from hl] at hc
  have he := congrArg (fun M => (g.val x)ᴴ * M * g.val (after i x)) hc.eq
  simpa only [backAxis,adj,conjTranspose_conjTranspose,nonAbelianGaugeTransform,
    project,axialField,Matrix.mul_assoc,(g.unitary (after i x)).1,Matrix.mul_one,
    cancel_dagger (g.unitary x)] using he

theorem axis_from_zero {B : LinkArray n}
    (hl : Lifts q g (axialField u 0) (axialField u B)) :
    ∀ x, backAxis u g x = backAxis u g 0 := by
  apply constant_of_edges
  intro i x
  apply Subtype.ext
  simpa only [Pi.zero_apply,zero_smul,link_zero,Matrix.mul_one,Matrix.one_mul] using
    transport_axis hl i x

/-- Wystarczą dwie próby bez żadnego założenia o energii podniesień.
Druga próba może mieć dowolny pojedynczy niecentralny rzut w węźle 0. -/
theorem normalizer_two_tests (hu : normSq u = 1) {A B C : LinkArray n}
    (hz : Lifts q g (axialField u 0) (axialField u B))
    (hl : Lifts q g (axialField u A) (axialField u C))
    {i : Fin 3} (hn : Real.sin (q * A i 0) ≠ 0) :
    ∃ s : ℝ, s^2 = 1 ∧ AxisSign u g s := by
  let Z := backAxis u g 0
  have he := transport_axis hl i 0
  rw [axis_from_zero hz (after i 0),link_axis hu] at he
  have hc : Commute Z.val (blochHiggs u) := (commute_hopf_iff hu hn _).mp he
  let s := axis u Z.val
  have hs : Z = s • fromSeed u := by
    apply Subtype.ext
    rw [Submodule.coe_smul,real_scale]
    exact (algebra_centralizer hu Z.property).mp hc
  have hm : trPair Z.val Z.val = 1 :=
    (trPair_conjugate (isUnitaryMat_conjTranspose (g.unitary 0)) _ _).trans (axis_self hu)
  rw [hs,axial_length hu] at hm
  exact ⟨s,hm,(axis_sign_iff hm u g).mpr (fun x => (axis_from_zero hz x).trans hs)⟩

theorem normalizer_necessary (hu : normSq u = 1) (hq : q ≠ 0)
    (hl : ∀ A : LinkArray n, energy (axialField u A) = 0 →
      ∃ B, Lifts q g (axialField u A) (axialField u B)) :
    ∃ s : ℝ, s^2 = 1 ∧ AxisSign u g s := by
  let A : LinkArray n := fun _ _ => (Real.pi/2)/q
  obtain ⟨B,hB⟩ := hl 0 ((energy_zero_iff _).mpr (by simp [curl,axialField]))
  obtain ⟨C,hC⟩ := hl A ((energy_zero_iff _).mpr (by simp [curl,axialField,A]))
  exact normalizer_two_tests hu hB hC (i := 0) (by simp [A,mul_div_cancel₀ _ hq])

end SeedCore.V5.BchA
