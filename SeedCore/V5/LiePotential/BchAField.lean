import SeedCore.V5.LiePotential.BchAExp
import SeedCore.V5.YangMills.B1YMGauge
import SeedCore.V5.YangMills.B1RestrictFlux

/-!
# Potencjał w algebrze, jego rotacja i energia

Używamy tr(KL)/2 i wszystkich uporządkowanych par kierunków.
Czynnik 1/4 odpowiada energii 1/2 na niezorientowaną ścianę.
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

open SeedCore.V5.B1Restrict (faceSum faceSum_nonneg faceSum_zero_iff)
variable {n : Fin 3 → ℕ}

abbrev Potential (n : Fin 3 → ℕ) := Electric n

def project (q : ℝ) (A : Potential n) : Links n := fun a x => link q (A a x)

theorem project_su2 (q : ℝ) (A : Potential n) (a : Fin 3) (x : Sites n) :
    IsSU2Mat (project q A a x) := link_su2 _ _

theorem project_surjective {q : ℝ} (hq : q ≠ 0) {U : Links n}
    (hu : ∀ a x, IsSU2Mat (U a x)) : ∃ A : Potential n, project q A = U := by
  choose A hA using fun a x => link_surjective hq (hu a x)
  exact ⟨A, funext fun a => funext (hA a)⟩

variable [∀ a, NeZero (n a)]

def curl (A : Potential n) (a b : Fin 3) (x : Sites n) : Color :=
  A a x + A b (after a x) - A a (after b x) - A b x

def energy (A : Potential n) : ℝ :=
  faceSum (fun a b x => trPair (curl A a b x).val (curl A a b x).val) / 4

theorem energy_nonneg (A : Potential n) : 0 ≤ energy A :=
  div_nonneg (faceSum_nonneg fun _ _ _ => trPair_nonneg _) (by norm_num)

theorem energy_zero_iff (A : Potential n) :
    energy A = 0 ↔ ∀ a b x, curl A a b x = 0 := by
  rw [energy, div_eq_zero_iff, or_iff_left (by norm_num : (4 : ℝ) ≠ 0),
    faceSum_zero_iff (fun a b x => trPair_nonneg (curl A a b x))]
  constructor
  · intro h a b x
    by_contra hn
    exact (trPair_pos hn).ne' (h a b x)
  · intro h a b x
    simp [h, trPair]

theorem energy_zero : energy (0 : Potential n) = 0 := by
  apply (energy_zero_iff _).mpr
  simp [curl]

theorem energy_pos_of_curl {A : Potential n} {a b : Fin 3} {x : Sites n}
    (h : curl A a b x ≠ 0) : 0 < energy A :=
  lt_of_le_of_ne (energy_nonneg A) fun hz => h ((energy_zero_iff _).mp hz.symm a b x)

theorem curl_zero_iff (A : Potential n) (a b : Fin 3) (x : Sites n) :
    curl A a b x = 0 ↔ A a x + A b (after a x) = A a (after b x) + A b x := by
  rw [curl, ← sub_add_eq_sub_sub, sub_eq_zero]

/-- Warunek na dowolny wynik cechowania, bez wymogu lokalności, gładkości
czy ustalonej reguły wyboru gałęzi. -/
def Lifts (q : ℝ) (g : Gauge n) (A B : Potential n) : Prop :=
  project q B = nonAbelianGaugeTransform g.val (project q A)

theorem lift_exists {q : ℝ} (hq : q ≠ 0) (g : Gauge n) (A : Potential n) :
    ∃ B, Lifts q g A B :=
  project_surjective hq fun a x =>
    su2_mul (su2_mul (g.property x) (project_su2 q A a x))
      (su2_dagger (g.property (after a x)))

theorem lift_pure_plaquette {q : ℝ} {g : Gauge n} {B : Potential n}
    (h : Lifts q g 0 B) (a b : Fin 3) (x : Sites n) :
    plaquette (project q B) a b x = 1 := by
  rw [Lifts] at h
  rw [h, plaquette_gauge_covariant g.val g.unitary]
  simp [plaquette, project, link_zero, (g.unitary x).2]

/-- Wszystkie stałe obroty SU(2) działają na pełnej przestrzeni potencjałów. -/
theorem global_lift (q : ℝ) (g : Gauge n) (hg : ∀ x, g.val x = g.val 0)
    (A : Potential n) :
    ∃ B, Lifts q g A B ∧ energy B = energy A := by
  let T := adjMap (g.unitary 0)
  let B : Potential n := fun a x => T (A a x)
  refine ⟨B, ?_, ?_⟩
  · funext a x
    change link q (adj (g.unitary 0) (A a x)) = g.val x * link q (A a x) * (g.val (after a x))ᴴ
    rw [link_conjugate, hg x, hg (after a x)]
  · have hc (a b : Fin 3) (x : Sites n) : curl B a b x = adj (g.unitary 0) (curl A a b x) := by
      change curl B a b x = T (curl A a b x)
      rw [curl, curl, map_sub, map_sub, map_add]
    simp only [energy, hc, adj, trPair_conjugate (g.unitary 0)]

end SeedCore.V5.BchA
