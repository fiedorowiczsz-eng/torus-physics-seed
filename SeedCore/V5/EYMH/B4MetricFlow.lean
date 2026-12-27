import SeedCore.V5.EYMH.B4MetricMaxwell
import SeedCore.V5.EYMH.B4MetricRegularity

/-!
Coordinate flux balances.  The first equation is a divergence constraint and
the next three are the cyclic components of κ ∂ₜ b + curl e.  In these formulas
b contains oriented areas and e contains line elements.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter

def fluxDiv (b : Field) (x : Point) : ℝ :=
  pd 1 (fun y => (b y).r) x + pd 2 (fun y => (b y).th) x + pd 3 (fun y => (b y).ph) x

def loopCurl (e : Field) (x : Point) : Vec :=
  ⟨pd 2 (fun y => (e y).ph) x - pd 3 (fun y => (e y).th) x,
   pd 3 (fun y => (e y).r) x - pd 1 (fun y => (e y).ph) x,
   pd 1 (fun y => (e y).th) x - pd 2 (fun y => (e y).r) x⟩

def BalanceAt (κ : ℝ) (b e : Field) (S : Ix → ℝ) (x : Point) : Prop :=
  fluxDiv b x = S 0 ∧
  κ * pd 0 (fun y => (b y).r) x + (loopCurl e x).r = S 1 ∧
  κ * pd 0 (fun y => (b y).th) x + (loopCurl e x).th = S 2 ∧
  κ * pd 0 (fun y => (b y).ph) x + (loopCurl e x).ph = S 3

theorem closed_faraday (e b : Field) (x : Point) :
    ClosedAt (fun y => faraday (e y) (b y)) x ↔ BalanceAt 1 b e 0 x := by
  rw [closed_iff_four (F := fun y => faraday (e y) (b y)) (x := x)
    (Eventually.of_forall fun _ => faraday_skew _ _)]
  simp [exterior, faraday, BalanceAt, fluxDiv, loopCurl, sub_eq_add_neg, add_assoc]

theorem four_eq_iff (s t : Ix → ℝ) :
    s = t ↔ s 0 = t 0 ∧ s 1 = t 1 ∧ s 2 = t 2 ∧ s 3 = t 3 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

theorem div_excitation (d h : Field) (S : Ix → ℝ) (x : Point) :
    divFour (fun y => excitation (d y) (h y)) x = S ↔ BalanceAt (-1) d h S x := by
  rw [four_eq_iff]
  simp [divFour, Fin.sum_univ_four, excitation, BalanceAt, fluxDiv, loopCurl,
    sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

end SeedCore.V5.B4Metric
