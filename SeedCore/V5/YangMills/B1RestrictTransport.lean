import SeedCore.L5_HopfEmbedding
import Mathlib.Data.ZMod.Defs

/-!
# Konstrukcja rzeczywistego podniesienia płaskich łączy

Na torusie sama całka po drzewie nie uwzględnia trzech holonomii.
Transport działa na parach (wierzchołek, kąt). Płaskość daje przemienność
transportów, z której wynikają dokładne poprawki przy przejściach przez szwy.
Kraty o okresach równych jeden pozostają dozwolone.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding
open Matrix


open SeedCore.L3_LatticeHodge (after_comm)

namespace Transport

open scoped Fin.CommRing

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

abbrev Angles (n : Fin 3 → ℕ) := Fin 3 → Sites n → Real.Angle
abbrev Point (n : Fin 3 → ℕ) := Sites n × Real.Angle

def advance (α : Angles n) (i : Fin 3) (p : Point n) : Point n :=
  (after i p.1, p.2 + α i p.1)

def flat (α : Angles n) : Prop :=
  ∀ i j x, α i x + α j (after i x) = α j x + α i (after j x)

def walk (α : Angles n) (v : Fin 3 → ℕ) (p : Point n) : Point n :=
  (advance α 0)^[v 0] ((advance α 1)^[v 1] ((advance α 2)^[v 2] p))

def stride (a : Fin 3) (k : ℕ) : Fin 3 → ℕ := fun i => if i = a then k else 0
def counts (x : Sites n) : Fin 3 → ℕ := fun i => (x i).val

abbrev crosses (a : Fin 3) (x : Sites n) : Prop := (x a).val + 1 = n a

def periodStep (a : Fin 3) (x : Sites n) : ℕ := if crosses a x then n a else 0

def potential (α : Angles n) (x : Sites n) : Real.Angle := (walk α (counts x) (0,0)).2
def holonomy (α : Angles n) (a : Fin 3) : Real.Angle :=
  (walk α (stride a (n a)) (0,0)).2

def seam (α : Angles n) (a : Fin 3) (x : Sites n) : Real.Angle :=
  if crosses a x then holonomy α a else 0

theorem commute {α : Angles n} (h : flat α) (a b : Fin 3) :
    Function.Commute (advance α a) (advance α b) := by
  intro p
  exact Prod.ext (after_comm a b p.1) (by simp only [advance, add_assoc, h a b])

theorem walk_add {α : Angles n} (h : flat α) (v w : Fin 3 → ℕ) (p : Point n) :
    walk α (v + w) p = walk α v (walk α w p) := by
  simp only [walk, Pi.add_apply, Function.iterate_add_apply]
  rw [(commute h 0 1).iterate_iterate (w 0) (v 1) _,
    (commute h 1 2).iterate_iterate (w 1) (v 2) _,
    (commute h 0 2).iterate_iterate (w 0) (v 2) _]

theorem walk_one (α : Angles n) (a : Fin 3) (p : Point n) :
    walk α (stride a 1) p = advance α a p := by
  fin_cases a <;> simp [walk, stride]

theorem iterate_site (α : Angles n) (a i : Fin 3) (k : ℕ) (p : Point n) :
    ((advance α a)^[k] p).1 i = p.1 i + if i = a then (k : Fin (n i)) else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : i = a
    · subst i
      simp only [advance, after, Function.update_self, ih, ite_true, Nat.cast_succ, add_assoc]
    · simp [advance, after, h, ih]

theorem walk_site (α : Angles n) (v : Fin 3 → ℕ) (p : Point n) (i : Fin 3) :
    (walk α v p).1 i = p.1 i + (v i : Fin (n i)) := by
  fin_cases i <;> simp [walk, iterate_site]

theorem reaches (α : Angles n) (x : Sites n) :
    walk α (counts x) (0,0) = (x, potential α x) := by
  refine Prod.ext ?_ rfl
  funext i
  simp [walk_site, counts]

theorem period_closed (α : Angles n) (a : Fin 3) :
    walk α (stride a (n a)) (0,0) = (0, holonomy α a) := by
  refine Prod.ext ?_ rfl
  funext i
  by_cases h : i = a
  · subst i
    simp [walk_site, stride]
  · simp [walk_site, stride, h]

theorem walk_seam (α : Angles n) (a : Fin 3) (x : Sites n) :
    walk α (stride a (periodStep a x)) (0,0) = (0, seam α a x) := by
  by_cases h : crosses a x
  · simpa only [periodStep, seam, ite_eq_left h] using period_closed α a
  · simp [periodStep, seam, h, stride, walk]

theorem counts_after (a : Fin 3) (x : Sites n) :
    stride a 1 + counts x = counts (after a x) + stride a (periodStep a x) := by
  funext i
  by_cases h : i = a
  · subst i
    have hc : ((x a) + 1).val = ((x a).val + 1) % n a := by
      have hh : (((x a).val + 1 : ℕ) : Fin (n a)) = x a + 1 := by simp
      rw [← hh, Fin.val_natCast]
    simp only [stride, counts, after, Pi.add_apply, Function.update_self, ite_true,
      hc, periodStep, crosses]
    by_cases ha : (x a).val + 1 = n a
    · rw [ite_eq_left ha, ha, Nat.mod_self]
      omega
    · have hlt : (x a).val + 1 < n a := by have := (x a).isLt; omega
      rw [ite_eq_right ha, Nat.mod_eq_of_lt hlt]
      omega
  · simp [stride, counts, after, h]

def rotatePoint (z : Real.Angle) (p : Point n) : Point n := (p.1, p.2 + z)

theorem walk_rotate (α : Angles n) (v : Fin 3 → ℕ) (z : Real.Angle) (p : Point n) :
    walk α v (rotatePoint z p) = rotatePoint z (walk α v p) := by
  have hh (a) : Function.Commute (advance α a) (rotatePoint z) := by
    intro w
    simp only [advance, rotatePoint, add_right_comm w.2 z]
  unfold walk
  rw [(hh 2).iterate_left (v 2) _, (hh 1).iterate_left (v 1) _, (hh 0).iterate_left (v 0) _]

/-- Postać normalna kąta łącza na kracie z dowolnymi trzema okresami. -/
theorem angle_normal_form {α : Angles n} (h : flat α) (a : Fin 3) (x : Sites n) :
    potential α x + α a x = potential α (after a x) + seam α a x := by
  have hh : advance α a (x, potential α x) =
      rotatePoint (seam α a x) (after a x, potential α (after a x)) := by
    calc
      _ = walk α (stride a 1 + counts x) (0,0) := by
        rw [walk_add h, reaches, walk_one]
      _ = walk α (counts (after a x)) (rotatePoint (seam α a x) (0,0)) := by
        rw [counts_after, walk_add h, walk_seam]
        simp [rotatePoint]
      _ = _ := by rw [walk_rotate, reaches]
  exact congrArg Prod.snd hh

theorem seam_across (α : Angles n) {a b : Fin 3} (h : a ≠ b) (x : Sites n) :
    seam α a (after b x) = seam α a x := by
  simp [seam, crosses, after, h]

/-- Wybór rzeczywistych wartości potencjału i holonomii, bez
nieciągłych zmian gałęzi w trakcie ewolucji. -/
def representative (α : Angles n) (q : ℝ) : LinkArray n :=
  fun a x => ((potential α (after a x)).toReal + (seam α a x).toReal -
    (potential α x).toReal) / q

theorem representative_flat (α : Angles n) (q : ℝ) : flux (representative α q) = 0 := by
  funext a b x
  by_cases h : a = b
  · subst b
    simp [flux]
  simp only [flux, representative, after_comm a b, seam_across α h, seam_across α (Ne.symm h),
    Pi.zero_apply]
  ring

theorem representative_angle {α : Angles n} (h : flat α) {q : ℝ} (hq : q ≠ 0)
    (a : Fin 3) (x : Sites n) :
    ((q * representative α q a x : ℝ) : Real.Angle) = α a x := by
  rw [representative, mul_div_cancel₀ _ hq, Real.Angle.coe_sub, Real.Angle.coe_add,
    Real.Angle.coe_toReal, Real.Angle.coe_toReal, Real.Angle.coe_toReal,
    ← angle_normal_form h, add_sub_cancel_left]

end Transport

end SeedCore.V5.B1Restrict
