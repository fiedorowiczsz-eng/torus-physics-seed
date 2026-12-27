import SeedCore.V5.LiePotential.BchAAlternating
import SeedCore.V5.LiePotential.BchAFlip
import SeedCore.V5.LiePotential.BchANoAction

/-!
# Test przez gradienty o czystej projekcji

Na rzeczywistej kracie sprawdzamy tylko te gradienty, których łącza
są zarazem zwartymi cechowaniami jedynki. Na każdej niezdegenerowanej
ścianie taki test wymusza identyczne ramy na obu przekątnych i różnice
ram w centrum na krawędziach.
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

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {q : ℝ} {a b : Fin 3} {g : Gauge n}

def FlatTest (q : ℝ) (g : Gauge n) : Prop :=
  ∀ f : Sites n → Color, (∃ k : Gauge n, Lifts q k 0 (gradient f)) →
    ∃ B, Lifts q g (gradient f) B ∧ energy B = 0

theorem pure_gradient (q : ℝ) (f : Sites n → Color)
    (hc : ∀ i y, Commute (f y).val (f (after i y)).val) :
    ∃ k : Gauge n, Lifts q k 0 (gradient f) := by
  let k : Gauge n := ⟨fun y => (link q (f y))ᴴ, fun y => su2_dagger (link_su2 _ _)⟩
  refine ⟨k,?_⟩
  funext i y
  have he : Commute (-f y).val (f (after i y)).val := (hc i y).neg_left
  rw [project,gradient,show f (after i y) - f y = -f y + f (after i y) by abel,
    link_add q he,link_neg_eq]
  simp [k,nonAbelianGaugeTransform,project,link_zero]

def paint (a b : Fin 3) (x : Sites n) (P Q R S : Color) (y : Sites n) : Color :=
  if y a = x a then (if y b = x b then P else R)
  else (if y b = x b then Q else S)

def tileAt {T : Type} (a b : Fin 3) (x : Sites n) (P Q R S : T) (y : Sites n) : T :=
  if y a = x a then (if y b = x b then P else R)
  else (if y b = x b then Q else S)

theorem tile_edges {T : Type} (r : T → T → Prop) (hab : a ≠ b) (x : Sites n)
    (P Q R S : T) (hP : r P P) (hQ : r Q Q) (hR : r R R) (hS : r S S)
    (hs : ∀ {p z}, r p z → r z p) (hpq : r P Q) (hpr : r P R) (hqs : r Q S) (hrs : r R S)
    (i : Fin 3) (y : Sites n) :
    r (tileAt a b x P Q R S y) (tileAt a b x P Q R S (after i y)) := by
  have hqp := hs hpq
  have hrp := hs hpr
  have hsq := hs hqs
  have hsr := hs hrs
  by_cases h : a = i
  · subst i
    have e : after a y b = y b := by simp [after,Ne.symm hab]
    simp only [tileAt,e]
    split_ifs <;> assumption
  have e : after i y a = y a := by simp [after,h]
  simp only [tileAt,e]
  split_ifs <;> assumption

theorem paint_pure (q : ℝ) (hab : a ≠ b) (x : Sites n)
    {P Q R S : Color} (hpq : Commute P.val Q.val) (hpr : Commute P.val R.val)
    (hqs : Commute Q.val S.val) (hrs : Commute R.val S.val) :
    ∃ k : Gauge n, Lifts q k 0 (gradient (paint a b x P Q R S)) := by
  apply pure_gradient
  exact tile_edges (fun A B : Color => Commute A.val B.val) hab x P Q R S
    (Commute.refl _) (Commute.refl _) (Commute.refl _) (Commute.refl _)
    (fun h => h.symm) hpq hpr hqs hrs

theorem paint_values (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b) (x : Sites n)
    (P Q R S : Color) :
    let f := paint a b x P Q R S
    f x = P ∧ f (after a x) = Q ∧ f (after b x) = R ∧ f (after b (after a x)) = S := by
  have h₁ := step_coord ha x
  have h₂ := step_coord hb x
  simp only [after,Function.update_self] at h₁ h₂
  simp [paint,after,hab,Ne.symm hab,h₁,h₂]

theorem square_of_flat (hg : FlatTest q g) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (x : Sites n) : ClosedSquare q (g.val x) (g.val (after a x)) (g.val (after b x))
      (g.val (after b (after a x))) := by
  intro P Q R S hpq hpr hqs hrs
  let f := paint a b x P Q R S
  obtain ⟨B,hB,hz⟩ := hg f (paint_pure q hab x hpq hpr hqs hrs)
  have he (i : Fin 3) (y : Sites n) :
      link q (B i y) = g.val y * link q (f (after i y) - f y) * (g.val (after i y))ᴴ :=
    congrFun (congrFun hB i) y
  obtain ⟨e₁,e₂,e₃,e₄⟩ := paint_values hab ha hb x P Q R S
  have h₁ := he a x
  have h₂ := he b (after a x)
  have h₃ := he a (after b x)
  have h₄ := he b x
  rw [SeedCore.L3_LatticeHodge.after_comm a b x] at h₃
  simp only [f,e₁,e₂,e₃,e₄] at h₁ h₂ h₃ h₄
  exact ⟨B a x,B b (after a x),B a (after b x),B b x,
    (curl_zero_iff _ _ _ _).mp ((energy_zero_iff _).mp hz a b x),h₁,h₂,h₃,h₄⟩

theorem flat_diagonals (hq : q ≠ 0) (hg : FlatTest q g) (hab : a ≠ b)
    (ha : 1 < n a) (hb : 1 < n b) (x : Sites n) :
    g.val x = g.val (after b (after a x)) ∧ g.val (after a x) = g.val (after b x) ∧
    IsSign (jump g a x) := by
  have h := square_of_flat hg hab ha hb x
  exact ⟨square_diagonal hq (g.property _) (g.property _) (g.property _) (g.property _) h,
    square_diagonal hq (g.property _) (g.property _) (g.property _) (g.property _) (flip_horizontal h),
    square_edge_sign hq (g.property _) (g.property _) (g.property _) (g.property _) h⟩

theorem flat_central (hq : q ≠ 0) (hg : FlatTest q g)
    (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b) : CentralJumps g := by
  intro i x
  by_cases hi : n i = 1
  · exact Or.inl (by rw [jump,collapsed hi,(g.unitary x).2])
  have hi' : 1 < n i := by have := NeZero.ne (n i); omega
  by_cases e : i = a
  · subst i
    exact (flat_diagonals hq hg hab ha hb x).2.2
  exact (flat_diagonals hq hg e hi' ha x).2.2

end SeedCore.V5.BchA
