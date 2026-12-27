import SeedCore.V5.LiePotential.BchAAxes
import SeedCore.V5.LiePotential.BchARigidity
import SeedCore.V5.LiePotential.BchAField
import SeedCore.V5.YangMills.B1RestrictCompact

/-!
# Czyste cechowanie na dowolnym torusie z dwiema nietrywialnymi osiami

Wartości g na rogach (0,a,b,a+b) to 1, Uᴴ, Wᴴ, (WW)ᴴ.
Po zmianie cechowania zerowego potencjału dostajemy na drogach odpowiednio
U, UᴴWW oraz W, W. Wszystkie zwarte plakietki pozostają tożsamościami.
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

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]
variable {a b : Fin 3} {U W : Mat2}

theorem coord_ne (ha : 1 < n a) : after a (0 : Sites n) a ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  simp only [after, Function.update_self, Pi.zero_apply, zero_add, Fin.val_one',
    Nat.mod_eq_of_lt ha, Fin.val_zero] at he
  exact Nat.one_ne_zero he

def corners (a b : Fin 3) (hu : IsSU2Mat U) (hw : IsSU2Mat W) : Gauge n :=
  ⟨fun x => if x a = 0 then (if x b = 0 then 1 else Wᴴ)
      else (if x b = 0 then Uᴴ else (W * W)ᴴ), by
    intro x
    dsimp only
    split_ifs
    · simp [IsSU2Mat]
    · exact su2_dagger hw
    · exact su2_dagger hu
    · exact su2_dagger (su2_mul hw hw)⟩

theorem corner_values (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (hu : IsSU2Mat U) (hw : IsSU2Mat W) :
    let g := corners (n := n) a b hu hw
    g.val 0 = 1 ∧ g.val (after a 0) = Uᴴ ∧ g.val (after b 0) = Wᴴ ∧
    g.val (after b (after a 0)) = (W * W)ᴴ ∧ g.val (after a (after b 0)) = (W * W)ᴴ := by
  have h₁ := coord_ne ha
  have h₂ := coord_ne hb
  simp only [after, Function.update_self, Pi.zero_apply, zero_add] at h₁ h₂
  simp [corners, after, hab, Ne.symm hab, h₁, h₂]

theorem path_noncommute (hu : IsSU2Mat U) (hn : ¬ Commute U (W * W)) :
    ¬ Commute U (Uᴴ * (W * W)) := by
  intro h
  apply hn
  have he : U * (Uᴴ * (W * W)) = W * W := cancel_unitary (adjoint_unitary hu) _
  exact he ▸ ((Commute.refl U).mul_right h)

theorem corner_edges (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (hu : IsSU2Mat U) (hw : IsSU2Mat W)
    {q : ℝ} {B : Potential n} (hl : Lifts q (corners a b hu hw) 0 B) :
    link q (B a 0) = U ∧ link q (B b (after a 0)) = Uᴴ * (W * W) ∧
    link q (B a (after b 0)) = W ∧ link q (B b 0) = W := by
  obtain ⟨h0,h1,h2,h12,h21⟩ := corner_values hab ha hb hu hw
  have hr (i : Fin 3) (x : Sites n) : link q (B i x) =
      (corners a b hu hw).val x * ((corners a b hu hw).val (after i x))ᴴ := by
    have e := congrFun (congrFun hl i) x
    simpa only [nonAbelianGaugeTransform, project, Pi.zero_apply, link_zero, Matrix.mul_one] using e
  have he1 : link q (B a 0) = U := by
    rw [hr, h0, h1, conjTranspose_conjTranspose, Matrix.one_mul]
  have he2 : link q (B b (after a 0)) = Uᴴ * (W * W) := by
    rw [hr, h1, h12, conjTranspose_conjTranspose]
  have he3 : link q (B a (after b 0)) = W := by
    rw [hr, h2, h21, conjTranspose_conjTranspose, cancel_dagger (adjoint_unitary hw)]
  have he4 : link q (B b 0) = W := by
    rw [hr, h0, h2, conjTranspose_conjTranspose, Matrix.one_mul]
  exact ⟨he1,he2,he3,he4⟩

theorem corner_curl (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (hu : IsSU2Mat U) (hw : IsSU2Mat W) (hn : ¬ Commute U (W * W))
    {q : ℝ} {B : Potential n} (hl : Lifts q (corners a b hu hw) 0 B) :
    curl B a b 0 ≠ 0 := by
  obtain ⟨he1,he2,he3,he4⟩ := corner_edges hab ha hb hu hw hl
  exact fun h => split_obstruction he1 he2 he3 he4
    (cancel_unitary (adjoint_unitary hu) _) (path_noncommute hu hn)
    ((curl_zero_iff B a b 0).mp h)

/-- Jednoparametrowa rodzina cechowań. Druga droga jest połowieniem
obrotu 2t, pierwsza wykorzystuje inną oś obrotu. -/
def plateGauge (a b : Fin 3) (t : ℝ) : Gauge n :=
  corners a b (hopf_su2 north_unit t) (hopf_su2 tilt_unit t)

theorem plate_noncommute {t : ℝ} (hp : 0 < t) (ht : t < Real.pi / 2) :
    ¬ Commute (hopfRot t north) (hopfRot t tilt * hopfRot t tilt) := by
  rw [hopf_add tilt_unit]
  exact rotations_noncommute
    (Real.sin_pos_of_pos_of_lt_pi hp (by linarith)).ne'
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

/-- Obstrukcja na każdym torusie o dwóch różnych kierunkach długości ≥ 2.
Nie ma wymogu stosowania tej samej gałęzi na różnych łączach. -/
theorem pure_gauge_gap (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    {t q : ℝ} (hp : 0 < t) (ht : t < Real.pi / 2) (hq : q ≠ 0) :
    (∃ B : Potential n, Lifts q (plateGauge a b t) 0 B) ∧
    ∀ B : Potential n, Lifts q (plateGauge a b t) 0 B →
      (∀ i j x, plaquette (project q B) i j x = 1) ∧
      curl B a b 0 ≠ 0 ∧ 0 < energy B := by
  refine ⟨lift_exists hq _ _, fun B hB => ?_⟩
  have h := corner_curl hab ha hb _ _ (plate_noncommute hp ht) hB
  exact ⟨lift_pure_plaquette hB, h, energy_pos_of_curl h⟩

end SeedCore.V5.BchA
