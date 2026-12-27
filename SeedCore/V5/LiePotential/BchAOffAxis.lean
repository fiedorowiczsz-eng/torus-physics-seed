import SeedCore.V5.LiePotential.BchAAxial
import SeedCore.V5.LiePotential.BchAPlate

/-!
# Granica symetrii U(1) poza sektorem osiowym

Dla każdej ustalonej osi u istnieje lokalne cechowanie w jej stabilizatorze
i pole leżące na innej osi v, dla którego każde podniesienie tego cechowania
podnosi energię. Oba kroki są zmianami ramy należącymi do grup jednoparametrowych.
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

open SeedCore.V5.B1Restrict (axis_self)
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]
variable {u v : SeedPair} {q t : ℝ} {a b : Fin 3}

theorem transverse_axis (hu : normSq u = 1) :
    ∃ v, normSq v = 1 ∧ ¬ Commute (blochHiggs u) (blochHiggs v) := by
  by_cases hn : Commute (blochHiggs u) (blochHiggs north)
  · refine ⟨tilt, tilt_unit, fun ht => ?_⟩
    have hz : fromSeed u = 0 := common_axis_zero hn ht
    have he : trPair (fromSeed u).val (fromSeed u).val = 1 := axis_self hu
    simp [hz, trPair] at he
  · exact ⟨north, north_unit, hn⟩

theorem transverse_turns (hu : normSq u = 1) (hv : normSq v = 1)
    (hn : ¬ Commute (blochHiggs u) (blochHiggs v)) (hp : 0 < t) (ht : t < Real.pi / 2) :
    ¬ Commute (hopfRot t u) (hopfRot t v * hopfRot t v) := by
  rw [hopf_add hv]
  intro h
  have h₁ := (Real.sin_pos_of_pos_of_lt_pi hp (by linarith)).ne'
  have h₂ : Real.sin (t+t) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  exact hn ((commute_hopf_iff hu h₁ _).mp ((commute_hopf_iff hv h₂ _).mp h).symm).symm

def localAngle (a b : Fin 3) (q t : ℝ) (x : Sites n) : ℝ :=
  if x a = 0 then 0 else if x b = 0 then t / q else 0

def backgroundAngle (a b : Fin 3) (q t : ℝ) (x : Sites n) : ℝ :=
  if x b = 0 then 0 else if x a = 0 then t / q else (t+t) / q

theorem factor_corners (hu : normSq u = 1) (hv : normSq v = 1)
    (hq : q ≠ 0) (t : ℝ) (a b : Fin 3) (x : Sites n) :
    (axialGauge hu q (localAngle a b q t)).val x *
      (axialGauge hv q (backgroundAngle a b q t)).val x =
      (corners a b (hopf_su2 hu t) (hopf_su2 hv t)).val x := by
  have hz (w : SeedPair) : hopfRot 0 w = 1 := by simp [hopfRot]
  by_cases ha : x a = 0 <;> by_cases hb : x b = 0 <;>
    simp [axialGauge, SeedCore.L5_HopfEmbedding.residual, localAngle, backgroundAngle, ha, hb,
      corners, mul_div_cancel₀ _ hq, hz, hopf_add hv, hopf_adj hu, hopf_adj hv]

theorem composition {g h k : Gauge n} (he : ∀ x, g.val x * h.val x = k.val x)
    {A B C : Potential n} (hh : Lifts q h A B) (hg : Lifts q g B C) : Lifts q k A C := by
  rw [Lifts] at hh hg ⊢
  rw [hg, hh]
  funext i x
  simp only [nonAbelianGaugeTransform, ← he, conjTranspose_mul, Matrix.mul_assoc]

/-- Brak symetrii na pełnej przestrzeni zachodzi nawet wtedy, gdy dane
początkowe są samym rzeczywistym gradientem na jednej innej osi. -/
theorem residual_obstruction (hu : normSq u = 1) (hq : q ≠ 0)
    (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b) (hp : 0 < t) (ht : t < Real.pi / 2) :
    ∃ v, normSq v = 1 ∧
      let A : Potential n := axialField v (gaugeLinks (backgroundAngle a b q t) 0)
      let g := axialGauge hu q (localAngle a b q t)
      energy A = 0 ∧ (∃ B, Lifts q g A B) ∧ ∀ B, Lifts q g A B → 0 < energy B := by
  obtain ⟨v,hv,hn⟩ := transverse_axis hu
  have hz : axialField (n := n) v 0 = 0 := by funext i x; simp [axialField]
  obtain ⟨hl,_,he⟩ := axial_symmetry (n := n) hv q (backgroundAngle a b q t) 0
  rw [hz] at hl he
  refine ⟨v, hv, he.trans energy_zero, lift_exists hq _ _, fun B hB => ?_⟩
  have hk := composition (factor_corners (n := n) hu hv hq t a b) hl hB
  exact energy_pos_of_curl
    (corner_curl hab ha hb _ _ (transverse_turns hu hv hn hp ht) hk)

end SeedCore.V5.BchA
