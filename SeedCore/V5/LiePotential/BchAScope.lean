import SeedCore.V5.LiePotential.BchAPlate
import SeedCore.V5.YangMills.B1RestrictNoGo

/-!
# Klasyfikacja rozmiarów kraty bez założeń o regularności podniesień

Czyste cechowania dają przeszkodę dokładnie od dwóch nietrywialnych
kierunków. Na pierścieniu z dwiema osiami długości jeden testujemy także
pętle własne. Tylko na jednym węźle każda zmiana ramy daje symetrię.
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

open SeedCore.V5.B1Restrict (other_axis)

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]
variable {a b : Fin 3} {U W : Mat2}

theorem collapsed (ha : n a = 1) (x : Sites n) : after a x = x := by
  funext i
  by_cases h : i = a
  · subst i
    apply Fin.ext
    have := (x a).isLt
    have := (after a x a).isLt
    omega
  · exact Function.update_of_ne h _ _

theorem single_site (hn : ∀ i, n i = 1) (x : Sites n) : x = 0 := by
  funext i
  apply Fin.ext
  have := (x i).isLt
  have := hn i
  rw [Pi.zero_apply, Fin.val_zero]
  omega

/-- Rzeczywista granica testu samą orbitą zera. Przy jednym kierunku
nietrywialnym można wyzerować logarytmy na wszystkich pętlach własnych. -/
theorem pure_lift_iff {q : ℝ} (hq : q ≠ 0) :
    (∀ g : Gauge n, ∃ B, Lifts q g 0 B ∧ energy B = 0) ↔
      ∀ a b, 1 < n a → 1 < n b → a = b := by
  constructor
  · intro h a b ha hb
    by_contra hab
    obtain ⟨B,hB,hz⟩ := h (plateGauge a b (Real.pi / 4))
    have hgap := (pure_gauge_gap hab ha hb (by positivity : 0 < Real.pi / 4)
      (by linarith [Real.pi_pos]) hq).2 B hB
    exact hgap.2.2.ne' hz
  · intro hn g
    obtain ⟨A,hA⟩ := lift_exists hq g 0
    let B : Potential n := fun i x => if n i = 1 then 0 else A i x
    refine ⟨B, ?_, (energy_zero_iff B).mpr ?_⟩
    · funext i x
      by_cases hi : n i = 1
      · simp [project, B, hi, nonAbelianGaugeTransform, collapsed hi, link_zero, (g.unitary x).2]
      · simpa only [project, B, ite_eq_right hi] using congrFun (congrFun hA i) x
    · intro i j x
      by_cases hi : n i = 1
      · simp [curl, B, hi, collapsed hi]
      by_cases hj : n j = 1
      · simp [curl, B, hj, collapsed hj]
      have h := hn i j (by have := NeZero.ne (n i); omega)
        (by have := NeZero.ne (n j); omega)
      subst j
      simp [curl]

def wall (b : Fin 3) (hu : IsSU2Mat U) : Gauge n :=
  ⟨fun x => if x b = 0 then 1 else U, by
    intro x
    dsimp only
    split
    · simp [IsSU2Mat]
    · exact hu⟩

/-- Gdy a jest pętlą własną, zerowa rotacja wymusza tę samą macierz
potencjału na sąsiednich pętlach. Lokalne sprzężenie potrafi je rozróżnić. -/
theorem loop_gap (ha : n a = 1) (hb : 1 < n b) (hu : IsSU2Mat U)
    (hn : ¬ Commute U W) {q : ℝ} {X : Color} (hx : link q X = W)
    {B : Potential n} (hl : Lifts q (wall b hu) (fun _ _ => X) B) :
    0 < energy B := by
  apply energy_pos_of_curl (a := a) (b := b) (x := 0)
  intro h
  have he := (curl_zero_iff B a b 0).mp h
  rw [collapsed ha, add_left_inj] at he
  have h₀ : link q (B a 0) = W := by
    simpa [project, wall, nonAbelianGaugeTransform, collapsed ha, hx] using
      congrFun (congrFun hl a) 0
  have h₁ : link q (B a (after b 0)) = U * W * Uᴴ := by
    simpa [project, wall, nonAbelianGaugeTransform, collapsed ha, coord_ne hb, hx] using
      congrFun (congrFun hl a) (after b 0)
  rw [he, h₁] at h₀
  apply hn
  change U * W = W * U
  rw [← Matrix.mul_one (U * W), ← hu.1, ← Matrix.mul_assoc, h₀]

/-- Brak cechowania lokalnego zachowującego energię w całej przestrzeni.
Nie zakładamy, że podniesienie wynika z działania grupowego. -/
theorem energy_lift_iff (q : ℝ) :
    (∀ (g : Gauge n) (A : Potential n), ∃ B, Lifts q g A B ∧ energy B = energy A) ↔
      ∀ i, n i = 1 := by
  constructor
  · intro h b
    by_contra h₁
    have hb : 1 < n b := by have := NeZero.ne (n b); omega
    let t := Real.pi / 2
    have hsin : Real.sin t ≠ 0 := by simp [t]
    have hn := rotations_noncommute hsin hsin
    have hu := hopf_su2 north_unit t
    by_cases hq : q = 0
    · obtain ⟨B,hB,_⟩ := h (wall b hu) 0
      have he := congrFun (congrFun hB b) 0
      simp [project, hq, link_neutral, nonAbelianGaugeTransform, wall, coord_ne hb] at he
      have hU := congrArg Matrix.conjTranspose he
      simp only [conjTranspose_conjTranspose, conjTranspose_one] at hU
      exact hn (by rw [← hU]; exact Commute.one_left _)
    obtain ⟨a,hab⟩ := other_axis b
    have he := (pure_lift_iff (n := n) hq).mp (by
      intro g
      simpa only [energy_zero] using h g 0)
    have ha : n a = 1 := by
      by_contra hne
      exact hab (he b a hb (by have := NeZero.ne (n a); omega))
    obtain ⟨X,hx⟩ := link_surjective hq (hopf_su2 tilt_unit t)
    obtain ⟨B,hB,henergy⟩ := h (wall b hu) (fun _ _ => X)
    have hz : energy (n := n) (fun _ _ => X) = 0 := by
      apply (energy_zero_iff _).mpr
      simp [curl]
    exact (loop_gap ha hb hu hn hx hB).ne' (henergy.trans hz)
  · intro hn g A
    exact global_lift q g (fun x => congrArg g.val (single_site hn x)) A

end SeedCore.V5.BchA
