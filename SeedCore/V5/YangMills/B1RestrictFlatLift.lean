import SeedCore.V5.YangMills.B1RestrictTransport
import SeedCore.V5.YangMills.B1RestrictVelocity

/-!
# Od jednostkowych plakietek do rzeczywistej płaskości

Dla łączy stabilizujących tę samą oś, jednostkowość wszystkich plakietek
jest warunkiem koniecznym i wystarczającym istnienia rzeczywistego
przedstawiciela o zerowym strumieniu. Ustalona ciągła droga nie zmienia
liczb nawinięć, gdy plakietki pozostają stałe.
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
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q : ℝ}

def compactFlat (U : NonAbelianLinks n 2) : Prop :=
  ∀ a b x, plaquette U a b x = 1

def linkAngles (q : ℝ) (A : LinkArray n) : Transport.Angles n :=
  fun i x => ((q * A i x : ℝ) : Real.Angle)

theorem compactFlat_angles_iff (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) :
    compactFlat (embed u q A) ↔ Transport.flat (linkAngles q A) := by
  unfold compactFlat Transport.flat
  have hz : hopfRot 0 u = 1 := by simp [hopfRot]
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun x => ?_
  rw [plaquette_embed hu, ← hz, hopf_eq_iff_mod hu, ← Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  simp only [flux, mul_sub, mul_add, Real.Angle.coe_sub, Real.Angle.coe_add,
    Real.Angle.coe_zero, linkAngles, zero_add, sub_eq_iff_eq_add]

theorem flat_embeds (hu : normSq u = 1) (q : ℝ) {A : LinkArray n} (hf : flux A = 0) :
    compactFlat (embed u q A) := by
  intro i j x
  rw [plaquette_embed hu, hf]
  simp [hopfRot]

/-- Kryterium w chwili początkowej. Nie trzeba wybierać gałęzi na
poszczególnych łączach ani zakładać zerowych holonomii torusa. -/
theorem flat_representative_iff (hu : normSq u = 1) (hq : q ≠ 0)
    {U : NonAbelianLinks n 2}
    (hU : ∀ a x, IsSU2Mat (U a x) ∧ U a x * blochHiggs u * (U a x)ᴴ = blochHiggs u) :
    (∃ B : LinkArray n, embed u q B = U ∧ flux B = 0) ↔ compactFlat U := by
  constructor
  · rintro ⟨B,rfl,hB⟩
    exact flat_embeds hu q hB
  · intro h
    obtain ⟨A,hA⟩ := embed_surjective hu hq U hU
    rw [← hA, compactFlat_angles_iff hu] at h
    refine ⟨Transport.representative (linkAngles q A) q, ?_, Transport.representative_flat _ _⟩
    rw [← hA]
    funext a x
    rw [embed, embed, hopf_eq_iff_mod hu, ← Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    exact Transport.representative_angle h hq a x

theorem continuous_flux_slice {A : ℝ → LinkArray n} (hc : Continuous A) (i : Fin 3) :
    Continuous (fun t => flux (A t) i) := by
  have he (j : Fin 3) (y : Sites n) : Continuous (fun t => A t j y) :=
    (continuous_apply y).comp ((continuous_apply j).comp hc)
  exact continuous_pi fun j => continuous_pi fun x =>
    (((he i x).add (he j (after i x))).sub (he i (after j x))).sub (he j x)

/-- Stałe plakietki na ciągłej drodze wymuszają stały strumień rzeczywisty.
Wartość początkowa może być dowolna. -/
theorem fixed_plaquettes_iff (hu : normSq u = 1) (hq : q ≠ 0)
    {A : ℝ → LinkArray n} (hc : Continuous A) :
    (∀ t a b x, plaquette (embed u q (A t)) a b x = plaquette (embed u q (A 0)) a b x) ↔
      ∀ t, flux (A t) = flux (A 0) := by
  constructor
  · intro h t
    funext a
    have hh : (fun s => flux (A s) a) = fun _ : ℝ => flux (A 0) a := by
      refine continuous_lift_unique hu hq (continuous_flux_slice hc a) continuous_const rfl ?_
      intro s
      funext b x
      simp only [embed]
      simpa only [plaquette_embed hu] using h s a b x
    exact congrFun hh t
  · intro h t a b x
    rw [plaquette_embed hu, plaquette_embed hu, h]

theorem real_flat_path_iff (hu : normSq u = 1) (hq : q ≠ 0)
    {A : ℝ → LinkArray n} (hc : Continuous A) :
    (∀ t, flux (A t) = 0) ↔
      flux (A 0) = 0 ∧ ∀ t, compactFlat (embed u q (A t)) := by
  constructor
  · intro h
    exact ⟨h 0, fun t => flat_embeds hu q (h t)⟩
  · rintro ⟨hf,h⟩ t
    exact ((fixed_plaquettes_iff hu hq hc).mp (fun s a b x =>
      (h s a b x).trans (h 0 a b x).symm) t).trans hf

end SeedCore.V5.B1Restrict
