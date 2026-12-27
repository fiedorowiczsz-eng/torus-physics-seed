import SeedCore.V5.Witness.PairNReflectFlow
import SeedCore.V5.Witness.PairNAlignment
import SeedCore.V5.Witness.PairNHuge

/-!
# Silna neutralność obu świadków

Dla jednorodnej w kierunku 2 warstwy podajemy wynik mocniejszy od
zachowania całkowitego ładunku i od więzu Gaussa. W każdym węźle obie
gęstości są równe przez cały czas, cały izospin materii znika, a źródło
elektryczne jest podwojonym prądem jednej z linii w kierunku 2.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.PairN

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1Restrict

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q : ℝ} {B : LinkArray n}

structure LocalNeutral (u : SeedPair) (q : ℝ) (P D : ℝ → DiracField n)
    (A E : ℝ → LinkArray n) : Prop where
  mirror : ∀ t, reflectSpin (P t) = D t
  equal : ∀ t x, diracDensity (P t x) = diracDensity (D t x)
  charge : ∀ t x, jrChargeDensity u q (paired u P D t x) = 0
  colour : ∀ t x K, IsSu2Alg K → colourDensity K (paired u P D t x) = 0
  divergence_zero : ∀ t x, divergence (E t) x = 0
  transverse : ∀ t i x, i ≠ 2 → A t i x = 0 ∧ E t i x = 0
  doubled : ∀ t i x, jrChargeCurrent u 0 q (embed u q (A t)) (paired u P D t) i x =
    (if i = 2 then 2 * q * diracWilsonCurrent 0 q (A t) (D t) i x else 0)

variable {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}

omit [∀ a, NeZero (n a)] in
theorem reflected_components {C : LinkArray n} (hc : reflectLinks C = C)
    (i : Fin 3) (x : Sites n) (hi : i ≠ 2) : C i x = 0 := by
  have hh := congrFun (congrFun hc i) x
  rw [reflectLinks, ite_eq_right hi] at hh
  linarith

theorem layer_reflected : reflectSpin (layerP (n := n)) = layerD := by
  funext x
  by_cases hx : x 0 = 0 <;> simp [reflectSpin, sigma_z, layerP, layerD, layer, hx, pole]

theorem layer_along : Along (layerP (n := n)) ∧ Along (layerD (n := n)) := by
  constructor <;> intro x <;> simp [layerP,layerD,layer,before]

theorem Solution.local_neutral (hu : normSq u = 1) (h : Solution u q B P D A E)
    (hb : AlongLinks B) (hf : reflectLinks B = B) : LocalNeutral u q P D A E := by
  have hd : Along (D 0) := by rw [h.initD]; exact layer_along.2
  have hp : Along (P 0) := by rw [h.initP]; exact layer_along.1
  have ha : AlongLinks (A 0) := by rwa [h.initA]
  have he : AlongLinks (E 0) := by rw [h.initE]; exact fun _ _ => rfl
  have ht := along_time h.two hd hp ha he
  have hm := reflected_fixed h.two hd hp ha he (by rw [h.initP,h.initD,layer_reflected])
    (by rwa [h.initA]) (by rw [h.initE]; funext i x; simp [reflectLinks])
  have heq (t) (x) : diracDensity (P t x) = diracDensity (D t x) := by
    rw [← (hm t).1, reflect_density]
  have hq₀ (t) (x) : jrChargeDensity u q (paired u P D t x) = 0 := by
    rw [paired, join, jrChargeDensity_mix hu, heq, sub_self, mul_zero]
  refine ⟨fun t => (hm t).1, heq, hq₀, ?_, ?_, ?_, ?_⟩
  · intro t x K hK
    rw [paired, (h.split t).density hu x K hK, join, colour_axis hu, heq,
      sub_self, mul_zero]
  · intro t x
    simpa only [jrGauss,hq₀,Pi.zero_apply,mul_zero,sub_zero] using congrFun (h.gauss t) x
  · intro t i x hi
    exact ⟨reflected_components (hm t).2.2.1 i x hi, reflected_components (hm t).2.2.2 i x hi⟩
  · intro t i x
    have hc := reflected_current q (A t) (ht t).2.1 i x
    rw [(hm t).2.2.1, (hm t).1, reflectLinks] at hc
    rw [paired, jrCharge_twoSpecies hu, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      twoSpeciesCurrent]
    by_cases hi : i = 2
    · rw [ite_eq_left hi] at hc ⊢
      rw [hc]
      ring
    · rw [ite_eq_right hi] at hc ⊢
      rw [hc]
      ring

theorem Solution.local_zero (hu : normSq u = 1)
    (h : Solution u q 0 P D A E) : LocalNeutral u q P D A E :=
  h.local_neutral hu (fun _ _ => rfl) (by funext i x; simp [reflectLinks])

theorem Solution.local_sheet (hu : normSq u = 1) {c : ℝ}
    (h : Solution u q (sheet c) P D A E) : LocalNeutral u q P D A E := by
  refine h.local_neutral hu ?_ ?_
  · intro a x
    simp [sheet,before]
  · funext i x
    by_cases hi : i = 2 <;> simp [reflectLinks,sheet,hi]

end SeedCore.V5.PairN
