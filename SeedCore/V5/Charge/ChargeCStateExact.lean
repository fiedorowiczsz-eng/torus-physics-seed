import SeedCore.V5.Charge.ChargeCOrbitMap

/-!
# Dokładne kryterium włożenia pełnych danych bez hipotez regularności

Warunek na dodatnie i ujemne ładunki oraz ich wspólne okresy jest
konieczny i wystarczający. Wystarczy istnienie jednego stanu świata
z abelowym Gaussem i właściwym stabilizatorem stałych cechowań.
W konstrukcji otrzymujemy oba więzy, wszystkie lokalne parametry,
zachowane A i E oraz dowolnie zadane pola U i Φ. Nie wyprowadzamy
stąd zachowania prądów, energii wejściowej ani zgodności przepływów.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {ι : Type} {n : Fin 3 → ℕ} {d : Model ι} {q : ℝ} (G : SignedGroups d q)

def SignedGroups.world (U : Links n) (Φ : Scalar n) (s : State2 n) : World n ι :=
  (((U,Φ),s.2.1,fun i x => G.encode (s.1.1 x,s.1.2 x) i),0,s.2.2)

theorem SignedGroups.world_injective (U : Links n) (Φ : Scalar n) :
    Function.Injective (G.world U Φ) := by
  intro s z h
  have he (x : Sites n) : (s.1.1 x,s.1.2 x) = (z.1.1 x,z.1.2 x) :=
    G.injective (funext fun i => congrArg (fun w : World n ι => w.1.2.2 i x) h)
  exact Prod.ext (Prod.ext (funext fun x => congrArg Prod.fst (he x))
    (funext fun x => congrArg Prod.snd (he x)))
    (Prod.ext (congrArg (fun w : World n ι => w.1.2.1) h)
      (congrArg (fun w : World n ι => w.2.2) h))

variable [Fintype ι] [∀ a, NeZero (n a)]

theorem SignedGroups.world_gauss (U : Links n) (Φ : Scalar n) (s : State2 n) :
    (∀ x, gaussSU d (G.world U Φ s) x = 0) ∧
      gaussR d (G.world U Φ s) = twoSpeciesGauss q s.1.1 s.1.2 s.2.2 := by
  constructor
  · intro x
    simp [SignedGroups.world,gaussSU,covDivE,bracket,G.neutral]
  · funext x
    simp only [SignedGroups.world,gaussR,G.density,twoSpeciesGauss]

theorem SignedGroups.world_code (U : Links n) (Φ : Scalar n) :
    StateCode d q (G.world U Φ) := by
  refine ⟨G.world_injective U Φ,?_,?_⟩
  · intro χ s
    exact Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun i => funext fun x =>
      G.covariant (χ x) (s.1.1 x,s.1.2 x) i))) rfl
  · intro s
    obtain ⟨hc,he⟩ := G.world_gauss U Φ s
    rw [Law,and_iff_right hc,he]
    exact ⟨fun h => funext h,fun h x => congrFun h x⟩

/-- Kryterium niezależne od rozmiaru kraty i parametrów JR. -/
theorem state_code_iff (d : Model ι) (hq : q ≠ 0) :
    (∃ F : State2 n → World n ι, StateCode d q F) ↔ PeriodSupport d q := by
  refine ⟨fun ⟨_,h⟩ => h.support hq,fun h => ?_⟩
  obtain ⟨B⟩ := h.groups hq
  exact ⟨_,B.world_code (fun _ _ => 1) 0⟩

/-- Na danym stanie nie wymagamy cechowania lokalnego, nieabelowego
więzu ani jakiejkolwiek szczególnej postaci pól i pędów w obrazie. -/
def OneOrbit (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (d : Model ι) (q : ℝ) : Prop :=
  ∃ w : World n ι, (∀ z, gaussR d w z = 0) ∧
    ∀ t, phaseWorld d (fun _ => t) w = w ↔ phase q t = 1

theorem one_orbit_iff (d : Model ι) (hq : q ≠ 0) :
    OneOrbit n d q ↔ PeriodSupport d q := by
  classical
  constructor
  · rintro ⟨w,hg,hp⟩
    have hh : phaseWorld d (fun _ => Real.pi / q) w ≠ w := by
      intro he
      have hz := (hp _).mp he
      simp [phase,mul_div_cancel₀ _ hq,fourierPhase_eq,rot] at hz
      norm_num at hz
    obtain ⟨i,j,hij,hi,hj⟩ := orbit_partner hg hh
    refine ⟨Finset.univ.filter (fun k => w.1.2.2 k ≠ 0),
      ⟨i,by simp [hi],j,by simp [hj],hij⟩,fun t => ?_⟩
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using
      (phaseWorld_fixed d w t).symm.trans (hp t)
  · intro h
    obtain ⟨F,hF⟩ := (state_code_iff (n := n) d hq).mpr h
    let s : State2 n := (((fun _ => ((1,0),0)),(fun _ => ((1,0),0))),0,0)
    have hg : twoSpeciesGauss q s.1.1 s.1.2 s.2.2 = 0 := by
      funext z
      simp [s,twoSpeciesGauss,divergence,diff]
    have hn : s.1 ≠ 0 := by
      intro he
      have hh := congrArg (fun p : DiracField n × DiracField n => (p.1 0).1.1) he
      exact one_ne_zero (show (1 : ℂ) = 0 from hh)
    exact ⟨F s,((hF.law s).mpr hg).2,fun t => (phaseWorld_fixed d _ _).trans (hF.period hn t)⟩

theorem state_code_orbit_iff (d : Model ι) (hq : q ≠ 0) :
    (∃ F : State2 n → World n ι, StateCode d q F) ↔ OneOrbit n d q :=
  (state_code_iff d hq).trans (one_orbit_iff d hq).symm

end SeedCore.V5.ChargeC
