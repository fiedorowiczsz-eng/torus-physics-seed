import SeedCore.V5.Charge.ChargeCNonlocalPair

/-!
# Regularne włożenie wierne na całym State2

Ustalamy jedynie U = I, Φ, zerowe pędy nieabelowe oraz przenosimy
A,E bez zmian. Wymagamy także równości liczby i źródła Maxwella.
Porównanie z warunkami NonlocalLift nie korzysta z tej ostatniej równości.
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
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {d : Model ι} {q : ℝ} {F : State2 n → World n ι} {Φ : Scalar n}

/-- Pełne dane wejściowe SEED z dowolnymi rzeczywistymi A,E.
Wszystkie równości obserwabli są wymagane także poza więzami.
Regularność dotyczy tylko składowych materii w jednym punkcie.
Nie wymagamy lokalności ani zgodności z równaniem ruchu. -/
structure RegularCode (d : Model ι) (q : ℝ) (Φ : Scalar n) (F : State2 n → World n ι) : Prop
    extends StateCode d q F where
  regular : ∀ z, DifferentiableAt ℝ (matterAt F z) 0
  fields : ∀ s, (F s).1.1 = ((fun _ _ => 1),Φ) ∧ (F s).1.2.1 = s.2.1 ∧
    (F s).2 = (0,s.2.2)
  number : ∀ s, particles d (F s) = pairNumber s.1.2 s.1.1
  electric : ∀ s, currentR d (F s).1 = q • twoSpeciesCurrent d.c.r q s.2.1 s.1.1 s.1.2

omit [∀ a, NeZero (n a)] in
theorem particles_vacuum {w : World n ι} (h : particles d w = 0) : w.1.2.2 = 0 := by
  have he := (mul_eq_zero.mp h).resolve_left d.positive.ne'
  funext i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => number_nonneg (w.1.2.2 j))).mp he i (Finset.mem_univ _)
  by_contra hn
  exact (jrTotalNorm_pos hn).ne' hz

theorem RegularCode.nonlocal_lift (h : RegularCode d q Φ F) : NonlocalLift d q F := by
  have hz : (F 0).1.2.2 = 0 := particles_vacuum (d := d) (by
    rw [h.number]
    simp [pairNumber,(spin_zero_iff _).mpr rfl])
  refine ⟨fun z => ?_,h.regular,fun s => (h.law s).mpr,?_,?_,?_⟩
  · funext i
    rw [matterAt,hz]
    rfl
  · intro s _ z
    rw [(h.fields s).2.2]
  · intro s _ z
    simp [BosonBalance,(h.fields s).2.2,covDivE,bracket]
  · intro s _ z t i
    rw [matterAt,h.gauge]
    rfl

theorem RegularCode.observable_exists (h : RegularCode d q Φ F) (hq : q ≠ 0) :
    ∃ G, CurrentLift d q Φ G :=
  h.nonlocal_lift.observable_exists hq (fun s _ => h.number s) Φ

theorem RegularCode.four_le (h : RegularCode d q Φ F) (hq : q ≠ 0)
    {x y : Sites n} (hxy : x ≠ y) : 4 ≤ Fintype.card ι :=
  h.nonlocal_lift.four_le hq hxy

/-- Osadzenie pojedynczych danych lokalnych w kolejności P,D.
W typie State2 pola D,P występują w odwrotnej kolejności. -/
def readPair (z : Sites n) : State2 n →ₗ[ℝ] IsoSpinor where
  toFun s := ![s.1.2 z,s.1.1 z]
  map_add' s t := by funext i; fin_cases i <;> rfl
  map_smul' t s := by funext i; fin_cases i <;> rfl

def siteWorld (G : IsoSpinor → Multiplet ι) (Φ : Scalar n) (s : State2 n) : World n ι :=
  dataWorld (fun _ => G) Φ s.1.2 s.1.1 s.2.1 s.2.2

variable {G : IsoSpinor → Multiplet ι}

omit [Fintype ι] [∀ a, NeZero (n a)] in
theorem siteWorld_injective (hi : Function.Injective G) (Φ : Scalar n) :
    Function.Injective (siteWorld G Φ) := by
  intro s t h
  have he (z : Sites n) : readPair z s = readPair z t :=
    hi (funext fun i => congrArg (fun w : World n ι => w.1.2.2 i z) h)
  exact Prod.ext (Prod.ext (funext fun z => congrFun (he z) 1) (funext fun z => congrFun (he z) 0))
    (Prod.ext (congrArg (fun w : World n ι => w.1.2.1) h) (congrArg (fun w : World n ι => w.2.2) h))

omit [Fintype ι] in
theorem siteWorld_gauge (hg : ∀ t X i, G (turnDW q t X) i = phase (d.Q i) t • G X i)
    (Φ : Scalar n) (χ : Sites n → ℝ) (s : State2 n) :
    siteWorld G Φ (phaseState q χ s) = phaseWorld d χ (siteWorld G Φ s) :=
  Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun i => funext fun z =>
    hg (χ z) (readPair z s) i))) rfl

omit [Fintype ι] [∀ a, NeZero (n a)] in
theorem siteWorld_regular (hl : ∃ L : IsoSpinor →ₗ[ℝ] Multiplet ι, ∀ X, L X = G X)
    (Φ : Scalar n) (z : Sites n) : DifferentiableAt ℝ (matterAt (siteWorld G Φ) z) 0 := by
  obtain ⟨L,hL⟩ := hl
  rw [← funext hL]
  exact (L.comp (readPair z)).toContinuousLinearMap.differentiableAt

omit [∀ a, NeZero (n a)] in
theorem placement_injective (hl : ∃ L : IsoSpinor →ₗ[ℝ] Multiplet ι, ∀ X, L X = G X)
    (hn : ∀ X, d.weight * ∑ i, jrDensity (G X i) = jrDensity X) :
    Function.Injective G := by
  obtain ⟨L,hL⟩ := hl
  intro X Y h
  have he : G (X-Y) = 0 := by rw [← hL,map_sub,hL,hL,h,sub_self]
  have hv := hn (X-Y)
  rw [he] at hv
  apply sub_eq_zero.mp
  apply (density_zero_iff _).mp
  simpa only [Pi.zero_apply,(density_zero_iff _).mpr rfl,Finset.sum_const_zero,mul_zero]
    using hv.symm

theorem siteWorld_code (hl : ∃ L : IsoSpinor →ₗ[ℝ] Multiplet ι, ∀ X, L X = G X)
    (hg : ∀ t X i, G (turnDW q t X) i = phase (d.Q i) t • G X i)
    (hn : ∀ X, d.weight * ∑ i, jrDensity (G X i) = jrDensity X)
    (he : ∀ X, d.weight * ∑ i, d.Q i * jrDensity (G X i) =
      q * (diracDensity (X 1) - diracDensity (X 0)))
    (hw : CurrentLift d q Φ (fun _ => G))
    (hc : ∀ s, currentR d (siteWorld G Φ s).1 =
      q • twoSpeciesCurrent d.c.r q s.2.1 s.1.1 s.1.2) :
    RegularCode d q Φ (siteWorld G Φ) := by
  refine ⟨⟨siteWorld_injective (placement_injective hl hn) Φ,siteWorld_gauge hg Φ,?_⟩,
    siteWorld_regular hl Φ,fun _ => ⟨rfl,rfl,rfl⟩,?_,hc⟩
  · intro s
    constructor
    · intro h
      funext z
      have hy := h.2 z
      simp only [gaussR,siteWorld,dataWorld,onData,he,Matrix.cons_val_zero,
        Matrix.cons_val_one] at hy
      exact hy
    · exact fun hs => hw.law s.1.2 s.1.1 s.2.2 hs
  · intro s
    rw [siteWorld,particles_local,Finset.mul_sum,pairNumber,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [fibre_self,hn,jrDensity,Fin.sum_univ_two]
    rfl

end SeedCore.V5.ChargeC
