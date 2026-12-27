import SeedCore.V5.Charge.ChargeCDipoleCurve

/-!
# Krotności bez ograniczenia zasięgu mapy

Włożenie może odczytywać cały stan DW, w tym pole elektryczne.
Dolna granica wymaga zgodności dywergencji, a w części SU(2)
tylko znoszenia się bozonowych składników prawa Gaussa.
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

open SeedCore.L4_DiracKramersAndWilsonSelection.Kramers (T)

variable {ι : Type} {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def matterAt (F : State2 n → World n ι) (z : Sites n) (s : State2 n) : ι → IsoSpinor :=
  fun i => (F s).1.2.2 i z

def OnGauss (q : ℝ) (s : State2 n) : Prop :=
  twoSpeciesGauss q s.1.1 s.1.2 s.2.2 = 0

def BosonBalance (w : World n ι) (z : Sites n) : Prop :=
  covDivE w.1.1.1 w.2.1.1 z = (bracket (w.1.1.2 z) (w.2.1.2 z)).val

variable [Fintype ι]

/-- Brak warunku lokalności, injektywności i zachowania liczby.
Wystarczy różniczkować w próżni samą materię, a na dopuszczalnych
stanach wymagać obu więzów, zgodności ze stałymi fazami i warunków
na źródła bozonowe. A, U i Φ mogą zależeć od całego wejścia. -/
structure NonlocalLift (d : Model ι) (q : ℝ) (F : State2 n → World n ι) : Prop where
  vacuum : ∀ z, matterAt F z 0 = 0
  regular : ∀ z, DifferentiableAt ℝ (matterAt F z) 0
  law : ∀ s, OnGauss q s → Law d (F s)
  electric : ∀ s, OnGauss q s → ∀ z, divergence (F s).2.2 z = divergence s.2.2 z
  balance : ∀ s, OnGauss q s → ∀ z, BosonBalance (F s) z
  constant : ∀ s, OnGauss q s → ∀ z t i,
    matterAt F z (phaseState q (fun _ => t) s) i = phase (d.Q i) t • matterAt F z s i

variable {F : State2 n → World n ι} {d : Model ι} {q : ℝ} {x y : Sites n} {E : LinkArray n}

theorem NonlocalLift.equations (h : NonlocalLift d q F) {s : State2 n} (hs : OnGauss q s)
    (z : Sites n) :
    (∑ i, (charge (matterAt F z s i)).val) = 0 ∧
    d.weight * ∑ i, d.Q i * jrDensity (matterAt F z s i) =
      q * (diracDensity (s.1.1 z) - diracDensity (s.1.2 z)) := by
  obtain ⟨hc,he⟩ := h.law s hs
  constructor
  · have hh := hc z
    have hb := h.balance s hs z
    unfold BosonBalance at hb
    rw [gaussSU,hb,sub_self,zero_sub,neg_eq_zero] at hh
    exact (smul_right_inj d.positive.ne').mp (hh.trans (smul_zero d.weight).symm)
  · exact (sub_eq_zero.mp (he z)).symm.trans
      ((h.electric s hs z).trans (sub_eq_zero.mp (congrFun hs z)))

def dipoleTrace (F : State2 n → World n ι) (x y : Sites n) (E : LinkArray n)
    (z : Sites n) (p : DiracSpinor) : ι → IsoSpinor := matterAt F z (dipoleState x y E p)

theorem NonlocalLift.trace_zero (h : NonlocalLift d q F) (z : Sites n) :
    dipoleTrace F x y E z 0 = 0 := by rw [dipoleTrace,dipole_zero,h.vacuum]

theorem NonlocalLift.trace_regular (h : NonlocalLift d q F) (z : Sites n) :
    DifferentiableAt ℝ (dipoleTrace F x y E z) 0 := by
  have hd : DifferentiableAt ℝ (matterAt F z) (dipoleState x y E 0) := by
    rw [dipole_zero]
    exact h.regular z
  exact hd.comp 0 (dipole_regular x y E 0)

theorem NonlocalLift.trace_phase (h : NonlocalLift d q F) (he : DipoleSeed q x y E)
    (z : Sites n) (t : ℝ) (p : DiracSpinor) (i : ι) :
    dipoleTrace F x y E z (phase q t • p) i =
      phase (d.Q i) t • dipoleTrace F x y E z p i := by
  rw [dipoleTrace,dipole_phase]
  exact h.constant _ (he.gauss p) z t i

theorem NonlocalLift.trace_law (h : NonlocalLift d q F) (he : DipoleSeed q x y E)
    (z : Sites n) (p : DiracSpinor) :
    (∑ i, (charge (dipoleTrace F x y E z p i)).val) = 0 ∧
    d.weight * ∑ i, d.Q i * jrDensity (dipoleTrace F x y E z p i) =
      q * (diracDensity p * (if z = x then 1 else 0) -
        diracDensity p * (if z = y then 1 else 0)) := by
  obtain ⟨hc,hr⟩ := h.equations (s := dipoleState x y E p) (he.gauss p) z
  refine ⟨hc,hr.trans ?_⟩
  simp only [dipoleState,point_density,conjugate_density]

/-- Jeden dipol wystarcza do otrzymania obu krotności. Na końcu
ujemnym parametryzujemy tę samą rodzinę antyliniowo przez T. -/
theorem NonlocalLift.multiplicities (h : NonlocalLift d q F) (hq : q ≠ 0) (hxy : x ≠ y) :
    (∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q) ∧ (∃ i j, i ≠ j ∧ d.Q i = q ∧ d.Q j = q) := by
  obtain ⟨E,he⟩ := dipole_exists q x y
  constructor
  · have hz : T 0 = 0 := map_zero conjugateSpin
    apply differentiable_multiplicity (d := d) (F := fun p => dipoleTrace F x y E y (T p))
      (neg_ne_zero.mpr hq) (by rw [hz,h.trace_zero])
    · have hd : DifferentiableAt ℝ (dipoleTrace F x y E y) (conjugateSpin 0) := by
        rw [map_zero]
        exact h.trace_regular y
      exact hd.comp 0 conjugateSpin.toContinuousLinearMap.differentiableAt
    · intro t p i
      rw [conjugate_smul,phase_negate,star_star]
      exact h.trace_phase he y t (T p) i
    · exact fun p => (h.trace_law he y (T p)).1
    · intro p
      rw [(h.trace_law he y (T p)).2,conjugate_density,ite_eq_right hxy.symm,ite_eq_left rfl,
        mul_zero,mul_one,zero_sub,mul_neg,neg_mul]
  · apply differentiable_multiplicity (d := d) (F := dipoleTrace F x y E x)
      hq (h.trace_zero x) (h.trace_regular x) (h.trace_phase he x)
    · exact fun p => (h.trace_law he x p).1
    · intro p
      rw [(h.trace_law he x p).2,ite_eq_left rfl,ite_eq_right hxy,mul_one,mul_zero,sub_zero]

theorem NonlocalLift.four_le (h : NonlocalLift d q F) (hq : q ≠ 0) (hxy : x ≠ y) :
    4 ≤ Fintype.card ι :=
  four_indices (d := d) hq (h.multiplicities hq hxy).1 (h.multiplicities hq hxy).2

end SeedCore.V5.ChargeC
