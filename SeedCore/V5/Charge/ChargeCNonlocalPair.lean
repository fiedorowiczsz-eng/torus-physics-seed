import SeedCore.V5.Charge.ChargeCNonlocal
import SeedCore.V5.Charge.ChargeCObservableExact

/-!
# Przypadek jednej komórki dla nielokalnego włożenia

Zachowanie liczby cząstek na stanach dopuszczalnych zapobiega
zniknięciu różniczki na rodzinie punktowo neutralnej. Wniosek
nie wymaga równości prądów. Istnienie odrębnej mapy zachowującej
prąd wynika następnie z samych krotności ładunków.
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

variable {ι : Type} [Fintype ι] {d : Model ι} {q : ℝ}

/-- Przy niezerowej normie różniczki nie może pozostać tylko jeden
ze znaków. Każda jej niezerowa składowa ma wagę q lub −q. -/
theorem neutral_tangent_pair {F : DiracSpinor → ι → IsoSpinor}
    (hq : q ≠ 0) (h0 : F 0 = 0) (hd : DifferentiableAt ℝ F 0)
    (hφ : ∀ t p i, F (phase q t • p) i = phase (d.Q i) t • F p i)
    (he : ∀ p, d.weight * ∑ i, d.Q i * jrDensity (F p i) = 0)
    (hn : ∀ p, d.weight * ∑ i, jrDensity (F p i) = 2 * diracDensity p) :
    (∃ i, d.Q i = -q) ∧ (∃ j, d.Q j = q) := by
  let p : DiracSpinor := ((1,0),0)
  let Y := fun i => tangentBranch F i p
  have hp : diracDensity p = 1 := by norm_num [p,diracDensity,normSq]
  have hw : d.weight * ∑ i, d.Q i * jrDensity (Y i) = 0 := by
    simpa only [zero_mul] using tangent_density (s := 0) (d := d) h0 hd
      (fun v => by rw [he,zero_mul]) p
  have hv : d.weight * ∑ i, jrDensity (Y i) = 2 := by
    simpa only [one_mul,hp,mul_one] using
      tangent_density (s := 2) (d := {d with Q := fun _ => 1}) h0 hd
        (fun v => by simpa only [one_mul] using hn v) p
  have hboth (s : ℝ) (hs : s ≠ 0) (ht : ∀ i, Y i ≠ 0 → d.Q i = s) : False := by
    have hh (i : ι) : d.Q i * jrDensity (Y i) = s * jrDensity (Y i) := by
      by_cases hy : Y i = 0
      · simp [hy,(density_zero_iff _).mpr rfl]
      rw [ht i hy]
    simp only [hh,← Finset.mul_sum,mul_left_comm d.weight s,hv] at hw
    exact (mul_ne_zero hs two_ne_zero) hw
  have ha (i : ι) (hi : Y i ≠ 0) : d.Q i = q ∨ d.Q i = -q :=
    (tangent_phase h0 hd hφ i).sign hi
  constructor
  · by_contra hm
    exact hboth q hq fun i hi => (ha i hi).resolve_right (fun h => hm ⟨i,h⟩)
  · by_contra hm
    exact hboth (-q) (neg_ne_zero.mpr hq) fun i hi =>
      (ha i hi).resolve_left (fun h => hm ⟨i,h⟩)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {F : State2 n → World n ι}

theorem NonlocalLift.single_pair [Subsingleton (Sites n)] (h : NonlocalLift d q F)
    (hq : q ≠ 0) (hn : ∀ s, OnGauss q s → particles d (F s) = pairNumber s.1.2 s.1.1) :
    (∃ i, d.Q i = -q) ∧ (∃ j, d.Q j = q) := by
  obtain ⟨E,he⟩ := dipole_exists q (0 : Sites n) 0
  apply neutral_tangent_pair (d := d) (F := dipoleTrace F 0 0 E 0)
    hq (h.trace_zero 0) (h.trace_regular 0) (h.trace_phase he 0)
  · intro p
    rw [(h.trace_law he 0 p).2,sub_self,mul_zero]
  · intro p
    have hh := hn (dipoleState 0 0 E p) (he.gauss p)
    simp only [particles,SeedCore.V5.B1YM.number,single_sum _ (0 : Sites n)] at hh
    refine hh.trans ?_
    rw [pairNumber,dipoleState,point_number,point_number,conjugate_density,two_mul]

/-- Oba rozmiary w jednej formule. Prawa strona jest taka sama
jak w przypadku lokalnego zachowania prądu bez regularności. -/
theorem NonlocalLift.observable_exists (h : NonlocalLift d q F) (hq : q ≠ 0)
    (hn : ∀ s, OnGauss q s → particles d (F s) = pairNumber s.1.2 s.1.1)
    (Φ : Scalar n) : ∃ G, CurrentLift d q Φ G := by
  by_cases hs : Subsingleton (Sites n)
  · exact (single_current_lift_iff d hq Φ).mpr (h.single_pair hq hn)
  have he : ∃ x y : Sites n, x ≠ y := by
    by_contra! hxy
    exact hs ⟨hxy⟩
  obtain ⟨x,y,hxy⟩ := he
  exact (current_lift_exact d hq hxy Φ).mpr (h.multiplicities hq hxy)

end SeedCore.V5.ChargeC
