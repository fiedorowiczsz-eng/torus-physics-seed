import SeedCore.V5.Charge.ChargeCTwoEnds
import SeedCore.V5.Charge.ChargeCSphereBound

/-!
# Pary na cyklu długości dwa

Na tym samym węźle zmieniamy parametr cechowania wprowadzony
w przesunięciu początku potencjału. Nie zakładamy, że podniesienie
samo przeplata to cechowanie.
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

variable {ι : Type} [Fintype ι] {d : Model ι} {q : ℝ} {a : Fin 3}
variable {n : Fin 3 → ℕ} [∀ b, NeZero (n b)] {x y : Sites n}
variable {F : SiteEncoding n ι} {Φ : Scalar n}

structure TwoCycle (a : Fin 3) (x y : Sites n) : Prop where
  ne : x ≠ y
  out : after a x = y
  back : after a y = x

omit [Fintype ι] in
theorem short_cycle (h : Fintype.card (Sites n) < 3) (hxy : x ≠ y) :
    ∃ a : Fin 3, TwoCycle a x y := by
  have two (z : Sites n) : z = x ∨ z = y := by
    by_contra! hz
    have hi : Function.Injective (![x,y,z] : Fin 3 → Sites n) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hxy,hxy.symm,hz.1,hz.2,Ne.symm hz.1,Ne.symm hz.2]
    have hc := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin] at hc
    exact h.not_ge hc
  obtain ⟨b,hb⟩ := nonloop_at hxy x
  have he := (two (after b x)).resolve_left hb
  refine ⟨b,hxy,he,(two (after b y)).resolve_right (fun hy => hxy ?_)⟩
  have hh := congrArg (before b) (he.trans hy.symm)
  rwa [before_after,before_after] at hh

theorem Observables.cycle_pair (h : Observables d q Φ F) (hq : q ≠ 0)
    (hc : TwoCycle a x y) {X Y : IsoSpinor} (hxy : Cancel X Y) (t : ℝ) :
    pairing d.weight (turnFamily d.Q t (F x X)) (backImage d q a (F y) Y) =
      (jrInner (turnDW q t X) Y).re := by
  let V := onSpin (kineticStep a) Y
  have hv : Cancel X V := by simpa only [Cancel,V,onSpin,kinetic_density] using hxy
  let P := packet x y (X 0) (V 0)
  let D := packet x y (X 1) (V 1)
  have hx : ![P x,D x] = X := by simp only [P,D,packet,ite_true,as_pair]
  have hy : ![P y,D y] = V := by
    simp only [P,D,packet,ite_eq_right hc.ne.symm,ite_true,as_pair]
  obtain ⟨E,hg⟩ := packet_gauss hc.ne q hv
  have hp := h.matches (P := P) (D := D) hg a y
  have hm := h.matches (P := P) (D := D) hg a x
  rw [hc.out,hx,hy] at hm
  rw [hc.back,hx,hy] at hp
  exact matched_pair (F := F x) (G := F y) hq hp hm.reverse t

theorem Observables.cycle_bound (h : Observables d q Φ F)
    (hc : TwoCycle a x y) {X Y : IsoSpinor} (hxy : Cancel X Y) :
    magnitude d.weight (F x X) + magnitude d.weight (backImage d q a (F y) Y) ≤
      jrDensity X + jrDensity Y := by
  let V := onSpin (kineticStep a) Y
  have hv : Cancel X V := by simpa only [Cancel,V,onSpin,kinetic_density] using hxy
  have he := h.ends hc.ne hv
  have hn : jrDensity V = jrDensity Y := by simp only [V,jrDensity,onSpin,kinetic_density]
  rw [hn] at he
  rw [backImage,kinetic_many_norm,← he]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (fibre_pick_le d.Q q (F y V)) d.positive.le) _

theorem CurrentLift.ends_law (h : CurrentLift d q Φ F) (hxy : x ≠ y) (X : IsoSpinor) :
    (∑ i, (charge (F x X i)).val) = 0 ∧
    d.weight * ∑ i, d.Q i * jrDensity (F x X i) = q * (diracDensity (X 1) - diracDensity (X 0)) := by
  let P := packet x y (X 0) (X 1)
  let D := packet x y (X 1) (X 0)
  have hx : ![P x,D x] = X := by simp only [P,D,packet,ite_true,as_pair]
  obtain ⟨E,hg⟩ := packet_gauss hxy q (X := X) (Y := reverseDW X)
    (by simp [Cancel,reverseDW,add_comm])
  obtain ⟨hc,he⟩ := h.law P D E hg
  constructor
  · have hs : d.weight • (∑ i, (charge (F x X i)).val) = (0 : Mat2) := by
      simpa [gaussSU,covDivE,bracket,dataWorld,onData,hx] using hc x
    exact (smul_right_inj d.positive.ne').mp (hs.trans (smul_zero d.weight).symm)
  · have hh := (sub_eq_zero.mp (he x)).symm.trans (sub_eq_zero.mp (congrFun hg x))
    simp only [dataWorld,onData,hx] at hh
    simpa only [packet,ite_true] using hh

end SeedCore.V5.ChargeC
