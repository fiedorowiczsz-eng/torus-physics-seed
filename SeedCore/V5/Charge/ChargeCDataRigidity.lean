import SeedCore.V5.Charge.ChargeCDipoles
import SeedCore.V5.Charge.ChargeCPadding

/-!
# Liniowość i zgodność cechowania z dwóch obserwabli DW

Żądamy jedynie poprawnej całkowitej liczby i poprawnego prądu
elektrycznego na wszystkich dopuszczalnych danych. Wnioski
dotyczą wszystkich lokalnych amplitud bez ograniczenia normy.
Nie musimy zakładać prawa Gaussa dla obrazu.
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
variable {F : SiteEncoding n ι} {d : Model ι} {q : ℝ} {Φ : Scalar n}
variable {a : Fin 3} {x : Sites n}

theorem Observables.matches (h : Observables d q Φ F) {P D : DiracField n}
    {E : LinkArray n} (hg : twoSpeciesGauss q D P E = 0) (a : Fin 3) (x : Sites n) :
    MatchesLink d q 1 a (F x ![P x,D x])
      (F (after a x) ![P (after a x),D (after a x)])
      ![P x,D x] ![P (after a x),D (after a x)] := by
  intro t
  let A := fun (_ : Fin 3) (_ : Sites n) => t
  have he := congrFun (congrFun (h.electric P D E hg A) a) x
  simp only [dataWorld,signal_JR,Pi.smul_apply,smul_eq_mul,twoSpeciesCurrent] at he
  change _ = linkSignal (-q) (diracInner (P x) (hop d.c.r 1 a (P (after a x)))) (A a x) +
    linkSignal q (diracInner (D x) (hop d.c.r 1 a (D (after a x)))) (A a x)
  rw [signal_DW,signal_DW]
  exact he.trans (by ring)

theorem Observables.fits (h : Observables d q Φ F)
    (h3 : 3 ≤ Fintype.card (Sites n)) (hx : x ≠ after a x) :
    Fits d q 1 a (F (after a x)) (F x) := by
  intro X Y
  obtain ⟨P,D,E,hg,rfl,rfl⟩ := arbitrary_ends h3 hx q X Y
  exact h.matches hg a x

theorem Observables.link_fit (h : Observables d q Φ F)
    (h3 : 3 ≤ Fintype.card (Sites n)) (x : Sites n) :
    ∃ a : Fin 3, LinkFit d q a (F x) (F (before a x)) (F (after a x)) := by
  obtain ⟨y,hxy,_⟩ := third_site h3 x x
  obtain ⟨a,ha⟩ := nonloop_at hxy x
  have hb : before a x ≠ after a (before a x) := by
    rw [after_before]
    exact fun he => ha ((congrArg (after a) he).symm.trans (after_before a x))
  have hi := h.fits h3 hb
  rw [after_before] at hi
  exact ⟨a,h.bound h3 x,h.bound h3 _,h.bound h3 _,hi,
    fun X Y => (h.fits h3 ha.symm Y X).reverse⟩

theorem Observables.linear (h : Observables d q Φ F) (hq : q ≠ 0)
    (h3 : 3 ≤ Fintype.card (Sites n)) (x : Sites n) :
    ∃ L : IsoSpinor →ₗ[ℝ] Multiplet ι, ∀ X, L X = F x X := by
  obtain ⟨_,hf⟩ := h.link_fit h3 x
  exact hf.linear hq

theorem Observables.gauge (h : Observables d q Φ F) (hq : q ≠ 0)
    (h3 : 3 ≤ Fintype.card (Sites n)) (x : Sites n) (t : ℝ) (X : IsoSpinor) (i : ι) :
    F x (turnDW q t X) i = phase (d.Q i) t • F x X i := by
  obtain ⟨_,hf⟩ := h.link_fit h3 x
  exact hf.phase hq t X i

end SeedCore.V5.ChargeC
