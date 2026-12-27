import SeedCore.V5.LiePotential.BchAProbeBounds
import SeedCore.V5.LiePotential.BchALocal

/-!
# Kiedy istnieją podniesienia zbieżne do identyczności?

Dopuszczamy dowolny filtr parametrów. Wystarczą granice w dwóch
ustalonych wejściach. Zbieżność samych cechowań do jedynki jest
potrzebna tylko w kierunku wystarczającym dla wszystkich wejść.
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

namespace Displacement

open Mirror (X Y X_spec Y_spec)
open SeedCore.V5.B1Restrict (axis_self)
variable {u v w : SeedPair} {q : ℝ}

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {g : Gauge n}
  {A B : Potential n} {i : Fin 3} {x : Sites n}

open Filter
open scoped Topology
variable {D : Type*} {l : Filter D} {G : D → Gauge n} {P Q : D → Potential n}

theorem close (hp : Tendsto P l (𝓝 (probe n q u))) :
    ∀ᶠ z in l, ∀ i x, shiftSq q u (P z) i x < Real.pi^2 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun x => ?_
  have hc : Continuous (fun A : Potential n => shiftSq q u A i x) := by
    simp only [shiftSq,lengthSq,trPair_color]
    fun_prop
  have he : shiftSq q u (probe n q u) i x < Real.pi^2 := by
    simp [shiftSq,lengthSq,trPair,sq_pos_of_pos Real.pi_pos]
  exact ((hc.tendsto (probe n q u)).comp hp).eventually (gt_mem_nhds he)

theorem eventually_global (hq : q ≠ 0) (hp : Tendsto P l (𝓝 (probe n q X)))
    (hr : Tendsto Q l (𝓝 (probe n q Y)))
    (hl : ∀ᶠ z in l, Lifts q (G z) (probe n q X) (P z) ∧ Lifts q (G z) (probe n q Y) (Q z)) :
    ∀ᶠ z in l, ∀ y, (G z).val y = (G z).val 0 := by
  filter_upwards [close hp,close hr,hl] with z hA hB hL
  exact (small_iff hq _).mp ⟨_,_,hL.1,hL.2,fun i x => ⟨hA i x,hB i x⟩⟩

theorem two_iff (hq : q ≠ 0) (l : Filter D) (G : D → Gauge n) :
    (∃ P Q : D → Potential n,
      Tendsto P l (𝓝 (probe n q X)) ∧ Tendsto Q l (𝓝 (probe n q Y)) ∧
        ∀ᶠ z in l, Lifts q (G z) (probe n q X) (P z) ∧ Lifts q (G z) (probe n q Y) (Q z)) ↔
      ∀ᶠ z in l, ∀ y, (G z).val y = (G z).val 0 := by
  constructor
  · rintro ⟨P,Q,hp,hr,hl⟩
    exact eventually_global hq hp hr hl
  · intro h
    refine ⟨fun _ => probe n q X,fun _ => probe n q Y,tendsto_const_nhds,tendsto_const_nhds,?_⟩
    filter_upwards [h] with z hz
    have same {u : SeedPair} (hu : normSq u = 1) :
        Lifts q (G z) (probe n q u) (probe n q u) := by
      funext i x
      simp only [project,probe_link hu hq,nonAbelianGaugeTransform,Matrix.mul_one,
        hz,((G z).unitary 0).2]
    exact ⟨same X_spec.1,same Y_spec.1⟩

def rotate (g : Gauge n) (A : Potential n) : Potential n :=
  fun i x => adjMap (g.unitary 0) (A i x)

theorem rotate_limit (hG : Tendsto G l (𝓝 (identityGauge n))) (A : Potential n) :
    Tendsto (fun z => rotate (G z) A) l (𝓝 A) := by
  have hc : Continuous (fun g : Gauge n => rotate g A) := by
    have hg : Continuous (fun g : Gauge n => g.val 0) :=
      (continuous_apply _).comp continuous_subtypeVal
    refine continuous_pi fun i => continuous_pi fun x => ?_
    apply Continuous.subtype_mk
    exact (hg.matrix_mul continuous_const).matrix_mul hg.matrix_conjTranspose
  have hid : rotate (identityGauge n) A = A := by
    funext i x
    apply Subtype.ext
    change (1 : Mat2) * (A i x).val * (1 : Mat2)ᴴ = _
    simp
  have h := (hc.tendsto (identityGauge n)).comp hG
  rw [hid] at h
  exact h

theorem rotate_lifts (hg : ∀ y, g.val y = g.val 0) (q : ℝ) (A : Potential n) :
    Lifts q g A (rotate g A) := by
  funext i x
  change link q (adj (g.unitary 0) (A i x)) =
    g.val x * link q (A i x) * (g.val (after i x))ᴴ
  rw [link_conjugate,hg x,hg (after i x)]

/-- Zbieżność punktowa, bez regularności względem potencjałów, prawa
składania i ograniczeń energii. Równanie można spełniać dopiero od
pewnego miejsca, nawet zależnego od wejścia. -/
theorem family_iff (hq : q ≠ 0) (hG : Tendsto G l (𝓝 (identityGauge n))) :
    (∃ F : D → Potential n → Potential n, ∀ A,
      Tendsto (fun z => F z A) l (𝓝 A) ∧ ∀ᶠ z in l, Lifts q (G z) A (F z A)) ↔
      ∀ᶠ z in l, ∀ y, (G z).val y = (G z).val 0 := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨hp,hp'⟩ := hF (probe n q X)
    obtain ⟨hr,hr'⟩ := hF (probe n q Y)
    exact eventually_global hq hp hr (hp'.and hr')
  · intro h
    refine ⟨fun z => rotate (G z),fun A => ⟨rotate_limit hG A,?_⟩⟩
    filter_upwards [h] with z hz
    exact rotate_lifts hz q A

end Displacement

end SeedCore.V5.BchA
