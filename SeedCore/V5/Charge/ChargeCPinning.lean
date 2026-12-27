import SeedCore.V5.Charge.ChargeCFlavourBonds

/-!
# Symetria skupiona w jednym węźle przy niezmienionych łączach

Nie ma nietrywialnej operacji na całym zestawie smaków w pojedynczym
węźle, zachowującej energię przy wszystkich fizycznych łączach.
Porównujemy rzeczywiste amplitudy z przodu i z tyłu. Ich różnica
rozdziela wektory niezależnie od masy, Wilsona i Yukawy.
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

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem bond_null (r : ℝ) (a : Fin 3) (Y : IsoSpinor) :
    jrBond r a 1 0 Y = 0 ∧ jrBond r a 1 Y 0 = 0 := by
  have he : onSpin (hop r 1 a) (0 : IsoSpinor) = 0 := by
    simpa using onSpin_scale (hop_linear r 1 a) 0 (0 : IsoSpinor)
  rw [jrBond,jrBond,actSpinor_one,actSpinor_one,he]
  simp [jrInner,diracInner,pairInner]

/-- Testujemy każdy smak niezależnym stanem sąsiada. -/
theorem bond_sum_separates {r : ℝ} {a : Fin 3} {X Z : Multiplet ι}
    (hp : ∀ Y, bondSum r a X Y = bondSum r a Z Y)
    (hm : ∀ Y, bondSum r a Y X = bondSum r a Y Z) : X = Z := by
  classical
  funext i
  apply real_separates
  intro W
  obtain ⟨Y,rfl⟩ := difference_onto r a W
  let V : Multiplet ι := fun j => if j = i then Y else 0
  have he (P : Multiplet ι) : bondSum r a P V = (jrInner (P i) (onSpin (hop r 1 a) Y)).re ∧
      bondSum r a V P = (jrInner (P i) (onSpin (hop r (-1) a) Y)).re := by
    constructor
    · rw [bondSum,Finset.sum_eq_single i]
      · simp only [V,ite_true,jrBond,actSpinor_one]
      · intro j _ hj
        simp [V,hj,(bond_null r a _).2]
      · simp
    · rw [bondSum,Finset.sum_eq_single i]
      · rw [show V i = Y from ite_eq_left rfl,← Complex.conj_re (jrBond r a 1 Y (P i)),
          ← Complex.star_def,jrBond_adj,conjTranspose_one,actSpinor_one]
      · intro j _ hj
        simp [V,hj,(bond_null r a _).1]
      · simp
  rw [jr_sub,jr_sub,Complex.sub_re,Complex.sub_re,← (he X).1,← (he X).2,
    ← (he Z).1,← (he Z).2,hp,hm]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d : Model ι} {Φ : Scalar n}

def siteMap (F : Sites n → Multiplet ι → Multiplet ι) (Ψ : ι → DoubletField n)
    (i : ι) (x : Sites n) : IsoSpinor := F x (fun j => Ψ j x) i

theorem pinned_identity {x y : Sites n} (hxy : x ≠ y)
    {F : Sites n → Multiplet ι → Multiplet ι}
    (hfix : ∀ z, z ≠ x → ∀ X, F z X = X)
    (he : ∀ U : Links n, (∀ a z, IsSU2Mat (U a z)) → ∀ Ψ : ι → DoubletField n,
      vEnergy d ((U,Φ),0,siteMap F Ψ) = vEnergy d ((U,Φ),0,Ψ))
    (X : Multiplet ι) : F x X = X := by
  obtain ⟨a,ha⟩ := nonloop_at hxy x
  have hb : before a x ≠ x :=
    fun e => ha ((congrArg (after a) e.symm).trans (after_before _ _))
  apply bond_sum_separates (r := d.c.r) (a := a)
  · intro Y
    let Ψ : ι → DoubletField n := fun i z => if z = x then X i else Y i
    have h := bond_sum_eq (fun U hu => he U hu Ψ) a x
    simpa only [siteMap,Ψ,ite_true,ite_eq_right ha,hfix _ ha] using h
  · intro Y
    let Ψ : ι → DoubletField n := fun i z => if z = x then X i else Y i
    have h := bond_sum_eq (fun U hu => he U hu Ψ) a (before a x)
    simpa only [siteMap,Ψ,after_before,ite_true,ite_eq_right hb,hfix _ hb] using h

end SeedCore.V5.ChargeC
