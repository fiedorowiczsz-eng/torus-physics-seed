import SeedCore.V5.Charge.ChargeCBackgroundEnergy
import SeedCore.V5.Charge.ChargeCUnified

/-!
# Próba użycia obrotu Higgsa jako drugiego czynnika w Product.vEnergy

Dla jednego smaku i każdego ustalonego Φ obrót hopfRot działający
tylko na fermiony, przy niezmienionych łączach U, musi zmienić energię
na pewnych danych, jeżeli sin θ ≠ 0. U można wybrać z sześciu prostych
konfiguracji fizycznych. Parametr jest stały na kracie, a = 0.
Obrót wraz z transformacją łączy w ramach samego SU(2) pozostaje legalny.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Rozwinięcie dotyczy obu trybów modelu i jego faktycznej wagi.
Masa oraz człon Wilsona pozostają w pierwszym składniku JR. -/
theorem one_flavour_energy (d : Model Unit) (U : Links n) (Φ : Scalar n) (Ψ : DoubletField n) :
    vEnergy d ((U,Φ),0,fun _ => Ψ) = bosonic d.c (U,Φ,0) + d.weight *
      (jrEnergy d.c.m d.c.r 0 U (asMatrices Φ) Ψ +
        ∑ x, (jrInner (Ψ x) (onsiteY d.mode (d.y ()) (Φ x) (Ψ x))).re) := by
  simp only [vEnergy,bare,Fintype.sum_unique,matterTerm,spinH,linksAt,parallel_product,
    product_zero_field,op,Pi.add_apply,jrInner_add,Complex.add_re,Finset.sum_add_distrib,jrEnergy]

/-- Brak założenia o komutowaniu F z grupą koloru. Tę własność
wymusza niezmienniczość części konfiguracyjnej energii. -/
theorem product_energy_colour (d : Model Unit) (a : Fin 3) (Φ : Scalar n)
    {F : Sites n → IsoSpinor → IsoSpinor}
    (ho : ∀ x, Function.Surjective (F x))
    (hu : ∀ x X Z, jrInner (F x X) (F x Z) = jrInner X Z)
    (he : ∀ M : Mat2, SixLinks M → ∀ Ψ : DoubletField n,
      vEnergy d ((probeLink n a M,Φ),0,fun _ x => F x (Ψ x)) =
        vEnergy d ((probeLink n a M,Φ),0,fun _ => Ψ))
    (x : Sites n) : ColourEquivariant (F x) := by
  apply ThreeGaps.colour (r := d.c.r) (a := a) _ ho hu x
  let V (Ψ : DoubletField n) :=
    ∑ y, (jrInner (Ψ y) (onsiteY d.mode (d.y ()) (Φ y) (Ψ y))).re
  apply offset_energy_gaps (m := d.c.m) (g := 0) (Φ := asMatrices Φ)
    (V := V) (C := fun _ => 0)
  intro M hm Ψ
  have h := he M hm Ψ
  rw [one_flavour_energy,one_flavour_energy] at h
  rw [add_zero,add_zero]
  exact mul_left_cancel₀ d.positive.ne' (add_left_cancel h)

/-- Każdy obrót o dwóch różnych fazach w ramie Higgsa zawodzi już
na zerowym potencjale abelowym. Pole ram u i samo Φ są dowolne. -/
theorem residual_changes_energy (d : Model Unit) (a : Fin 3) (Φ : Scalar n)
    {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1)
    {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    ∃ M : Mat2, SixLinks M ∧ (∀ b x, IsSU2Mat (probeLink n a M b x)) ∧
      ∃ Ψ : DoubletField n, vEnergy d ((probeLink n a M,Φ),0,
        fun _ x => isoActSpinor (hopfRot θ (u x)) (Ψ x)) ≠
        vEnergy d ((probeLink n a M,Φ),0,fun _ => Ψ) := by
  by_contra! h
  let F (x : Sites n) := isoActSpinor (hopfRot θ (u x))
  have hk (x : Sites n) : IsUnitaryMat (hopfRot θ (u x)) :=
    hopfRot_unitary θ (by rw [hu x]; exact one_ne_zero)
  have ho (x : Sites n) : Function.Surjective (F x) := by
    intro X
    refine ⟨isoActSpinor (hopfRot θ (u x))ᴴ X,?_⟩
    rw [show F x = isoActSpinor (hopfRot θ (u x)) from rfl,← actSpinor_mul,
      (hk x).2,actSpinor_one]
  have hc := product_energy_colour d a Φ ho (fun y => jrInner_unitary (hk y))
    (fun M hm => h M hm (probe_su2 n a hm.physical)) 0
  have hw := line_weights_eq hc (hu 0) (actSpinor_mix (hopf_in_frame (hu 0) θ))
  have hi := congrArg Complex.im hw
  simp [fourierPhase_eq,rot] at hi
  rw [← Complex.ofReal_sin,Complex.ofReal_re] at hi
  exact hθ (by linarith)

end SeedCore.V5.ChargeC
