import SeedCore.V5.Sector.SpinUAction

/-!
# Sprzężenie dwóch pełnych hamiltonianów

Każdy ładunek Qᵢ wnosi tę samą fazę na obu liniach koloru. Dzięki temu
inwolucja zachowuje działanie także dla dowolnych potencjałów rzeczywistych.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.Product
namespace SeedCore.V5.SpinU

theorem twist_onsite (m r : ℝ) (K : Mat2) (X : IsoSpinor) :
    onsite (-m) (-r) 0 (reflect K) (twist X) = twist (onsite m r 0 K X) := by
  have hb : onSpin betaSpin (twist X) = -twist (onSpin betaSpin X) := twist_mass .scalar X
  rw [onsite, onsite, hb, show -m + 3 * -r = -(m + 3*r) by ring]
  simp only [Complex.ofReal_zero, zero_smul, add_zero, Complex.ofReal_neg, neg_smul, smul_neg,
    neg_neg, twist_smul]

variable {ι : Type} {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Sprzężenie całego operatora, z obydwoma orientacjami skoku. -/
theorem refl_op (b : Mode) (m r y : ℝ) (U : Links n) (Φ : Scalar n) (X : DoubletField n) :
    op b (-m) (-r) (-y) (reflLinks U) (reflScalar Φ) (reflSpin X) =
      reflSpin (op b m r y U Φ X) := by
  funext x
  simp only [op, Pi.add_apply, jrDiracH_hopping, asMatrices, reflLinks, reflScalar, reflSpin,
    reflectC_val, twist_onsite, twist_onsiteY, ← reflect_dagger, twist_hop, twist_act,
    twist_smul, map_add, map_sum]

theorem refl_current (K : Mat2) (r : ℝ) (U : Links n) (X : DoubletField n) :
    jrCurrent (reflect K) (-r) (reflLinks U) (reflSpin X) = jrCurrent K r U X := by
  funext a x
  rw [jrCurrent_eval, jrCurrent_eval]
  simp only [reflLinks, reflSpin, ← reflect_mul, twist_bond]

theorem refl_number (r : ℝ) (U : Links n) (X : DoubletField n) :
    jrNumberCurrent (-r) (reflLinks U) (reflSpin X) = jrNumberCurrent r U X := by
  simpa only [jrNumberCurrent, reflect_one] using refl_current 1 r U X

omit [∀ a, NeZero (n a)] in
theorem refl_rev_linksAt [Fintype ι] (d : Model ι) (w : Config n ι) (i : ι) :
    linksAt (reverseModel d) (reflConfig w) i = reflLinks (linksAt d w i) :=
  refl_linksAt d w i

variable [Fintype ι]

theorem refl_spinH (d : Model ι) (w : Config n ι) (i : ι) :
    spinH (reverseModel d) (reflConfig w) i = reflSpin (spinH d w i) := by
  rw [spinH, reverse_y, refl_rev_linksAt]
  exact refl_op _ _ _ _ _ _ _

theorem refl_currentR (d : Model ι) (w : Config n ι) :
    currentR (reverseModel d) (reflConfig w) = currentR d w := by
  have hn (i : ι) :
      jrNumberCurrent (reverseModel d).c.r (linksAt (reverseModel d) (reflConfig w) i)
        ((reflConfig w).2.2 i) = jrNumberCurrent d.c.r (linksAt d w i) (w.2.2 i) := by
    rw [refl_rev_linksAt]
    exact refl_number _ _ _
  funext a x
  simp only [currentR, hn]
  rfl

theorem refl_matterTerm (d : Model ι) (w : Config n ι) (i : ι) :
    matterTerm (reverseModel d) (reflConfig w) i = matterTerm d w i := by
  unfold matterTerm
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [refl_spinH]
  exact congrArg Complex.re (twist_inner _ _)

/-- Niezmienniczość działania Wilsona wymaga unitarności macierzy σ₃.
Łącza U nadal są dowolnymi macierzami. -/
theorem refl_bosonic (c : Couplings) (w : Config n ι) :
    bosonic c (bare (reflConfig w)) = bosonic c (bare w) := by
  have hw : wilson (reflLinks w.1.1) = wilson w.1.1 := by
    let G : GaugeField n 2 := fun _ => Z
    have hu : ∀ x, IsUnitaryMat (G x) := fun _ => Z_unitary
    change wilson (nonAbelianGaugeTransform G w.1.1) = _
    simp only [wilson, wilsonPlaquetteAction_gauge_invariant G hu]
  have hd (a : Fin 3) (x : Sites n) :
      covariantDiff (reflLinks w.1.1) (reflScalar w.1.2) a x =
        reflect (covariantDiff w.1.1 w.1.2 a x) := by
    simp only [covariantDiff, reflLinks, reflScalar, reflectC_val, ← reflect_dagger,
      ← reflect_mul]
    exact conjugate_difference Z _ _
  have hs : spatial (reflLinks w.1.1) (reflScalar w.1.2) = spatial w.1.1 w.1.2 := by
    simp only [spatial, hd, ← reflect_dagger, reflect_pair]
  have hq : quartic c (reflScalar w.1.2) = quartic c w.1.2 := by
    simp only [quartic, reflScalar, reflectC_val, reflect_pair]
  simp only [bosonic, bare, reflConfig_apply, hw, hs, hq]

theorem refl_vEnergy (d : Model ι) (w : Config n ι) :
    vEnergy (reverseModel d) (reflConfig w) = vEnergy d w := by
  simp only [vEnergy, refl_bosonic, refl_matterTerm]
  rfl

theorem reverse_energy (d : Model ι) (s : World n ι) :
    energy (reverseModel d) (sigma s) = energy d s := by
  rw [energy, sigma_apply, kinetic, reflMom_metric, refl_vEnergy]
  rfl

/-- Niezmienniczość bez założenia osiowości, więzów ani unitarności U. -/
theorem sigma_energy {d : Model ι} (hm : d.c.m = 0) (hr : d.c.r = 0)
    (hy : d.c.gY = 0) (s : World n ι) :
    energy d (sigma s) = energy d s := by
  simpa only [reverse_eq hm hr hy] using reverse_energy d s

end SeedCore.V5.SpinU
