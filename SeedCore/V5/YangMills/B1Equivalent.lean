import SeedCore.V5.YangMills.B1Rate

/-!
Strong and weak formulations on the same phase space. Testing all
variations gives the actual derivative of the colored momentum, not
just its component parallel to a chosen axis. This file uses unit
electric coupling in lattice units.
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1Bridge

variable {n : Fin 3 → ℕ}


variable [∀ a, NeZero (n a)] {c : Couplings} {z : ℝ → Phase n}

def describes (c : Couplings) (z : ℝ → Phase n) : Prop :=
  B1Restrict.Canonical c.lam c.v c.m c.r c.gY 1
    (fun t => (z t).1.1) (fun t => unpack (z t).2.1)
    (fun t => asMatrices (z t).1.2.1) (fun t => asMatrices (z t).2.2)
    (fun t => (z t).1.2.2)

theorem spin_iff (c : Couplings) (s : Phase n) (w : DoubletField n) :
    B1Restrict.spinHamilton (energy c s.1.1 (unpack s.2.1)
        (asMatrices s.1.2.1) (asMatrices s.2.2)) s.1.2.2 w ↔
      w = (-Complex.I) • dirac c s.1 :=
  B1Restrict.full_spin_iff _ _ _ _ _ _ _ _ _ _ (scalar_alg _) _ _

theorem fields_deriv (h : describes c z) (t : ℝ) :
    HasDerivAt (fun s => (z s).1) (fieldsSpeed c (z t).1 (z t).2) t := by
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,(derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩⟩
  · apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro x
    have hh := mrate.mpr (h.linkVelocity t a x)
    rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] at hh
    exact hh
  · apply hasDerivAt_pi.mpr
    intro x
    exact color_deriv_iff.mpr (mrate.mpr (h.higgsVelocity t x))
  · obtain ⟨w,hw,he⟩ := h.spin t
    rw [(spin_iff c (z t) w).mp he] at hw
    exact hw

theorem mom_deriv (h : describes c z) (t : ℝ) :
    HasDerivAt (fun s => (z s).2) (force c (z t).1) t := by
  apply weak_derivative.mpr
  rintro ⟨K,D⟩
  obtain ⟨γ,hγ⟩ := B1Restrict.leftPath_exists (h.group t) (unpack_alg K)
  obtain ⟨d,hd,hf⟩ := h.force t (unpack K) (unpack_alg K) γ hγ
  obtain ⟨d',hd',hf'⟩ := h.source t (asMatrices D) (scalar_alg D)
  rw [hd.unique (left_rate c (z t) K hγ),one_mul] at hf
  rw [hd'.unique (scalar_rate c (z t) (h.group t) D),neg_neg] at hf'
  exact hf.add hf'

theorem weak_strong (h : describes c z) : Evolves c z :=
  fun t => (fields_deriv h t).prodMk (mom_deriv h t)

theorem strong_weak (hp : ∀ t, physical (z t).1.1) (h : Evolves c z) : describes c z := by
  have hd (t) := (derivative_prod_iff _ _ _).mp (h t)
  have hw (t) := (derivative_prod_iff _ _ _).mp (hd t).1
  have hh (t) := (derivative_prod_iff _ _ _).mp (hw t).2
  refine ⟨hp,fun _ => unpack_alg _,fun _ => scalar_alg _,fun _ => scalar_alg _,
    ?_,?_,?_,?_,?_⟩
  · intro t a x
    rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]
    exact mrate.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hw t).1 a) x)
  · intro t x
    exact mrate.mp (color_deriv_iff.mp (hasDerivAt_pi.mp (hh t).1 x))
  · intro t
    exact ⟨_,(hh t).2,(spin_iff c (z t) _).mpr rfl⟩
  · intro t K hK γ hγ
    let K' : Electric n := fun a x => ⟨K a x,hK a x⟩
    refine ⟨_,left_rate c (z t) K' hγ,?_⟩
    have hf := weak_derivative.mp (hd t).2 (K',0)
    simp only [electric_pair] at hf
    rw [one_mul]
    exact hf
  · intro t D hD
    let D' : Scalar n := fun x => ⟨D x,hD x⟩
    refine ⟨_,scalar_rate c (z t) (hp t) D',?_⟩
    have hf := weak_derivative.mp (hd t).2 (0,D')
    simp only [scalar_pair] at hf
    rw [neg_neg]
    exact hf

theorem canonical_iff :
    describes c z ↔ (∀ t, physical (z t).1.1) ∧ Evolves c z :=
  ⟨fun h => ⟨h.group,weak_strong h⟩,fun h => strong_weak h.1 h.2⟩

end SeedCore.V5.B1Bridge
