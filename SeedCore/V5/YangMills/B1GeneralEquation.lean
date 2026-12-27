import SeedCore.V5.YangMills.B1GeneralRate

/-! No transverse test is dropped in either direction of the equivalence. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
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

namespace SeedCore.V5.B1General

variable {n : Fin 3 → ℕ}

open B1Restrict.Regular (C11 smooth_pair_lip compose_clm_smooth)
open Set Metric
variable [∀ a, NeZero (n a)] {W : Links n → ℝ}
open B1Bridge
open B1Change (delta delta_pair vel Solves)

variable {c : Couplings} {z : ℝ → Phase n}

theorem spin_iff (W : Links n → ℝ) (c : Couplings) (s : Phase n) (w : DoubletField n) :
    B1Restrict.spinHamilton (H c W s.1.1 (unpack s.2.1)
        (asMatrices s.1.2.1) (asMatrices s.2.2)) s.1.2.2 w ↔
      w = (-Complex.I) • dirac c s.1 :=
  B1Restrict.full_spin_iff _ _ _ _ _ _ _ _ _ _ (scalar_alg _) _ _

theorem fields_deriv (h : motion c W 1 z) (t : ℝ) :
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
    rw [(spin_iff W c (z t) w).mp he] at hw
    exact hw

theorem mom_deriv (hP : C11 (correction W)) (h : motion c W 1 z) (t : ℝ) :
    HasDerivAt (fun s => (z s).2) (acceleration c W (z t).1) t := by
  apply weak_derivative.mpr
  rintro ⟨K,D⟩
  obtain ⟨γ,hγ⟩ := B1Restrict.leftPath_exists (h.group t) (unpack_alg K)
  obtain ⟨d,hd,hf⟩ := h.force t (unpack K) (unpack_alg K) γ hγ
  obtain ⟨d',hd',hf'⟩ := h.source t (asMatrices D) (scalar_alg D)
  rw [hd.unique (left_rate hP c (z t) K hγ),one_mul] at hf
  rw [hd'.unique (scalar_rate W c (z t) (h.group t) D),neg_neg] at hf'
  exact hf.add hf'

theorem weak_strong (hP : C11 (correction W)) (h : motion c W 1 z) : Solves c (correction W) z :=
  fun t => (fields_deriv h t).prodMk (mom_deriv hP h t)

theorem strong_weak (hP : C11 (correction W)) (hp : ∀ t, physical (z t).1.1) (h : Solves c (correction W) z) : motion c W 1 z := by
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
    exact ⟨_,(hh t).2,(spin_iff W c (z t) _).mpr rfl⟩
  · intro t K hK γ hγ
    let K' : Electric n := fun a x => ⟨K a x,hK a x⟩
    refine ⟨_,left_rate hP c (z t) K' hγ,?_⟩
    have hf := weak_derivative.mp (hd t).2 (K',0)
    simp only [electric_pair] at hf
    rw [one_mul]
    exact hf
  · intro t D hD
    let D' : Scalar n := fun x => ⟨D x,hD x⟩
    refine ⟨_,scalar_rate W c (z t) (hp t) D',?_⟩
    have hf := weak_derivative.mp (hd t).2 (0,D')
    simp only [scalar_pair] at hf
    rw [neg_neg]
    exact hf

theorem canonical_iff (hP : C11 (correction W)) :
    motion c W 1 z ↔ (∀ t, physical (z t).1.1) ∧ Solves c (correction W) z :=
  ⟨fun h => ⟨h.group,weak_strong hP h⟩,fun h => strong_weak hP h.1 h.2⟩

theorem conjugacy {q : ℝ} (hq : q ≠ 0) (hP : C11 (correction (rescale q W))) :
    motion c W q z ↔
      (∀ t, Physical (z t)) ∧ Solves (units q c) (correction (rescale q W))
        (fun t => dilate q (z t)) := by
  rw [scale_iff hq,div_self hq,canonical_iff hP]
  rfl

end SeedCore.V5.B1General
