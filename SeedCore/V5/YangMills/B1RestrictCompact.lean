import SeedCore.L5_JRCurrent

/-!
# Geometria łączy i jednoznaczność wyboru kąta

Zwartość dotyczy konfiguracji łączy, bez pędów i bez materii.
Odzyskanie strumienia rzeczywistego z argumentu plakietki wymaga wyboru gałęzi.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open Matrix

variable {n : Fin 3 → ℕ} {u : SeedPair}

/-- Norma każdego elementu macierzy unitarnej jest co najwyżej jeden. -/
theorem entry_le_one {M : Mat2} (hM : IsSU2Mat M) (i j : Fin 2) : ‖M i j‖ ≤ 1 := by
  have hc := congrFun (congrFun hM.1 j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hc
  have hsum : (∑ k, ‖M k j‖ ^ 2) = 1 := by
    have hr := congrArg Complex.re hc
    simp only [Complex.re_sum, Complex.one_re] at hr
    rw [← hr]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hi : ‖M i j‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖M k j‖) (Finset.mem_univ _)
  nlinarith [sq_nonneg (‖M i j‖ - 1)]

/-- Zwartość bez wprowadzania osobnej normy operatorowej na macierzach. -/
theorem su2_compact : IsCompact {M : Mat2 | IsSU2Mat M} := by
  have he : IsClosed {M : Mat2 | IsSU2Mat M} := by
    have h : Continuous (fun M : Mat2 => M) := continuous_id
    exact (isClosed_eq (h.matrix_conjTranspose.mul h) continuous_const).inter
      ((isClosed_eq (h.mul h.matrix_conjTranspose) continuous_const).inter
        (isClosed_eq h.matrix_det continuous_const))
  let C := {f : Fin 2 → Fin 2 → ℂ | ∀ i j, f i j ∈ Metric.closedBall (0 : ℂ) 1}
  have hC : IsCompact C :=
    isCompact_pi_infinite (s := fun _ : Fin 2 =>
      {g : Fin 2 → ℂ | ∀ j, g j ∈ Metric.closedBall (0 : ℂ) 1}) fun _ =>
      isCompact_pi_infinite (s := fun _ : Fin 2 => Metric.closedBall (0 : ℂ) 1)
        fun _ => isCompact_closedBall _ _
  have hf : Continuous (fun f : Fin 2 → Fin 2 → ℂ => Matrix.of f) := by
    refine continuous_matrix fun i j => ?_
    exact (continuous_apply j).comp (continuous_apply i)
  apply (hC.image hf).of_isClosed_subset he
  intro M hM
  refine ⟨fun i j => M i j, ?_, rfl⟩
  intro i j
  exact mem_closedBall_zero_iff.mpr (entry_le_one hM i j)

/-- Zwartość wszystkich konfiguracji SU(2), również poza stabilizatorem. -/
theorem links_compact (n : Fin 3 → ℕ) :
    IsCompact {U : NonAbelianLinks n 2 | ∀ a x, IsSU2Mat (U a x)} :=
  isCompact_pi_infinite (s := fun _ : Fin 3 => {f : Sites n → Mat2 | ∀ x, IsSU2Mat (f x)})
    fun _ => isCompact_pi_infinite (s := fun _ : Sites n => {M : Mat2 | IsSU2Mat M})
      fun _ => su2_compact

/-- Dla każdego q obraz potencjałów rzeczywistych jest zwarty. Przy q=0 to jeden punkt. -/
theorem embed_compact (hu : normSq u = 1) (q : ℝ) (n : Fin 3 → ℕ) :
    IsCompact (Set.range (embed (n := n) u q)) := by
  by_cases hq : q = 0
  · subst q
    have he : Set.range (embed (n := n) u 0) = {embed (n := n) u 0 0} := by
      ext U
      constructor
      · rintro ⟨A,rfl⟩
        exact Set.mem_singleton_iff.mpr (by funext a x; simp [embed])
      · intro h
        exact ⟨0, (Set.mem_singleton_iff.mp h).symm⟩
    rw [he]
    exact isCompact_singleton
  let S := Set.range (embedCircle hu)
  have hc : IsCompact S := isCompact_range (embedCircle_closed hu).continuous
  have he : Set.range (embed (n := n) u q) =
      {U : NonAbelianLinks n 2 | ∀ a x, U a x ∈ S} := by
    ext U
    unfold S
    rw [embedCircle_range hu]
    constructor
    · rintro ⟨A,rfl⟩
      exact embed_stabilizes hu q A
    · exact embed_surjective hu hq U
  rw [he]
  exact isCompact_pi_infinite (s := fun _ : Fin 3 =>
    {f : Sites n → Mat2 | ∀ x, f x ∈ S}) fun _ =>
      isCompact_pi_infinite (s := fun _ : Sites n => S) fun _ => hc

theorem hopf_continuous (u : SeedPair) : Continuous (fun θ : ℝ => hopfRot θ u) := by
  refine continuous_matrix fun i j => ?_
  simp only [hopfRot, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hc := Complex.continuous_ofReal.comp Real.continuous_cos
  have hs := Complex.continuous_ofReal.comp Real.continuous_sin
  exact (hc.mul continuous_const).add
    (((hs.mul continuous_const).div_const _).mul continuous_const)

theorem embed_continuous (u : SeedPair) (q : ℝ) :
    Continuous (embed (n := n) u q) := by
  refine continuous_pi fun a => continuous_pi fun x => ?_
  exact (hopf_continuous u).comp
    (continuous_const.mul ((continuous_apply x).comp (continuous_apply a)))

/-- Własność topologiczna silniejsza od braku iniekcji. Nawet przy dowolności
wyboru reprezentanta nie ma globalnej ciągłej sekcji na obrazie osadzenia. -/
theorem no_continuous_section [∀ a, NeZero (n a)] (hu : normSq u = 1)
    {q : ℝ} (hq : q ≠ 0) (σ : NonAbelianLinks n 2 → LinkArray n)
    (hc : ContinuousOn σ (Set.range (embed (n := n) u q))) :
    ¬ ∀ A : LinkArray n, embed u q (σ (embed u q A)) = embed u q A := by
  intro hs
  let A : ℝ → LinkArray n := fun t _ _ => t / q
  let U : ℝ → NonAbelianLinks n 2 := fun t => embed u q (A t)
  have hU : Continuous U := (embed_continuous u q).comp
    (continuous_pi fun _ => continuous_pi fun _ => continuous_id.div_const q)
  have hcσ : Continuous (fun t => σ (U t)) :=
    hc.comp_continuous hU (fun t => ⟨A t, rfl⟩)
  let d : ℝ → ℝ := fun t => q * σ (U t) 0 0 - t
  have hd : Continuous d := (continuous_const.mul
    ((continuous_apply (0 : Sites n)).comp ((continuous_apply (0 : Fin 3)).comp hcσ))).sub
      continuous_id
  have hcos (t : ℝ) : Real.cos (d t) = 1 := by
    obtain ⟨k, hk⟩ := (embed_eq_iff_mod hu q _ _).mp (hs (A t)) 0 0
    rw [mul_sub, show q * A t 0 0 = t by dsimp [A]; field_simp] at hk
    exact (Real.cos_eq_one_iff _).mpr ⟨k, (mul_comm _ _).trans hk.symm⟩
  have he : U (2 * Real.pi) = U 0 := by
    apply (embed_eq_iff_mod hu q _ _).mpr
    intro a x
    refine ⟨1, ?_⟩
    simp only [A, Int.cast_one, zero_div, sub_zero, mul_one]
    field_simp
  have he' : d (2 * Real.pi) = d 0 - 2 * Real.pi := by simp only [d, he, sub_zero]
  have hm : d 0 - Real.pi ∈ Set.Icc (d (2 * Real.pi)) (d 0) := by
    rw [he']
    constructor <;> linarith [Real.pi_pos]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (by positivity) hd.continuousOn hm
  have hh := hcos t
  rw [ht, Real.cos_sub_pi, hcos] at hh
  norm_num at hh

/-- Kąt na pierwszej linii, wyznaczony przez macierz i ustaloną ramę. -/
def axisAngle (u : SeedPair) (M : Mat2) : ℝ := (inFrame u M 0 0).arg

theorem axisAngle_hopf (hu : normSq u = 1) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) : axisAngle u (hopfRot θ u) = θ := by
  have h : inFrame u (hopfRot θ u) =
      diag₂ (fourierPhase θ) (star (fourierPhase θ)) := by
    rw [inFrame, Matrix.mul_assoc, hopf_in_frame hu, ← Matrix.mul_assoc,
      (frame_su2 hu).1, Matrix.one_mul]
  rw [axisAngle, h]
  change (fourierPhase θ).arg = θ
  rw [fourierPhase_eq, rot, mul_comm Complex.I]
  rw [Complex.ofReal_cos, Complex.ofReal_sin]
  exact Complex.arg_cos_add_sin_mul_I hθ

variable [∀ a, NeZero (n a)]

/-- Odczyt strumienia z plakietki na ustalonej gałęzi argumentu. -/
def chartFlux (u : SeedPair) (q : ℝ) (U : NonAbelianLinks n 2) : Fin 3 → LinkArray n :=
  fun a b x => axisAngle u (plaquette U a b x) / q

/-- Ścisłe odtworzenie całego strumienia, gdy wszystkie kąty leżą w otwartym
przedziale podstawowym. Warunek dotyczy plakietek, nie poszczególnych łączy. -/
theorem chartFlux_embed (hu : normSq u = 1) {q : ℝ} (hq : q ≠ 0) (A : LinkArray n)
    (hc : ∀ a b x, |q * flux A a b x| < Real.pi) :
    chartFlux u q (embed u q A) = flux A := by
  funext a b x
  have h := abs_lt.mp (hc a b x)
  rw [chartFlux, plaquette_embed hu, axisAngle_hopf hu ⟨h.1, h.2.le⟩]
  field_simp

theorem chartForce_embed (hu : normSq u = 1) {q : ℝ} (hq : q ≠ 0) (A : LinkArray n)
    (hc : ∀ a b x, |q * flux A a b x| < Real.pi) :
    coDiv (chartFlux u q (embed u q A)) = magnetic A := by
  rw [chartFlux_embed hu hq A hc]
  rfl

end SeedCore.V5.B1Restrict
