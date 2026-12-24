import SeedCore.L0_SU2Characterization
import SeedCore.L5_DiscreteIntegrator
import SeedCore.L5_THooftProjectorAndResidualU1

/-!
# Rama Hopfa i osadzenie U(1) w SU(2)

Kolumnami ramy są `u` i `kramersAntipode u`. Działamy wierszami.
Przy orientacji `hopfRot (q * A a x) u` pierwsza linia ma ładunek −q,
druga +q. Rozkład obejmuje dowolne pola na periodycznej kracie.
Do dokładnego odtworzenia przez projekcję ’t Hoofta konieczny i wystarczający
jest moduł nakładania równy jeden na każdym łączu.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace SeedCore.L5_HopfEmbedding

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_MonopoleChargeBianchi (latticeMonopoleCharge red red_eq_sub_div)
open SeedCore.L5_THooftProjectionAndDirac1D
open SeedCore.L5_THooftProjectorAndResidualU1
open SID_Canonical.Act0_UnifiedPrimitives (kramersAntipode)
open SeedCore.L4_DiracWilsonWellPosed (State diracMaxwell_global_well_posed)
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Matrix
open scoped BigOperators

/-! ## Dwie kolumny SU(2) i pełny stabilizator -/

/-- Baza o kolumnach u i K u, gdzie K jest operatorem Kramersa. -/
def frame (u : SeedPair) : Mat2 := SeedCore.L0_SU2Characterization.U u.1 u.2

/-- Macierz diagonalna w bazie izospinu, kolejno składowe + i −. -/
def diag₂ (z w : ℂ) : Mat2 := !![z, 0; 0, w]

/-- Warunek jednostkowości u daje obustronną unitarność bazy i wyznacznik jeden. -/
theorem frame_su2 {u : SeedPair} (hu : normSq u = 1) : IsSU2Mat (frame u) := by
  apply SeedCore.L0_SU2Characterization.matrix_ok
  have h := pairInner_self u
  rw [hu, Complex.ofReal_one] at h
  unfold pairInner at h
  simpa only [mul_comm (star u.1), mul_comm (star u.2)] using h

/-- Kolumny bazy są ortogonalne, obie mają normę jeden. -/
theorem frame_columns {u : SeedPair} (hu : normSq u = 1) :
    pairInner u u = 1 ∧ pairInner u (kramersAntipode u) = 0 ∧
    pairInner (kramersAntipode u) u = 0 ∧
    pairInner (kramersAntipode u) (kramersAntipode u) = 1 := by
  rw [pairInner_self, pairInner_self, kramers_normSq, hu, Complex.ofReal_one]
  have h : pairInner u (kramersAntipode u) = 0 := by
    simp only [pairInner, kramersAntipode]
    ring
  exact ⟨rfl, h, by rw [← pairInner_conj, h, star_zero], rfl⟩

/-- Macierz Higgsa z L5 ma w tej bazie wartości własne +1 i −1. -/
theorem higgs_in_frame {u : SeedPair} (hu : normSq u = 1) :
    blochHiggs u * frame u = frame u * diag₂ 1 (-1) := by
  have h : u.1 * star u.1 + u.2 * star u.2 = 1 := by
    rw [mul_comm, mul_comm u.2]
    exact (frame_columns hu).1
  rw [blochHiggs_explicit]
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [frame, SeedCore.L0_SU2Characterization.U, diag₂, Matrix.mul_apply,
      Fin.sum_univ_two]
  all_goals simp only [Complex.star_def] at h
  · linear_combination u.1 * h
  · linear_combination (starRingEnd ℂ) u.2 * h
  · linear_combination u.2 * h
  · linear_combination -((starRingEnd ℂ) u.1) * h

/-- Rzutnik ’t Hoofta wybiera dokładnie pierwszą kolumnę. -/
theorem projector_in_frame {u : SeedPair} (hu : normSq u = 1) :
    blochProj u * frame u = frame u * diag₂ 1 0 := by
  rw [blochProj, hu, Complex.ofReal_one, inv_one, one_smul, Matrix.smul_mul,
    Matrix.add_mul, Matrix.one_mul, higgs_in_frame hu]
  ext i j : 2
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, diag₂]
  ring

/-- Przemnożenie przez obrót Hopfa daje przeciwne fazy obu kolumn. -/
theorem hopf_in_frame {u : SeedPair} (hu : normSq u = 1) (θ : ℝ) :
    hopfRot θ u * frame u =
      frame u * diag₂ (fourierPhase θ) (star (fourierPhase θ)) := by
  rw [hopfRot, hu, Complex.ofReal_one, div_one, Matrix.add_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, higgs_in_frame hu, ← phase_neg, fourierPhase_eq,
    fourierPhase_eq]
  ext i j : 2
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, diag₂, rot] <;> ring

/-- Wzór sprzężeniowy z jednoznacznie ustalonym znakiem kąta. -/
theorem hopf_conjugate {u : SeedPair} (hu : normSq u = 1) (θ : ℝ) :
    hopfRot θ u = frame u * diag₂ (fourierPhase θ) (star (fourierPhase θ)) * (frame u)ᴴ := by
  rw [← hopf_in_frame hu, Matrix.mul_assoc, (frame_su2 hu).2.1, Matrix.mul_one]

/-- Wzór na iloczyn macierzy diagonalnych. -/
theorem diag₂_mul (a b c d : ℂ) : diag₂ a b * diag₂ c d = diag₂ (a * c) (b * d) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [diag₂, Matrix.mul_apply, Fin.sum_univ_two]

/-- Sprzężenie przez bazę zachowuje mnożenie macierzy. -/
theorem frame_conjugate_mul {u : SeedPair} (hu : normSq u = 1) (A B : Mat2) :
    frame u * A * (frame u)ᴴ * (frame u * B * (frame u)ᴴ) =
      frame u * (A * B) * (frame u)ᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (frame u)ᴴ (frame u), (frame_su2 hu).1, Matrix.one_mul]

/-- Osadzenie koła jednostkowego jako homomorfizm multiplikatywny. -/
def embedCircle {u : SeedPair} (hu : normSq u = 1) : Circle →* Mat2 where
  toFun z := frame u * diag₂ z (star (z : ℂ)) * (frame u)ᴴ
  map_one' := by
    rw [Circle.coe_one, star_one, show diag₂ 1 1 = 1 from Matrix.one_fin_two.symm,
      Matrix.mul_one, (frame_su2 hu).2.1]
  map_mul' z w := by
    rw [Circle.coe_mul, star_mul', frame_conjugate_mul hu, diag₂_mul]

/-- Współrzędna (0,0) w bazie własnej odzyskuje osadzoną fazę. -/
theorem embedCircle_injective {u : SeedPair} (hu : normSq u = 1) :
    Function.Injective (embedCircle hu) := by
  have recover (z : Circle) : ((frame u)ᴴ * embedCircle hu z * frame u) 0 0 = (z : ℂ) := by
    change ((frame u)ᴴ * (frame u * diag₂ z (star (z : ℂ)) * (frame u)ᴴ) * frame u) 0 0 = _
    simp only [Matrix.mul_assoc, (frame_su2 hu).1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, (frame_su2 hu).1, Matrix.one_mul]
    rfl
  intro z w h
  apply Subtype.ext
  exact (recover z).symm.trans ((congrArg (fun M => ((frame u)ᴴ * M * frame u) 0 0) h).trans (recover w))

/-- Parametryzacja koła przez kąty odpowiada dokładnie `hopfRot` z 31B. -/
theorem embedCircle_exp {u : SeedPair} (hu : normSq u = 1) (θ : ℝ) :
    embedCircle hu (Circle.exp θ) = hopfRot θ u := by
  rw [hopf_conjugate hu]
  rfl

/-- Dwa rzeczywiste kąty dają tę samą macierz wtedy i tylko wtedy,
gdy różnią się o całkowitą wielokrotność pełnego obrotu. -/
theorem hopf_eq_iff_mod {u : SeedPair} (hu : normSq u = 1) (θ φ : ℝ) :
    hopfRot θ u = hopfRot φ u ↔ ∃ k : ℤ, θ - φ = 2 * Real.pi * (k : ℝ) := by
  rw [← Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  constructor
  · intro h
    have hph : fourierPhase θ = fourierPhase φ := by
      have hh := (embedCircle_injective hu)
        ((embedCircle_exp hu θ).trans (h.trans (embedCircle_exp hu φ).symm))
      exact congrArg (fun z : Circle => (z : ℂ)) hh
    have harg (a : ℝ) : ((fourierPhase a).arg : Real.Angle) = (a : Real.Angle) := by
      rw [fourierPhase_eq, rot, mul_comm Complex.I]
      exact Complex.arg_cos_add_sin_mul_I_coe_angle (a : Real.Angle)
    exact (harg θ).symm.trans ((congrArg (fun z : ℂ => (z.arg : Real.Angle)) hph).trans (harg φ))
  · intro h
    have hc : Real.cos θ = Real.cos φ := congrArg Real.Angle.cos h
    have hs : Real.sin θ = Real.sin φ := congrArg Real.Angle.sin h
    rw [hopfRot, hopfRot, hc, hs]

/-- Prawo składania obrotów wokół tej samej osi w SU(2). -/
theorem hopf_add {u : SeedPair} (hu : normSq u = 1) (θ φ : ℝ) :
    hopfRot θ u * hopfRot φ u = hopfRot (θ + φ) u := by
  rw [hopf_conjugate hu, hopf_conjugate hu φ, frame_conjugate_mul hu, diag₂_mul,
    hopf_conjugate hu (θ + φ), SeedAlternatives.phase_add, star_mul']

/-- Odwrócenie orientacji łącza zmienia znak kąta. -/
theorem hopf_adj {u : SeedPair} (hu : normSq u = 1) (θ : ℝ) :
    (hopfRot θ u)ᴴ = hopfRot (-θ) u := by
  rw [hopf_conjugate hu, hopf_conjugate hu (-θ), phase_neg, star_star,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc]
  have h (z : ℂ) : (diag₂ z (star z))ᴴ = diag₂ (star z) z := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [diag₂, Matrix.conjTranspose_apply]
  rw [h]

/-- Sprawdzenie wyznacznika uzupełnia unitarność z 31B. -/
theorem hopf_su2 {u : SeedPair} (hu : normSq u = 1) (θ : ℝ) :
    IsSU2Mat (hopfRot θ u) := by
  have hU := hopfRot_unitary θ (ne_zero_of_eq_one hu)
  refine ⟨hU.1, hU.2, ?_⟩
  rw [hopf_conjugate hu, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    (frame_su2 hu).2.2, star_one, one_mul, mul_one]
  simp only [diag₂, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, sub_zero, fourierPhase_eq]
  rw [mul_comm, rot_star_mul_self]

/-- W macierzy SU(2) komutującej z diag(1,−1) obie fazy są sprzężone. -/
theorem diagonal_stabilizer {W : Mat2} (hW : IsSU2Mat W)
    (hc : W * diag₂ 1 (-1) = diag₂ 1 (-1) * W) :
    W = diag₂ (fourierPhase (W 0 0).arg) (star (fourierPhase (W 0 0).arg)) := by
  have h01 := congrFun (congrFun hc 0) 1
  have h10 := congrFun (congrFun hc 1) 0
  simp [diag₂, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have h₁ : W 0 1 = 0 := by linear_combination -(1 / 2 : ℂ) * h01
  have h₂ : W 1 0 = 0 := by linear_combination (1 / 2 : ℂ) * h10
  have hunit := congrFun (congrFun hW.1 0) 0
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h₂,
    mul_zero, add_zero, Matrix.one_apply_eq] at hunit
  have hdet := hW.2.2
  rw [Matrix.det_fin_two, h₁, zero_mul, sub_zero] at hdet
  have h₃ : W 1 1 = star (W 0 0) := by
    calc W 1 1 = (star (W 0 0) * W 0 0) * W 1 1 := by rw [hunit, one_mul]
      _ = star (W 0 0) := by rw [mul_assoc, hdet, mul_one]
  have hn : ‖W 0 0‖ = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_one] at hunit
    have := Complex.ofReal_injective hunit
    nlinarith [norm_nonneg (W 0 0)]
  have he := Complex.norm_mul_exp_arg_mul_I (W 0 0)
  rw [hn, Complex.ofReal_one, one_mul] at he
  rw [fourierPhase, he]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [diag₂, h₁, h₂, h₃]

/-- Przeniesienie macierzy Higgsa z lewej strony do bazy własnej. -/
theorem adj_higgs_frame {u : SeedPair} (hu : normSq u = 1) :
    (frame u)ᴴ * blochHiggs u = diag₂ 1 (-1) * (frame u)ᴴ := by
  have h := congrArg Matrix.conjTranspose (higgs_in_frame hu)
  have he : (diag₂ 1 (-1))ᴴ = diag₂ 1 (-1) := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [diag₂, Matrix.conjTranspose_apply]
  simpa only [Matrix.conjTranspose_mul, blochHiggs_hermitian, he] using h

/-- Stabilizator w SU(2) jest dokładnie obrazem włókna Hopfa. Kąt ma
jawnego reprezentanta w przedziale argumentu głównego. -/
theorem stabilizer_iff {u : SeedPair} (hu : normSq u = 1) (G : Mat2) :
    IsSU2Mat G ∧ G * blochHiggs u * Gᴴ = blochHiggs u ↔
      ∃ θ : ℝ, G = hopfRot θ u := by
  constructor
  · rintro ⟨hG, hs⟩
    have hV := frame_su2 hu
    let W := (frame u)ᴴ * G * frame u
    have hW : IsSU2Mat W := by
      have hv : IsUnitaryMat (frame u) := ⟨hV.1, hV.2.1⟩
      have hw : IsUnitaryMat W := isUnitaryMat_mul (isUnitaryMat_mul
        (isUnitaryMat_conjTranspose hv) ⟨hG.1, hG.2.1⟩) hv
      refine ⟨hw.1, hw.2, ?_⟩
      unfold W
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
        hV.2.2, hG.2.2, star_one, one_mul, one_mul]
    have hc := congrArg (fun M => M * G) hs
    rw [Matrix.mul_assoc, hG.1, Matrix.mul_one] at hc
    have hd := adj_higgs_frame hu
    have hwc : W * diag₂ 1 (-1) = diag₂ 1 (-1) * W := by
      unfold W
      rw [Matrix.mul_assoc, ← higgs_in_frame hu, ← Matrix.mul_assoc,
        Matrix.mul_assoc (frame u)ᴴ G, hc, ← Matrix.mul_assoc (frame u)ᴴ,
        hd, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    refine ⟨(W 0 0).arg, ?_⟩
    rw [hopf_conjugate hu, ← diagonal_stabilizer hW hwc]
    unfold W
    simp only [Matrix.mul_assoc, hV.2.1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hV.2.1, Matrix.one_mul]
  · rintro ⟨θ, rfl⟩
    exact ⟨hopf_su2 hu θ, hopfRot_stabilizes_blochHiggs θ (ne_zero_of_eq_one hu)⟩

/-- Osadzenie koła jest na cały stabilizator i nie ma sztucznej wielokrotności
związanej z wyborem rzeczywistego reprezentanta kąta. -/
theorem embedCircle_range {u : SeedPair} (hu : normSq u = 1) :
    Set.range (embedCircle hu) =
      {G | IsSU2Mat G ∧ G * blochHiggs u * Gᴴ = blochHiggs u} := by
  ext G
  change (∃ z, embedCircle hu z = G) ↔ IsSU2Mat G ∧ G * blochHiggs u * Gᴴ = blochHiggs u
  rw [stabilizer_iff hu]
  constructor
  · rintro ⟨z, rfl⟩
    have hz : Circle.exp (z : ℂ).arg = z := by
      apply Subtype.ext
      have h := Complex.norm_mul_exp_arg_mul_I z
      rwa [Circle.norm_coe, Complex.ofReal_one, one_mul, ← Circle.coe_exp] at h
    exact ⟨(z : ℂ).arg, by rw [← embedCircle_exp hu, hz]⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨Circle.exp θ, embedCircle_exp hu θ⟩

/-- Generator obrotu jest jednocześnie kierunkiem bezmasowym Georgiego–Glashowa. -/
theorem generator_massless {u : SeedPair} (hu : normSq u = 1) :
    ggMassSq (blochHiggs u) (blochHiggs u) = 0 := by
  have hA : IsSu2Alg (blochHiggs u) := ⟨blochHiggs_hermitian u, blochHiggs_traceless u⟩
  exact (ggMassSq_eq_zero_iff_parallel (ne_zero_of_eq_one hu) hA).mpr
    ⟨1, by rw [Complex.ofReal_one, one_smul]⟩

/-! ## Rozkład na dwa niezależne pola -/

/-- Złożenie działań na dubletach Weyla jest działaniem iloczynu macierzy. -/
theorem actPair_mul (A B : Mat2) (p : Fin 2 → SeedPair) :
    isoActPair (A * B) p = isoActPair A (isoActPair B p) := by
  funext i
  apply Prod.ext <;>
  · simp only [isoActPair, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

/-- Działanie jednostki na dubletach Weyla. -/
theorem actPair_one (p : Fin 2 → SeedPair) : isoActPair 1 p = p := by
  funext i
  simp [isoActPair, Matrix.one_apply]

/-- Złożenie działań na dubletach Diraca. -/
theorem actSpinor_mul (A B : Mat2) (p : IsoSpinor) :
    isoActSpinor (A * B) p = isoActSpinor A (isoActSpinor B p) := by
  funext i
  simp only [isoActSpinor, actPair_mul]

/-- Działanie jednostki na dubletach Diraca. -/
theorem actSpinor_one (p : IsoSpinor) : isoActSpinor 1 p = p := by
  funext i
  simp only [isoActSpinor, actPair_one]

/-- Złożenie dwóch dwuspinorów w bazie Hopfa. -/
def mixPair (u p d : SeedPair) : Fin 2 → SeedPair :=
  isoActPair (frame u) ![p, d]

/-- Ten sam rozkład na każdym z obu składników Weyla. -/
def mix (u : SeedPair) (P D : DiracSpinor) : IsoSpinor :=
  fun i => (mixPair u P.1 D.1 i, mixPair u P.2 D.2 i)

/-- Współrzędne w bazie u oraz K u dla dwuspinorów. -/
def unmixPair (u : SeedPair) (p : Fin 2 → SeedPair) : SeedPair × SeedPair :=
  (isoActPair (frame u)ᴴ p 0, isoActPair (frame u)ᴴ p 1)

/-- Współrzędne w bazie u oraz K u dla dubletu Diraca. -/
def unmix (u : SeedPair) (P : IsoSpinor) : DiracSpinor × DiracSpinor :=
  (isoActSpinor (frame u)ᴴ P 0, isoActSpinor (frame u)ᴴ P 1)

/-- Jawna superpozycja z obiema kolumnami bazy. -/
theorem mixPair_apply (u p d : SeedPair) (i : Fin 2) :
    mixPair u p d i = frame u i 0 • p + frame u i 1 • d := by
  apply Prod.ext <;> simp [mixPair, isoActPair, Fin.sum_univ_two]

/-- Zgodność z oryginalnym działaniem izospinowym JR. -/
theorem mix_as_iso (u : SeedPair) (P D : DiracSpinor) :
    mix u P D = isoActSpinor (frame u) ![P, D] := by
  have hL : (fun j => (![P, D] j).1) = ![P.1, D.1] := by funext j; fin_cases j <;> rfl
  have hR : (fun j => (![P, D] j).2) = ![P.2, D.2] := by funext j; fin_cases j <;> rfl
  funext i
  simp only [mix, mixPair, isoActSpinor, hL, hR]

/-- Transformacja odwrotna po złożeniu zachowuje obie współrzędne. -/
theorem unmixPair_mixPair {u : SeedPair} (hu : normSq u = 1) (p d : SeedPair) :
    unmixPair u (mixPair u p d) = (p, d) := by
  simp only [unmixPair, mixPair, ← actPair_mul, (frame_su2 hu).1, actPair_one]
  rfl

/-- Każdy dublet Weyla jest superpozycją swoich współrzędnych. -/
theorem mixPair_unmixPair {u : SeedPair} (hu : normSq u = 1) (p : Fin 2 → SeedPair) :
    mixPair u (unmixPair u p).1 (unmixPair u p).2 = p := by
  have h : ![(unmixPair u p).1, (unmixPair u p).2] = isoActPair (frame u)ᴴ p := by
    funext j
    fin_cases j <;> rfl
  rw [mixPair, h, ← actPair_mul, (frame_su2 hu).2.1, actPair_one]

/-- Jednoznaczność obu współrzędnych dubletu Diraca. -/
theorem unmix_mix {u : SeedPair} (hu : normSq u = 1) (P D : DiracSpinor) :
    unmix u (mix u P D) = (P, D) := by
  rw [mix_as_iso]
  simp only [unmix, ← actSpinor_mul, (frame_su2 hu).1, actSpinor_one]
  rfl

/-- Istnienie rozkładu dla każdego dubletu Diraca. -/
theorem mix_unmix {u : SeedPair} (hu : normSq u = 1) (P : IsoSpinor) :
    mix u (unmix u P).1 (unmix u P).2 = P := by
  have h : ![(unmix u P).1, (unmix u P).2] = isoActSpinor (frame u)ᴴ P := by
    funext j
    fin_cases j <;> rfl
  rw [mix_as_iso, h, ← actSpinor_mul, (frame_su2 hu).2.1, actSpinor_one]

/-- Działanie diagonalne między dwiema bazami o różnych osiach. -/
theorem actPair_between {u v : SeedPair} {M : Mat2} {z w : ℂ}
    (h : M * frame v = frame u * diag₂ z w) (p d : SeedPair) :
    isoActPair M (mixPair v p d) = mixPair u (z • p) (w • d) := by
  have hd : isoActPair (diag₂ z w) ![p,d] = ![z • p, w • d] := by
    funext i
    fin_cases i <;> apply Prod.ext <;> simp [isoActPair, diag₂, Fin.sum_univ_two]
  rw [mixPair, ← actPair_mul, h, actPair_mul, hd]
  rfl

/-- Reguła działania macierzy diagonalnej w ustalonej bazie. -/
theorem actPair_mixPair {u : SeedPair} {M : Mat2} {z w : ℂ}
    (h : M * frame u = frame u * diag₂ z w) (p d : SeedPair) :
    isoActPair M (mixPair u p d) = mixPair u (z • p) (w • d) :=
  actPair_between h p d

/-- Reguła działania na obu chiralnościach naraz. -/
theorem actSpinor_mix {u : SeedPair} {M : Mat2} {z w : ℂ}
    (h : M * frame u = frame u * diag₂ z w) (P D : DiracSpinor) :
    isoActSpinor M (mix u P D) = mix u (z • P) (w • D) := by
  funext i
  simp only [isoActSpinor, mix, actPair_mixPair h, Prod.smul_fst, Prod.smul_snd]

/-- Addytywność superpozycji w parze pól. -/
theorem mixPair_add (u p d p' d' : SeedPair) (i : Fin 2) :
    mixPair u p d i + mixPair u p' d' i = mixPair u (p + p') (d + d') i := by
  simp only [mixPair_apply, smul_add]
  abel

/-- Różnica superpozycji w parze pól. -/
theorem mixPair_sub (u p d p' d' : SeedPair) (i : Fin 2) :
    mixPair u p d i - mixPair u p' d' i = mixPair u (p - p') (d - d') i := by
  simp only [mixPair_apply, smul_sub]
  abel

/-- Wspólne mnożenie przez skalar zespolony. -/
theorem mixPair_smul (u p d : SeedPair) (c : ℂ) (i : Fin 2) :
    c • mixPair u p d i = mixPair u (c • p) (c • d) i := by
  simp only [mixPair_apply, smul_add]
  rw [smul_comm c, smul_comm c]

/-- Macierz Pauliego działa na spinie, niezależnie od izospinu. -/
theorem mixPair_pauli (u p d : SeedPair) (a : Fin 3) (i : Fin 2) :
    pauli a (mixPair u p d i) = mixPair u (pauli a p) (pauli a d) i := by
  rw [mixPair_apply, pauli_add, pauli_smul, pauli_smul, mixPair_apply]

/-- Superpozycja komutuje z sumowaniem po kierunkach. -/
theorem mixPair_sum (u : SeedPair) (p d : Fin 3 → SeedPair) (i : Fin 2) :
    (∑ a, mixPair u (p a) (d a) i) = mixPair u (∑ a, p a) (∑ a, d a) i := by
  simp only [mixPair_apply, Finset.sum_add_distrib, Finset.smul_sum]

/-- Działanie sprzężonej macierzy można przenieść między argumentami iloczynu JR. -/
theorem jrInner_adj (M : Mat2) (P Q : IsoSpinor) :
    jrInner P (isoActSpinor M Q) = jrInner (isoActSpinor Mᴴ P) Q := by
  have move (p d : Fin 2 → SeedPair) :
      (∑ i, pairInner (p i) (isoActPair M d i)) =
        ∑ j, pairInner (isoActPair Mᴴ p j) (d j) := by
    simp only [pairInner, isoActPair, Matrix.conjTranspose_apply, star_sum, star_mul,
      star_star, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [jrInner, diracInner, isoActSpinor, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·)
    (move (fun j => (P j).1) (fun j => (Q j).1))
    (move (fun j => (P j).2) (fun j => (Q j).2))

/-- Niezmienniczość iloczynu wewnętrznego pod unitarną zmianą bazy izospinu. -/
theorem jrInner_unitary {M : Mat2} (h : IsUnitaryMat M) (P Q : IsoSpinor) :
    jrInner (isoActSpinor M P) (isoActSpinor M Q) = jrInner P Q := by
  rw [jrInner_adj, ← actSpinor_mul, h.1, actSpinor_one]

/-- Brak wyrazów mieszanych w iloczynie wewnętrznym, także gdy argumenty są różne. -/
theorem jrInner_mix {u : SeedPair} (hu : normSq u = 1) (P D P' D' : DiracSpinor) :
    jrInner (mix u P D) (mix u P' D') = diracInner P P' + diracInner D D' := by
  rw [mix_as_iso, mix_as_iso, jrInner_unitary ⟨(frame_su2 hu).1, (frame_su2 hu).2.1⟩,
    jrInner, Fin.sum_univ_two]
  rfl

/-- Suma gęstości liczby obu składowych. -/
theorem jrDensity_mix {u : SeedPair} (hu : normSq u = 1) (P D : DiracSpinor) :
    jrDensity (mix u P D) = diracDensity P + diracDensity D := by
  have h := jrInner_mix hu P D P D
  simp only [jrInner, diracInner_self, ← Complex.ofReal_sum, ← Complex.ofReal_add] at h
  exact Complex.ofReal_injective h

section Fields
variable {n : Fin 3 → ℕ}

/-- Izospinowy dublet Weyla na całej kracie. -/
abbrev WeylDoublet (n : Fin 3 → ℕ) := Sites n → Fin 2 → SeedPair

/-- Liniowa superpozycja pól Weyla na całej kracie. -/
def joinPair (u : SeedPair) (p d : Sites n → SeedPair) : WeylDoublet n :=
  fun x => mixPair u (p x) (d x)

/-- Liniowa superpozycja pól Diraca na całej kracie. -/
def join (u : SeedPair) (P D : DiracField n) : DoubletField n :=
  fun x => mix u (P x) (D x)

/-- Pełna równoważność dwóch pól Weyla z dubletem. -/
def pairEquiv {u : SeedPair} (hu : normSq u = 1) :
    ((Sites n → SeedPair) × (Sites n → SeedPair)) ≃ WeylDoublet n where
  toFun p := joinPair u p.1 p.2
  invFun p := (fun x => (unmixPair u (p x)).1, fun x => (unmixPair u (p x)).2)
  left_inv p := by simp only [joinPair, unmixPair_mixPair hu]
  right_inv p := by funext x; exact mixPair_unmixPair hu (p x)

/-- Pełna równoważność dwóch pól Diraca z dubletem. -/
def fieldEquiv {u : SeedPair} (hu : normSq u = 1) :
    (DiracField n × DiracField n) ≃ DoubletField n where
  toFun p := join u p.1 p.2
  invFun p := (fun x => (unmix u (p x)).1, fun x => (unmix u (p x)).2)
  left_inv p := by simp only [join, unmix_mix hu]
  right_inv p := by funext x; exact mix_unmix hu (p x)

/-- Każdy dublet ma jednoznaczne współrzędne w tej samej, stałej bazie. -/
theorem decomposition {u : SeedPair} (hu : normSq u = 1) (Ψ : DoubletField n) :
    ∃! p : DiracField n × DiracField n, join u p.1 p.2 = Ψ := by
  let e := fieldEquiv (n := n) hu
  refine ⟨e.symm Ψ, e.apply_symm_apply Ψ, ?_⟩
  intro p hp
  exact e.injective (hp.trans (e.apply_symm_apply Ψ).symm)

/-- Iniektywność na parach pól, także przy znikaniu jednego z nich. -/
theorem join_inj {u : SeedPair} (hu : normSq u = 1) {P D P' D' : DiracField n} :
    join u P D = join u P' D' ↔ P = P' ∧ D = D' := by
  constructor
  · intro h
    have e : (P, D) = (P', D') := (fieldEquiv (n := n) hu).injective h
    exact Prod.mk.inj e
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Osadzenie z dokładnie dodatnim znakiem kąta, w kolejności argumentów 31B. -/
def embed (u : SeedPair) (q : ℝ) (A : LinkArray n) : NonAbelianLinks n 2 :=
  fun a x => hopfRot (q * A a x) u

/-- Osadzenie jest wierne na fazach, lecz nie na dowolnych potencjałach.
Nie dzielimy przez q, więc kryterium uwzględnia też q = 0. -/
theorem embed_eq_iff_mod {u : SeedPair} (hu : normSq u = 1) (q : ℝ) (A B : LinkArray n) :
    embed u q A = embed u q B ↔
      ∀ a x, ∃ k : ℤ, q * (A a x - B a x) = 2 * Real.pi * (k : ℝ) := by
  constructor
  · intro h a x
    simp only [mul_sub]
    exact (hopf_eq_iff_mod hu _ _).mp (congrFun (congrFun h a) x)
  · intro h
    funext a x
    apply (hopf_eq_iff_mod hu _ _).mpr
    simpa only [mul_sub] using h a x

/-- Lokalny obrót odpowiadający `gaugeLinks`, z właściwym znakiem. -/
def residual (u : SeedPair) (q : ℝ) (h : Sites n → ℝ) : GaugeField n 2 :=
  fun x => hopfRot (-(q * h x)) u

/-- Wszystkie osadzone łącza należą do stabilizatora w SU(2). -/
theorem embed_stabilizes {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    IsSU2Mat (embed u q A a x) ∧
    embed u q A a x * blochHiggs u * (embed u q A a x)ᴴ = blochHiggs u :=
  (stabilizer_iff hu _).mpr ⟨q * A a x, rfl⟩

/-- Cechowanie resztkowe należy do SU(2) i zachowuje pole Higgsa. -/
theorem residual_stabilizes {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (h : Sites n → ℝ) (x : Sites n) :
    IsSU2Mat (residual u q h x) ∧
    residual u q h x * blochHiggs u * (residual u q h x)ᴴ = blochHiggs u :=
  (stabilizer_iff hu _).mpr ⟨-(q * h x), rfl⟩

/-- Dla niezerowego q rzeczywiste funkcje cechowania pokrywają cały lokalny
stabilizator. Nie wprowadzamy tego założenia do twierdzeń o operatorach. -/
theorem residual_surjective {u : SeedPair} (hu : normSq u = 1) {q : ℝ} (hq : q ≠ 0)
    (G : GaugeField n 2)
    (hG : ∀ x, IsSU2Mat (G x) ∧ G x * blochHiggs u * (G x)ᴴ = blochHiggs u) :
    ∃ h : Sites n → ℝ, residual u q h = G := by
  choose θ hθ using fun x => (stabilizer_iff hu (G x)).mp (hG x)
  refine ⟨fun x => -θ x / q, ?_⟩
  funext x
  rw [residual, hθ x, show -(q * (-θ x / q)) = θ x by field_simp]

/-- Dla q ≠ 0 osadzone potencjały pokrywają wszystkie łącza w stabilizatorze. -/
theorem embed_surjective {u : SeedPair} (hu : normSq u = 1) {q : ℝ} (hq : q ≠ 0)
    (U : NonAbelianLinks n 2)
    (hU : ∀ a x, IsSU2Mat (U a x) ∧ U a x * blochHiggs u * (U a x)ᴴ = blochHiggs u) :
    ∃ A : LinkArray n, embed u q A = U := by
  choose θ hθ using fun a x => (stabilizer_iff hu (U a x)).mp (hU a x)
  refine ⟨fun a x => θ a x / q, ?_⟩
  funext a x
  rw [embed, hθ a x, show q * (θ a x / q) = θ a x by field_simp]

/-- Transformacja dubletu daje dwa przeciwne lokalne cechowania L4. -/
theorem residual_join {u : SeedPair} (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ)
    (P D : DiracField n) :
    (fun x => isoActSpinor (residual u q h x) (join u P D x)) =
      join u (gaugeSpinor (-q) h P) (gaugeSpinor q h D) := by
  funext x
  rw [residual, join, actSpinor_mix (hopf_in_frame hu _), phase_neg, star_star]
  simp only [join, gaugeSpinor, neg_mul, phase_neg]
  rfl

/-- Obrót resztkowy na ziarnie u odtwarza fazę cechowania pierwszej linii. -/
theorem residual_seed {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (h : Sites n → ℝ) (x : Sites n) :
    spinorAct (residual u q h x) u = fourierPhase (-q * h x) • u := by
  rw [residual, hopfRot_acts_as_phase _ (ne_zero_of_eq_one hu), neg_mul, fourierPhase_eq]

variable [∀ a, NeZero (n a)]

/-- Dokładny diagram cechowania łączy. Wartość h na końcu łącza wchodzi
z przeciwnym znakiem niż na początku. -/
theorem embed_gauge {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (h : Sites n → ℝ) (A : LinkArray n) :
    nonAbelianGaugeTransform (residual u q h) (embed u q A) =
      embed u q (gaugeLinks h A) := by
  funext a x
  simp only [nonAbelianGaugeTransform, residual, embed, gaugeLinks, hopf_adj hu, hopf_add hu]
  congr 1
  ring

/-- Kowariancja całego operatora JR w tym samym, stałym tle Higgsa. -/
theorem jr_gauge {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ)
    (h : Sites n → ℝ) (A : LinkArray n) (Ψ : DoubletField n) :
    jrDiracH m r gY (embed u q (gaugeLinks h A)) (fun _ => blochHiggs u)
      (fun x => isoActSpinor (residual u q h x) (Ψ x)) =
    fun x => isoActSpinor (residual u q h x)
      (jrDiracH m r gY (embed u q A) (fun _ => blochHiggs u) Ψ x) := by
  have hG (x : Sites n) : IsUnitaryMat (residual u q h x) :=
    hopfRot_unitary _ (ne_zero_of_eq_one hu)
  have he (x : Sites n) := (residual_stabilizes hu q h x).2
  funext x
  simpa only [embed_gauge hu, he] using
    jrDiracH_su2_gauge_covariant m r gY _ hG (embed u q A) (fun _ => blochHiggs u) Ψ x

/-- Plakietka jest obrotem o kąt równy abelowemu strumieniowi pomnożonemu przez q. -/
theorem plaquette_embed {u : SeedPair} (hu : normSq u = 1) (q : ℝ) (A : LinkArray n)
    (a b : Fin 3) (x : Sites n) :
    plaquette (embed u q A) a b x = hopfRot (q * flux A a b x) u := by
  simp only [plaquette, embed, hopf_adj hu, hopf_add hu, flux]
  congr 1
  ring

/-- Nienormalizowane działanie Wilsona w SU(2) jest podwojone względem U(1). -/
theorem wilsonAction_embed {u : SeedPair} (hu : normSq u = 1) (q : ℝ) (A : LinkArray n)
    (a b : Fin 3) (x : Sites n) :
    wilsonPlaquetteAction (embed u q A) a b x =
      2 * wilsonPlaquetteAction (abelianToMatrix q A) a b x := by
  rw [abelian_wilsonAction_eq_one_sub_cos, wilsonPlaquetteAction, wilsonActionMat,
    plaquette_embed hu, hopfRot, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    blochHiggs_traceless, smul_zero, add_zero, Matrix.trace_one]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Fintype.card_fin, Complex.re_ofNat, Nat.cast_ofNat]
  ring

/-- Odzyskanie fazy łącza przez pierwotny rzut ’t Hoofta. -/
theorem tHooftInner_embed {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    tHooftInner (embed u q A) (fun _ => u) a x = gridLink q A a x := by
  unfold embed
  simpa only [gridLink, fourierPhase_eq, hu, Complex.ofReal_one, mul_one] using
    tHooftInner_unbroken_photon (ne_zero_of_eq_one hu) (fun b y => q * A b y) a x

/-- Rzeczywista faza rzutu jest równa qA po redukcji do przedziału głównego. -/
theorem tHooftPhase_embed {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (A : LinkArray n) :
    tHooftLinkPhase (embed u q A) (fun _ => u) = fun a x => red (q * A a x) := by
  funext a x
  rw [tHooftLinkPhase, tHooftInner_embed hu, gridLink, fourierPhase,
    Complex.arg_exp_mul_I, red]

/-- Ładunek DeGranda–Toussainta rzutu i pola qA są takie same, również
po niezależnej zmianie fazy lokalnego reprezentanta ziarna. -/
theorem tHooftCharge_embed {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (A : LinkArray n) (χ : Sites n → ℝ) (x : Sites n) :
    latticeMonopoleCharge
      (tHooftLinkPhase (embed u q A) (fun y => rot (χ y) • u)) x =
    latticeMonopoleCharge (fun a y => q * A a y) x := by
  have hn (a : Fin 3) (y : Sites n) :
      tHooftInner (embed u q A) (fun _ => u) a y ≠ 0 := by
    rw [tHooftInner_embed hu, gridLink, fourierPhase]
    exact Complex.exp_ne_zero _
  rw [tHooftMonopoleCharge_residual_U1 _ _ hn, tHooftPhase_embed hu]
  let k : Fin 3 → Sites n → ℤ :=
    fun a y => -toIocDiv Real.two_pi_pos (-Real.pi) (q * A a y)
  have hk := latticeMonopoleCharge_gradient_shift (fun a y => q * A a y)
    (fun _ => 0) k x
  simpa only [k, sub_self, add_zero, Int.cast_neg, neg_mul, ← sub_eq_add_neg, red_eq_sub_div] using hk

end Fields

/-! ## Różnice, kinetyka i laplasjan w rzeczywistych konwencjach 31B -/

section Operators
variable {n : Fin 3 → ℕ}

/-- Transport z sąsiedniego węzła w przód. W L4 używa się sprzężenia łącza,
dlatego równoległa składowa ma ładunek −q. -/
theorem forward_frame {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    embed u q A a x * frame u =
      frame u * diag₂ (star (gridLink (-q) A a x)) (star (gridLink q A a x)) := by
  simp only [embed, hopf_in_frame hu, gridLink, neg_mul, phase_neg, star_star]

/-- Transport w tył przez sprzężenie hermitowskie tego samego łącza. -/
theorem backward_frame {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    (embed u q A a x)ᴴ * frame u =
      frame u * diag₂ (gridLink (-q) A a x) (gridLink q A a x) := by
  simp only [embed, hopf_adj hu, hopf_in_frame hu, gridLink, neg_mul, phase_neg, star_star]

variable [∀ a, NeZero (n a)]

/-- Równość pól po zastosowaniu symetrycznej różnicy kowariantnej. -/
theorem jrCovDiff_joinPair {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (A : LinkArray n) (a : Fin 3) (p d : Sites n → SeedPair) :
    jrCovDiff (embed u q A) a (joinPair u p d) =
      joinPair u (covDiff (-q) A a p) (covDiff q A a d) := by
  funext x i
  simp only [jrCovDiff, joinPair, covDiff, actPair_mixPair (forward_frame hu q A a x),
    actPair_mixPair (backward_frame hu q A a (before a x)), one_div, mixPair_sub, mixPair_smul]

/-- Obie chiralności, a nawet dowolny rzeczywisty współczynnik s. -/
theorem jrWeylKin_joinPair {u : SeedPair} (hu : normSq u = 1) (s q : ℝ)
    (A : LinkArray n) (p d : Sites n → SeedPair) :
    jrWeylKin s (embed u q A) (joinPair u p d) =
      joinPair u (weylKin s (-q) A p) (weylKin s q A d) := by
  funext x i
  simp only [jrWeylKin, jrCovDiff_joinPair hu]
  simp only [joinPair, mixPair_pauli, mixPair_smul, mixPair_sum, weylKin]

/-- Równość obu kowariantnych laplasjanów Wilsona na każdej superpozycji. -/
theorem jrWilsonLap_joinPair {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (A : LinkArray n) (p d : Sites n → SeedPair) :
    jrWilsonLap (embed u q A) (joinPair u p d) =
      joinPair u (wilsonLap (-q) A p) (wilsonLap q A d) := by
  have hf (a : Fin 3) (x : Sites n) := actPair_mixPair (forward_frame hu q A a x)
  have hb (a : Fin 3) (x : Sites n) := actPair_mixPair (backward_frame hu q A a x)
  funext x i
  simp only [jrWilsonLap, joinPair, wilsonLap, hf, hb, mixPair_smul, mixPair_sub, mixPair_sum]

/-- Sprzężenie różnicy kowariantnej przez pełną równoważność przestrzeni pól. -/
theorem jrCovDiff_conjugacy {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (A : LinkArray n) (a : Fin 3) :
    (pairEquiv hu).symm ∘ jrCovDiff (embed u q A) a ∘ pairEquiv hu =
      Prod.map (covDiff (-q) A a) (covDiff q A a) := by
  funext p
  apply (pairEquiv (n := n) hu).injective
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact jrCovDiff_joinPair hu q A a p.1 p.2

/-- Sprzężenie laplasjanu Wilsona, bez ograniczania pola wejściowego. -/
theorem jrWilsonLap_conjugacy {u : SeedPair} (hu : normSq u = 1) (q : ℝ)
    (A : LinkArray n) :
    (pairEquiv hu).symm ∘ jrWilsonLap (embed u q A) ∘ pairEquiv hu =
      Prod.map (wilsonLap (-q) A) (wilsonLap q A) := by
  funext p
  apply (pairEquiv (n := n) hu).injective
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact jrWilsonLap_joinPair hu q A p.1 p.2

end Operators

/-! ## Liniowość rozkładu pól -/

/-- Złożenie obu linii izospinowych jest liniowe względem wspólnego skalara. -/
theorem mix_smul (u : SeedPair) (c : ℂ) (P D : DiracSpinor) :
    c • mix u P D = mix u (c • P) (c • D) := by
  funext i
  apply Prod.ext <;>
    simp only [mix, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, mixPair_smul]

/-- Addytywność złożenia względem pary współrzędnych. -/
theorem mix_add (u : SeedPair) (P D P' D' : DiracSpinor) :
    mix u P D + mix u P' D' = mix u (P + P') (D + D') := by
  funext i
  apply Prod.ext <;>
    simp only [mix, Pi.add_apply, Prod.fst_add, Prod.snd_add, mixPair_add]

/-- Zespolona równoważność liniowa pól potrzebna przy przejściu między
dwiema niezależnymi funkcjami falowymi a dubletem. -/
def fieldLinearEquiv {n : Fin 3 → ℕ} {u : SeedPair} (hu : normSq u = 1) :
    (DiracField n × DiracField n) ≃ₗ[ℂ] DoubletField n where
  toEquiv := fieldEquiv hu
  map_add' p d := by
    funext x
    exact (mix_add u (p.1 x) (p.2 x) (d.1 x) (d.2 x)).symm
  map_smul' c p := by
    funext x
    exact (mix_smul u c (p.1 x) (p.2 x)).symm

/-- Zespolona równoważność dla samych dubletów Weyla. -/
def pairLinearEquiv {n : Fin 3 → ℕ} {u : SeedPair} (hu : normSq u = 1) :
    ((Sites n → SeedPair) × (Sites n → SeedPair)) ≃ₗ[ℂ] WeylDoublet n where
  toEquiv := pairEquiv hu
  map_add' p d := by
    funext x i
    exact (mixPair_add u (p.1 x) (p.2 x) (d.1 x) (d.2 x) i).symm
  map_smul' c p := by
    funext x i
    exact (mixPair_smul u (p.1 x) (p.2 x) c i).symm

/-! ## Domknięte osadzenie i kryterium redukcji w lokalnej bazie -/

/-- Homomorfizm grupy koła jest osadzeniem topologicznym o domkniętym
obrazie. Wraz z `embedCircle_range` wyznacza cały stabilizator w SU(2). -/
theorem embedCircle_closed {u : SeedPair} (hu : normSq u = 1) :
    Topology.IsClosedEmbedding (embedCircle hu) := by
  have hc : Continuous (embedCircle hu) := by
    change Continuous (fun z : Circle => frame u * diag₂ z (star (z : ℂ)) * (frame u)ᴴ)
    have hd : Continuous (fun z : Circle => diag₂ z (star (z : ℂ))) := by
      refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp only [diag₂, Matrix.of_apply] <;> fun_prop
    exact (continuous_const.mul hd).mul continuous_const
  exact hc.isClosedEmbedding (embedCircle_injective hu)

/-- Zgodność pierwszej współrzędnej macierzy w dwóch różnych bazach
z iloczynem krawędziowym użytym w projekcji ’t Hoofta. -/
theorem edge_entry (u v : SeedPair) (M : Mat2) :
    ((frame u)ᴴ * M * frame v) 0 0 = pairInner u (spinorAct M v) := by
  simp [frame, SeedCore.L0_SU2Characterization.U, Matrix.mul_apply, Fin.sum_univ_two,
    spinorAct, linearStep, pairInner]
  ring

/-- Łącze SU(2) rozkłada się w bazach końców dokładnie wtedy, gdy
przenosi oś Higgsa. Wówczas wystarcza sam argument rzutu ’t Hoofta. -/
theorem parallel_edge_iff {u v : SeedPair} (hu : normSq u = 1) (hv : normSq v = 1)
    {M : Mat2} (hM : IsSU2Mat M) :
    M * blochHiggs v = blochHiggs u * M ↔
      let z := fourierPhase (pairInner u (spinorAct M v)).arg
      M = frame u * diag₂ z (star z) * (frame v)ᴴ := by
  dsimp only
  constructor
  · intro hm
    let W := (frame u)ᴴ * M * frame v
    have hu' := frame_su2 hu
    have hv' := frame_su2 hv
    have hW : IsSU2Mat W := by
      have hw : IsUnitaryMat W := isUnitaryMat_mul (isUnitaryMat_mul
        (isUnitaryMat_conjTranspose ⟨hu'.1, hu'.2.1⟩) ⟨hM.1, hM.2.1⟩) ⟨hv'.1, hv'.2.1⟩
      refine ⟨hw.1, hw.2, ?_⟩
      unfold W
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hu'.2.2, hM.2.2, hv'.2.2,
        star_one, one_mul, one_mul]
    have hc : W * diag₂ 1 (-1) = diag₂ 1 (-1) * W := by
      unfold W
      rw [Matrix.mul_assoc, ← higgs_in_frame hv, Matrix.mul_assoc,
        ← Matrix.mul_assoc M, hm, ← Matrix.mul_assoc (frame u)ᴴ,
        ← Matrix.mul_assoc (frame u)ᴴ, adj_higgs_frame hu]
      simp only [Matrix.mul_assoc]
    have he := diagonal_stabilizer hW hc
    unfold W at he
    rw [edge_entry] at he
    rw [← he]
    simp only [Matrix.mul_assoc, hv'.2.1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hu'.2.1, Matrix.one_mul]
  · intro h
    let z := fourierPhase (pairInner u (spinorAct M v)).arg
    have hc : diag₂ z (star z) * diag₂ 1 (-1) = diag₂ 1 (-1) * diag₂ z (star z) := by
      rw [diag₂_mul, diag₂_mul, one_mul, mul_one, mul_comm (star z)]
    calc
      M * blochHiggs v = (frame u * diag₂ z (star z) * (frame v)ᴴ) * blochHiggs v :=
        congrArg (fun N => N * blochHiggs v) h
      _ = blochHiggs u * (frame u * diag₂ z (star z) * (frame v)ᴴ) := by
        rw [Matrix.mul_assoc, adj_higgs_frame hv, ← Matrix.mul_assoc,
          Matrix.mul_assoc (frame u), hc, ← Matrix.mul_assoc (frame u),
          ← higgs_in_frame hu]
        simp only [Matrix.mul_assoc]
      _ = blochHiggs u * M := congrArg (fun N => blochHiggs u * N) h.symm

/-- Północ jako wspólna współrzędna odniesienia do zmiennej bazy. -/
def pole : SeedPair := (1, 0)

/-- Ziarno odniesienia ma jednostkową normę. -/
theorem pole_unit : normSq pole = 1 := by simp [pole, normSq]

/-- Jego baza jest jedynką, co ustala kolejność kolumn na całej kracie. -/
theorem frame_pole : frame pole = 1 := by
  simp [frame, SeedCore.L0_SU2Characterization.U, pole, Matrix.one_fin_two]

/-- Przekształcenie bieguna w zadany lokalny wektor. -/
theorem frame_pole_act (u : SeedPair) : spinorAct (frame u) pole = u := by
  simp [frame, SeedCore.L0_SU2Characterization.U, pole, spinorAct, linearStep]

section Local
variable {n : Fin 3 → ℕ}

/-- Rozkład pól w bazie różnej dla różnych węzłów. -/
def localJoin (u : Sites n → SeedPair) (P D : DiracField n) : DoubletField n :=
  fun x => mix (u x) (P x) (D x)

/-- Każdy dublet, także w zmiennej bazie, pochodzi z dokładnie jednej pary pól. -/
def localEquiv {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1) :
    (DiracField n × DiracField n) ≃ₗ[ℂ] DoubletField n where
  toFun p := localJoin u p.1 p.2
  invFun p := (fun x => (unmix (u x) (p x)).1, fun x => (unmix (u x) (p x)).2)
  left_inv p := by simp only [localJoin, unmix_mix (hu _)]
  right_inv p := by funext x; exact mix_unmix (hu x) (p x)
  map_add' p d := by
    funext x
    exact (mix_add (u x) (p.1 x) (p.2 x) (d.1 x) (d.2 x)).symm
  map_smul' c p := by
    funext x
    exact (mix_smul (u x) c (p.1 x) (p.2 x)).symm

/-- Baza w węźle x jest cechowaniem dubletu w bazie bieguna. -/
theorem localJoin_gauge (u : Sites n → SeedPair) (P D : DiracField n) :
    (fun x => isoActSpinor (frame (u x)) (join pole P D x)) = localJoin u P D := by
  funext x
  simp only [join, localJoin, mix_as_iso, frame_pole, actSpinor_one]

variable [∀ a, NeZero (n a)]

/-- Łącza abelowe między lokalnymi bazami na początku i końcu krawędzi. -/
def localEmbed (u : Sites n → SeedPair) (q : ℝ) (A : LinkArray n) : NonAbelianLinks n 2 :=
  fun a x => frame (u x) * diag₂ (gridLink q A a x) (star (gridLink q A a x)) *
    (frame (u (after a x)))ᴴ

/-- Przy stałej bazie dokładnie odzyskujemy pierwotne osadzenie. -/
theorem localEmbed_const {u : SeedPair} (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) :
    localEmbed (fun _ => u) q A = embed u q A := by
  funext a x
  rw [localEmbed, embed, hopf_conjugate hu, gridLink]

/-- Osadzenie w lokalnej bazie to zwykłe cechowanie osadzenia w biegunie. -/
theorem localEmbed_gauge (u : Sites n → SeedPair) (q : ℝ) (A : LinkArray n) :
    nonAbelianGaugeTransform (fun x => frame (u x)) (embed pole q A) = localEmbed u q A := by
  funext a x
  simp only [nonAbelianGaugeTransform, embed, hopf_conjugate pole_unit, frame_pole,
    Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, localEmbed, gridLink]

/-- Dokładne kryterium rekonstrukcji całego pola łączy SU(2) z projekcji
’t Hoofta i zadanych ziaren. Wymaga równoległości osi na każdej krawędzi. -/
theorem parallel_iff_reconstruction {u : Sites n → SeedPair}
    (hu : ∀ x, normSq (u x) = 1) {U : NonAbelianLinks n 2}
    (hU : ∀ a x, IsSU2Mat (U a x)) :
    (∀ a x, U a x * blochHiggs (u (after a x)) = blochHiggs (u x) * U a x) ↔
      U = localEmbed u 1 (tHooftLinkPhase U u) := by
  constructor
  · intro h
    funext a x
    simpa only [localEmbed, gridLink, one_mul, tHooftLinkPhase, tHooftInner] using
      (parallel_edge_iff (hu x) (hu (after a x)) (hU a x)).mp (h a x)
  · intro h a x
    apply (parallel_edge_iff (hu x) (hu (after a x)) (hU a x)).mpr
    simpa only [localEmbed, gridLink, one_mul, tHooftLinkPhase, tHooftInner] using
      congrFun (congrFun h a) x

/-- Odtworzenie dokładnej fazy zespolonej w zmiennej bazie przestrzennej. -/
theorem tHooftInner_local {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1)
    (q : ℝ) (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    tHooftInner (localEmbed u q A) u a x = gridLink q A a x := by
  have hf (y : Sites n) : IsUnitaryMat (frame (u y)) :=
    ⟨(frame_su2 (hu y)).1, (frame_su2 (hu y)).2.1⟩
  simpa only [frame_pole_act, localEmbed_gauge, tHooftInner_embed pole_unit] using
    tHooftInner_su2_gauge_invariant _ hf (embed pole q A) (fun _ => pole) a x

end Local

/-- W macierzy unitarnej 2 × 2 pierwszy współczynnik ma moduł jeden,
gdy oba współczynniki pozadiagonalne znikają. Tu potrzebny jest kierunek
od modułu do zaniku pozostałych współczynników. -/
theorem unit_entry_diagonal {W : Mat2} (hW : IsUnitaryMat W) (h : ‖W 0 0‖ = 1) :
    W 0 1 = 0 ∧ W 1 0 = 0 := by
  have h₁ := congrFun (congrFun hW.1 0) 0
  have h₂ := congrFun (congrFun hW.2 0) 0
  have h₀ : W 0 0 * star (W 0 0) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h, one_pow, Complex.ofReal_one]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    mul_comm (star (W 0 0)), h₀, add_eq_left] at h₁ h₂
  exact ⟨(mul_eq_zero.mp h₂).elim id (fun hz => star_eq_zero.mp hz),
    (mul_eq_zero.mp h₁).elim (fun hz => star_eq_zero.mp hz) id⟩

/-- Test redukowalności jednego łącza przez moduł amplitudy ’t Hoofta.
Sam warunek niezerowości amplitudy jest za słaby. -/
theorem parallel_edge_iff_norm {u v : SeedPair} (hu : normSq u = 1) (hv : normSq v = 1)
    {M : Mat2} (hM : IsSU2Mat M) :
    M * blochHiggs v = blochHiggs u * M ↔ ‖pairInner u (spinorAct M v)‖ = 1 := by
  let W := (frame u)ᴴ * M * frame v
  have hu' := frame_su2 hu
  have hv' := frame_su2 hv
  rw [← edge_entry]
  change _ ↔ ‖W 0 0‖ = 1
  constructor
  · intro hm
    have he := (parallel_edge_iff hu hv hM).mp hm
    let θ := (pairInner u (spinorAct M v)).arg
    have hw : W = diag₂ (fourierPhase θ) (star (fourierPhase θ)) := by
      calc W = (frame u)ᴴ * (frame u * diag₂ (fourierPhase θ) (star (fourierPhase θ)) *
            (frame v)ᴴ) * frame v := congrArg (fun N => (frame u)ᴴ * N * frame v) he
        _ = _ := by
          simp only [Matrix.mul_assoc, hv'.1, Matrix.mul_one]
          rw [← Matrix.mul_assoc, hu'.1, Matrix.one_mul]
    rw [hw]
    change ‖fourierPhase θ‖ = 1
    simp [fourierPhase, Complex.norm_exp]
  · intro h
    have hW : IsUnitaryMat W := isUnitaryMat_mul (isUnitaryMat_mul
      (isUnitaryMat_conjTranspose ⟨hu'.1, hu'.2.1⟩) ⟨hM.1, hM.2.1⟩) ⟨hv'.1, hv'.2.1⟩
    obtain ⟨h₁, h₂⟩ := unit_entry_diagonal hW h
    have hc : W * diag₂ 1 (-1) = diag₂ 1 (-1) * W := by
      ext i j : 2
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, diag₂, h₁, h₂]
    have he : M = frame u * W * (frame v)ᴴ := by
      unfold W
      simp only [Matrix.mul_assoc, hv'.2.1, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hu'.2.1, Matrix.one_mul]
    rw [he, Matrix.mul_assoc, adj_higgs_frame hv, ← Matrix.mul_assoc, Matrix.mul_assoc (frame u),
      hc, ← Matrix.mul_assoc (frame u), ← higgs_in_frame hu]
    simp only [Matrix.mul_assoc]

/-- Warunek pełnego odtworzenia wprost na danych projekcji ’t Hoofta. -/
theorem projection_exact_iff {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
    {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1) {U : NonAbelianLinks n 2}
    (hU : ∀ a x, IsSU2Mat (U a x)) :
    U = localEmbed u 1 (tHooftLinkPhase U u) ↔ ∀ a x, ‖tHooftInner U u a x‖ = 1 := by
  rw [← parallel_iff_reconstruction hu hU]
  exact forall_congr' fun a => forall_congr' fun x =>
    parallel_edge_iff_norm (hu x) (hu (after a x)) (hU a x)

section Transport
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Osadzone łącza należą do SU(2), również między różnymi bazami. -/
theorem localEmbed_su2 {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1)
    (q : ℝ) (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    IsSU2Mat (localEmbed u q A a x) := by
  have hx := frame_su2 (hu x)
  have hy := frame_su2 (hu (after a x))
  have he := (embed_stabilizes pole_unit q A a x).1
  rw [← localEmbed_gauge, nonAbelianGaugeTransform]
  have hw := isUnitaryMat_mul (isUnitaryMat_mul (U := frame (u x)) (V := embed pole q A a x)
    ⟨hx.1, hx.2.1⟩ ⟨he.1, he.2.1⟩)
    (isUnitaryMat_conjTranspose (U := frame (u (after a x))) ⟨hy.1, hy.2.1⟩)
  refine ⟨hw.1, hw.2, ?_⟩
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hx.2.2, he.2.2, hy.2.2,
    star_one, one_mul, one_mul]

/-- Dla każdego niezerowego q rozkład jest możliwy dokładnie wtedy,
gdy wszystkie amplitudy projekcji mają moduł jeden. -/
theorem localEmbed_exists_iff {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1)
    {q : ℝ} (hq : q ≠ 0) {U : NonAbelianLinks n 2} (hU : ∀ a x, IsSU2Mat (U a x)) :
    (∃ A, localEmbed u q A = U) ↔ ∀ a x, ‖tHooftInner U u a x‖ = 1 := by
  constructor
  · rintro ⟨A, rfl⟩ a x
    rw [tHooftInner_local hu]
    simp [gridLink, fourierPhase, Complex.norm_exp]
  · intro h
    let B := tHooftLinkPhase U u
    refine ⟨fun a x => B a x / q, ?_⟩
    refine Eq.trans ?_ ((projection_exact_iff hu hU).mpr h).symm
    funext a x
    simp only [localEmbed, gridLink, one_mul, show q * (B a x / q) = B a x by field_simp, B]

/-- Prawo transportu w obie strony na rzeczywistej krawędzi. -/
theorem local_transport {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1)
    (q : ℝ) (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    localEmbed u q A a x * frame (u (after a x)) =
      frame (u x) * diag₂ (star (gridLink (-q) A a x)) (star (gridLink q A a x)) ∧
    (localEmbed u q A a x)ᴴ * frame (u x) =
      frame (u (after a x)) * diag₂ (gridLink (-q) A a x) (gridLink q A a x) := by
  have hdiag (z : ℂ) : (diag₂ z (star z))ᴴ = diag₂ (star z) z := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [diag₂, Matrix.conjTranspose_apply]
  constructor
  · rw [localEmbed, Matrix.mul_assoc, (frame_su2 (hu (after a x))).1, Matrix.mul_one]
    simp only [gridLink, neg_mul, phase_neg, star_star]
  · rw [localEmbed, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, (frame_su2 (hu x)).1,
      Matrix.mul_one, hdiag]
    simp only [gridLink, neg_mul, phase_neg]

/-- Różnica kowariantna nie otrzymuje dodatkowych wyrazów od zmiany
osi przestrzennej, gdy łącza przenoszą tę oś. -/
theorem jrCovDiff_local {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1)
    (q : ℝ) (A : LinkArray n) (a : Fin 3) (p d : Sites n → SeedPair) :
    jrCovDiff (localEmbed u q A) a (fun x => mixPair (u x) (p x) (d x)) =
      fun x => mixPair (u x) (covDiff (-q) A a p x) (covDiff q A a d x) := by
  funext x i
  simp only [jrCovDiff, covDiff, actPair_between (local_transport hu q A a x).1,
    actPair_between (local_transport hu q A a (before a x)).2, after_before, one_div,
    mixPair_sub, mixPair_smul]

/-- Laplasjan Wilsona na dwóch liniach przy zmiennej osi przestrzennej. -/
theorem jrWilsonLap_local {u : Sites n → SeedPair} (hu : ∀ x, normSq (u x) = 1)
    (q : ℝ) (A : LinkArray n) (p d : Sites n → SeedPair) :
    jrWilsonLap (localEmbed u q A) (fun x => mixPair (u x) (p x) (d x)) =
      fun x => mixPair (u x) (wilsonLap (-q) A p x) (wilsonLap q A d x) := by
  have hf (a : Fin 3) (x : Sites n) := actPair_between (local_transport hu q A a x).1
  have hb (a : Fin 3) (x : Sites n) := actPair_between (local_transport hu q A a (before a x)).2
  funext x i
  simp only [jrWilsonLap, wilsonLap, hf, hb, after_before, mixPair_smul, mixPair_sub, mixPair_sum]

end Transport

/-! ## Audyt zależności -/

#print axioms frame
#print axioms diag₂
#print axioms frame_su2
#print axioms frame_columns
#print axioms higgs_in_frame
#print axioms projector_in_frame
#print axioms hopf_in_frame
#print axioms hopf_conjugate
#print axioms diag₂_mul
#print axioms frame_conjugate_mul
#print axioms embedCircle
#print axioms embedCircle_injective
#print axioms embedCircle_exp
#print axioms hopf_eq_iff_mod
#print axioms hopf_add
#print axioms hopf_adj
#print axioms hopf_su2
#print axioms diagonal_stabilizer
#print axioms adj_higgs_frame
#print axioms stabilizer_iff
#print axioms embedCircle_range
#print axioms generator_massless
#print axioms actPair_mul
#print axioms actPair_one
#print axioms actSpinor_mul
#print axioms actSpinor_one
#print axioms mixPair
#print axioms mix
#print axioms unmixPair
#print axioms unmix
#print axioms mixPair_apply
#print axioms mix_as_iso
#print axioms unmixPair_mixPair
#print axioms mixPair_unmixPair
#print axioms unmix_mix
#print axioms mix_unmix
#print axioms actPair_between
#print axioms actPair_mixPair
#print axioms actSpinor_mix
#print axioms mixPair_add
#print axioms mixPair_sub
#print axioms mixPair_smul
#print axioms mixPair_pauli
#print axioms mixPair_sum
#print axioms jrInner_adj
#print axioms jrInner_unitary
#print axioms jrInner_mix
#print axioms jrDensity_mix
#print axioms WeylDoublet
#print axioms joinPair
#print axioms join
#print axioms pairEquiv
#print axioms fieldEquiv
#print axioms decomposition
#print axioms join_inj
#print axioms embed
#print axioms embed_eq_iff_mod
#print axioms residual
#print axioms embed_stabilizes
#print axioms residual_stabilizes
#print axioms residual_surjective
#print axioms embed_surjective
#print axioms residual_join
#print axioms residual_seed
#print axioms embed_gauge
#print axioms jr_gauge
#print axioms plaquette_embed
#print axioms wilsonAction_embed
#print axioms tHooftInner_embed
#print axioms tHooftPhase_embed
#print axioms tHooftCharge_embed
#print axioms forward_frame
#print axioms backward_frame
#print axioms jrCovDiff_joinPair
#print axioms jrWeylKin_joinPair
#print axioms jrWilsonLap_joinPair
#print axioms jrCovDiff_conjugacy
#print axioms jrWilsonLap_conjugacy
#print axioms mix_smul
#print axioms mix_add
#print axioms fieldLinearEquiv
#print axioms pairLinearEquiv
#print axioms embedCircle_closed
#print axioms edge_entry
#print axioms parallel_edge_iff
#print axioms pole
#print axioms pole_unit
#print axioms frame_pole
#print axioms frame_pole_act
#print axioms localJoin
#print axioms localEquiv
#print axioms localJoin_gauge
#print axioms localEmbed
#print axioms localEmbed_const
#print axioms localEmbed_gauge
#print axioms parallel_iff_reconstruction
#print axioms tHooftInner_local
#print axioms unit_entry_diagonal
#print axioms parallel_edge_iff_norm
#print axioms projection_exact_iff
#print axioms localEmbed_su2
#print axioms localEmbed_exists_iff
#print axioms local_transport
#print axioms jrCovDiff_local
#print axioms jrWilsonLap_local

end SeedCore.L5_HopfEmbedding
