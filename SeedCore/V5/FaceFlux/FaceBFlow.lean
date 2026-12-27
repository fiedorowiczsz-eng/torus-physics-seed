import SeedCore.V5.FaceFlux.FaceBEnergy
import SeedCore.V5.FaceFlux.FaceBRegular

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.FaceB

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Globalne rozwiązania dla obydwu równań. Niezależny kolor ścianowy nie
ma narzuconego ograniczenia. Jego normę kontroluje energia rozwiązania,
z tym samym liniowym kosztem Higgsa co dla zwykłych pędów w 36A.
-/

open SeedCore.V5
open Set

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem drive_lip (s : Side) (c : Couplings) :
    LocallyLipschitz (drive (n := n) s c) := by
  have hu : ContDiff ℝ 1 (fun z : Extended n => z.1.1.1) := by fun_prop
  have he : ContDiff ℝ 1 (fun z : Extended n => z.1.2.1) := by fun_prop
  have hb : ContDiff ℝ 1 (fun z : Extended n => z.2) := contDiff_snd
  have h₀ : ContDiff ℝ 1 (fun z : Extended n => z.1) := contDiff_fst
  have hv := (B1Change.vector_lip c removeWilson_c11).comp h₀.locallyLipschitz
  have hf : ContDiff ℝ 1 (fun z : Extended n =>
      ((0 : Fields n),curlAdj s z.1.1.1 z.2,(0 : Scalar n))) :=
    contDiff_const.prodMk ((curlAdj_smooth s hu hb).prodMk contDiff_const)
  have heq : drive (n := n) s c = fun z =>
      (B1Change.vector c removeWilson z.1 + ((0 : Fields n),curlAdj s z.1.1.1 z.2,(0 : Scalar n)),
        -curl s z.1.1.1 z.1.2.1) := by
    funext z
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    exact (add_zero _).symm
  rw [heq]
  exact (hv.add hf.locallyLipschitz).prodMk (curl_smooth s hu he).neg.locallyLipschitz

theorem momentum_growth (c : Couplings) (R H : ℝ) :
    ∃ A D : ℝ, 0 ≤ A ∧ ∀ z : Extended n, Physical z.1 →
      ‖z.1.1.2.2‖ ≤ R → total c z = H →
      ‖z.1.2‖ ≤ A * ‖z.1.1.2.1‖ + D ∧ ‖z.2‖ ≤ A * ‖z.1.1.2.1‖ + D := by
  obtain ⟨B,hB,hb⟩ := matter_lower (n := n) c R
  refine ⟨4*B,2*H + 6*B + 1,by positivity,?_⟩
  intro z hu hψ ht
  have hm := hb z.1.1 (links_bound hu.unitary) hψ
  have hs := spatial_nonneg z.1.1.1 z.1.1.2.1
  have hq := quartic_nonneg c z.1.1.2.1
  rw [total_eq] at ht
  constructor
  · linarith only [hm,hs,hq,ht,faceEnergy_nonneg z.2,kinetic_bound z.1.2,
      sq_nonneg (‖z.1.2‖ - 1)]
  · have hk : 0 ≤ kinetic z.1.2 := div_nonneg (metric_nonneg _) (by norm_num)
    linarith only [hm,hs,hq,ht,hk,faceEnergy_bound z.2,sq_nonneg (‖z.2‖ - 1)]

theorem scaled_bound (s : Side) (c : Couplings) (z₀ : Extended n)
    (hu : Physical z₀.1) (T : ℝ) (hT : 0 < T) :
    ∃ R : ℝ, ∀ (z : ℝ → Extended n) (η : ℝ → ℝ), z 0 = z₀ → (∀ t, |η t| ≤ 1) →
      (∀ t ∈ Icc (-T) T, HasDerivAt z (η t • drive s c (z t)) t) →
      ∀ t ∈ Icc (-T) T, ‖z t‖ ≤ R := by
  let L := Real.sqrt (number z₀.1.1.2.2)
  obtain ⟨A,D,hA,hp⟩ := momentum_growth (n := n) c L (total c z₀)
  obtain ⟨G,hG⟩ := gronwall_window ‖z₀.1.1.2.1‖ A D T
  refine ⟨max (max (max 2 (max G L)) (A*G+D)) (A*G+D),?_⟩
  intro z η h0 hη hd
  have hm : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le,hT.le⟩
  have hs (t : ℝ) (ht : t ∈ Icc (-T) T) : Physical (z t).1 :=
    scaled_physical hT.le (h0.symm ▸ hu) hd ht
  have hψ (t : ℝ) (ht : t ∈ Icc (-T) T) : ‖(z t).1.1.2.2‖ ≤ L := by
    have hh := fixed_on_interval (f := fun u => number (z u).1.1.2.2)
      (fun u hv => scaled_number (hd u hv)) ht hm
    rw [h0] at hh
    exact (number_bound _).trans_eq (congrArg Real.sqrt hh)
  have he (t : ℝ) (ht : t ∈ Icc (-T) T) : total c (z t) = total c z₀ := by
    rw [← h0]
    exact fixed_on_interval (f := fun u => total c (z u))
      (fun u hv => scaled_energy (hd u hv)) ht hm
  have hP (t : ℝ) (ht : t ∈ Icc (-T) T) := hp (z t) (hs t ht) (hψ t ht) (he t ht)
  have hdΦ (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ‖η t • (z t).1.2.2‖ ≤ A*‖(z t).1.1.2.1‖+D := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hη t)).trans
      ((norm_snd_le _).trans (hP t ht).1)
  intro t ht
  have hg := symmetric_growth (f := fun u => (z u).1.1.2.1) (d := fun u => η u • (z u).1.2.2)
    (fun u hv => scaled_higgs (hd u hv)) hdΦ t ht
  rw [h0] at hg
  have hφ := hg.trans (hG t ht)
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hφ hA) (le_refl D)
  rw [Prod.norm_def,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  exact max_le_max (max_le_max (max_le_max (links_bound (hs t ht).unitary)
    (max_le_max hφ (hψ t ht))) ((hP t ht).1.trans hbound)) ((hP t ht).2.trans hbound)

/-- Założenie fizyczności dotyczy tylko łączy początkowych.
Jedyność wśród wszystkich trajektorii pełnego układu. -/
theorem global_Cauchy (s : Side) (c : Couplings) (z₀ : Extended n) (hu : Physical z₀.1) :
    ∃! z : ℝ → Extended n, z 0 = z₀ ∧ Solves s c z :=
  B1Window.global_by_bound (drive_lip s c) z₀ (scaled_bound s c z₀ hu)

end SeedCore.V5.FaceB
