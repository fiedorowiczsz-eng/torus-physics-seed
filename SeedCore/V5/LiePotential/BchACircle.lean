import SeedCore.V5.LiePotential.BchAPolar
import SeedCore.V5.LiePotential.BchAAxes
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Ciągłe rodziny reprezentantów w jednym włóknie

Sfera logarytmów jedynki łączy dwa przeciwne pełne obroty. Jeżeli zbiór
energii danego włókna jest przeliczalny, energia jest stała na tej drodze.
Warunek dotyczy wartości energii. Nie wymaga ciągłości wyboru logarytmów.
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

variable {u : SeedPair} {q : ℝ} {n : Fin 3 → ℕ}

def meridian (t : ℝ) : SeedPair := (Real.cos t, Real.sin t)

theorem meridian_unit (t : ℝ) : normSq (meridian t) = 1 := by
  simp only [meridian, normSq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq t

theorem meridian_cont : Continuous (fun t => fromSeed (meridian t)) := by
  apply Continuous.subtype_mk
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [blochHiggs_explicit, meridian] <;> fun_prop

def halfCircle (hu : normSq u = 1) (q t : ℝ) : Color :=
  adjMap (adjoint_unitary (frame_su2 hu)) ((2 * Real.pi / q) • fromSeed (meridian t))

theorem halfCircle_cont (hu : normSq u = 1) (q : ℝ) : Continuous (halfCircle hu q) :=
  (adjMap (adjoint_unitary (frame_su2 hu))).continuous.comp
    (meridian_cont.const_smul (2 * Real.pi / q))

theorem halfCircle_link (hu : normSq u = 1) (hq : q ≠ 0) (t : ℝ) :
    link q (halfCircle hu q t) = 1 := by
  have hf := adjoint_unitary (frame_su2 hu)
  change link q (adj hf _) = 1
  rw [link_conjugate, link_axis (meridian_unit t), mul_div_cancel₀ _ hq]
  simp [hopfRot, hf.2]

theorem halfCircle_endpoints (hu : normSq u = 1) (q : ℝ) :
    halfCircle hu q 0 = (2 * Real.pi / q) • fromSeed u ∧
    halfCircle hu q (Real.pi / 2) = -((2 * Real.pi / q) • fromSeed u) := by
  let T := adjMap (adjoint_unitary (frame_su2 hu))
  have h₀ : T (fromSeed (meridian 0)) = fromSeed u := by
    have h : blochHiggs (meridian 0) = diag₂ 1 (-1) := by
      ext i j : 2
      fin_cases i <;> fin_cases j <;> simp [meridian, blochHiggs_explicit, diag₂]
    apply Subtype.ext
    change frame u * blochHiggs (meridian 0) * (frame u)ᴴ = blochHiggs u
    rw [h, ← higgs_in_frame hu, Matrix.mul_assoc, (frame_su2 hu).2.1, Matrix.mul_one]
  have h₁ : fromSeed (meridian (Real.pi / 2)) = -fromSeed (meridian 0) := by
    apply Subtype.ext
    change blochHiggs (meridian (Real.pi / 2)) = -blochHiggs (meridian 0)
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [meridian, blochHiggs_explicit]
  change T _ = _ ∧ T _ = _
  rw [h₁, map_smul, map_smul, map_neg, h₀, smul_neg]
  exact ⟨rfl,rfl⟩

variable [∀ i, NeZero (n i)]

theorem continuous_energy : Continuous (energy (n := n)) := by
  change Continuous (fun A : Potential n => energy A)
  simp only [energy, SeedCore.V5.B1Restrict.faceSum, trPair_color]
  unfold curl
  fun_prop

def fibreEnergies (q : ℝ) (U : Links n) : Set ℝ :=
  energy '' {A : Potential n | project q A = U}

theorem countable_path {U : Links n} (hc : (fibreEnergies q U).Countable)
    {A : ℝ → Potential n} (ha : Continuous A) (he : ∀ t, project q (A t) = U)
    (s t : ℝ) : energy (A s) = energy (A t) := by
  have hr : Set.range (energy ∘ A) ⊆ fibreEnergies q U := by
    rintro _ ⟨r,rfl⟩
    exact ⟨A r,he r,rfl⟩
  have hs := hc.isTotallyDisconnected _ hr (isPreconnected_range (continuous_energy.comp ha))
  exact hs (Set.mem_range_self s) (Set.mem_range_self t)

/-- Przeliczalność zbioru energii narzuca zerowanie postaci spolaryzowanej
w każdym kierunku pełnego obrotu na łączu jednostkowym. -/
theorem countable_orthogonal (hu : normSq u = 1) (hq : q ≠ 0)
    {A : Potential n} {a : Fin 3} {x : Sites n} (hx : A a x = 0)
    (hc : (fibreEnergies q (project q A)).Countable) :
    curlPair A (pulse a x ((2 * Real.pi / q) • fromSeed u)) = 0 := by
  let B : ℝ → Potential n := fun t => A + pulse a x (halfCircle hu q t)
  have hb : Continuous B := by
    apply continuous_const.add
    exact continuous_pi fun i => continuous_pi fun y =>
      (halfCircle_cont hu q).const_smul (SeedCore.V5.B1Restrict.spike a x 1 i y)
  have he (t : ℝ) : project q (B t) = project q A := by
    funext j y
    by_cases h : j = a ∧ y = x
    · obtain ⟨rfl,rfl⟩ := h
      simp only [project, B, Pi.add_apply, pulse_at, hx, zero_add, halfCircle_link hu hq, link_zero]
    · simp [project, B, pulse, SeedCore.V5.B1Restrict.spike, h]
  have h := countable_path hc hb he 0 (Real.pi / 2)
  obtain ⟨h0,h1⟩ := halfCircle_endpoints hu q
  simp only [B, h0, h1, pulse_neg, ← sub_eq_add_neg] at h
  rw [← polar, h, sub_self]

end SeedCore.V5.BchA
