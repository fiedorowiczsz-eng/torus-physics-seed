import SeedCore.V5.FaceFlux.FaceBNoether
import SeedCore.V5.FaceFlux.FaceBFlow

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
Rzeczywiste dane początkowe na dowolnym niepustym torusie 36A.
W płaszczyźnie 01 mamy U₀ = iσ₁ i U₁ = exp(iπσ₃/4),
a więc P₀₁ = exp(−iπσ₃/2). Jedna ściana z kolorem σ₁ daje
dokładnie 2σ₁ lub −2σ₁. Obliczenie obejmuje też okresy równe jeden.
-/

open Filter
open scoped Topology
open SeedCore.V5.B1YM.Tilt

def badLoop : Mat2 := zLink (-(Real.pi/2))

theorem badLoop_su2 : IsSU2Mat badLoop := zLink_su2 _

theorem badLoop_flip : carry badLoop axisX = -axisX ∧ carry badLoopᴴ axisX = -axisX := by
  have he (θ : ℝ) (h : θ+θ = Real.pi ∨ θ+θ = -Real.pi) :
      carry (zLink θ) axisX = -axisX := by
    apply Subtype.ext
    rw [carry_unitary (adjoint_unitary (zLink_su2 θ)),zLink_adjoint]
    rcases h with ht | ht <;> rw [ht] <;> simp [zLink,turn]
  rw [badLoop,zLink_dagger,neg_neg]
  exact ⟨he _ (Or.inr (by ring)),he _ (Or.inl (by ring))⟩

theorem badLoop_defect (s : Side) :
    defect s badLoop axisX = match s with
    | .right => axisX - -axisX
    | .left => -axisX - axisX := by
  cases s
  · rw [defect_right,badLoop_flip.2]
  · rw [defect_left,badLoop_flip.1]

theorem badLoop_nonzero (s : Side) : defect s badLoop axisX ≠ 0 := by
  have hx : axisX ≠ -axisX := by
    intro he
    have hh := congrArg (fun K : Color => K.val 0 1) he
    norm_num [axisX] at hh
  rw [badLoop_defect]
  cases s
  · exact sub_ne_zero.mpr hx
  · exact sub_ne_zero.mpr (Ne.symm hx)

theorem badLoop_noncommuting : axisX.val * badLoop - badLoop * axisX.val ≠ 0 :=
  (defect_ne_iff .right (adjoint_unitary badLoop_su2) axisX).mp (badLoop_nonzero .right)

variable {n : Fin 3 → ℕ}

def rest (U : Links n) (B : Faces n) : Extended n := (((U,0,0),0),B)

def oneFace (x : Sites n) : Faces n :=
  fun a y => if a = 0 then if y = x then axisX else 0 else 0

def datum (x : Sites n) : Extended n := rest (links n (Real.pi/4)) (oneFace x)

theorem datum_physical (x : Sites n) : Physical (datum x).1 := links_su2 n _

variable [∀ a, NeZero (n a)]

theorem rest_law (U : Links n) (B : Faces n) : GaussLaw (rest U B).1 := by
  intro x
  simp [rest,gauss,covDivE,bracket,vacuum_charge]

theorem datum_loop (x : Sites n) : plaquette (datum x).1.1.1 0 1 x = badLoop := by
  change plaquette (links n (Real.pi/4)) 0 1 x = _
  rw [loop01,show Real.pi/4+Real.pi/4 = Real.pi/2 by ring]
  rfl

theorem datum_source (s : Side) (x : Sites n) :
    source s (datum x).1.1.1 (datum x).2 x = defect s badLoop axisX := by
  rw [source_single s _ _ x 0 (by intro a ha; simp [datum,rest,oneFace,ha])]
  change defect s (plaquette (datum x).1.1.1 0 1 x) (oneFace x 0 x) = _
  rw [datum_loop]
  simp [oneFace]

theorem datum_elsewhere (s : Side) {x y : Sites n} (h : y ≠ x) :
    source s (datum x).1.1.1 (datum x).2 y = 0 := by
  simp [source,datum,rest,oneFace,h,defect_zero]

/-- Brak zachowania dla właściwego rozwiązania pełnego nieliniowego
układu. Jedyność obejmuje wszystkie trajektorie, również te bez
założonych praw zachowania. -/
theorem global_counterexample (s : Side) (c : Couplings) (x : Sites n) :
    ∃ z : ℝ → Extended n, z 0 = datum x ∧ Solves s c z ∧
      (∀ y : ℝ → Extended n, y 0 = datum x → Solves s c y → y = z) ∧
      GaussLaw (z 0).1 ∧ (∀ t, Physical (z t).1) ∧
      (∀ t, total c (z t) = total c (z 0)) ∧
      (∀ t, number (z t).1.1.2.2 = number (z 0).1.1.2.2) ∧
      HasDerivAt (fun t => gauss (z t).1 x) (defect s badLoop axisX).val 0 ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ), gauss (z t).1 x ≠ 0) := by
  obtain ⟨z,⟨hz,hd⟩,huniq⟩ := global_Cauchy s c (datum x) (datum_physical x)
  have hu : Physical (z 0).1 := by rw [hz]; exact datum_physical x
  have h0 : GaussLaw (z 0).1 := by rw [hz]; exact rest_law _ _
  have hs : source s (z 0).1.1.1 (z 0).2 x = defect s badLoop axisX := by rw [hz,datum_source]
  have hn : source s (z 0).1.1.1 (z 0).2 x ≠ 0 := hs.symm ▸ badLoop_nonzero s
  refine ⟨z,hz,hd,fun y hy h => huniq y ⟨hy,h⟩,h0,hd.physical hu,
    fun t => (hd.conservation t 0).1,fun t => (hd.conservation t 0).2,?_,
    hd.immediate_violation hu h0 x hn⟩
  exact (hd.gauss_rate hu 0 x).congr_deriv (congrArg Subtype.val hs)

end SeedCore.V5.FaceB
