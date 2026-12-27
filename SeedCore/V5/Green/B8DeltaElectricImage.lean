import SeedCore.V5.Green.B8DeltaIntegerQuartic
import SeedCore.V5.Green.B8DeltaIntegerInterior
import SeedCore.V5.Green.B8DeltaIntegerMonotone

/-!
Differencing the finite-volume image removes the unknown constant
exactly. The leading field correction is evaluated at the edge midpoint
and the remainder is cubic in distance, including the first shell.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B8Delta

def finiteEdge (k : ℕ) (a : Fin 3) (m : Z3) :=
  finiteKernel k m - finiteKernel k (m + integerAxis a)

theorem integerLap_constant (c : ℝ) (m : Z3) : integerLap (fun _ ↦ c) m = 0 := by
  simp [integerLap, two_mul]

theorem integerStep_harmonicImage :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ m : Z3, ‖integerPoint m‖ < width k / 16 → ∀ a : Fin 3,
      |integerStep a (harmonicImage k) m| ≤ B * (‖integerPoint m‖ + 1) ^ 3 / width k ^ 5 := by
  obtain ⟨C, hc, hC⟩ := integerStep_interior
  obtain ⟨D, hd, hD⟩ := harmonicImage_quartic
  refine ⟨16 * C * D, by positivity, ?_⟩
  intro k m hm a
  have hp := width_pos k
  by_cases hz : m = 0
  · rw [integerStep, hz, zero_add, harmonicImage_edge, sub_self, abs_zero]
    positivity
  have hr := integerPoint_one_le hz
  let R := ‖integerPoint m‖ + 1
  let A := D * (2 * R) ^ 4 / width k ^ 5
  let f := harmonicImage k - (fun _ ↦ harmonicImage k 0)
  have hR : 0 < R := by unfold R; positivity
  have ha : 0 < A := by unfold A; positivity
  have hv (j : Z3) (hj : ‖integerPoint j‖ ≤ 2 * ‖integerPoint m‖) : |f j| ≤ A := by
    refine (hD k j (by linarith)).trans ?_
    unfold A R
    gcongr
    linarith
  have ht := hC R A hR ha f m a (hv m (by linarith)) (hv _ (by
    rw [integerPoint_add_axis]
    exact (norm_add_le _ _).trans (by rw [axes.orthonormal.norm_eq_one]; linarith)))
  have he : |integerStep a f m| ≤ C * A / R := by
    apply ht
    intro _ n hn
    have hu : ‖integerPoint (m + n)‖ ≤ 2 * ‖integerPoint m‖ := by
      rw [integerPoint_add]
      exact (norm_add_le _ _).trans (by unfold R at hn; linarith)
    refine ⟨hv _ hu, ?_⟩
    rw [show f = harmonicImage k - (fun _ ↦ harmonicImage k 0) from rfl, integerLap_sub,
      harmonicImage_lap (by linarith), integerLap_constant, sub_zero, abs_zero]
    positivity
  have hf : integerStep a f m = integerStep a (harmonicImage k) m := by
    simp only [integerStep, f, Pi.sub_apply]
    ring
  rw [hf] at he
  refine he.trans_eq ?_
  change C * (D * (2 * R) ^ 4 / width k ^ 5) / R = 16 * C * D * R ^ 3 / width k ^ 5
  field_simp
  ring

theorem finiteEdge_image (k : ℕ) (a : Fin 3) (m : Z3) :
    finiteEdge k a m - axisDrop a m + (integerPoint m a + 1 / 2) / (3 * width k ^ 3) =
      -integerStep a (harmonicImage k) m := by
  have he : ‖integerPoint (m + integerAxis a)‖ ^ 2 =
      ‖integerPoint m‖ ^ 2 + (1 + 2 * integerPoint m a) := by
    rw [integerPoint_add_axis]
    have hu := radialSquare_add (integerPoint m) a
    unfold radialSquare at hu
    linarith
  rw [finiteEdge, axisDrop, integerStep, harmonicImage, harmonicImage, he]
  ring

theorem finiteEdge_volume_expansion :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ m : Z3, ‖integerPoint m‖ < width k / 16 → ∀ a : Fin 3,
      |finiteEdge k a m - axisDrop a m + (integerPoint m a + 1 / 2) / (3 * width k ^ 3)| ≤
        B * (‖integerPoint m‖ + 1) ^ 3 / width k ^ 5 := by
  obtain ⟨B, hb, hB⟩ := integerStep_harmonicImage
  refine ⟨B, hb, ?_⟩
  intro k m hm a
  rw [finiteEdge_image, abs_neg]
  exact hB k m hm a

end SeedCore.V5.B8Delta
