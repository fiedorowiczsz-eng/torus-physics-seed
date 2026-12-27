import SeedCore.V5.EYMH.B4MetricTensor

/-!
Physical components in the Euclidean spherical frame of the comparison space.
The coordinate one-forms and oriented fluxes have different scale factors.
The construction parametrizes every antisymmetric tensor on the regular chart.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric

@[ext] structure Vec where
  r : ℝ
  th : ℝ
  ph : ℝ

/-- Conversion from orthonormal components to coordinate one-form components. -/
def line (q σ : ℝ) (u : Vec) : Vec := ⟨u.r, q * u.th, q * σ * u.ph⟩

/-- Oriented areas in the order θφ, φq, qθ. -/
def flux (q σ : ℝ) (v : Vec) : Vec :=
  ⟨q ^ 2 * σ * v.r, q * σ * v.th, q * v.ph⟩

/-- Covariant Faraday tensor with E = -∂ₜA in temporal gauge. -/
def faraday (e b : Vec) : Mat :=
  !![0, -e.r, -e.th, -e.ph;
     e.r, 0, b.ph, -b.th;
     e.th, -b.ph, 0, b.r;
     e.ph, b.th, -b.r, 0]

/-- Components of an excitation density in the same orientation. -/
def excitation (d h : Vec) : Mat :=
  !![0, d.r, d.th, d.ph;
     -d.r, 0, h.ph, -h.th;
     -d.th, -h.ph, 0, h.r;
     -d.ph, h.th, -h.r, 0]

def encode (q σ : ℝ) (E B : Vec) : Mat := faraday (line q σ E) (flux q σ B)
def encodeDual (q σ : ℝ) (D H : Vec) : Mat := excitation (flux q σ D) (line q σ H)

theorem faraday_skew (e b : Vec) : Skew (faraday e b) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [faraday]

theorem excitation_skew (d h : Vec) : Skew (excitation d h) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [excitation]

theorem Skew.ext {F G : Mat} (hf : Skew F) (hg : Skew G)
    (h01 : F 0 1 = G 0 1) (h02 : F 0 2 = G 0 2) (h03 : F 0 3 = G 0 3)
    (h23 : F 2 3 = G 2 3) (h31 : F 3 1 = G 3 1) (h12 : F 1 2 = G 1 2) : F = G := by
  have tr {i j : Ix} (he : F i j = G i j) : F j i = G j i := by
    rw [hf j i, hg j i, he]
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact h01 | exact h02 | exact h03 | exact h23 | exact h31 | exact h12
          | exact tr h01 | exact tr h02 | exact tr h03 | exact tr h23
          | exact tr h31 | exact tr h12 | exact (hf.diag _).trans (hg.diag _).symm

def electric (q σ : ℝ) (F : Mat) : Vec :=
  ⟨-F 0 1, -F 0 2 / q, -F 0 3 / (q * σ)⟩

def magnetic (q σ : ℝ) (F : Mat) : Vec :=
  ⟨F 2 3 / (q ^ 2 * σ), F 3 1 / (q * σ), F 1 2 / q⟩

theorem decode_encode {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ) (E B : Vec) :
    electric q σ (encode q σ E B) = E ∧ magnetic q σ (encode q σ E B) = B := by
  constructor <;> ext <;> simp [electric, magnetic, encode, faraday, flux, line] <;> field_simp

theorem encode_decode {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ) {F : Mat} (hf : Skew F) :
    encode q σ (electric q σ F) (magnetic q σ F) = F := by
  apply Skew.ext (faraday_skew _ _) hf <;>
    simp [electric, magnetic, faraday, flux, line] <;> field_simp

end SeedCore.V5.B4Metric
