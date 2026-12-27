import SeedCore.V5.YangMills.B1YMCanonical
import SeedCore.V5.YangMills.B1YMTilt

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace SeedCore.V5.JacB

open SeedCore.V5.B1YM
open SeedCore.V5.B1YM.Tilt
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_EmbeddedJRMaxwell (derivative_prod_iff)
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Kanoniczny nawias pędów na łączach. Przyjmujemy ι_{X_H} ω = dH i
{F,H} = dF(X_H). W ramie SEED U' = −iAU nawias pól ma znak przeciwny
do nawiasu funkcji pędowych. Sprawdzamy go na formie ω z 36A. -/

variable {n : Fin 3 → ℕ}

theorem frame_pair (p q r : Mom n) :
    metric (frameBracket p q) r = metric p (frameBracket q r) := by
  simp only [metric_apply, momentumForm, frameBracket, bracket_pair]
  simp [trPair]

/-- Funkcja pędowa i jej pole Hamiltona. -/
def momentum (p : Mom n) (s : Phase n) : ℝ := metric s.2 p

def generator (s : Phase n) (p : Mom n) : Variation n :=
  (p, 0, frameBracket s.2 p)

theorem generator_omega (s : Phase n) (p : Mom n) (Y : Variation n) :
    omega s (generator s p) Y = metric Y.2.2 p := by
  simp only [omega, generator, frame_pair, metric_comm p Y.2.2]
  rw [spinArea_skew 0, map_zero, neg_zero]
  ring

theorem momentum_rate {s : Phase n} {z : ℝ → Phase n} {Y : Variation n}
    (hd : HasDerivAt z (velocity s Y) 0) (p : Mom n) :
    HasDerivAt (fun t => momentum p (z t)) (omega s (generator s p) Y) 0 := by
  rw [generator_omega]
  simp only [momentum, metric_comm _ p]
  exact (metric p).hasFDerivAt.comp_hasDerivAt 0 ((derivative_prod_iff _ _ _).mp hd).2

/-- Jednoznaczność na rzeczywistych krzywych w T*SU(2) z pozostałymi
polami modelu. Żaden niezależny stopień ścianowy nie jest tu jeszcze dodany. -/
theorem generator_iff {s : Phase n} (hs : Physical s) (p : Mom n) (X : Variation n) :
    (∀ (Y : Variation n) (z : ℝ → Phase n), z 0 = s → (∀ t, Physical (z t)) →
      HasDerivAt z (velocity s Y) 0 →
      HasDerivAt (fun t => momentum p (z t)) (omega s X Y) 0) ↔ X = generator s p := by
  constructor
  · intro h
    apply omega_nondegenerate (s := s)
    intro Y
    obtain ⟨z, he, hu, hd⟩ := velocity_curve hs Y
    exact (h Y z he hu hd).unique (momentum_rate hd p)
  · rintro rfl Y z _ _ hd
    exact momentum_rate hd p

theorem atom_frame (d : Fin 3) (x : Sites n) (A D : Color) :
    frameBracket (electricTest d x A) (electricTest d x D) =
      electricTest d x (bracket A D) := by
  refine Prod.ext ?_ rfl
  funext b y
  by_cases hb : b = d <;> by_cases hy : y = x <;>
    simp [frameBracket, electricTest, hb, hy, bracket, Subtype.ext_iff]

theorem momentum_atom (d : Fin 3) (x : Sites n) (A : Color) (s : Phase n) :
    momentum (electricTest d x A) s = trPair (s.2.1 d x).val A.val :=
  electricTest_pair _ _ _ _

/-- {p_A,p_D} = p_{i(DA−AD)}. Kolejność D,A wynika z ω. -/
theorem canonical_electric (d : Fin 3) (x : Sites n) (A D : Color) (s : Phase n) :
    omega s (generator s (electricTest d x A)) (generator s (electricTest d x D)) =
      momentum (electricTest d x (bracket D A)) s := by
  rw [generator_omega]
  change metric (frameBracket s.2 (electricTest d x D)) (electricTest d x A) = _
  rw [frame_pair, atom_frame]
  rfl

/-- Kolor wybranej składowej B. Jest to −2σ₂ w bazie Pauliego. -/
def transverse : Color := bracket axisZ axisX

theorem transverse_X : trPair axisX.val transverse.val = 0 := by
  rw [trPair_comm]
  exact bracket_self_pair _ _

theorem transverse_Z : trPair axisZ.val transverse.val = 0 := by
  rw [transverse, ← bracket_pair]
  simp [bracket, trPair]

theorem transverse_norm : trPair transverse.val transverse.val = 4 := by
  norm_num [transverse, bracket, axisX, axisZ, trPair, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]

theorem transverse_ne_zero : transverse ≠ 0 := by
  intro h
  have hn := transverse_norm
  simp [h, trPair] at hn

end SeedCore.V5.JacB
