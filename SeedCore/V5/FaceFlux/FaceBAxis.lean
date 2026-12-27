import SeedCore.V5.FaceFlux.FaceBAdjoint

set_option autoImplicit false
set_option maxHeartbeats 600000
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
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Osadzenie osiowe w normalizacji jednostkowej B1YM. Parametr q w
embed jest dowolny. Strumień rzeczywisty nie występuje pod funkcją
okresową w prawie Faradaya ani w sile. Na osi obie trywializacje
dają identyczny wynik, nawet dla niezależnych początkowych ścian.
-/

variable {n : Fin 3 → ℕ} {u : SeedPair}

def axial (u : SeedPair) (E : LinkArray n) : Electric n :=
  fun a x => E a x • fromSeed u

theorem carry_axis (hu : normSq u = 1) (θ : ℝ) :
    carry (hopfRot θ u) (fromSeed u) = fromSeed u := by
  apply Subtype.ext
  rw [carry_val (adjoint_unitary (hopf_su2 hu θ))]
  exact ((stabilizer_iff hu _).mpr ⟨θ,rfl⟩).2

theorem axis_sub (u : SeedPair) (r t : ℝ) :
    (r - t) • fromSeed u = r • fromSeed u - t • fromSeed u :=
  _root_.sub_smul r t (fromSeed u)

theorem rotation_axis (s : Side) (hu : normSq u = 1) (θ r t : ℝ) :
    rotation s (hopfRot θ u) (r • fromSeed u) (t • fromSeed u) =
      (r-t) • fromSeed u := by
  cases s with
  | right => rw [rotation_right,map_smul,carry_axis hu,axis_sub]
  | left => rw [rotation_left,hopf_adj hu,map_smul,carry_axis hu,axis_sub]

variable [∀ a, NeZero (n a)]

def cyclicFlux (E : LinkArray n) : LinkArray n :=
  fun a x => flux E a (a+1) x

theorem arm_axis (hu : normSq u = 1) (q : ℝ) (A E : LinkArray n)
    (a b : Fin 3) (x : Sites n) :
    arm (embed u q A) (axial u E) a b x = (E a x + E b (after a x)) • fromSeed u := by
  rw [arm,embed,axial,axial,map_smul,carry_axis hu,_root_.add_smul]

theorem faceCurl_axis (s : Side) (hu : normSq u = 1) (q : ℝ) (A E : LinkArray n)
    (a b : Fin 3) (x : Sites n) :
    faceCurl s (embed u q A) (axial u E) a b x = flux E a b x • fromSeed u := by
  rw [faceCurl,plaquette_embed hu,arm_axis hu,arm_axis hu,rotation_axis s hu,flux]
  congr 1
  ring

theorem curl_axis (s : Side) (hu : normSq u = 1) (q : ℝ) (A E : LinkArray n) :
    curl s (embed u q A) (axial u E) = axial u (cyclicFlux E) :=
  funext fun a => funext fun x => faceCurl_axis s hu q A E a (a+1) x

theorem pull_axis (s : Side) (hu : normSq u = 1) (q : ℝ) (A F : LinkArray n) :
    pull (firstFrame s) (embed u q A) (axial u F) = axial u F ∧
    pull (secondFrame s) (embed u q A) (axial u F) = axial u F := by
  constructor <;> funext a x <;> cases s <;>
    simp [pull,axial,plaquette_embed hu,firstFrame,secondFrame,hopf_adj hu,carry_one,carry_axis hu]

theorem incoming_axis (hu : normSq u = 1) (q : ℝ) (A F : LinkArray n)
    (b a : Fin 3) (x : Sites n) :
    incoming (embed u q A) (axial u F b) a x = F b (before a x) • fromSeed u := by
  rw [incoming,embed,axial,hopf_adj hu,map_smul,carry_axis hu]

def cyclicForce (F : LinkArray n) : LinkArray n := fun a x =>
  F a x + F (a-1) (before (a-1) x) - (F (a-1) x + F a (before (a+1) x))

theorem curlAdj_axis (s : Side) (hu : normSq u = 1) (q : ℝ) (A F : LinkArray n) :
    curlAdj s (embed u q A) (axial u F) = axial u (cyclicForce F) := by
  obtain ⟨hf,hg⟩ := pull_axis s hu q A F
  rw [curlAdj,hf,hg]
  funext a x
  rw [Pi.sub_apply,Pi.sub_apply,firstForce,secondForce,incoming_axis hu,incoming_axis hu]
  simp only [axial,cyclicForce,axis_sub,_root_.add_smul]

theorem cyclicForce_flux (A : LinkArray n) : cyclicForce (cyclicFlux A) = magnetic A := by
  funext a x
  have diag (d : Fin 3) (y : Sites n) : flux A d d y = 0 := by
    rw [flux]
    ring
  have prev (d : Fin 3) : d-1+1 = d := by fin_cases d <;> decide
  have expand (f : Fin 3 → ℝ) : (∑ b, f b) = f a + f (a+1) + f (a-1) := by
    rw [Fin.sum_univ_three]
    fin_cases a
    · change _ = f 0 + f 1 + f 2
      rfl
    · change _ = f 1 + f 2 + f 0
      ring
    · change _ = f 2 + f 0 + f 1
      ring
  rw [cyclicForce,magnetic,coDiv,expand]
  simp only [cyclicFlux,diff,prev,diag]
  rw [flux_skew A (a-1) a x,flux_skew A (a-1) a (before (a-1) x)]
  ring

theorem ampere_axis (s : Side) (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) :
    curlAdj s (embed u q A) (axial u (cyclicFlux A)) = axial u (magnetic A) := by
  rw [curlAdj_axis s hu,cyclicForce_flux]

end SeedCore.V5.FaceB
