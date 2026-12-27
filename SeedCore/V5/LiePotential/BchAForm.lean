import SeedCore.V5.LiePotential.BchACharge
import SeedCore.V5.YangMills.B1YMMomentumMap
import SeedCore.V5.YangMills.B1RestrictConservation

/-!
# Stała forma symplektyczna na podukładzie osiowym

Kolejność współrzędnych to ((a,Φ), Ψ, (E,P)). Rzeczywistym pędem
sprzężonym z a jest −E. Oba pola Higgsa pozostają trójskładowe.
Część spinorowa dziedziczy pełną normalizację z 36A.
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

namespace Axis

open SeedCore.V5.B1Restrict (linkPair linkPair_flip linkPair_separates)
variable {n : Fin 3 → ℕ}

abbrev State (n : Fin 3 → ℕ) :=
  (LinkArray n × Scalar n) × DoubletField n × (LinkArray n × Scalar n)

def scalarPair (X Y : Scalar n) : ℝ := metric ((0 : Electric n), X) (0,Y)

theorem scalarPair_comm (X Y : Scalar n) : scalarPair X Y = scalarPair Y X :=
  metric_comm _ _

theorem scalarPair_add (X Y Z : Scalar n) :
    scalarPair X (Y+Z) = scalarPair X Y + scalarPair X Z := by
  have he : ((0 : Electric n),Y+Z) = (0,Y) + (0,Z) := Prod.ext (zero_add _).symm rfl
  unfold scalarPair
  rw [he,map_add]

theorem scalarPair_smul (t : ℝ) (X Y : Scalar n) :
    scalarPair X (t • Y) = t * scalarPair X Y := by
  have he : ((0 : Electric n),t • Y) = t • ((0 : Electric n),Y) :=
    Prod.ext (smul_zero t).symm rfl
  unfold scalarPair
  rw [he,map_smul,smul_eq_mul]

theorem scalarPair_zero (X : Scalar n) : scalarPair X 0 = 0 := map_zero (metric (0,X))

theorem scalarPair_pos (X : Scalar n) (hne : X ≠ 0) : 0 < scalarPair X X := by
  apply metric_pos
  intro h
  exact hne (congrArg Prod.snd h)

def form (X Y : State n) : ℝ :=
  linkPair Y.1.1 X.2.2.1 - linkPair Y.2.2.1 X.1.1 +
    (scalarPair X.1.2 Y.2.2.2 - scalarPair X.2.2.2 Y.1.2) + spinArea X.2.1 Y.2.1

theorem form_skew (X Y : State n) : form X Y = -form Y X := by
  rw [form,form,linkPair_flip X.1.1,linkPair_flip X.2.2.1,scalarPair_comm Y.1.2,
    scalarPair_comm Y.2.2.2,spinArea_skew Y.2.1]
  ring

theorem form_add (X Y Z : State n) : form X (Y+Z) = form X Y + form X Z := by
  have hp (A B C : LinkArray n) : linkPair (A+B) C = linkPair A C + linkPair B C := by
    simp only [linkPair,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  simp only [form,Prod.fst_add,Prod.snd_add,hp,scalarPair_add,map_add]
  ring

theorem form_smul (X Y : State n) (t : ℝ) : form X (t • Y) = t * form X Y := by
  have hp (A B : LinkArray n) : linkPair (t • A) B = t * linkPair A B := by
    simp only [linkPair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  simp only [form,Prod.smul_fst,Prod.smul_snd,hp,scalarPair_smul,map_smul,smul_eq_mul]
  ring

theorem form_nondegenerate {X : State n} (h : ∀ Y, form X Y = 0) : X = 0 := by
  have hz (Y : LinkArray n) : linkPair 0 Y = 0 := by simp [linkPair]
  have ha : X.1.1 = 0 := by
    apply linkPair_separates
    intro Y
    have hh := h ((0,0),0,(Y,0))
    simp only [form,hz,scalarPair_zero,map_zero,sub_zero,add_zero,zero_sub,neg_eq_zero] at hh
    simp [hh,linkPair_flip Y 0,hz]
  have he : X.2.2.1 = 0 := by
    apply linkPair_separates
    intro Y
    have hh := h ((Y,0),0,(0,0))
    simp only [form,hz,scalarPair_zero,map_zero,sub_zero,add_zero] at hh
    simp [hh,linkPair_flip Y 0,hz]
  have hΦ : X.1.2 = 0 := by
    by_contra hn
    have hh := h ((0,0),0,(0,X.1.2))
    simp only [form,hz,scalarPair_zero,map_zero,sub_zero,add_zero,zero_add] at hh
    exact (scalarPair_pos _ hn).ne' hh
  have hP : X.2.2.2 = 0 := by
    by_contra hn
    have hh := h ((0,X.2.2.2),0,(0,0))
    simp only [form,hz,scalarPair_zero,map_zero,sub_zero,add_zero,zero_add,zero_sub,neg_eq_zero] at hh
    exact (scalarPair_pos _ hn).ne' hh
  have hψ : X.2.1 = 0 := by
    apply spinArea_ext
    intro ψ
    have hh := h ((0,0),ψ,(0,0))
    simp only [form,hz,scalarPair_zero,sub_zero,zero_add] at hh
    rw [hh,spinArea_skew 0,map_zero,neg_zero]
  exact Prod.ext (Prod.ext ha hΦ) (Prod.ext hψ (Prod.ext he hP))

end Axis

end SeedCore.V5.BchA
