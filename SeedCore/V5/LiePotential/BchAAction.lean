import SeedCore.V5.LiePotential.BchAForm
import SeedCore.V5.LiePotential.BchAAngles

/-!
# Działanie rzeczywistych kątów na całej osiowej przestrzeni fazowej

Przy ustalonym h działanie jest afiniczne. Jego część liniowa zachowuje
formę symplektyczną. Energia i więz Gaussa są niezmiennicze dla pełnego
Higgsa, również wobec dużych zmian kątów węzłowych.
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

variable {n : Fin 3 → ℕ} {u : SeedPair}

def push (g : Gauge n) (X : State n) : State n :=
  ((X.1.1,moveHiggs g X.1.2),moveSpin g X.2.1,X.2.2.1,moveHiggs g X.2.2.2)

theorem scalar_rotate (g : Gauge n) (Φ P : Scalar n) :
    scalarPair (moveHiggs g Φ) (moveHiggs g P) = scalarPair Φ P := by
  have he (Z : Scalar n) : gaugeMom g (0,Z) = (0,moveHiggs g Z) := by
    refine Prod.ext ?_ rfl
    funext a x
    exact map_zero (adjMap (g.unitary x))
  have h := metric_gauge g (0,Φ) (0,P)
  rw [he,he] at h
  exact h

theorem form_preserved (g : Gauge n) (X Y : State n) : form (push g X) (push g Y) = form X Y := by
  have hs : spinArea (moveSpin g X.2.1) (moveSpin g Y.2.1) = spinArea X.2.1 Y.2.1 :=
    spinArea_gauge g _ _
  simp only [form,push,scalar_rotate,hs]

theorem rotate_affine (g : Gauge n) (Φ P : Scalar n) (t : ℝ) :
    moveHiggs g (Φ + t • P) = moveHiggs g Φ + t • moveHiggs g P := by
  funext x
  let T := adjMap (g.unitary x)
  exact (map_add T (Φ x) (t • P x)).trans (congrArg (T (Φ x) + ·) (map_smul T t (P x)))

theorem spin_affine (g : Gauge n) (Ψ V : DoubletField n) (t : ℝ) :
    moveSpin g (Ψ + t • V) = moveSpin g Ψ + t • moveSpin g V := by
  funext x
  let T := isoTensor (g.val x)
  exact (map_add T (Ψ x) (t • V x)).trans (congrArg (T (Ψ x) + ·) (map_smul T t (V x)))

theorem rotate_mul {g k m : Gauge n} (hm : ∀ x, m.val x = g.val x * k.val x) (Φ : Scalar n) :
    moveHiggs m Φ = moveHiggs g (moveHiggs k Φ) := by
  funext x
  apply Subtype.ext
  simp only [moveHiggs,adj,hm,conjTranspose_mul,Matrix.mul_assoc]

variable [∀ i, NeZero (n i)]

def act (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (z : State n) : State n :=
  let g := axialGauge hu q h
  ((gaugeLinks h z.1.1,moveHiggs g z.1.2),moveSpin g z.2.1,z.2.2.1,moveHiggs g z.2.2.2)

def hamiltonian (u : SeedPair) (q : ℝ) (c : Couplings) (z : State n) : ℝ :=
  total q c (axialField u z.1.1) z.1.2 z.2.1 (axialField u z.2.2.1,z.2.2.2)

def constraint (u : SeedPair) (q : ℝ) (b : Sites n → ℝ) (z : State n) : Sites n → ℝ :=
  axialGauss u q b z.1.2 z.2.2.2 z.2.1 z.1.1 z.2.2.1

theorem act_zero (hu : normSq u = 1) (q : ℝ) (z : State n) : act hu q 0 z = z := by
  have h0 (x : Sites n) : (axialGauge hu q (0 : Sites n → ℝ)).val x = 1 := by
    simp [axialGauge,SeedCore.L5_HopfEmbedding.residual,hopfRot]
  have he (Φ : Scalar n) : moveHiggs (axialGauge hu q 0) Φ = Φ := by
    funext x
    apply Subtype.ext
    simp [moveHiggs,adj,h0]
  have hs : moveSpin (axialGauge hu q 0) z.2.1 = z.2.1 := by
    funext x
    rw [moveSpin,h0,actSpinor_one]
  simp only [act,shift_zero,he,hs]

theorem act_add (hu : normSq u = 1) (q : ℝ) (h k : Sites n → ℝ) (z : State n) :
    act hu q (h+k) z = act hu q h (act hu q k z) := by
  have hs : moveSpin (axialGauge hu q (h+k)) z.2.1 =
      moveSpin (axialGauge hu q h) (moveSpin (axialGauge hu q k) z.2.1) := by
    funext x
    simp only [moveSpin,axial_gauge_add hu,actSpinor_mul]
  simp only [act,axial_shift_add,rotate_mul (axial_gauge_add hu q h k),hs]

abbrev action (hu : normSq u = 1) (q : ℝ) : AddAction (Sites n → ℝ) (State n) where
  vadd := act hu q
  zero_vadd := act_zero hu q
  add_vadd := act_add hu q

theorem act_affine (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (z X : State n) (t : ℝ) :
    act hu q h (z + t • X) = act hu q h z + t • push (axialGauge hu q h) X := by
  have ha (A D : LinkArray n) : gaugeLinks h (A + t • D) = gaugeLinks h A + t • D := by
    funext i x
    simp only [gaugeLinks,Pi.add_apply,Pi.smul_apply]
    ring
  simp only [act,push,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,ha,rotate_affine,spin_affine]
  rfl

theorem act_energy (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (z : State n) (c : Couplings) :
    hamiltonian u q c (act hu q h z) = hamiltonian u q c z := by
  let g := axialGauge hu q h
  have hp : gaugeMom g (axialField u z.2.2.1,z.2.2.2) =
      (axialField u z.2.2.1,moveHiggs g z.2.2.2) := by
    refine Prod.ext ?_ rfl
    funext i x
    have hs : adjMap (g.unitary x) (fromSeed u) = fromSeed u :=
      Subtype.ext (residual_stabilizes hu q h x).2
    exact (map_smul (adjMap (g.unitary x)) (z.2.2.1 i x) (fromSeed u)).trans
      (congrArg (fun Z : Color => z.2.2.1 i x • Z) hs)
  have he := full_axis q c hu h z.1.1 z.1.2 z.2.1 (axialField u z.2.2.1,z.2.2.2)
  dsimp only at he
  rw [show gaugeMom (axialGauge hu q h) _ = _ from hp] at he
  exact he

theorem act_constraint (hu : normSq u = 1) (q : ℝ) (h b : Sites n → ℝ) (z : State n) :
    constraint u q b (act hu q h z) = constraint u q b z :=
  axialGauss_gauge hu q h b z.1.2 z.2.2.2 z.2.1 z.1.1 z.2.2.1

end Axis

end SeedCore.V5.BchA
