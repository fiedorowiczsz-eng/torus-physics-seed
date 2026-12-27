import SeedCore.V5.LiePotential.BchAAxial
import SeedCore.V5.YangMills.B1YMProjection
import SeedCore.V5.YangMills.B1YMElectricForce
import SeedCore.V5.YangMills.B1YMHomogeneous

/-!
# Lokalna tożsamość Warda z dowolnym Higgsem

Z pracy wirtualnej 36A wydzielamy lokalnie część zależną od Higgsa i JR.
Wystarczy odjąć tę samą tożsamość dla zerowych pól materii przy tych samych
łączach. Składnik Wilsona znika dokładnie. Nie używamy dynamiki Wilsona.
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

open SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {u : SeedPair}

def spinRate (K : Color) (c : Couplings) (w : Fields n) (x : Sites n) : ℝ :=
  2 * (jrInner (isoActSpinor K.val (w.2.2 x)) (dirac c w x)).im

theorem ward_local (c : Couplings) (w : Fields n) (h : ∀ i x, IsUnitaryMat (w.1 i x))
    (K : Color) (x : Sites n) :
    trPair (SeedCore.V5.B1YM.flux w (force c w) x) K.val + spinRate K c w x = 0 := by
  let L : Scalar n := fun y => if y = x then K else 0
  have he := flux_pair w (force c w) h L
  rw [noether_work c w h L] at he
  have hz (X : IsoSpinor) : isoActSpinor 0 X = 0 := by
    funext j
    simp [actSpinor_apply]
  have hs : (∑ y, trPair (SeedCore.V5.B1YM.flux w (force c w) y) (L y).val) =
      trPair (SeedCore.V5.B1YM.flux w (force c w) x) K.val := by
    rw [Finset.sum_eq_single x]
    · simp [L]
    · intro y _ hne
      simp [L,hne,trPair]
    · simp
  rw [hs,Finset.sum_eq_single x] at he
  · simp only [L,ite_eq_left (rfl : x = x)] at he
    exact eq_neg_iff_add_eq_zero.mp he
  · intro y _ hne
    simp [L,hne,hz,vacuum_inner]
  · simp

def torque (u : SeedPair) (Φ P : Scalar n) (x : Sites n) : ℝ :=
  trPair (bracket (Φ x) (P x)).val (fromSeed u).val

def longitudinal (u : SeedPair) (E : Electric n) : LinkArray n :=
  component (fun _ => fromSeed u) E

def source (u : SeedPair) (c : Couplings) (w : Fields n) : LinkArray n :=
  fun i x => linkResponse w.1 w.2.1 i x (fromSeed u) +
    jrCurrent (fromSeed u).val c.r w.1 w.2.2 i x

theorem ward_stabilizer (c : Couplings) (w : Fields n) (h : ∀ i x, IsUnitaryMat (w.1 i x))
    (hs : ∀ i x, w.1 i x * blochHiggs u * (w.1 i x)ᴴ = blochHiggs u) (x : Sites n) :
    divergence (longitudinal u (force c w).1) x - torque u w.2.1 (force c w).2 x +
      spinRate (fromSeed u) c w x = 0 := by
  have he := ward_local c w h (fromSeed u) x
  rw [SeedCore.V5.B1YM.flux, trPair_sub_left,
    component_divergence w.1 (force c w).1 (fun _ => fromSeed u) hs x] at he
  exact he

theorem vacuum_divergence (c : Couplings) (U : Links n) (h : ∀ i x, IsUnitaryMat (U i x))
    (hs : ∀ i x, U i x * blochHiggs u * (U i x)ᴴ = blochHiggs u) (x : Sites n) :
    divergence (longitudinal u (force c (U,0,0)).1) x = 0 := by
  have he := ward_stabilizer (u := u) c (U,0,0) h hs x
  have hz : isoActSpinor (fromSeed u).val 0 = 0 := map_zero (isoTensor _)
  simpa [torque,bracket,trPair,spinRate,hz,vacuum_inner] using he

theorem source_split (u : SeedPair) (c : Couplings) (w : Fields n)
    (h : ∀ i x, IsUnitaryMat (w.1 i x)) :
    longitudinal u (force c w).1 =
      longitudinal u (force c (w.1,0,0)).1 + source u c w := by
  funext i x
  simp only [Pi.add_apply, longitudinal, component, source]
  rw [electric_force_local c w i x (fromSeed u) (h i x),
    electric_force_local c (w.1,0,0) i x (fromSeed u) (h i x),
    linkResponse_eq w.1 w.2.1 i x (fromSeed u) (h i x)]
  have he : bracket (0 : Color) (adj (h i x) 0) = 0 := by
    apply Subtype.ext
    simp [bracket]
  simp only [Pi.zero_apply,he,Submodule.coe_zero,vacuum_current]
  have hz (Y : Mat2) : trPair 0 Y = 0 := by simp [trPair]
  rw [hz,add_zero,add_zero,add_assoc]

theorem source_ward (c : Couplings) (w : Fields n)
    (h : ∀ i x, IsUnitaryMat (w.1 i x))
    (hs : ∀ i x, w.1 i x * blochHiggs u * (w.1 i x)ᴴ = blochHiggs u) (x : Sites n) :
    divergence (source u c w) x - torque u w.2.1 (force c w).2 x +
      spinRate (fromSeed u) c w x = 0 := by
  have hdiv (F G : LinkArray n) : divergence (F + G) x = divergence F x + divergence G x := by
    simp only [divergence,diff,Pi.add_apply,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  have he := ward_stabilizer c w h hs x
  rwa [source_split u c w h, hdiv, vacuum_divergence c w.1 h hs x, zero_add] at he

end SeedCore.V5.BchA
