import SeedCore.V5.LiePotential.BchAInfinitesimal

/-!
# Wydzielenie momentu materii

Pomocniczy stan 36A z jednostkowymi łączami oraz zerowym polem
elektrycznym pozwala przenieść gotową tożsamość dla momentu Higgsa i JR.
Nie wprowadza żadnego pomocniczego równania ewolucji.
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

open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1Restrict (sum_diff_by_parts linkPair linkPair_flip)
variable {n : Fin 3 → ℕ}

def matterState (z : State n) : Phase n :=
  (((fun _ _ => 1),z.1.2,z.2.1),(0,z.2.2.2))

def matterVector (Y : State n) : Variation n :=
  ((0,Y.1.2),Y.2.1,0,Y.2.2.2)

theorem physical_matter (z : State n) : Physical (matterState z) := by
  intro i x
  simp [matterState,IsSU2Mat]

theorem scalar_test (X : Mom n) (P : Scalar n) : metric X (0,P) = scalarPair X.2 P := by
  simp [scalarPair,metric_apply,momentumForm,trPair]

theorem bracket_empty (X : Mom n) (P : Scalar n) : frameBracket X (0,P) = 0 := by
  refine Prod.ext ?_ rfl
  funext i x
  apply Subtype.ext
  simp [frameBracket,bracket]

theorem matter_rate {z : ℝ → State n} {Y : State n} {t : ℝ} (hd : HasDerivAt z Y t) :
    HasDerivAt (fun s => matterState (z s)) (velocity (matterState (z t)) (matterVector Y)) t := by
  obtain ⟨hc,ht⟩ := (derivative_prod_iff _ _ _).mp hd
  have hΦ := ((derivative_prod_iff _ _ _).mp hc).2
  obtain ⟨hψ,hp⟩ := (derivative_prod_iff _ _ _).mp ht
  have hP := ((derivative_prod_iff _ _ _).mp hp).2
  have he : velocity (matterState (z t)) (matterVector Y) =
      (((0 : Links n),Y.1.2,Y.2.1),(0,Y.2.2.2)) := by
    rw [velocity_apply]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    funext i x
    simp [matterVector,linkSpeed]
  rw [he]
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
  · exact (derivative_prod_iff _ _ _).mpr ⟨hasDerivAt_const t (fun _ _ => (1 : Mat2)),
      (derivative_prod_iff _ _ _).mpr ⟨hΦ,hψ⟩⟩
  · exact (derivative_prod_iff _ _ _).mpr ⟨hasDerivAt_const t (0 : Electric n),hP⟩

variable [∀ i, NeZero (n i)]

theorem form_generator (u : SeedPair) (q : ℝ) (h : Sites n → ℝ) (z Y : State n) :
    form (generator u q h z) Y = -linkPair (spatialGradient h) Y.2.2.1 +
      omega (matterState z) (gaugeGenerator (physical_matter z) (direction u q h)) (matterVector Y) := by
  have hz (E : LinkArray n) : linkPair E 0 = 0 := by simp [linkPair]
  simp only [form,generator,hz,zero_sub,linkPair_flip Y.2.2.1,omega,matterVector,scalar_test,
    bracket_empty,map_zero,add_zero,gaugeGenerator,orbitMom,gaugeMomentumRate,matterState]
  ring

theorem divergence_pair (h : Sites n → ℝ) (E : LinkArray n) :
    (∑ x, h x * divergence E x) = -linkPair (spatialGradient h) E := by
  simp only [divergence,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [sum_diff_by_parts,linkPair,spatialGradient,← Finset.sum_neg_distrib,← neg_mul,neg_sub]

theorem matter_charge (u : SeedPair) (q : ℝ) (h : Sites n → ℝ) (z : State n) :
    testGauss (matterState z) (direction u q h) =
      ∑ x, h x * (jrChargeDensity u q (z.2.1 x) + q * torque u z.1.2 z.2.2.2 x) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have hz : covDivE (matterState z).1.1 (matterState z).2.1 x = 0 := by
    simp [matterState,covDivE]
  have h0 : trPair 0 (fromSeed u).val = 0 := by simp [trPair]
  rw [gauss,hz,direction,Submodule.coe_smul,trPair_smul,trPair_sub_left,
    trPair_sub_left,h0,← charge_seed,torque]
  simp only [matterState]
  ring

theorem paired_constraint (u : SeedPair) (q : ℝ) (h b : Sites n → ℝ) (z : State n) :
    (∑ x, h x * constraint u q b z x) =
      -linkPair (spatialGradient h) z.2.2.1 + (∑ x, h x * (q * b x)) -
        testGauss (matterState z) (direction u q h) := by
  rw [← divergence_pair,matter_charge,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [constraint,axialGauss,jrGauss]
  ring

end Axis

end SeedCore.V5.BchA
