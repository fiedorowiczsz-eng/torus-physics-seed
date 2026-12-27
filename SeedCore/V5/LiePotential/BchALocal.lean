import SeedCore.V5.LiePotential.BchAPlate
import SeedCore.V5.LiePotential.BchAPrincipal

/-!
# Przeszkoda w dowolnie małym otoczeniu zera

Także małe transformacje cechowania mają małe podniesienia. Każde
podniesienie wskazanej rodziny ma dodatnią energię. Punkt cięcia przy
−I nie jest przyczyną tej drugiej, lokalnej przeszkody.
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

open Filter
open scoped Topology
open SeedCore.V5.B1Restrict (hopf_continuous)

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]

def identityGauge (n : Fin 3 → ℕ) : Gauge n :=
  ⟨fun _ => 1, fun _ => by simp [IsSU2Mat]⟩

theorem plate_zero (a b : Fin 3) : plateGauge (n := n) a b 0 = identityGauge n := by
  apply Subtype.ext
  funext x
  simp [plateGauge, corners, identityGauge, hopfRot]

theorem plate_continuous (a b : Fin 3) : Continuous (plateGauge (n := n) a b) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro x
  by_cases ha : x a = 0 <;> by_cases hb : x b = 0 <;>
    simp only [ha, hb, ite_true, ite_false]
  · exact continuous_const
  · exact (hopf_continuous tilt).matrix_conjTranspose
  · exact (hopf_continuous north).matrix_conjTranspose
  · exact ((hopf_continuous tilt).mul (hopf_continuous tilt)).matrix_conjTranspose

theorem principal_one (q : ℝ) : principal q 1 = 0 := by
  have he : (SeedCore.V5.B6Cover.matrixQuat 1).im = 0 := by
    ext <;> simp [SeedCore.V5.B6Cover.matrixQuat]
  apply Subtype.ext
  simp [principal, radial, he]

def orbitLink (g : Gauge n) (i : Fin 3) (x : Sites n) : Mat2 :=
  g.val x * (g.val (after i x))ᴴ

def nearLift (q : ℝ) (g : Gauge n) : Potential n :=
  fun i x => principal q (orbitLink g i x)

theorem orbitLink_cont (i : Fin 3) (x : Sites n) :
    Continuous (fun g : Gauge n => orbitLink g i x) :=
  ((continuous_apply x).comp continuous_subtypeVal).mul
    (((continuous_apply (after i x)).comp continuous_subtypeVal).matrix_conjTranspose)

theorem orbitLink_at_id (i : Fin 3) (x : Sites n) :
    orbitLink (identityGauge n) i x = 1 := by simp [orbitLink, identityGauge]

theorem one_ne_minus : (1 : Mat2) ≠ -1 := by
  intro h
  have he := congrFun (congrFun h 0) 0
  norm_num at he

theorem nearLift_limit (q : ℝ) : Tendsto (nearLift q) (𝓝 (identityGauge n)) (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun x => ?_
  have h := (orbitLink_cont i x).tendsto (identityGauge n)
  rw [orbitLink_at_id] at h
  have hc := (principal_continuous q (by simp [IsSU2Mat]) one_ne_minus).tendsto.comp h
  rw [principal_one] at hc
  exact hc

theorem nearLift_lifts {q : ℝ} (hq : q ≠ 0) :
    ∀ᶠ g in 𝓝 (identityGauge n), Lifts q g 0 (nearLift q g) := by
  have he : ∀ᶠ g in 𝓝 (identityGauge n), ∀ i x, orbitLink g i x ≠ -1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun x => ?_
    have h := (orbitLink_cont i x).tendsto (identityGauge n)
    rw [orbitLink_at_id] at h
    exact h.eventually (eventually_ne_nhds one_ne_minus)
  filter_upwards [he] with g hg
  funext i x
  have hu : IsSU2Mat (orbitLink g i x) :=
    su2_mul (g.property x) (su2_dagger (g.property (after i x)))
  simpa only [nonAbelianGaugeTransform, project, nearLift, orbitLink, link_zero,
    Pi.zero_apply, Matrix.mul_one]
    using principal_link hq hu (hg i x)

/-- Każda para otoczeń jedynki i zera zawiera przykład na rzeczywistej
kracie. Zarówno mała gałąź, jak i wszystkie odległe gałęzie mają koszt. -/
theorem local_gap {a b : Fin 3} (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    {q : ℝ} (hq : q ≠ 0) {O : Set (Gauge n)} (hO : O ∈ 𝓝 (identityGauge n))
    {P : Set (Potential n)} (hP : P ∈ 𝓝 0) :
    ∃ g ∈ O, (∃ B ∈ P, Lifts q g 0 B) ∧
      ∀ B, Lifts q g 0 B → (∀ i j x, plaquette (project q B) i j x = 1) ∧ 0 < energy B := by
  have hc : Tendsto (plateGauge (n := n) a b) (𝓝[>] 0) (𝓝 (identityGauge n)) := by
    rw [← plate_zero a b]
    exact (plate_continuous a b).continuousAt.continuousWithinAt
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t < Real.pi / 2 :=
    (gt_mem_nhds (by positivity : 0 < Real.pi / 2)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht0,hlt,ho,hp,hl⟩ := (hpos.and (ht.and ((hc.eventually hO).and
    (((nearLift_limit q |>.comp hc).eventually hP).and
      (hc.eventually (nearLift_lifts hq)))))).exists
  refine ⟨plateGauge a b t, ho, ⟨_, hp, hl⟩, fun B hB => ?_⟩
  have h := (pure_gauge_gap hab ha hb ht0 hlt hq).2 B hB
  exact ⟨h.1, h.2.2⟩

end SeedCore.V5.BchA
