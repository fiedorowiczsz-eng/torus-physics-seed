import SeedCore.V5.FaceFlux.FaceBGauge
import SeedCore.V5.YangMills.B1ModifiedSymmetry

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
Rozszerzenie stanu 36A o osobny kolor na każdej z trzech ścian bazowych.
Usuwamy człon Wilsona razem z jego siłą. Pozostawiamy oryginalny Higgs,
JR i metrykę elektryczną. Energia nie jest założeniem definicji rozwiązania.
-/

open SeedCore.V5
open SeedCore.V5.B1Restrict.Regular (C11)

abbrev Extended (n : Fin 3 → ℕ) := Phase n × Faces n

variable {n : Fin 3 → ℕ}

def faceEnergy (B : Faces n) : ℝ := kinetic (B,0)

theorem faceEnergy_eq (B : Faces n) :
    faceEnergy B = (∑ a, ∑ x, trPair (B a x).val (B a x).val) / 2 := by
  rw [faceEnergy,kinetic,metric_pairing,pairing]

theorem faceEnergy_bound (B : Faces n) : ‖B‖ ^ 2 ≤ 4 * faceEnergy B :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (B,(0 : Scalar n))) 2).trans
    (kinetic_bound (B,0))

theorem faceEnergy_nonneg (B : Faces n) : 0 ≤ faceEnergy B :=
  div_nonneg (metric_nonneg (B,0)) (by norm_num)

variable [∀ a, NeZero (n a)]

def removeWilson (U : Links n) : ℝ := -wilson U

theorem removeWilson_c11 : C11 (removeWilson (n := n)) :=
  C11.of_two wilson_smooth.neg

theorem removeWilson_invariant : B1Change.Invariant (removeWilson (n := n)) := by
  intro g U
  simp only [removeWilson,wilson,wilsonPlaquetteAction_gauge_invariant g.val g.unitary]

def total (c : Couplings) (z : Extended n) : ℝ :=
  B1Change.energy c removeWilson z.1 + faceEnergy z.2

theorem total_eq (c : Couplings) (z : Extended n) :
    total c z = kinetic z.1.2 + spatial z.1.1.1 z.1.1.2.1 + quartic c z.1.1.2.1 +
      matter c z.1.1 + faceEnergy z.2 := by
  unfold total B1Change.energy removeWilson hamiltonian potential bosonic
  ring

def acceleration (s : Side) (c : Couplings) (w : Fields n) (B : Faces n) : Mom n :=
  force c w + B1Change.delta removeWilson w + (curlAdj s w.1 B,0)

def drive (s : Side) (c : Couplings) (z : Extended n) : Extended n :=
  ((fieldsSpeed c z.1.1 z.1.2,acceleration s c z.1.1 z.2),-curl s z.1.1.1 z.1.2.1)

def Solves (s : Side) (c : Couplings) (z : ℝ → Extended n) : Prop :=
  ∀ t, HasDerivAt z (drive s c (z t)) t

def transform (g : Gauge n) : Extended n →L[ℝ] Extended n := (gauge g).prodMap (act g)

theorem transform_apply (g : Gauge n) (z : Extended n) :
    transform g z = (gauge g z.1,act g z.2) := rfl

theorem total_gauge (c : Couplings) (g : Gauge n) (z : Extended n) :
    total c (transform g z) = total c z := by
  rw [total,transform_apply,total,B1Change.gauge_energy c removeWilson_invariant]
  simp only [faceEnergy,kinetic,metric_pairing,pairing_gauge]

omit [∀ a, NeZero (n a)] in
theorem act_mom (g : Gauge n) (E : Electric n) : gaugeMom g (E,0) = (act g E,0) := by
  refine Prod.ext rfl ?_
  funext x
  exact map_zero (adjMap (g.unitary x))

theorem acceleration_gauge (s : Side) (c : Couplings) (g : Gauge n) (w : Fields n) (B : Faces n) :
    acceleration s c (gaugeFields g w) (act g B) = gaugeMom g (acceleration s c w B) := by
  rw [acceleration,acceleration,force_gauge,
    B1Change.delta_gauge removeWilson_c11 removeWilson_invariant,map_add,map_add,act_mom]
  exact congrArg (fun E => gaugeMom g (force c w) +
    gaugeMom g (B1Change.delta removeWilson w) + (E,0)) (curlAdj_gauge s g w.1 B)

theorem drive_gauge (s : Side) (c : Couplings) (g : Gauge n) (z : Extended n) :
    drive s c (transform g z) = transform g (drive s c z) := by
  simp only [drive,transform_apply,gauge_apply,fieldsSpeed_gauge,acceleration_gauge]
  refine Prod.ext rfl ?_
  change -curl s (nonAbelianGaugeTransform g.val z.1.1.1) (act g z.1.2.1) = _
  rw [curl_gauge,map_neg]

theorem Solves.gauge_transform {s : Side} {c : Couplings} {z : ℝ → Extended n}
    (hd : Solves s c z) (g : Gauge n) : Solves s c (fun t => transform g (z t)) := by
  intro t
  rw [drive_gauge]
  exact (transform g).hasFDerivAt.comp_hasDerivAt t (hd t)

end SeedCore.V5.FaceB
