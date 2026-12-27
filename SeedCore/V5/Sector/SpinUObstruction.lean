import SeedCore.V5.Sector.SpinUMotion
import SeedCore.V5.Sector.SpinUFixed

/-!
# Obstrukcja przy niezerowej masie Yukawy

Oba operatory masowe są odwracalne. Zmiana znaku lokalnego członu
nie może zniknąć na niezerowym dublecie przy Φ = H bieguna.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.Product
namespace SeedCore.V5.SpinU

theorem mass_sq (b : Mode) (p : DiracSpinor) : massOp b (massOp b p) = p := by
  cases b <;> simp [massOp, axial, betaSpin, smul_smul, Complex.I_mul_I]

theorem onsite_pole_ne_zero {y : ℝ} (hy : y ≠ 0) {X : IsoSpinor} (hX : X ≠ 0) (b : Mode) :
    onsiteY b y (fromSeed pole) X ≠ 0 := by
  intro h
  have he : isoActSpinor Z (onSpin (massOp b) X) = 0 :=
    (smul_eq_zero_iff_right (Complex.ofReal_ne_zero.mpr hy)).mp h
  have hz : onSpin (massOp b) X = 0 := by
    have hh := congrArg (isoTensor Z) he
    rw [map_zero, isoTensor_apply, ← actSpinor_mul, Z_sq, actSpinor_one] at hh
    exact hh
  apply hX
  funext j
  have hj : massOp b (X j) = 0 := congrFun hz j
  rw [← mass_sq b (X j), hj]
  cases b <;> simp [massOp, axial, betaSpin]

variable {ι : Type} {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d : Model ι}

/-- Przy zerowych m,r potrzebna jest dokładnie zerowość iloczynu gY
z orientacją każdego smaku. Sam parametr gY może być niewidoczny, jeśli
wszystkie orientacje są zerowe. -/
theorem silent_spinH (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : ∀ i, d.y i = 0)
    (w : Config n ι) (i : ι) : spinH (reverseModel d) w i = spinH d w i := by
  rw [spinH, reverse_y]
  change op d.mode (-d.c.m) (-d.c.r) (-d.y i) (linksAt d w i) w.1.2 (w.2.2 i) = _
  rw [spinH, hm, hr, hy i, neg_zero]

variable [Fintype ι]

theorem silent_potential (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : ∀ i, d.y i = 0) :
    vEnergy (n := n) (reverseModel d) = vEnergy d := by
  funext w
  simp only [vEnergy, matterTerm, silent_spinH hm hr hy]
  rfl

theorem silent_energy (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : ∀ i, d.y i = 0)
    (s : World n ι) : energy d (sigma s) = energy d s := by
  have he := reverse_energy d s
  rw [energy, silent_potential hm hr hy] at he
  exact he

theorem silent_speed (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : ∀ i, d.y i = 0)
    (s : World n ι) : speed d (sigma s) = sigma (speed d s) := by
  have he := reverse_speed d s
  have hj : currentR (reverseModel d) (sigma s).1 = currentR d (sigma s).1 := by
    have h : (reverseModel d).c.r = d.c.r := by change -d.c.r = _; simp [hr]
    funext a x
    simp only [currentR, h]
    rfl
  rw [← he]
  simp only [speed, forceU, silent_potential hm hr hy, silent_spinH hm hr hy, hj]

/-- Obstrukcja punktowa. Wystarcza jeden obsadzony smak w jednym węźle.
Nie ma warunku na łącza, pola elektryczne, pozostałe smaki ani źródło Higgsa. -/
theorem speed_defect_at_pole (hm : d.c.m = 0) (hr : d.c.r = 0)
    {s : World n ι} {i : ι} {x : Sites n} (hy : d.y i ≠ 0)
    (hφ : s.1.1.2 x = fromSeed pole) (hX : s.1.2.2 i x ≠ 0) :
    speed d (sigma s) ≠ sigma (speed d s) := by
  intro h
  have he : speed (reverseModel d) s = speed d s := by
    apply involution.injective
    rw [← reverse_speed, reverse_sq]
    exact h
  have hh : (-Complex.I) • spinH (reverseModel d) s.1 i x =
      (-Complex.I) • spinH d s.1 i x :=
    congrArg (fun w : World n ι => w.1.2.2 i x) he
  rw [smul_right_inj (neg_ne_zero.mpr Complex.I_ne_zero), spinH, reverse_y] at hh
  change op d.mode (-d.c.m) (-d.c.r) (-d.y i) (linksAt d s.1 i) s.1.1.2 (s.1.2.2 i) x =
    spinH d s.1 i x at hh
  rw [spinH, hm, hr, neg_zero, op, op, Pi.add_apply, Pi.add_apply, add_right_inj, hφ] at hh
  have hn : onsiteY d.mode (-d.y i) (fromSeed pole) (s.1.2.2 i x) =
      -onsiteY d.mode (d.y i) (fromSeed pole) (s.1.2.2 i x) := by
    rw [onsiteY, onsiteY, Complex.ofReal_neg, neg_smul]
  rw [hn] at hh
  apply onsite_pole_ne_zero hy hX d.mode
  apply smul_right_injective IsoSpinor (by norm_num : (2 : ℝ) ≠ 0)
  dsimp only
  rw [two_smul, smul_zero]
  exact neg_eq_iff_add_eq_zero.mp hh

/-- Pochodna krzywej zawartej w zbiorze punktów stałych liniowej
transformacji jest również przez nią ustalana, także na końcu przedziału. -/
theorem leaves_fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] E} {u : ℝ → E} {v : E} (hd : HasDerivAt u v 0)
    (h0 : T (u 0) = u 0) (hv : T v ≠ v) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ T (u t) ≠ u t := by
  by_contra! h
  have hf (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) (ε / 2)) : T (u r) = u r := by
    rcases hr.1.eq_or_lt with he | hp
    · rwa [← he]
    · exact h r hp (by linarith [hr.2])
  have ht : 0 ∈ Set.Icc (0 : ℝ) (ε / 2) := ⟨le_rfl,by positivity⟩
  have he : HasDerivWithinAt u (T v) (Set.Icc 0 (ε / 2)) 0 :=
    (transform_deriv T hd).hasDerivWithinAt.congr_of_mem (fun r hr => (hf r hr).symm) ht
  exact hv ((uniqueDiffOn_Icc (by positivity : 0 < ε / 2) 0 ht).eq_deriv _
    he hd.hasDerivWithinAt)

/-- Nawet przy hipotetycznej kompensacji sumy źródeł Yukawy spinor
musi opuścić zbiór punktów stałych dowolnie blisko chwili początkowej. -/
theorem sector_escape (hm : d.c.m = 0) (hr : d.c.r = 0)
    {z : ℝ → World n ι} (hz : Motion d z) (hs : Sector (z 0))
    {i : ι} {x : Sites n} (hy : d.y i ≠ 0)
    (hφ : (z 0).1.1.2 x = fromSeed pole) (hX : (z 0).1.2.2 i x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ t, 0 < t ∧ t < ε ∧ ¬Sector (z t) := by
  have hf := (fixed_iff _).mpr hs
  have hn : sigma (speed d (z 0)) ≠ speed d (z 0) := by
    intro he
    apply speed_defect_at_pole (s := z 0) hm hr hy hφ hX
    rw [hf, he]
  obtain ⟨t,ht,he,hn'⟩ := leaves_fixed (hz 0) hf hn hε
  exact ⟨t,ht,he,fun hs' => hn' ((fixed_iff _).mpr hs')⟩

end SeedCore.V5.SpinU
