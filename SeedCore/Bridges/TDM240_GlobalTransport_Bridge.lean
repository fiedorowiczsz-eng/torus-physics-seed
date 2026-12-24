import SeedCore.Spine
import SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge

/-!
# P6. Pełny transport w cyklu sześciu warstw
Przy zerowych fazach i kącie π/4 każdy element macierzy przejścia po pięciu
cyklach jest niezerowy w pierwszej składowej. Obliczenia na parach liczb
całkowitych są sprawdzane przez jądro. Faza lokalna i fazy łączy mają
niezależny dowód kowariantności, bez założenia pełnego nośnika.
-/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
noncomputable section

namespace SeedCore.Bridges.TDM240_GlobalTransport_Bridge

open SeedCore L2_Memory240
open SeedCore.Bridges.TDM240_CoexistingSites_Discharge
open SeedCore.Bridges.TDM240_CoupledEcho_VacuumBridge
open SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge

/-! Gaussian integer numerators under one layer and a complete 1D cycle. -/
abbrev Coeff := ℤ × ℤ

def combine (a b : Coeff) : Coeff := (a.1 - b.2, a.2 + b.1)
def asComplex (a : Coeff) : ℂ := ⟨a.1, a.2⟩

theorem asComplex_combine (a b : Coeff) :
    asComplex (combine a b) = asComplex a + Complex.I * asComplex b := by
  apply Complex.ext <;> simp [combine, asComplex, sub_eq_add_neg]

theorem asComplex_ne_zero (a : Coeff) (h : a ≠ (0,0)) : asComplex a ≠ 0 := by
  intro he
  apply h
  apply Prod.ext
  · simpa [asComplex] using congrArg Complex.re he
  · simpa [asComplex] using congrArg Complex.im he

variable {n : ℕ}

def impulse (a j : Fin n) : Coeff := if j = a then (1,0) else (0,0)

def layer (p : Fin n → Fin n) (f : Fin n → Coeff) (j : Fin n) : Coeff :=
  combine (f j) (f (p j))

def axisWalk (p q : Fin n → Fin n) (a : Fin n) : ℕ → Fin n → Coeff
  | 0 => impulse a
  | k+1 => layer q (layer p (axisWalk p q a k))

theorem fullX : ∀ a i : Fin 6, axisWalk flipEvenPair6 flipOddPair6 a 5 i ≠ (0,0) := by
  decide +kernel
theorem fullY : ∀ a i : Fin 4, axisWalk flipEvenPair4 flipOddPair4 a 5 i ≠ (0,0) := by
  decide +kernel
theorem fullZ : ∀ a i : Fin 10, axisWalk flipEvenPair10 flipOddPair10 a 5 i ≠ (0,0) := by
  decide +kernel

abbrev Frame := Fin 240 → L0_Seed.SeedPair

def qAmp : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
def noPhase : Box240 → ℝ := fun _ => 0
def freeCycle : Frame → Frame :=
  tdmFullBrickwall3DCycle 0 (Real.pi / 4) noPhase noPhase noPhase noPhase noPhase noPhase

def tensorFrame (r : ℂ) (X : Fin 6 → Coeff) (Y : Fin 4 → Coeff) (Z : Fin 10 → Coeff) : Frame :=
  fun s =>
    let x := slot240Equiv.symm s
    (r * asComplex (X x.1) * asComplex (Y x.2.1) * asComplex (Z x.2.2), 0)

theorem tensor_eval (r : ℂ) (X : Fin 6 → Coeff) (Y : Fin 4 → Coeff) (Z : Fin 10 → Coeff)
    (x : Box240) :
    tensorFrame r X Y Z (slot240Equiv x) =
    (r * asComplex (X x.1) * asComplex (Y x.2.1) * asComplex (Z x.2.2), 0) := by
  simp only [tensorFrame, slot240Equiv.symm_apply_apply]

private theorem quarter (a b : ℂ) :
    gaugePairMix (Real.pi/4) 0 (a,0) (b,0) = (qAmp * (a + Complex.I * b), 0) := by
  simp [qAmp, gaugePairMix, L0_Seed.rot, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

theorem tensorX (p : Fin 6 → Fin 6) (r : ℂ)
    (X : Fin 6 → Coeff) (Y : Fin 4 → Coeff) (Z : Fin 10 → Coeff) :
    tdmAxisStep (fun x => (p x.1, x.2.1, x.2.2)) (Real.pi/4) noPhase (tensorFrame r X Y Z) =
      tensorFrame (qAmp * r) (layer p X) Y Z := by
  funext slot
  obtain ⟨x, rfl⟩ := slot240Equiv.surjective slot
  rw [tdmAxisStep_eval, tensor_eval, tensor_eval, tensor_eval]
  simp only [noPhase, quarter, layer, asComplex_combine]
  congr 1
  ring

theorem tensorY (p : Fin 4 → Fin 4) (r : ℂ)
    (X : Fin 6 → Coeff) (Y : Fin 4 → Coeff) (Z : Fin 10 → Coeff) :
    tdmAxisStep (fun x => (x.1, p x.2.1, x.2.2)) (Real.pi/4) noPhase (tensorFrame r X Y Z) =
      tensorFrame (qAmp * r) X (layer p Y) Z := by
  funext slot
  obtain ⟨x, rfl⟩ := slot240Equiv.surjective slot
  rw [tdmAxisStep_eval, tensor_eval, tensor_eval, tensor_eval]
  simp only [noPhase, quarter, layer, asComplex_combine]
  congr 1
  ring

theorem tensorZ (p : Fin 10 → Fin 10) (r : ℂ)
    (X : Fin 6 → Coeff) (Y : Fin 4 → Coeff) (Z : Fin 10 → Coeff) :
    tdmAxisStep (fun x => (x.1, x.2.1, p x.2.2)) (Real.pi/4) noPhase (tensorFrame r X Y Z) =
      tensorFrame (qAmp * r) X Y (layer p Z) := by
  funext slot
  obtain ⟨x, rfl⟩ := slot240Equiv.surjective slot
  rw [tdmAxisStep_eval, tensor_eval, tensor_eval, tensor_eval]
  simp only [noPhase, quarter, layer, asComplex_combine]
  congr 1
  ring

theorem tensor_cycle (r : ℂ)
    (X : Fin 6 → Coeff) (Y : Fin 4 → Coeff) (Z : Fin 10 → Coeff) :
    freeCycle (tensorFrame r X Y Z) =
      tensorFrame (qAmp ^ 6 * r)
        (layer flipOddPair6 (layer flipEvenPair6 X))
        (layer flipOddPair4 (layer flipEvenPair4 Y))
        (layer flipOddPair10 (layer flipEvenPair10 Z)) := by
  simp only [freeCycle, tdmFullBrickwall3DCycle, tdm3AxisGaugeEchoStep, L0_Seed.Q_zero]
  unfold partnerX partnerY partnerZ partnerOddX partnerOddY partnerOddZ
  rw [tensorX, tensorY, tensorZ, tensorX, tensorY, tensorZ]
  rw [show qAmp * (qAmp * (qAmp * (qAmp * (qAmp * (qAmp * r))))) = qAmp ^ 6 * r by ring]

def pointSource (x : Box240) : Frame := fun s => if slot240Equiv x = s then (1,0) else (0,0)

theorem tensor_initial (x : Box240) :
    pointSource x = tensorFrame 1 (impulse x.1) (impulse x.2.1) (impulse x.2.2) := by
  funext s
  obtain ⟨y, rfl⟩ := slot240Equiv.surjective s
  rw [tensor_eval]
  rcases x with ⟨i,j,k⟩
  rcases y with ⟨a,b,c⟩
  have h1 : asComplex (1,0) = 1 := by apply Complex.ext <;> simp [asComplex]
  have h0 : asComplex (0,0) = 0 := by apply Complex.ext <;> simp [asComplex]
  by_cases hi : a = i <;> by_cases hj : b = j <;> by_cases hk : c = k <;>
    simp [pointSource, impulse, hi, hj, hk, h1, h0, Ne.symm, eq_comm]

theorem tensor_iterate (x : Box240) (k : ℕ) :
    (freeCycle^[k]) (pointSource x) =
      tensorFrame ((qAmp ^ 6) ^ k)
        (axisWalk flipEvenPair6 flipOddPair6 x.1 k)
        (axisWalk flipEvenPair4 flipOddPair4 x.2.1 k)
        (axisWalk flipEvenPair10 flipOddPair10 x.2.2 k) := by
  induction k with
  | zero => rw [pow_zero]; exact tensor_initial x
  | succ k ih => rw [Function.iterate_succ_apply', ih, tensor_cycle, pow_succ' (qAmp ^ 6) k]; rfl

/-- All 57,600 ordered pairs of sites. There is no random sampling or floating-point threshold. -/
theorem full_support_five_cycles (x y : Box240) :
    0 < L0_Seed.normSq ((freeCycle^[5]) (pointSource x) (slot240Equiv y)) := by
  rw [tensor_iterate, tensor_eval]
  have hq : qAmp ≠ 0 := by unfold qAmp; exact_mod_cast (by positivity : Real.sqrt 2 / 2 ≠ 0)
  have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 (pow_ne_zero 6 hq))
    (asComplex_ne_zero _ (fullX x.1 y.1))) (asComplex_ne_zero _ (fullY x.2.1 y.2.1)))
    (asComplex_ne_zero _ (fullZ x.2.2 y.2.2))
  simpa [L0_Seed.normSq] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)

theorem not_full_before_five (x : Box240) (k : ℕ) (hk : k < 5) :
    ∃ y : Box240, L0_Seed.normSq ((freeCycle^[k]) (pointSource x) (slot240Equiv y)) = 0 := by
  have early : ∀ t : Fin 5,
      (∀ a : Fin 4, ∃ i, axisWalk flipEvenPair4 flipOddPair4 a t.val i = (0,0)) ∨
      (∀ a : Fin 10, ∃ i, axisWalk flipEvenPair10 flipOddPair10 a t.val i = (0,0)) := by
    decide +kernel
  have h0 : asComplex (0,0) = 0 := by apply Complex.ext <;> simp [asComplex]
  rcases early ⟨k,hk⟩ with hy | hz
  · obtain ⟨i, hi⟩ := hy x.2.1
    refine ⟨(0, i, 0), ?_⟩
    rw [tensor_iterate, tensor_eval]
    simp [hi, h0, L0_Seed.normSq]
  · obtain ⟨i, hi⟩ := hz x.2.2
    refine ⟨(0, 0, i), ?_⟩
    rw [tensor_iterate, tensor_eval]
    simp [hi, h0, L0_Seed.normSq]

/-! Local gauge change through all six mixings and the on-site clock. -/
def gaugeFrame (α : Box240 → ℝ) (f : Frame) : Frame :=
  fun s => scalePairRot (α (slot240Equiv.symm s)) (f s)

def gaugeAngle (P : Box240 → Box240) (α θ : Box240 → ℝ) (x : Box240) : ℝ :=
  θ x + α x - α (P x)

theorem angle_antisymmetric (P : Box240 → Box240) (hp : Function.Involutive P)
    (α θ : Box240 → ℝ) (hθ : ∀ x, θ (P x) = - θ x) (x : Box240) :
    gaugeAngle P α θ (P x) = -gaugeAngle P α θ x := by
  unfold gaugeAngle
  rw [hp x, hθ x]
  ring

theorem gauge_axis (P : Box240 → Box240) (κ : ℝ) (α θ : Box240 → ℝ) (f : Frame) :
    tdmAxisStep P κ (gaugeAngle P α θ) (gaugeFrame α f) =
      gaugeFrame α (tdmAxisStep P κ θ f) := by
  funext s
  obtain ⟨x, rfl⟩ := slot240Equiv.surjective s
  simp only [tdmAxisStep_eval, gaugeFrame, slot240Equiv.symm_apply_apply, gaugeAngle,
    scalePairRot, gaugePairMix_local_u1_covariant]

theorem gauge_clock (ω : ℝ) (α : Box240 → ℝ) (f : Frame) :
    (fun s => L0_Seed.Q ω (gaugeFrame α f s)) = gaugeFrame α (fun s => L0_Seed.Q ω (f s)) := by
  funext s
  unfold gaugeFrame scalePairRot L0_Seed.Q
  apply Prod.ext <;> dsimp <;> ring

theorem full_cycle_gauge_covariance (ω κ : ℝ)
    (α a b c d e g : Box240 → ℝ) (f : Frame) :
    tdmFullBrickwall3DCycle ω κ (gaugeAngle partnerX α a) (gaugeAngle partnerY α b)
      (gaugeAngle partnerZ α c) (gaugeAngle partnerOddX α d) (gaugeAngle partnerOddY α e)
      (gaugeAngle partnerOddZ α g) (gaugeFrame α f) =
    gaugeFrame α (tdmFullBrickwall3DCycle ω κ a b c d e g f) := by
  simp only [tdmFullBrickwall3DCycle, tdm3AxisGaugeEchoStep, L0_Seed.Q_zero, gauge_axis]
  exact gauge_clock ω α _


/-- The angles can change from tick to tick. This is a prescribed background,
not an equation of motion for the links. -/
structure Tick where
  ω : ℝ
  κ : ℝ
  a : Box240 → ℝ
  b : Box240 → ℝ
  c : Box240 → ℝ
  d : Box240 → ℝ
  e : Box240 → ℝ
  g : Box240 → ℝ
  ha : ∀ x, a (partnerX x) = -a x
  hb : ∀ x, b (partnerY x) = -b x
  hc : ∀ x, c (partnerZ x) = -c x
  hd : ∀ x, d (partnerOddX x) = -d x
  he : ∀ x, e (partnerOddY x) = -e x
  hg : ∀ x, g (partnerOddZ x) = -g x

def Tick.run (t : Tick) (f : Frame) : Frame :=
  tdmFullBrickwall3DCycle t.ω t.κ t.a t.b t.c t.d t.e t.g f

def runSchedule (T : ℕ → Tick) (start : Frame) : ℕ → Frame
  | 0 => start
  | k+1 => (T k).run (runSchedule T start k)

theorem schedule_norm (T : ℕ → Tick) (start : Frame) (k : ℕ) :
    (∑ x : Box240, L0_Seed.normSq (runSchedule T start k (slot240Equiv x))) =
    ∑ x : Box240, L0_Seed.normSq (start (slot240Equiv x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let t := T k
    exact (tdmFullBrickwall3DCycle_conserves_total_norm t.ω t.κ t.a t.b t.c t.d t.e t.g
      t.ha t.hb t.hc t.hd t.he t.hg (runSchedule T start k)).trans ih

def swapCycle : Frame → Frame :=
  tdmFullBrickwall3DCycle 0 (Real.pi / 2) noPhase noPhase noPhase noPhase noPhase noPhase

/-- Preimage under the six simultaneous full swaps. -/
def swapSource (x : Box240) : Box240 :=
  (flipEvenPair6 (flipOddPair6 x.1), flipEvenPair4 (flipOddPair4 x.2.1),
   flipEvenPair10 (flipOddPair10 x.2.2))

private theorem mix_swap (u v : L0_Seed.SeedPair) :
    gaugePairMix (Real.pi / 2) 0 u v = (Complex.I * v.1, Complex.I * v.2) := by
  simp [gaugePairMix, L0_Seed.rot]

theorem swap_permutation (f : Frame) (x : Box240) :
    swapCycle f (slot240Equiv x) = -f (slot240Equiv (swapSource x)) := by
  have hi : ∀ a : ℂ, Complex.I * (Complex.I * a) = -a := by
    intro a
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  simp only [swapCycle, tdmFullBrickwall3DCycle, tdm3AxisGaugeEchoStep, L0_Seed.Q_zero,
    tdmAxisStep_eval, noPhase, mix_swap, hi, neg_neg]
  rfl

theorem swap_source_iterate (x : Box240) (k : ℕ) :
    (swapSource^[k]) x =
      (((flipEvenPair6 ∘ flipOddPair6)^[k]) x.1, ((flipEvenPair4 ∘ flipOddPair4)^[k]) x.2.1,
       ((flipEvenPair10 ∘ flipOddPair10)^[k]) x.2.2) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, swapSource, Function.comp_apply]

theorem swap_return_time (x : Box240) (k : ℕ) (hk : k ≤ 30) :
    (swapSource^[k]) x = x ↔ k = 0 ∨ k = 30 := by
  have hx : ∀ a : Fin 6, ∀ n : Fin 31,
      ((flipEvenPair6 ∘ flipOddPair6)^[n.val]) a = a ↔ n.val % 3 = 0 := by decide +kernel
  have hy : ∀ a : Fin 4, ∀ n : Fin 31,
      ((flipEvenPair4 ∘ flipOddPair4)^[n.val]) a = a ↔ n.val % 2 = 0 := by decide +kernel
  have hz : ∀ a : Fin 10, ∀ n : Fin 31,
      ((flipEvenPair10 ∘ flipOddPair10)^[n.val]) a = a ↔ n.val % 5 = 0 := by decide +kernel
  rcases x with ⟨i,j,l⟩
  rw [swap_source_iterate, Prod.mk.injEq, Prod.mk.injEq]
  dsimp only
  rw [hx i ⟨k, by omega⟩, hy j ⟨k, by omega⟩, hz l ⟨k, by omega⟩]
  have h : ∀ t : Fin 31, t.val % 3 = 0 ∧ t.val % 2 = 0 ∧ t.val % 5 = 0 ↔
      t.val = 0 ∨ t.val = 30 := by decide
  exact h ⟨k, by omega⟩

end SeedCore.Bridges.TDM240_GlobalTransport_Bridge
