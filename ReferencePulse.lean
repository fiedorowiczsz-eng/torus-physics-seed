import Pulse
/-! Readouts from a signal and a simultaneous reference in a changing frame.
Only the two signed areas at one shot need the same linear transformation.
Frame and origin may vary between samples. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Geometry85.ReferencePulse
open SeedCore.L0_Seed
open Geometry85.Pulse (Gate gate Sensor)

structure Frame where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  origin : ℂ

def det (f : Frame) : ℂ := f.a*f.d-f.b*f.c

def area (f : Frame) (z : ℂ) : ℂ :=
  canonicalWedge (linearStep f.a f.b f.c f.d (z+f.origin,1))
                 (linearStep f.a f.b f.c f.d (f.origin,1))

theorem signal (f : Frame) (z : ℂ) : area f z = det f * z := by
  rw [area,linearStep_wedge]
  simp only [canonicalWedge,mul_one,one_mul,add_sub_cancel_right,det]

theorem reference (f : Frame) : area f 1 = det f := by rw [signal,mul_one]

def read (f : Frame) (z : ℂ) : ℂ := area f z / area f 1

theorem read_eq (f : Frame) (z : ℂ) (h : det f ≠ 0) : read f z = z := by
  rw [read,signal,reference,mul_div_cancel_left₀ z h]

theorem degenerate (f : Frame) (h : det f = 0) (z : ℂ) :
    area f z = 0 ∧ area f 1 = 0 := by rw [signal,reference,h,zero_mul]; exact ⟨rfl,rfl⟩

theorem mixed (f g : Frame) (z : ℂ) (h : det g ≠ 0) (hz : z ≠ 0) :
    area f z / area g 1 = z ↔ det f = det g := by
  rw [signal,reference,div_eq_iff h,mul_comm z,mul_left_inj' hz]

def diagonal (w t : ℂ) : Frame := ⟨w,0,0,1,t⟩

theorem diagonal_det (w t : ℂ) : det (diagonal w t) = w := by simp [det,diagonal]

/-- With the reference suppressed, any two distinct nonzero signals can
agree through different nonsingular frames, with arbitrary origins. -/
theorem ambiguity (z w p q : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    ∃ f g : Frame, f.origin=p ∧ g.origin=q ∧ det f ≠ 0 ∧ det g ≠ 0 ∧
      area f z = area g w ∧ read f z=z ∧ read g w=w := by
  refine ⟨diagonal w p,diagonal z q,rfl,rfl,?_,?_,?_,?_,?_⟩
  · rwa [diagonal_det]
  · rwa [diagonal_det]
  · rw [signal,signal,diagonal_det,diagonal_det,mul_comm]
  · exact read_eq _ _ (by rwa [diagonal_det])
  · exact read_eq _ _ (by rwa [diagonal_det])

/-- An absolute error certificate in terms of the observed reference.
The numerator and denominator may have independent errors. -/
theorem error (f : Frame) (z x y : ℂ) (ε δ : ℝ)
    (hx : ‖x-area f z‖ ≤ ε) (hy : ‖y-area f 1‖ ≤ δ) (hne : y ≠ 0) :
    ‖x/y-z‖ ≤ (ε + δ*‖z‖)/‖y‖ := by
  have e : x/y-z = ((x-area f z)-(y-area f 1)*z)/y := by
    rw [signal,reference]
    field_simp
    ring
  rw [e,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have r := norm_sub_le (x-area f z) ((y-area f 1)*z)
  rw [norm_mul] at r
  exact r.trans (add_le_add hx (mul_le_mul_of_nonneg_right hy (norm_nonneg _)))

theorem direct_gate (z w : ℂ) : gate (z+w) = gate z * gate w :=
  Pulse.ext (Pulse.sequential z w).symm

theorem empty_gate : gate 0 = 1 := Pulse.ext Pulse.neutral

variable {R : Type} [AddCommMonoid R]

/-- A channel is implemented by actually dividing the observed determinants.
It may use a different frame for every input. -/
theorem channel (embed : R → ℂ) (hz : embed 0 = 0)
    (hadd : ∀ a b, embed (a+b) = embed a + embed b) (hi : Function.Injective embed)
    (frames : R → Frame) (h : ∀ a, det (frames a) ≠ 0) :
    ∃ sensor : Sensor R, ∀ x, sensor.sound x = gate (read (frames x) (embed x)) := by
  let emit := fun x => gate (read (frames x) (embed x))
  have law (x : R) : emit x = gate (embed x) :=
    congrArg gate (read_eq (frames x) _ (h x))
  have start : emit 0 = 1 := by rw [law,hz,empty_gate]
  have add (x y : R) : emit (x+y) = emit x * emit y := by
    rw [law,hadd,law,law,direct_gate]
  have faithful : Function.Injective emit := by
    intro x y he
    rw [law,law] at he
    exact hi (Pulse.inject he)
  exact ⟨⟨emit,start,add,faithful⟩,fun _ => rfl⟩

/-- A reference can be remeasured at every symbol of both finite packets. -/
theorem two_packets {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (p : ι → Frame) (q : κ → Frame) (f : ι → ℂ) (g : κ → ℂ)
    (hp : ∀ i ∈ s, det (p i) ≠ 0) (hq : ∀ j ∈ t, det (q j) ≠ 0) :
    (∏ i ∈ s, gate (read (p i) (f i))) = (∏ j ∈ t, gate (read (q j) (g j))) ↔
      (∑ i ∈ s, f i) = ∑ j ∈ t, g j := by
  rw [Finset.prod_congr (s₂:=s) rfl (fun i hi => congrArg gate (read_eq (p i) (f i) (hp i hi))),
      Finset.prod_congr (s₂:=t) rfl (fun j hj => congrArg gate (read_eq (q j) (g j) (hq j hj))),
      ← Pulse.transmit gate empty_gate direct_gate,← Pulse.transmit gate empty_gate direct_gate,
      Pulse.inject.eq_iff]

/-- Fix an arbitrary nonzero gain and an input-dependent origin. -/
theorem available (embed : R → ℂ) (hz : embed 0 = 0)
    (hadd : ∀ a b, embed (a+b) = embed a+embed b) (hi : Function.Injective embed) :
    Nonempty (Sensor R) := by
  obtain ⟨p,_⟩ := channel embed hz hadd hi (fun x => diagonal 2 (embed x))
    (fun x => by rw [diagonal_det]; norm_num)
  exact ⟨p⟩

theorem complex : Nonempty (Sensor ℂ) :=
  available id rfl (fun _ _ => rfl) Function.injective_id

theorem real : Nonempty (Sensor ℝ) :=
  available (fun x : ℝ => (x:ℂ)) rfl (fun x y => Complex.ofReal_add x y) Complex.ofReal_injective

theorem integer : Nonempty (Sensor ℤ) :=
  available (fun x : ℤ => (x:ℂ)) Int.cast_zero (fun x y => Int.cast_add x y) Int.cast_injective

theorem natural : Nonempty (Sensor ℕ) :=
  available (fun x : ℕ => (x:ℂ)) Nat.cast_zero (fun x y => Nat.cast_add x y) Nat.cast_injective

theorem rational : Nonempty (Sensor ℚ) :=
  available (fun x : ℚ => (x:ℂ)) Rat.cast_zero (fun x y => Rat.cast_add x y) Rat.cast_injective

end Geometry85.ReferencePulse
