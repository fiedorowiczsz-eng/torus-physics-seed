import Plane
/-! Multiplexing finite signals. A symbol is measured as a signed area in
the B frame. A pulse adds this measurement to the first channel times the
second. Concatenation is composition of actual maps on the Seed pair.
Finite sums can therefore be compared by equality of the resulting maps,
even across different index sets. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Geometry85.Pulse
open SeedCore.L0_Seed
open Plane (B scale)

def shear (z : ℂ) : SeedPair → SeedPair := linearStep 1 z 0 1

theorem neutral : shear 0 = id := by
  funext u
  simp only [shear,linearStep,one_mul,zero_mul,add_zero,zero_add,id_eq]

theorem sequential (a b : ℂ) : shear a ∘ shear b = shear (a+b) := by
  funext u
  apply Prod.ext <;> simp only [Function.comp_apply,shear,linearStep] <;> ring

structure Gate where
  act : SeedPair → SeedPair
  realisable : ∃ z, act = shear z

theorem ext {p q : Gate} (e : p.act = q.act) : p = q := by
  cases p; cases q; congr

def gate (z : ℂ) : Gate := ⟨shear z,z,rfl⟩

instance : CommMonoid Gate where
  mul p q := ⟨p.act ∘ q.act, by
    obtain ⟨x,hx⟩ := p.realisable
    obtain ⟨y,hy⟩ := q.realisable
    exact ⟨x+y,by rw [hx,hy,sequential]⟩⟩
  one := ⟨id,0,neutral.symm⟩
  mul_assoc _ _ _ := ext rfl
  one_mul _ := ext rfl
  mul_one _ := ext rfl
  mul_comm p q := by
    apply ext
    change p.act ∘ q.act = q.act ∘ p.act
    obtain ⟨x,hx⟩ := p.realisable
    obtain ⟨y,hy⟩ := q.realisable
    rw [hx,hy,sequential,sequential,add_comm]

theorem inject : Function.Injective gate := by
  intro x y he
  have v := congrArg (fun p : Gate => (p.act (0,1)).1) he
  simpa only [gate,shear,linearStep,mul_zero,mul_one,zero_add] using v

def command (z : ℂ) : Gate := gate (canonicalWedge (B (z,1)) (B (0,1)))

theorem measure (z : ℂ) : command z = gate (scale * z) := by
  rw [command,Plane.area]
  simp only [canonicalWedge,mul_one,mul_zero,sub_zero]

theorem observed : Function.Injective command := by
  intro z w e
  rw [measure,measure] at e
  exact Plane.faithful (inject e)

theorem run (z w : ℂ) : command (z+w) = command z * command w := by
  rw [measure,measure,measure,mul_add]
  exact ext (sequential _ _).symm

theorem idle : command 0 = 1 := by rw [measure,mul_zero]; exact ext neutral

structure Sensor (R : Type) [AddCommMonoid R] where
  sound : R → Gate
  stop : sound 0 = 1
  join : ∀ a b, sound (a+b) = sound a * sound b
  decode : Function.Injective sound

def complex : Sensor ℂ := ⟨command,idle,run,observed⟩
def real : Sensor ℝ := ⟨fun x => command x,idle,
  fun x y => by rw [Plane.ofReal_add,run],observed.comp Complex.ofReal_injective⟩

def natural : Sensor ℕ := ⟨fun x => command x,by rw [Nat.cast_zero,idle],
  fun x y => by rw [Nat.cast_add,run], observed.comp Nat.cast_injective⟩
def integer : Sensor ℤ := ⟨fun x => command x,by rw [Int.cast_zero,idle],
  fun x y => by rw [Int.cast_add,run], observed.comp Int.cast_injective⟩
def rational : Sensor ℚ := ⟨fun x => command x,by rw [Rat.cast_zero,idle],
  fun x y => by rw [Rat.cast_add,run], observed.comp Rat.cast_injective⟩

variable {R : Type} {ι κ : Type*}

theorem transmit [AddCommMonoid R] (p : R → Gate) (p0 : p 0 = 1)
    (pa : ∀ x y, p (x+y) = p x * p y) (s : Finset ι) (f : ι → R) :
    p (∑ i ∈ s, f i) = ∏ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,p0,Finset.prod_empty]
  | insert x s h ih => rw [Finset.sum_insert h,pa,ih,Finset.prod_insert h]

theorem packet [AddCommMonoid R] (d : Sensor R) (s : Finset ι) (f : ι → R) :
    d.sound (∑ i ∈ s, f i) = ∏ i ∈ s, d.sound (f i) :=
  transmit _ d.stop d.join s f

theorem equal [AddCommMonoid R] (d : Sensor R) (s : Finset ι) (t : Finset κ)
    (f : ι → R) (g : κ → R) :
    (∑ i ∈ s, f i) = (∑ j ∈ t, g j) ↔
      (∏ i ∈ s, d.sound (f i)) = ∏ j ∈ t, d.sound (g j) := by
  rw [← packet,← packet,d.decode.eq_iff]

theorem bilinear [NonUnitalNonAssocSemiring R] (d : Sensor R) (s : Finset ι)
    (f : ι → R) (a : R) : a * (∑ i ∈ s, f i) = ∑ i ∈ s, a * f i := by
  apply d.decode
  rw [packet]
  exact transmit (fun z => d.sound (a*z)) (by rw [mul_zero,d.stop])
    (fun x y => by rw [mul_add,d.join]) s f

theorem right [NonUnitalNonAssocSemiring R] (d : Sensor R) (s : Finset ι)
    (f : ι → R) (a : R) : (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  apply d.decode
  rw [packet]
  exact transmit (fun z => d.sound (z*a)) (by rw [zero_mul,d.stop])
    (fun x y => by rw [add_mul,d.join]) s f

theorem split [AddCommMonoid R] (d : Sensor R) (s : Finset ι) (f g : ι → R) :
    (∑ i ∈ s, (f i + g i)) = (∑ i ∈ s, f i) + ∑ i ∈ s, g i := by
  apply d.decode
  rw [d.join,packet,packet,packet]
  simp only [d.join,Finset.prod_mul_distrib]

theorem invert [AddCommGroup R] (d : Sensor R) (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, -f i) = -(∑ i ∈ s, f i) := by
  apply d.decode
  rw [packet]
  exact (transmit (fun z => d.sound (-z)) (by rw [neg_zero,d.stop])
    (fun x y => by rw [neg_add,d.join]) s f).symm

theorem diff [AddCommGroup R] (d : Sensor R) (s : Finset ι) (f g : ι → R) :
    (∑ i ∈ s, (f i - g i)) = (∑ i ∈ s, f i) - ∑ i ∈ s, g i := by
  simp only [sub_eq_add_neg,split d,invert d]

theorem lanes [AddCommMonoid R] (d : Sensor R) (s : Finset ι) (t : Finset κ)
    (f : ι → κ → R) : (∑ i ∈ s, ∑ j ∈ t, f i j) = ∑ j ∈ t, ∑ i ∈ s, f i j := by
  apply d.decode
  simp only [packet d]
  exact Finset.prod_comm

theorem repeatSound [AddCommMonoid R] (d : Sensor R) (v : R) (n : ℕ) :
    d.sound (n • v) = d.sound v ^ n := by
  induction n with
  | zero => rw [zero_smul,d.stop,pow_zero]
  | succ n ih => rw [succ_nsmul,d.join,ih,pow_succ]

theorem constant [AddCommMonoid R] (d : Sensor R) (s : Finset ι) (v : R) :
    (∑ _i ∈ s, v) = s.card • v := by
  apply d.decode
  rw [packet,Finset.prod_const,repeatSound]

theorem silence [AddCommMonoid R] (d : Sensor R) (s : Finset ι) :
    (∑ _i ∈ s, (0:R)) = 0 := by rw [constant d,smul_zero]

end Geometry85.Pulse
