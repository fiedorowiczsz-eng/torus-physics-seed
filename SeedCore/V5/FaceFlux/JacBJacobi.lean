import SeedCore.V5.FaceFlux.JacBLink
import SeedCore.V5.FaceFlux.JacBFace

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace SeedCore.V5.JacB

open SeedCore.V5.B1YM
open SeedCore.V5.B1YM.Tilt
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Obstrukcja Jacobiego dla niezależnych, rzeczywistych pól ścianowych.
Pracujemy na całej fizycznej przestrzeni fazowej 36A razy Faces. O działaniu
nawiasu poza wyszczególnionymi obserwablami niczego nie trzeba zakładać.
W szczególności nie wymagamy struktury Poissona na funkcjach niegładkich. -/

variable {n : Fin 3 → ℕ}

structure State (n : Fin 3 → ℕ) where
  phase : Phase n
  valid : Physical phase
  B : Faces n

abbrev Obs (n : Fin 3 → ℕ) := State n → ℝ
abbrev Operation (n : Fin 3 → ℕ) := Obs n → Obs n → Obs n

def setMom (s : State n) (p : Mom n) : State n :=
  ⟨(s.phase.1, p), s.valid, s.B⟩

theorem setMom_self (s : State n) : setMom s s.phase.2 = s := rfl

def electric (p : Mom n) : Obs n := fun s => momentum p s.phase
def magnetic (a : Fin 3) (x : Sites n) (T : Color) : Obs n :=
  fun s => trPair (s.B a x).val T.val

def atom (r : Side) (a : Fin 3) (x : Sites n) (A : Color) : Obs n :=
  electric (electricTest (edge r a) x A)

def jacobiator (op : Operation n) (F G H : Obs n) : Obs n :=
  fun s => op F (op G H) s + op G (op H F) s + op H (op F G) s

/-- Wystarcza zachowanie nawiasów pędów na tym samym łączu.
Prawa strona jest liczona z formy symplektycznej, bez zgadywania znaku. -/
def Canonical (op : Operation n) : Prop :=
  ∀ (d : Fin 3) (x : Sites n) (A D : Color) (s : State n),
    op (electric (electricTest d x A)) (electric (electricTest d x D)) s =
      omega s.phase (generator s.phase (electricTest d x A))
        (generator s.phase (electricTest d x D))

def SkewMixed (op : Operation n) : Prop :=
  ∀ (p : Mom n) (a : Fin 3) (x : Sites n) (T : Color) (s : State n),
    op (electric p) (magnetic a x T) s = -op (magnetic a x T) (electric p) s

/-- Kierunki generowane przez pędy zachowują zbiór D w sensie
różniczkowania funkcji znikających na D. Dla całej przestrzeni wystarcza {p,0}=0. -/
def TangentOn (op : Operation n) (D : State n → Prop) : Prop :=
  ∀ (p : Mom n) (F : Obs n), (∀ s, D s → F s = 0) →
    ∀ s, D s → op (electric p) F s = 0

variable [∀ a, NeZero (n a)]

/-- Standardowy blok mieszany tensora, testowany tylko na jednej składowej
jednej ściany i kolorach jednego łącza. κ = −1 dla B' = −C(U,E). -/
def MixedOn (op : Operation n) (r : Side) (κ : ℝ) (D : State n → Prop)
    (a : Fin 3) (x : Sites n) (T : Color) : Prop :=
  ∀ (A : Color) (s : State n), D s →
    op (magnetic a x T) (atom r a x A) s =
      κ * trPair (curl r s.valid (electricTest (edge r a) x A).1 a x).val T.val

theorem mixed_edge {op : Operation n} {r : Side} {κ : ℝ} {D : State n → Prop}
    {a : Fin 3} {x : Sites n} {T : Color} (h : after (crossDir r a) x ≠ x)
    (hm : MixedOn op r κ D a x T) (A : Color) (s : State n) (hs : D s) :
    op (magnetic a x T) (atom r a x A) s =
      κ * (orientation r * trPair A.val T.val) := by
  rw [hm _ _ hs, curl_edge r s.valid a x h, Submodule.coe_smul, trPair_smul_left]

/-- Wartość dokładna na trójce B_{−2σ₂}, p_{σ₁}, p_{σ₃}. Dwa wewnętrzne
nawiasy mieszane są zerowe na D, trzeci to funkcja pędowa o kolorze −2σ₂.
Nie wchodzi tu ani {B,B}, ani równanie siły, ani więzy Gaussa. -/
theorem jacobiator_on {op : Operation n} {r : Side} {κ : ℝ} {D : State n → Prop}
    {a : Fin 3} {x : Sites n} (h : after (crossDir r a) x ≠ x)
    (hc : Canonical op) (hk : SkewMixed op) (ht : TangentOn op D)
    (hm : MixedOn op r κ D a x transverse) (s : State n) (hs : D s) :
    jacobiator op (magnetic a x transverse) (atom r a x axisX) (atom r a x axisZ) s =
      κ * (orientation r * 4) := by
  have he : op (atom r a x axisX) (atom r a x axisZ) = atom r a x transverse := by
    funext u
    exact (hc _ _ _ _ u).trans (canonical_electric _ _ _ _ u.phase)
  have hz (u : State n) (hu : D u) :
      op (atom r a x axisZ) (magnetic a x transverse) u = 0 := by
    rw [atom, hk]
    change -op (magnetic a x transverse) (atom r a x axisZ) u = 0
    rw [mixed_edge h hm _ u hu, transverse_Z]
    ring
  have hx (u : State n) (hu : D u) :
      op (magnetic a x transverse) (atom r a x axisX) u = 0 := by
    rw [mixed_edge h hm _ u hu, transverse_X]
    ring
  have h₁ := ht (electricTest (edge r a) x axisX) _ hz s hs
  have h₂ := ht (electricTest (edge r a) x axisZ) _ hx s hs
  rw [jacobiator, he, mixed_edge h hm _ s hs, transverse_norm]
  unfold atom at h₁ h₂ ⊢
  rw [h₁, h₂, add_zero, add_zero]

/-- Na pełnej przestrzeni dana trójka spełnia tożsamość Jacobiego
dokładnie dla zerowego współczynnika mieszania. -/
theorem jacobi_iff_zero {op : Operation n} {r : Side} {κ : ℝ}
    {a : Fin 3} {x : Sites n} (h : after (crossDir r a) x ≠ x)
    (hc : Canonical op) (hk : SkewMixed op) (h0 : ∀ p : Mom n, op (electric p) 0 = 0)
    (hm : MixedOn op r κ (fun _ => True) a x transverse) (s : State n) :
    jacobiator op (magnetic a x transverse) (atom r a x axisX) (atom r a x axisZ) s = 0 ↔
      κ = 0 := by
  have ht : TangentOn op (fun _ => True) := by
    intro p F hF u _
    have hf : F = 0 := funext fun v => hF v trivial
    rw [hf, h0]
    rfl
  rw [jacobiator_on h hc hk ht hm s trivial]
  rw [mul_eq_zero, or_iff_left (mul_ne_zero (orientation_ne_zero r) (by norm_num))]

theorem no_standard_poisson {op : Operation n} {r : Side} {κ : ℝ} (hκ : κ ≠ 0)
    {a : Fin 3} {x : Sites n} (hn : 1 < n (crossDir r a))
    (hc : Canonical op) (hk : SkewMixed op) (h0 : ∀ p : Mom n, op (electric p) 0 = 0)
    (hm : MixedOn op r κ (fun _ => True) a x transverse) (s : State n) :
    jacobiator op (magnetic a x transverse) (atom r a x axisX) (atom r a x axisZ) s ≠ 0 :=
  fun hj => hκ ((jacobi_iff_zero (after_ne hn x) hc hk h0 hm s).mp hj)

end SeedCore.V5.JacB
