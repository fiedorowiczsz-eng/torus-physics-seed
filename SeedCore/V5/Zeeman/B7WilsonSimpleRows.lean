import SeedCore.V5.Zeeman.B7WilsonSimpleAlgebra
import SeedCore.V5.Zeeman.B7WilsonSimpleField

/-!
# B7.2. Redukcja hamiltonianu przykładu do sześciu równań

K i M w tym pliku oznaczają współczynniki skalarnych wierszy. M to
podwojony blok masowy, a do K dochodzi i z kinetyki Weyla. Twierdzenia
o wierszach odnoszą się do operatorów v4.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B7Wilson

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open scoped BigOperators Topology

namespace SimpleExample

def K (t : ℂ) (u : Triple) : Triple :=
  ![-u 1 + u 2, u 0 + 2*t*u 1 + u 2, -u 0 - u 1 - 2*t*u 2]

def M (y z : ℂ) (u : Triple) : Triple :=
  ![(10-2*y+2*z)*u 0 - u 1 - u 2,
    -u 0 + (10-2*z)*u 1 + u 2,
    -u 0 + u 1 + (10-2*z)*u 2]

def Rows (y z t : ℂ) (l r p q : Triple) : Prop :=
  ∀ i, Complex.I * K t p i + M y z r i = 8 * l i ∧
       -(Complex.I * K t q i) + M y z l i = 8 * r i ∧
       Complex.I * K (-t) l i + M y z q i = 8 * p i ∧
       -(Complex.I * K (-t) r i) + M y z p i = 8 * q i

theorem rows_flip {y z t : ℂ} {l r p q : Triple} (h : Rows y z t l r p q) :
    Rows y z (-t) p q l r := by
  intro i
  rw [neg_neg]
  exact ⟨(h i).2.2.1, (h i).2.2.2, (h i).1, (h i).2.1⟩

theorem rows_block {y z t : ℂ} {l r p q : Triple} (h : Rows y z t l r p q) :
    Block y z t (l+r) (Complex.I • (p-q)) := by
  have ha (i : Fin 3) : M y z (l+r) i - 8*(l+r) i + K t (Complex.I • (p-q)) i = 0 := by
    have hm : M y z (l+r) i = M y z l i + M y z r i := by
      fin_cases i <;> simp [M] <;> ring
    have hk : K t (Complex.I • (p-q)) i = Complex.I * (K t p i - K t q i) := by
      fin_cases i <;> simp [K] <;> ring
    rw [hm, hk, Pi.add_apply]
    linear_combination (h i).1 + (h i).2.1
  have hb (i : Fin 3) :
      M y z (Complex.I • (p-q)) i + 8*(Complex.I • (p-q)) i + K (-t) (l+r) i = 0 := by
    have hm : M y z (Complex.I • (p-q)) i = Complex.I * (M y z p i - M y z q i) := by
      fin_cases i <;> simp [M] <;> ring
    have hk : K (-t) (l+r) i = K (-t) l i + K (-t) r i := by
      fin_cases i <;> simp [K] <;> ring
    rw [hm, hk, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination -Complex.I * (h i).2.2.1 + Complex.I * (h i).2.2.2 +
      (K (-t) l i + K (-t) r i) * Complex.I_sq
  generalize l + r = u, Complex.I • (p - q) = v at ha hb ⊢
  have ha0 := ha 0
  have ha1 := ha 1
  have ha2 := ha 2
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  simp [M,K] at ha0 ha1 ha2 hb0 hb1 hb2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination ha0
  · linear_combination ha1
  · linear_combination ha2
  · linear_combination hb0
  · linear_combination hb1
  · linear_combination hb2

theorem before_y (x : Sites box) : before 1 x = after 1 x := by
  have hh : ∀ i : Fin 2, i - 1 = i + 1 := by decide
  exact congrArg (fun t : Fin (box 1) => Function.update x 1 t) (hh (x 1))

theorem before_z (x : Sites box) : before 2 x = after 2 x := by
  have hh : ∀ i : Fin 2, i - 1 = i + 1 := by decide
  exact congrArg (fun t : Fin (box 2) => Function.update x 2 t) (hh (x 2))

def firstRow (u : WeylField box) : Triple := fun i => (u (site i 0 0)).1

def secondRow (u : WeylField box) : Triple := fun i => (u (site i 0 0)).2

variable {u : WeylField box} {y z : ℂ}

theorem kin_rows (hy : ∀ x, u (after 1 x) = y • u x)
    (hz : ∀ x, u (after 2 x) = z • u x) (i : Fin 3) :
    2 * (weylKin 1 1 background u (site i 0 0)).1 = Complex.I * K y (secondRow u) i ∧
    2 * (weylKin 1 1 background u (site i 0 0)).2 = Complex.I * K (-y) (firstRow u) i := by
  simp only [weylKin, Fin.sum_univ_three, covDiff, link_value, before_x, site_right, site_left]
  simp only [before_y, before_z, hy, hz]
  have hx (a : Fin 3) : site a 0 0 0 = a := rfl
  simp only [hx]
  fin_cases i <;>
    norm_num [K, firstRow, secondRow, link, pauli, linearStep,
      show (0 : Fin 3) - 1 = 2 by rfl, show (2 : Fin 3) - 1 = 1 by rfl,
      show (1 : Fin 3) + 1 = 2 by rfl, show (2 : Fin 3) + 1 = 0 by rfl] <;>
    constructor <;> ring_nf <;>
      norm_num [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul],
        Complex.I_sq] <;> ring

theorem mass_rows (hy : ∀ x, u (after 1 x) = y • u x)
    (hz : ∀ x, u (after 2 x) = z • u x) (i : Fin 3) :
    2 * (massWilsonOp 2 1 1 background u (site i 0 0)).1 = M y z (firstRow u) i ∧
    2 * (massWilsonOp 2 1 1 background u (site i 0 0)).2 = M y z (secondRow u) i := by
  simp only [massWilsonOp, wilsonLap, Fin.sum_univ_three, link_value, before_x, site_right, site_left]
  simp only [before_y, before_z, hy, hz]
  have hx (a : Fin 3) : site a 0 0 0 = a := rfl
  simp only [hx]
  fin_cases i <;>
    norm_num [M, firstRow, secondRow, link,
      show (0 : Fin 3) - 1 = 2 by rfl, show (2 : Fin 3) - 1 = 1 by rfl,
      show (1 : Fin 3) + 1 = 2 by rfl, show (2 : Fin 3) + 1 = 0 by rfl] <;>
    constructor <;> ring

theorem eigen_rows {Ψ : DiracField box} (he : Eigen 2 1 1 background 4 Ψ)
    (hy : ∀ x, Ψ (after 1 x) = y • Ψ x) (hz : ∀ x, Ψ (after 2 x) = z • Ψ x) :
    Rows y z y (firstRow (left Ψ)) (firstRow (right Ψ))
      (secondRow (left Ψ)) (secondRow (right Ψ)) := by
  intro i
  have hyl (x) : left Ψ (after 1 x) = y • left Ψ x := congrArg Prod.fst (hy x)
  have hzl (x) : left Ψ (after 2 x) = z • left Ψ x := congrArg Prod.fst (hz x)
  have hyr (x) : right Ψ (after 1 x) = y • right Ψ x := congrArg Prod.snd (hy x)
  have hzr (x) : right Ψ (after 2 x) = z • right Ψ x := congrArg Prod.snd (hz x)
  obtain ⟨hl1,hl2⟩ := kin_rows hyl hzl i
  obtain ⟨hr1,hr2⟩ := kin_rows hyr hzr i
  obtain ⟨ml1,ml2⟩ := mass_rows hyl hzl i
  obtain ⟨mr1,mr2⟩ := mass_rows hyr hzr i
  let x := site i 0 0
  have hL : weylKin 1 1 background (left Ψ) x + massWilsonOp 2 1 1 background (right Ψ) x =
      (4 : ℂ) • left Ψ x := by
    have h := congrArg Prod.fst (congrFun he x)
    rw [Complex.ofReal_ofNat] at h
    exact h
  have hR : -weylKin 1 1 background (right Ψ) x + massWilsonOp 2 1 1 background (left Ψ) x =
      (4 : ℂ) • right Ψ x := by
    rw [← weylKin_minus]
    have h := congrArg Prod.snd (congrFun he x)
    rw [Complex.ofReal_ofNat] at h
    exact h
  have e1 := congrArg Prod.fst hL
  have e2 := congrArg Prod.fst hR
  have e3 := congrArg Prod.snd hL
  have e4 := congrArg Prod.snd hR
  simp only [x, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hl1, ← mr1, firstRow]
    linear_combination 2*e1
  · rw [← hr1, ← ml1, firstRow]
    linear_combination 2*e2
  · rw [← hl2, ← mr2, secondRow]
    linear_combination 2*e3
  · rw [← hr2, ← ml2, secondRow]
    linear_combination 2*e4

end SimpleExample

end SeedCore.V5.B7Wilson
