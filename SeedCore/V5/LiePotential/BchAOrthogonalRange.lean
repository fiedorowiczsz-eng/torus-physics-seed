import SeedCore.V5.LiePotential.BchAOrthogonalPath
import SeedCore.V5.LiePotential.BchAFibres

/-!
# Cały zbiór wartości nad jednym czystym cechowaniem

Dokładnym zbiorem q² razy energia jest domknięta półprosta.
Każdą jej wartość, także początek, realizuje rodzina różnowartościowa
indeksowana przez ℝ. Do tego ostatniego wniosku wystarcza odczytanie
stałego kierunku pełnego obrotu z jednego sąsiedniego łącza.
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

namespace Orthogonal

open Mirror (X Y X_spec Y_spec)

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {u : SeedPair} {q r : ℝ} {k : ℤ}

theorem large_winding (r : ℝ) :
    ∃ k : ℤ, 0 < (k : ℝ) ∧ 2*r ≤ (2 * (k * (2 * Real.pi)))^2 := by
  obtain ⟨k,hk⟩ := exists_int_gt ((|r|+1)/(4 * Real.pi))
  have hp : (0 : ℝ) < k := lt_trans (by positivity) hk
  have he := (div_lt_iff₀ (by positivity : 0 < 4 * Real.pi)).mp hk
  have hx : |r|+1 ≤ 2 * (k * (2 * Real.pi)) := by linarith
  refine ⟨k,hp,le_trans ?_ (pow_le_pow_left₀ (by positivity) hx 2)⟩
  nlinarith [le_abs_self r,sq_nonneg |r|]

theorem path_reaches (ha : 1 < n 0) (hb : 1 < n 1) (hu : normSq u = 1)
    (hr : minimumCost n ≤ r) (hk : 2*r ≤ (2 * (k * (2 * Real.pi)))^2) :
    ∃ t ∈ Set.Icc (0 : ℝ) (Real.pi/2), energy (path n hu k t) = r := by
  have h₀ : energy (path n hu k 0) ≤ r := by
    rw [path_start,chosen_energy ha hb]
    exact hr
  have h₁ : r ≤ energy (path n hu k (Real.pi/2)) := by linarith [path_end ha hu k]
  exact intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi/2)
    (continuous_energy.comp (path_continuous n hu k)).continuousOn ⟨h₀,h₁⟩

theorem family (ha : 1 < n 0) (hb : 1 < n 1) (hq : q ≠ 0) (hr : minimumCost n ≤ r) :
    ∃ F : ℝ → Potential n, Function.Injective F ∧
      ∀ a, Lifts q (frames n) 0 (F a) ∧ q^2 * energy (F a) = r := by
  obtain ⟨k,hk,hl⟩ := large_winding r
  choose t _ ht using fun a => path_reaches ha hb (ray_unit a) hr hl
  let P := fun a => path n (ray_unit a) k (t a)
  have he (a : ℝ) : P a 2 (after 0 0) = (k * (2 * Real.pi)) • fromSeed (ray a) := by
    have hx : after 0 (0 : Sites n) ≠ 0 := fun h => coord_ne ha (congrFun h 0)
    simp only [P,path,ite_true,ite_eq_right hx,winding_start]
  have hi : Function.Injective P := by
    intro a b h
    have hx := congrFun (congrFun h 2) (after 0 0)
    rw [he,he] at hx
    exact ray_injective ((smul_right_inj (by positivity : (k : ℝ) * (2 * Real.pi) ≠ 0)).mp hx)
  refine ⟨fun a => q⁻¹ • P a,fun _ _ h => hi ((smul_right_inj (inv_ne_zero hq)).mp h),?_⟩
  intro a
  rw [scale_iff,← scale_energy,smul_inv_smul₀ hq]
  exact ⟨path_lifts _ _ _,ht a⟩

theorem spectrum (ha : 1 < n 0) (hb : 1 < n 1) (hq : q ≠ 0) :
    {r : ℝ | ∃ P : Potential n, Lifts q (frames n) 0 P ∧ q^2 * energy P = r} =
      Set.Ici (minimumCost n) := by
  ext r
  constructor
  · rintro ⟨P,hP,rfl⟩
    exact (sharp_bound ha hb hq hP).1
  · intro hr
    obtain ⟨F,_,hF⟩ := family ha hb hq hr
    exact ⟨F 0,hF 0⟩

end Orthogonal

end SeedCore.V5.BchA
