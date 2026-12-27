import SeedCore.V5.Sector.SpinUObstruction
import SeedCore.V5.Sector.SpinUWitness
import SeedCore.V5.Sector.SpinUScalar

/-!
# Ostre kryterium symetrii przy m=r=0

Model dopuszcza zarówno puste zbiory smaków, jak i orientacje zerowe.
Kryterium dotyczy efektywnych sprzężeń, bez założenia ich znaku.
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

variable {ι : Type} {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

variable [Fintype ι] {d : Model ι}

/-- Przy ustalonych łączach i spinorach punktów stałych część energii
nieparzysta względem σ jest dokładnie energią Yukawy. Φ jest dowolne,
w szczególności nie musi leżeć na osi. Twierdzenie nie wymaga m=r=0. -/
theorem energy_defect (d : Model ι) (s : World n ι)
    (hu : reflLinks s.1.1.1 = s.1.1.1) (hx : ∀ i, reflSpin (s.1.2.2 i) = s.1.2.2 i) :
    energy d (sigma s) = energy d s -
      2 * d.weight * ∑ i, ∑ x, sourceY d.mode (d.y i) (s.1.2.2 i x) (s.1.1.2 x) := by
  have hl (i : ι) : linksAt d (reflConfig s.1) i = linksAt d s.1 i := by
    simp only [linksAt, reflConfig_apply, hu]
  have ht (i : ι) :
      matterTerm d (reflConfig s.1) i = matterTerm d s.1 i -
        2 * ∑ x, sourceY d.mode (d.y i) (s.1.2.2 i x) (s.1.1.2 x) := by
    have hy (x : Sites n) :
        sourceY d.mode (d.y i) (s.1.2.2 i x) (reflectC (s.1.1.2 x)) =
          -sourceY d.mode (d.y i) (s.1.2.2 i x) (s.1.1.2 x) := by
      have he : twist (s.1.2.2 i x) = s.1.2.2 i x := congrFun (hx i) x
      have hh := twist_sourceY d.mode (d.y i) (s.1.2.2 i x) (s.1.1.2 x)
      rwa [he] at hh
    rw [matter_split, matter_split, hl]
    simp only [reflConfig_apply, hx i, reflScalar, hy, Finset.sum_neg_distrib]
    ring
  rw [energy, sigma_apply, kinetic, reflMom_metric, vEnergy, refl_bosonic, energy, kinetic,
    vEnergy]
  simp only [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [reflConfig_apply]
  ring

/-- Jeden smak z niezerowym gY⋅orientacja wystarcza do złamania
niezmienniczości energii. Pozostałe dublety mogą być puste. -/
theorem energy_obstruction (d : Model ι) (i : ι) (hi : d.y i ≠ 0) :
    ∃ s : World n ι, valid s ∧ energy d (sigma s) ≠ energy d s := by
  classical
  let X : ι → DoubletField n := fun j _ => if j = i then pair 0 else 0
  let s : World n ι := (((fun _ _ => 1, fun _ => transverseC), 0, X), (0,0), 0)
  have hu : reflLinks s.1.1.1 = s.1.1.1 := funext fun _ => funext fun _ => reflect_one
  have hx (j : ι) : reflSpin (s.1.2.2 j) = s.1.2.2 j := by
    funext x
    change twist (X j x) = X j x
    by_cases h : j = i
    · simp [X, h, (twist_iff _).mpr (pair_split 0)]
    · simp [X, h]
  have hs : valid s := by
    intro a x
    change IsSU2Mat (1 : Mat2)
    simp [IsSU2Mat]
  refine ⟨s,hs,?_⟩
  rw [energy_defect d s hu hx, ne_eq, sub_eq_self]
  apply mul_ne_zero (mul_ne_zero (by norm_num) d.positive.ne')
  rw [Finset.sum_eq_single i]
  · have he (x : Sites n) : sourceY d.mode (d.y i) (s.1.2.2 i x) (s.1.1.2 x) =
        d.y i * 2 := by simp [s, X, pair_source]
    simp only [he, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_ne_zero (by positivity) (mul_ne_zero hi (by norm_num))
  · intro j _ hj
    simp [s, X, hj, sourceY, jrInner, diracInner, pairInner]
  · simp

theorem energy_symmetry_iff (hm : d.c.m = 0) (hr : d.c.r = 0) :
    (∀ s : World n ι, valid s → energy d (sigma s) = energy d s) ↔ ∀ i, d.y i = 0 := by
  refine ⟨fun h i => ?_, fun h s _ => silent_energy hm hr h s⟩
  by_contra hn
  obtain ⟨s,hs,he⟩ := energy_obstruction (n := n) d i hn
  exact he (h s hs)

/-- Taki sam warunek konieczny i wystarczający na komutację prędkości.
Dane testowe mają Φ = H bieguna. -/
theorem speed_symmetry_iff (hm : d.c.m = 0) (hr : d.c.r = 0) :
    (∀ s : World n ι, valid s → speed d (sigma s) = sigma (speed d s)) ↔ ∀ i, d.y i = 0 := by
  refine ⟨fun h i => ?_, fun h s _ => silent_speed hm hr h s⟩
  by_contra hn
  let s : World n ι := (((fun _ _ => 1, fun _ => fromSeed pole), 0, fun _ => layer 0), (0,0), 0)
  have hs : valid s := by
    intro a x
    change IsSU2Mat (1 : Mat2)
    simp [IsSU2Mat]
  have hx : s.1.2.2 i 0 ≠ 0 := by
    intro he
    have hρ : jrDensity (s.1.2.2 i 0) = 4 := (witness_nontrivial (n := n) (fromSeed pole) 0).2
    rw [he] at hρ
    norm_num [jrDensity, diracDensity, normSq] at hρ
  exact speed_defect_at_pole hm hr hn rfl hx (h s hs)

end SeedCore.V5.SpinU
