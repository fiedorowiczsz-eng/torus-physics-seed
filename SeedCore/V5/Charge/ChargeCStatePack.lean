import SeedCore.V5.Charge.ChargeCOrbit
import SeedCore.V5.Charge.ChargeCNonlinear

/-!
# Wierne włożenie całych danych z dwiema wagami ±q

Dla dowolnej wspólnej dodatniej wagi i dowolnych pozycji smaków
używamy partnera Kramersa z korektą fazy. Składniki U i Φ można
wybrać swobodnie. Abelowe A i E przenosimy bez zmian. Kodowanie nie
wymaga punktowej neutralności wejściowej pary Diraca. Jest to wynik
o danych i cechowaniu, bez zgodności z prądem i przepływem.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {ι : Type} {d : Model ι} {i j : ι} {q : ℝ}

def scaledPack (d : Model ι) (p : DiracSpinor) : IsoSpinor :=
  packed ((copyScale d : ℂ) • p)

theorem scaledPack_injective (d : Model ι) : Function.Injective (scaledPack d) := by
  have hn : (copyScale d : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    intro he
    have hh := copy_normalization d
    rw [he] at hh
    norm_num at hh
  intro p v he
  exact (smul_right_inj hn).mp (packed_injective he)

theorem scaledPack_smul (d : Model ι) (c : ℂ) (p : DiracSpinor) :
    scaledPack d (c • p) = c • scaledPack d p := by
  rw [scaledPack,scaledPack,smul_comm,packed_smul]

theorem scaledPack_density (d : Model ι) (p : DiracSpinor) :
    d.weight * jrDensity (scaledPack d p) = diracDensity p := by
  rw [scaledPack,packed_number,scaled_spin_density,← mul_assoc,← mul_assoc,
    mul_assoc d.weight 2,copy_normalization,one_mul]

open scoped Classical in
def placePack (d : Model ι) (i j : ι) (p v : DiracSpinor) : ι → IsoSpinor :=
  fun k => if k = i then scaledPack d p else if k = j then scaledPack d v else 0

theorem placePack_eq (hij : i ≠ j) (d : Model ι) (p v : DiracSpinor) :
    placePack d i j p v i = scaledPack d p ∧ placePack d i j p v j = scaledPack d v := by
  simp [placePack,hij.symm]

theorem placePack_gauge (hi : d.Q i = -q) (hj : d.Q j = q) (t : ℝ)
    (p v : DiracSpinor) (k : ι) :
    placePack d i j (phase (-q) t • p) (phase q t • v) k =
      phase (d.Q k) t • placePack d i j p v k := by
  by_cases hk : k = i
  · subst k
    simp [placePack,scaledPack_smul,hi]
  · by_cases hk' : k = j
    · simp [placePack,hk',scaledPack_smul,hj,show j ≠ i by simpa [hk'] using hk]
    · simp [placePack,hk,hk']

theorem placePack_neutral (d : Model ι) (i j : ι) (p v : DiracSpinor) (k : ι) :
    charge (placePack d i j p v k) = 0 := by
  unfold placePack
  split_ifs <;> simp only [scaledPack,packed_charge,empty_charge]

variable [Fintype ι]

theorem placePack_sum (d : Model ι) (hij : i ≠ j) (p v : DiracSpinor) (a : ι → ℝ) :
    d.weight * ∑ k, a k * jrDensity (placePack d i j p v k) =
      a i * diracDensity p + a j * diracDensity v := by
  classical
  have he (k : ι) : a k * jrDensity (placePack d i j p v k) =
      (if k = i then a i * jrDensity (scaledPack d p) else 0) +
      (if k = j then a j * jrDensity (scaledPack d v) else 0) := by
    by_cases hi : k = i
    · subst k
      simp [placePack,hij]
    · by_cases hj : k = j
      · subst k
        simp [placePack,hij.symm]
      · simp [placePack,hi,hj,(density_zero_iff _).mpr rfl]
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  linear_combination a i * scaledPack_density d p + a j * scaledPack_density d v

variable {n : Fin 3 → ℕ}

def packedWorld (d : Model ι) (i j : ι) (U : Links n) (Φ : Scalar n)
    (s : State2 n) : World n ι :=
  (((U,Φ),s.2.1,fun k x => placePack d i j (s.1.2 x) (s.1.1 x) k),0,s.2.2)

omit [Fintype ι] in
theorem packedWorld_injective (d : Model ι) (hij : i ≠ j) (U : Links n) (Φ : Scalar n) :
    Function.Injective (packedWorld d i j U Φ) := by
  intro s z h
  have he (k : ι) (x : Sites n) :=
    congrArg (fun w : World n ι => w.1.2.2 k x) h
  refine Prod.ext (Prod.ext (funext fun x => ?_) (funext fun x => ?_))
    (Prod.ext (congrArg (fun w : World n ι => w.1.2.1) h)
      (congrArg (fun w : World n ι => w.2.2) h))
  · apply scaledPack_injective d
    simpa only [packedWorld,(placePack_eq hij d _ _).2] using he j x
  · apply scaledPack_injective d
    simpa only [packedWorld,(placePack_eq hij d _ _).1] using he i x

theorem packedWorld_particles (d : Model ι) (hij : i ≠ j) (U : Links n) (Φ : Scalar n)
    (s : State2 n) : particles d (packedWorld d i j U Φ s) =
      ∑ x, (diracDensity (s.1.2 x) + diracDensity (s.1.1 x)) := by
  rw [particles]
  simp only [number,packedWorld]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    simpa only [one_mul] using placePack_sum d hij (s.1.2 x) (s.1.1 x) (fun _ => 1)

variable [∀ b, NeZero (n b)]

theorem packedWorld_code (hij : i ≠ j) (hi : d.Q i = -q) (hj : d.Q j = q)
    (U : Links n) (Φ : Scalar n) :
    StateCode d q (packedWorld d i j U Φ) := by
  refine ⟨packedWorld_injective d hij U Φ,?_,?_⟩
  · intro χ s
    exact Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun k => funext fun x =>
      placePack_gauge hi hj (χ x) (s.1.2 x) (s.1.1 x) k))) rfl
  · intro s
    have hc : ∀ x, gaussSU d (packedWorld d i j U Φ s) x = 0 := by
      intro x
      simp [gaussSU,packedWorld,covDivE,bracket,placePack_neutral]
    have he : gaussR d (packedWorld d i j U Φ s) = twoSpeciesGauss q s.1.1 s.1.2 s.2.2 := by
      funext x
      simp only [gaussR,packedWorld,placePack_sum d hij,hi,hj,twoSpeciesGauss]
      ring
    rw [Law,and_iff_right hc,he]
    exact ⟨fun h => funext h,fun h x => congrFun h x⟩

end SeedCore.V5.ChargeC
