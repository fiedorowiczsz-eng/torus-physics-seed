import SeedCore.V5.Hydrogen.B6HilbertOperator
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# B6.1. Działania unitarne na sumie Hilberta

Podnosimy dowolne działania unitarne na powłokach. Podniesienie zachowuje
mnożenie, komutuje z Hamiltonianem i przenosi ciągłość orbit z każdej powłoki.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Hilbert

open Filter Topology

/-- Jeden operator unitarny na każdej powłoce. -/
abbrev BlockUnitaries := ∀ k, Block k ≃ₗᵢ[ℂ] Block k

/-- Wersja liniowa ciągła, z jednostajną stałą 1. -/
def unitaryBlocksL (U : BlockUnitaries) : Hilbert →L[ℂ] Hilbert :=
  blockOperator (fun k => (U k).toLinearEquiv.toLinearMap) 1 zero_le_one
    (fun k u => by change ‖U k u‖ ≤ 1 * ‖u‖; rw [(U k).norm_map, one_mul])

@[simp] theorem unitaryBlocksL_apply (U : BlockUnitaries) (x : Hilbert) (k : ℕ) :
    unitaryBlocksL U x k = U k (x k) := rfl

/-- Odwrotność działa przez odwrotności bloków. -/
def liftUnitary (U : BlockUnitaries) : Hilbert ≃ₗᵢ[ℂ] Hilbert where
  toLinearMap := (unitaryBlocksL U).toLinearMap
  invFun := unitaryBlocksL (fun k => (U k).symm)
  left_inv x := lp.ext (funext fun k => (U k).symm_apply_apply (x k))
  right_inv x := lp.ext (funext fun k => (U k).apply_symm_apply (x k))
  norm_map' x := le_antisymm
    (lp.norm_mono (by simp) fun k => ((U k).norm_map (x k)).le)
    (lp.norm_mono (by simp) fun k => ((U k).norm_map (x k)).ge)

@[simp] theorem liftUnitary_apply (U : BlockUnitaries) (x : Hilbert) (k : ℕ) :
    liftUnitary U x k = U k (x k) := rfl

@[simp] theorem liftUnitary_symm_apply (U : BlockUnitaries) (x : Hilbert) (k : ℕ) :
    (liftUnitary U).symm x k = (U k).symm (x k) := rfl

@[simp] theorem liftUnitary_single (U : BlockUnitaries) (k : ℕ) (u : Block k) :
    liftUnitary U (lp.single (E := Block) 2 k u) =
      lp.single (E := Block) 2 k (U k u) := by
  refine lp.ext (funext fun j => ?_)
  rw [liftUnitary_apply]
  by_cases h : j = k
  · subst j
    rw [lp.single_apply_self, lp.single_apply_self]
  rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]

theorem liftUnitary_commute_apply (e : ℝ) (U : BlockUnitaries) (x : Hilbert) :
    pauliH_hilbert e (liftUnitary U x) = liftUnitary U (pauliH_hilbert e x) := by
  refine lp.ext (funext fun k => ?_)
  rw [pauliH_hilbert_apply, liftUnitary_apply, liftUnitary_apply, pauliH_hilbert_apply,
    map_smul]

theorem liftUnitary_commute (e : ℝ) (U : BlockUnitaries) :
    Commute (pauliH_hilbert e) (liftUnitary U : Hilbert →L[ℂ] Hilbert) :=
  ContinuousLinearMap.ext (liftUnitary_commute_apply e U)

/-- Homomorfizm grupy wszystkich rodzin blokowych. -/
def liftUnitaryHom : BlockUnitaries →* (Hilbert ≃ₗᵢ[ℂ] Hilbert) where
  toFun := liftUnitary
  map_one' := LinearIsometryEquiv.ext fun _ => lp.ext (funext fun _ => rfl)
  map_mul' _ _ := LinearIsometryEquiv.ext fun _ => lp.ext (funext fun _ => rfl)

theorem liftUnitary_injective : Function.Injective liftUnitary := by
  intro U V h
  funext k
  refine LinearIsometryEquiv.ext fun u => ?_
  have hh := congrArg (fun T : Hilbert ≃ₗᵢ[ℂ] Hilbert =>
    T (lp.single (E := Block) 2 k u) k) h
  simpa only [liftUnitary_apply, lp.single_apply_self] using hh

/-- Reprezentacje blokowe dowolnego monoidu składają się w reprezentację na ℓ². -/
def liftUnitaryRep {G : Type*} [Monoid G] (ρ : ∀ k, G →* (Block k ≃ₗᵢ[ℂ] Block k)) :
    G →* (Hilbert ≃ₗᵢ[ℂ] Hilbert) where
  toFun g := liftUnitary (fun k => ρ k g)
  map_one' := by
    simp only [map_one]
    exact liftUnitaryHom.map_one
  map_mul' g h := by
    simp only [map_mul]
    exact liftUnitaryHom.map_mul (fun k => ρ k g) (fun k => ρ k h)

@[simp] theorem liftUnitaryRep_apply {G : Type*} [Monoid G]
    (ρ : ∀ k, G →* (Block k ≃ₗᵢ[ℂ] Block k)) (g : G) (x : Hilbert) (k : ℕ) :
    liftUnitaryRep ρ g x k = ρ k g (x k) := rfl

theorem liftUnitaryRep_commute {G : Type*} [Monoid G]
    (ρ : ∀ k, G →* (Block k ≃ₗᵢ[ℂ] Block k)) (e : ℝ) (g : G) :
    Commute (pauliH_hilbert e) (liftUnitaryRep ρ g : Hilbert →L[ℂ] Hilbert) :=
  liftUnitary_commute e (fun k => ρ k g)

/-- Ciągłość silna wynika z ciągłości orbit na każdym bloku. Błąd opuszczenia
ogona w normie jest jednakowy dla wszystkich wartości parametru. -/
theorem liftUnitary_stronglyContinuous {G : Type*} [TopologicalSpace G]
    (U : G → BlockUnitaries) (hU : ∀ k u, Continuous fun g => U g k u) (x : Hilbert) :
    Continuous fun g => liftUnitary (U g) x := by
  let s (I : Finset ℕ) : Hilbert := ∑ k ∈ I, lp.single (E := Block) 2 k (x k)
  have hs : Tendsto s atTop (𝓝 x) := lp.hasSum_single ENNReal.ofNat_ne_top x
  have ht : TendstoUniformly (fun I g => liftUnitary (U g) (s I))
      (fun g => liftUnitary (U g) x) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hs ε hε] with I hI g
    rw [(liftUnitary (U g)).isometry.dist_eq, dist_comm]
    exact hI
  refine ht.continuous (Eventually.frequently (Eventually.of_forall fun I => ?_))
  simp only [s, map_sum, liftUnitary_single]
  exact continuous_finsetSum _ fun k _ =>
    (lp.singleContinuousLinearMap ℂ Block 2 k).continuous.comp (hU k (x k))

end SeedCore.V5.B6Hilbert
end
