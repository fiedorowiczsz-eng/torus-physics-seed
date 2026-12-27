import SeedCore.V5.FaceFlux.JacBJacobi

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
open Filter Topology

/-! Wniosek przy słabszej informacji o bloku mieszanym. Znamy tylko
działanie nawiasu na kinetyce. Na zerowym przekroju przestrzeni pędów
ciągłość i reguła łańcuchowa odtwarzają potrzebne nawiasy liniowe. -/

variable {n : Fin 3 → ℕ}

def rest (s : State n) : Prop := s.phase.2 = 0

def kineticEnergy : Obs n := fun s => kinetic s.phase.2

/-- Ten sam kierunek w przestrzeni pędów działa na funkcjach liniowych
i na ich kinetyce. Jest to reguła łańcuchowa w drugim argumencie. -/
def KineticRule (op : Operation n) (F : Obs n) : Prop :=
  ∀ s, ∃ v : Mom n, op F kineticEnergy s = metric v s.phase.2 ∧
    ∀ p : Mom n, op F (electric p) s = metric v p

theorem kinetic_rule_of_curve {op : Operation n} {F : Obs n}
    (h : ∀ s : State n, ∃ (z : ℝ → State n) (v : Mom n), z 0 = s ∧
      HasDerivAt (fun t => (z t).phase.2) v 0 ∧
      HasDerivAt (fun t => kineticEnergy (z t)) (op F kineticEnergy s) 0 ∧
      ∀ p, HasDerivAt (fun t => electric p (z t)) (op F (electric p) s) 0) :
    KineticRule op F := by
  intro s
  obtain ⟨z, v, hz, hd, ht, he⟩ := h s
  have hk := kinetic_rate hd
  rw [hz] at hk
  refine ⟨v, ht.unique hk, fun p => ?_⟩
  apply (he p).unique
  simp only [electric, momentum, metric_comm _ p]
  exact (metric p).hasFDerivAt.comp_hasDerivAt 0 hd

def ContinuousRays (op : Operation n) (F : Obs n) : Prop :=
  ∀ (s : State n) (p : Mom n), rest s →
    ContinuousAt (fun t : ℝ => op F (electric p) (setMom s (t • p))) 0

private theorem eq_of_punctured {f : ℝ → ℝ} {c : ℝ} (hc : ContinuousAt f 0)
    (he : ∀ t : ℝ, t ≠ 0 → f t = c) : f 0 = c := by
  have ht : Tendsto f (𝓝[≠] 0) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (he t ht).symm
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) ht

variable [∀ a, NeZero (n a)]

def KineticFaraday (op : Operation n) (r : Side) (κ : ℝ) (a : Fin 3) (x : Sites n)
    (T : Color) : Prop :=
  ∀ s, op (magnetic a x T) kineticEnergy s =
    κ * trPair (curl r s.valid s.phase.2.1 a x).val T.val

theorem mixed_at_rest {op : Operation n} {r : Side} {κ : ℝ} {a : Fin 3} {x : Sites n}
    {T : Color} (hk : KineticRule op (magnetic a x T))
    (hf : KineticFaraday op r κ a x T) (hc : ContinuousRays op (magnetic a x T)) :
    MixedOn op r κ rest a x T := by
  intro A s hs
  let p := electricTest (edge r a) x A
  have he (t : ℝ) (ht : t ≠ 0) :
      op (magnetic a x T) (electric p) (setMom s (t • p)) =
        κ * trPair (curl r s.valid p.1 a x).val T.val := by
    obtain ⟨v, hv, hp⟩ := hk (setMom s (t • p))
    have hg := hv.symm.trans (hf (setMom s (t • p)))
    change metric v (t • p) = κ * trPair (curl r s.valid (t • p.1) a x).val T.val at hg
    rw [map_smul, smul_eq_mul, curl_smul, Pi.smul_apply, Pi.smul_apply, Submodule.coe_smul,
      trPair_smul_left, mul_left_comm κ t] at hg
    rw [hp]
    exact mul_left_cancel₀ ht hg
  have hh := eq_of_punctured (hc s p hs) he
  change s.phase.2 = 0 at hs
  rw [zero_smul, ← hs, setMom_self] at hh
  exact hh

/-- Nawet blok zależny od pędów nie naprawi Jacobiego, gdy na samej
kinetyce narzucamy prawo Faradaya i zachowujemy wymienione warunki lokalne. -/
theorem no_kinetic_poisson {op : Operation n} {r : Side} {κ : ℝ} (hκ : κ ≠ 0)
    {a : Fin 3} {x : Sites n} (hn : 1 < n (crossDir r a))
    (hc : Canonical op) (hs : SkewMixed op) (ht : TangentOn op rest)
    (hk : KineticRule op (magnetic a x transverse))
    (hf : KineticFaraday op r κ a x transverse)
    (hr : ContinuousRays op (magnetic a x transverse)) (s : State n) (hz : rest s) :
    jacobiator op (magnetic a x transverse) (atom r a x axisX) (atom r a x axisZ) s ≠ 0 := by
  rw [jacobiator_on (after_ne hn x) hc hs ht (mixed_at_rest hk hf hr) s hz]
  exact mul_ne_zero hκ (mul_ne_zero (orientation_ne_zero r) (by norm_num))

end SeedCore.V5.JacB
