import SeedCore.V5.Fock.B6Approximation
import SeedCore.V5.Fock.B6Zonal
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
The matrix elements span a dense subspace both uniformly in C(S³)
and in L²(S³). This derives completeness without assuming a spectral
expansion of the Fock equation.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin

open SeedCore.L5_HydrogenLevels SeedCore.V5.B6Hilbert
open scoped ENNReal


abbrev H := Lp ℂ 2 surface
def includeC : C(S,ℂ) →L[ℂ] H := ContinuousMap.toLp 2 surface ℂ
def cw {k : ℕ} (A : Spin k) : C(S,ℂ) := ⟨wave A,wave_cont A⟩
def packet {k : ℕ} (A : Spin k) : H := includeC (cw A)

theorem ae_include (f : C(S,ℂ)) : (includeC f : S → ℂ) =ᵐ[surface] f :=
  ContinuousMap.coeFn_toLp surface _

theorem packet_ae {k : ℕ} (A : Spin k) : (packet A : S → ℂ) =ᵐ[surface] wave A :=
  ae_include _

theorem packet_add {k : ℕ} (A B : Spin k) : packet (A+B) = packet A + packet B := by
  have he : cw (A+B) = cw A + cw B := DFunLike.ext' (wave_add A B)
  rw [packet,he,map_add]
  rfl

theorem packet_smul {k : ℕ} (z : ℂ) (A : Spin k) : packet (z • A) = z • packet A := by
  have he : cw (z • A) = z • cw A := DFunLike.ext' (wave_smul z A)
  rw [packet,he,map_smul]
  rfl

theorem approx_packet (f : C(S,ℂ)) (n : ℕ) : Packet (approx n f) := by
  have he : approx n f = ((mass n : ℂ)⁻¹) • (sums n 0 f) := by
    funext u
    simp [approx,Pi.smul_apply,sums,weighted,zone_zero,Complex.real_smul]
  exact he.symm ▸ Packet.scale _ (finite_sum f.continuous n 0)

def poly (n : ℕ) (f : C(S,ℂ)) : C(S,ℂ) := ⟨approx n f,(approx_packet f n).cont⟩

theorem poly_converges (f : C(S,ℂ)) : Tendsto (fun n => poly n f) atTop (𝓝 f) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mpr (approx_uniform f.continuous)

theorem packet_induction {p : H → Prop} (hp : IsClosed {x | p x})
    (hs : ∀ (k : ℕ) (A : Spin k), p (packet A))
    (ha : ∀ x y, p x → p y → p (x+y)) (hm : ∀ z : ℂ, ∀ x, p x → p (z • x))
    (x : H) : p x := by
  have hc : DenseRange includeC :=
    ContinuousMap.toLp_denseRange ℂ surface ℂ (p := 2) (by norm_num)
  refine hc.induction_on (p := p) x hp fun f => ?_
  have hi {φ} (h : Packet φ) : p (includeC ⟨φ,h.cont⟩) := by
    induction h with
    | shell A => exact hs _ A
    | @add a b h₁ h₂ ih₁ ih₂ =>
      change p (includeC ((⟨a,h₁.cont⟩ : C(S,ℂ)) + ⟨b,h₂.cont⟩))
      rw [map_add]
      exact ha _ _ ih₁ ih₂
    | @scale a z h ih =>
      change p (includeC (z • (⟨a,h.cont⟩ : C(S,ℂ))))
      rw [map_smul]
      exact hm _ _ ih
  apply hp.mem_of_tendsto (includeC.continuous.continuousAt.tendsto.comp (poly_converges f))
  exact Eventually.of_forall fun n => hi (approx_packet f n)

theorem packet_inner {k : ℕ} (A B : Spin k) :
    inner ℂ (packet A) (packet B) = (value k : ℂ) * trace (Aᴴ * B) := by
  rw [MeasureTheory.L2.inner_def,← Complex.real_smul,← parseval]
  apply integral_congr_ae
  filter_upwards [packet_ae A,packet_ae B] with x hx hy
  rw [hx,hy,RCLike.inner_apply,mul_comm]

theorem include_inj : Function.Injective includeC := by
  intro f g h
  have hf := ae_include f
  rw [h] at hf
  exact DFunLike.ext' (Measure.eq_of_ae_eq (hf.symm.trans (ae_include g))
    f.continuous g.continuous)

end SeedCore.V5.B6Sphere
