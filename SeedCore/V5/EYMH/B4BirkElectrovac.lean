import SeedCore.V5.EYMH.B4BirkField
import SeedCore.V5.EYMH.B4BirkGeometric

/-! Characterization of the admissible spherical Maxwell sources, and the resulting RN theorem. -/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk.EM

open Axis Filter Topology

variable {m : Areal} {w : EM} {U : Set Plane} {αG Q P : ℝ}

def coulomb (m : Areal) (Q P : ℝ) : EM :=
  ⟨fun p => Q * Real.sqrt (m.D p) / p.2 ^ 2, fun _ => P⟩

theorem coulomb_on (m : Areal) (Q P : ℝ) (U : Set Plane) :
    (coulomb m Q P).CoulombOn m Q P U := fun _ _ => ⟨rfl, rfl⟩

theorem coulomb_charge (h : m.RegularOn U) {p : Plane} (hp : p ∈ U) (Q P : ℝ) :
    (coulomb m Q P).charge m p = Q := by
  simp only [charge, coulomb]
  field_simp [(h.radius p hp).ne', (Real.sqrt_pos.mpr (h.lorentz p hp)).ne']

set_option maxHeartbeats 600000 in
theorem coulomb_closed (m : Areal) (Q P : ℝ) (x : Event) (i j k : Axis) :
    lineDeriv ℝ ((coulomb m Q P).field j k) x i.dir +
      lineDeriv ℝ ((coulomb m Q P).field k i) x j.dir +
      lineDeriv ℝ ((coulomb m Q P).field i j) x k.dir = 0 := by
  cases i <;> cases j <;> cases k <;> simp [field, coulomb, lineDeriv, dir, skew, et, er]

theorem coulomb_density_line (h : m.RegularOn U) {x : Event} (hp : x.1 ∈ U)
    (hu : Real.sin x.2.1 ≠ 0) (Q P : ℝ) (i j : Axis) :
    lineDeriv ℝ ((coulomb m Q P).density m i j) x i.dir = 0 := by
  rw [(coulomb m Q P).density_line (x := x) h hp hu]
  let f := fun y : Event => skew (-(Q * Real.sin y.2.1))
    (Real.sqrt (m.D y.1) * P / y.1.2 ^ 2) i j
  have he : (coulomb m Q P).densityEntries m i j =ᶠ[𝓝 x] f := by
    have hev : ∀ᶠ y : Event in 𝓝 x, y.1 ∈ U :=
      continuousAt_fst.eventually (h.isOpen.mem_nhds hp)
    filter_upwards [hev] with y hy
    rw [densityEntries, coulomb_charge h hy]
    rfl
  rw [he.lineDeriv_eq]
  cases i <;> cases j <;> simp [f, lineDeriv, dir, skew, er]

theorem coulomb_source_free (h : m.RegularOn U) (Q P : ℝ) :
    (coulomb m Q P).SourceFree m U := by
  constructor
  · intro p hp
    have hv : DifferentiableAt ℝ (fun q : Plane => Q * Real.sqrt (m.D q) / q.2 ^ 2) p :=
      Areal.quotient_at ((differentiableAt_const Q).mul ((h.smooth hp).dD.sqrt (h.lorentz p hp).ne'))
        (differentiableAt_snd.pow 2) (pow_ne_zero 2 (h.radius p hp).ne')
    exact hv.differentiableWithinAt
  · exact differentiableOn_const _
  · exact fun x _ _ => coulomb_closed m Q P x
  · intro x hp hu j
    simp [sum4, coulomb_density_line (x := x) h hp hu]

/-- Equivalence with an actual source-free field, with arbitrary electric and magnetic charges. -/
theorem spherical_source_iff (h : m.RegularOn U) (αG : ℝ) :
    (∃ w : EM, w.SourceFree m U ∧ w.Coupled m αG U) ↔
      ∃ Q P, m.Solves (chargeTerm αG Q P) U := by
  constructor
  · rintro ⟨w, hw, hc⟩
    obtain ⟨Q, P, hf⟩ := hw.constant_charges h
    exact ⟨Q, P, (hf.coupled_iff h).mp hc⟩
  · rintro ⟨Q, P, he⟩
    exact ⟨coulomb m Q P, coulomb_source_free h Q P,
      ((coulomb_on m Q P U).coupled_iff h).mpr he⟩

/-- Birkhoff with the full source-free equations in place of a prescribed stress tensor.
The constants are obtained on the connected domain before choosing new coordinates. -/
theorem birkhoff_maxwell (h : m.RegularOn U) (hw : w.SourceFree m U) (hc : w.Coupled m αG U) :
    ∃! q : ℝ × ℝ, w.CoulombOn m q.1 q.2 U ∧
      ∃! M, m.Classification U M (chargeTerm αG q.1 q.2) := by
  obtain ⟨Q, P, hf⟩ := hw.constant_charges h
  have he := (hf.coupled_iff h).mp hc
  refine ⟨(Q, P), ⟨hf, Areal.birkhoff h he⟩, ?_⟩
  rintro ⟨R, S⟩ ⟨hg, _⟩
  obtain ⟨p, hp⟩ := h.connected.nonempty
  have heq : R * Real.sqrt (m.D p) / p.2 ^ 2 = Q * Real.sqrt (m.D p) / p.2 ^ 2 :=
    (hg p hp).1.symm.trans (hf p hp).1
  have hr := (h.radius p hp).ne'
  have hd := (Real.sqrt_pos.mpr (h.lorentz p hp)).ne'
  field_simp at heq
  exact Prod.ext heq ((hg p hp).2.symm.trans (hf p hp).2)

/-- Unreduced tensor form of the coupled Einstein equation. -/
theorem coupled_iff_tensor (h : m.RegularOn U) :
    w.Coupled m αG U ↔ ∀ x : Event, x.1 ∈ U → Real.sin x.2.1 ≠ 0 → ∀ i j,
      m.einsteinTensor x i j =
        (m.atEvent x).maxwellStress αG (fun a b => w.field a b x) i j := by
  constructor
  · intro hc x hx hu i j
    rw [Areal.einstein_eq (x := x) h hx]
    exact hc x hx hu i j
  · intro hc x hx hu i j
    rw [← Areal.einstein_eq (x := x) h hx]
    exact hc x hx hu i j

/-- Starting with the differential Einstein and Maxwell equations, obtain
unique global parameters and simultaneous local normal forms of both tensors. -/
theorem birkhoff_maxwell_tensor (h : m.RegularOn U) (hw : w.SourceFree m U)
    (he : ∀ x : Event, x.1 ∈ U → Real.sin x.2.1 ≠ 0 → ∀ i j,
      m.einsteinTensor x i j =
        (m.atEvent x).maxwellStress αG (fun a b => w.field a b x) i j) :
    ∃! q : ℝ × ℝ, w.CoulombOn m q.1 q.2 U ∧ ∃! M,
      m.Classification U M (chargeTerm αG q.1 q.2) ∧
      w.RNCharts m U M (chargeTerm αG q.1 q.2) q.1 q.2 := by
  have hc := (coupled_iff_tensor h).mpr he
  obtain ⟨q, ⟨hf, M, hm, hM⟩, hq⟩ := birkhoff_maxwell h hw hc
  have hs := (hf.coupled_iff h).mp hc
  refine ⟨q, ⟨hf, M, ⟨hm, hf.rn_charts h hs hm.radial⟩, fun N hN => hM N hN.1⟩, ?_⟩
  rintro r ⟨hg, _⟩
  exact hq r ⟨hg, Areal.birkhoff h ((hg.coupled_iff h).mp hc)⟩

end SeedCore.V5.B4Birk.EM
