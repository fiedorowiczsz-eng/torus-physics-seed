import SeedCore.V5.Charge.UniRankMinimum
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
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Recovery

open SeedCore.V5.Product SeedCore.V5.ChargeC
open SeedCore.L5_DiracMaxwellTwoSpecies
open Real (pi)
open Filter hiding pi join
open Topology

open SeedCore.V5.Onset

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ j, NeZero (n j)]
  {d : Model ι} {q : ℝ} {Φ : Scalar n} {F : SiteEncoding n ι}

/-- A physical counterexperiment in the unrestricted, globally unique
flow. The flux mismatch has a nonzero leading coefficient of order two. -/
def Mismatch (L : FacesAt n) (d : Model ι) (q : ℝ) (Φ : Scalar n) (F : SiteEncoding n ι)
    (P D : DiracField n) (E : LinkArray n) (a : Fin 3) (x : Sites n) (v : ℝ) : Prop :=
  ∃ (z : ℝ → World n ι) (w : ℝ → State2 n),
    Certified d (dataWorld F Φ P D (scan a x v) E) 0 z ∧
    (∀ t, Law d (z t)) ∧ w 0 = ((D,P),scan a x v,E) ∧ MaxwellPath d.c q w ∧
    ∃ γ : ℝ, γ ≠ 0 ∧ Jet
      (fun t => flux (z t).1.2.1 a (L.direction a x) x - flux (w t).2.1 a (L.direction a x) x) 2 γ

theorem mismatch_of_failure (L : FacesAt n) (hp : Prepared d q Φ F) {P D : DiracField n}
    {E : LinkArray n} (hg : twoSpeciesGauss q D P E = 0) {a : Fin 3} {x : Sites n} {v : ℝ}
    (h : ¬OneFace L d q Φ F P D E a x v) : Mismatch L d q Φ F P D E a x v := by
  let A := scan a x v
  have hh : valid (dataWorld F Φ P D A E) := by
    intro i y
    simp [dataWorld,IsSU2Mat]
  obtain ⟨z,hz,_⟩ := certified_cauchy d (dataWorld F Φ P D A E) hh 0
  obtain ⟨w,⟨hw,hm⟩,_⟩ := twoSpecies_global_well_posed d.c.m d.c.r q D P A E
  have he : Experiment d q z w := ⟨hz.evolves,hm,by rw [hz.start,hw]; rfl,by rw [hz.start,hw]; rfl⟩
  let k := L.direction a x
  let f (t : ℝ) := flux (z t).1.2.1 a k x - flux (w t).2.1 a k x
  have hj := (((he.link a x).add (he.link k (after a x))).sub
    (he.link a (after k x))).sub (he.link k x)
  obtain ⟨γ,hγ⟩ : ∃ γ, Jet f 2 γ := ⟨_,hj.congr (by intro t; unfold f flux; ring)⟩
  have hl : Law d (dataWorld F Φ P D A E) := (hp P D E hg).1
  refine ⟨z,w,hz,hz.zero_constraints hl,hw,hm,γ,?_,hγ⟩
  intro h₀
  subst γ
  apply h
  refine ⟨z,w,hz.start,hw,hz.evolves,hm,?_⟩
  change Returns f
  intro ε hε
  unfold Jet at hγ
  exact ((hγ.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < ε by simpa using hε))).mono
    (fun _ h' => le_of_lt h')).frequently

theorem magnetic_failure (L : FacesAt n) (d : Model ι) (hq : q ≠ 0)
    (hk : Fintype.card ι < 4) :
    ∃ B : Finset ℝ, 0 ∈ B ∧ B.card ≤ 2*Fintype.card ι + 3 ∧ ∀ Φ F, Prepared d q Φ F →
      ∃ (P D : DiracField n) (E : LinkArray n), twoSpeciesGauss q D P E = 0 ∧
      ∃ a x, ∃ v ∈ B, Mismatch L d q Φ F P D E a x v := by
  obtain ⟨B,h₀,hB,h⟩ := four_from_faces L d hq
  refine ⟨B,h₀,hB,?_⟩
  intro Φ F hp
  have he : ¬ ∀ P D E, twoSpeciesGauss q D P E = 0 → ∀ a x, ∀ v ∈ B,
      OneFace L d q Φ F P D E a x v :=
    fun ht => (not_le_of_gt hk) (h Φ F ⟨hp,ht⟩).2.1
  push Not at he
  obtain ⟨P,D,E,hg,a,x,v,hv,hn⟩ := he
  exact ⟨P,D,E,hg,a,x,v,hv,mismatch_of_failure L hp hg hn⟩

end SeedCore.V5.Recovery
