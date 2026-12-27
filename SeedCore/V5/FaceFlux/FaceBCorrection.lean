import SeedCore.V5.FaceFlux.FaceBCentre
import SeedCore.V5.FaceFlux.FaceBSurjective
import SeedCore.V5.FaceFlux.FaceBWitness
import SeedCore.V5.FaceFlux.FaceBLocal

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.FaceB

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Nawet zmieniony poziom zerowy więzu G + R(U,B) zawodzi. Poprawka
może być nielokalna i ma wartości w kolorze. Ustawiamy E = Ψ = 0.
Dzięki surjektywności momentu Higgsa dowolną poprawkę kompensujemy
dokładnie danymi Φ i Π, niezależnie w każdym węźle. W pierwszej
pochodnej U i B pozostają nieruchome, a źródło jest niezależne od Φ,Π.
-/

open Filter
open scoped Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

abbrev Correction (n : Fin 3 → ℕ) := Links n × Faces n → Scalar n

def corrected (R : Correction n) (z : Extended n) (x : Sites n) : Mat2 :=
  gauss z.1 x + (R (z.1.1.1,z.2) x).val

theorem zero_level_realizable (R : Correction n) (U : Links n) (B : Faces n) :
    ∃ z : Extended n, z.1.1.1 = U ∧ z.2 = B ∧ z.1.2.1 = 0 ∧ z.1.1.2.2 = 0 ∧
      ∀ x, corrected R z x = 0 := by
  choose Φ pH h using fun x => realize_moment (R (U,B) x)
  refine ⟨(((U,Φ,0),0,pH),B),rfl,rfl,rfl,rfl,fun x => ?_⟩
  simp [corrected,gauss,covDivE,h,vacuum_charge]

theorem corrected_obstruction (s : Side) (c : Couplings) (U : Links n) (B : Faces n)
    (hu : ∀ a x, IsSU2Mat (U a x)) (x : Sites n) (hn : source s U B x ≠ 0)
    (R : Correction n) (hR : DifferentiableAt ℝ R (U,B)) :
    ∃ z : ℝ → Extended n, Equations s c z ∧ (∀ t, Physical (z t).1) ∧
      (z 0).1.1.1 = U ∧ (z 0).2 = B ∧ (z 0).1.2.1 = 0 ∧ (z 0).1.1.2.2 = 0 ∧
      (∀ y, corrected R (z 0) y = 0) ∧
      HasDerivAt (fun v => corrected R (z v) x) (source s U B x).val 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), corrected R (z t) x ≠ 0 := by
  obtain ⟨w,hw,hb,he,hψ,h0⟩ := zero_level_realizable R U B
  have hp : Physical w.1 := by unfold Physical; rw [hw]; exact hu
  obtain ⟨z,⟨hz,hd⟩,_⟩ := global_Cauchy s c w hp
  have hzu : Physical (z 0).1 := by rw [hz]; exact hp
  have hE : (z 0).1.2.1 = 0 := by rw [hz,he]
  have hG : ∀ y, corrected R (z 0) y = 0 := by rw [hz]; exact h0
  have hA : DifferentiableAt ℝ R ((z 0).1.1.1,(z 0).2) := by rw [hz,hw,hb]; exact hR
  have hC := hA.hasFDerivAt.comp_hasDerivAt 0 (hd.stationary_configuration hE)
  have hB : HasDerivAt (fun v => R ((z v).1.1.1,(z v).2)) 0 0 :=
    hC.congr_deriv (map_zero (fderiv ℝ R ((z 0).1.1.1,(z 0).2)))
  have hr : HasDerivAt (fun v => corrected R (z v) x) (source s U B x).val 0 := by
    refine ((hd.gauss_rate hzu 0 x).add (color_deriv_iff.mp
      (hasDerivAt_pi.mp hB x))).congr_deriv ?_
    rw [hz,hw,hb,Pi.zero_apply,Submodule.coe_zero,add_zero]
  exact ⟨z,(equations_iff s c z).mpr hd,hd.physical hzu,by rw [hz,hw],by rw [hz,hb],hE,
    by rw [hz,hψ],hG,hr,leave_zero hr (fun h => hn (Subtype.ext h)) (hG x)⟩

/-- Lokalizacja przeszkody przy dowolnych ustalonych łączach. Wystarczy
jedna niecentralna plakietka i jeden z dwóch kolorów Pauliego. -/
theorem noncentral_obstruction (s : Side) (c : Couplings) {U : Links n}
    (hu : ∀ a x, IsSU2Mat (U a x)) (a : Fin 3) (x : Sites n)
    (hn : ¬ (plaquette U a (a+1) x = 1 ∨ plaquette U a (a+1) x = -1))
    (R : Correction n) (hR : Differentiable ℝ R) :
    ∃ K : Color, (K = Tilt.axisX ∨ K = Tilt.axisZ) ∧
      ∃ z : ℝ → Extended n, Equations s c z ∧ (∀ t, Physical (z t).1) ∧
        (z 0).1.1.1 = U ∧ (z 0).2 = localFace a x K ∧ (z 0).1.2.1 = 0 ∧
        (z 0).1.1.2.2 = 0 ∧ (∀ y, corrected R (z 0) y = 0) ∧
        ∀ᶠ t in 𝓝[≠] (0 : ℝ), corrected R (z t) x ≠ 0 := by
  have hex : ∃ K : Color, (K = Tilt.axisX ∨ K = Tilt.axisZ) ∧
      source s U (localFace a x K) x ≠ 0 := by
    rcases noncentral_source s hu a x hn with h | h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  obtain ⟨K,hK,hs⟩ := hex
  obtain ⟨z,hd,hp,hU,hB,hE,hψ,hG,_,hv⟩ := corrected_obstruction s c U _ hu x hs R (hR _)
  exact ⟨K,hK,z,hd,hp,hU,hB,hE,hψ,hG,hv⟩

/-- Nie istnieje różniczkowalna poprawka tej klasy, której poziom
zerowy byłby zachowany dla wszystkich danych fizycznych. -/
theorem no_corrected_constraint (s : Side) (c : Couplings) (x : Sites n) :
    ¬ ∃ R : Correction n, Differentiable ℝ R ∧
      (∀ z : ℝ → Extended n, Equations s c z → Physical (z 0).1 →
        (∀ y, corrected R (z 0) y = 0) → ∀ t y, corrected R (z t) y = 0) := by
  rintro ⟨R,hR,hl⟩
  have hn : source s (datum x).1.1.1 (datum x).2 x ≠ 0 := by
    rw [datum_source]
    exact badLoop_nonzero s
  obtain ⟨z,hd,hp,_,_,_,_,hg,_,he⟩ :=
    corrected_obstruction s c _ _ (datum_physical x) x hn R (hR _)
  obtain ⟨t,ht⟩ := he.exists
  exact ht (hl z hd (hp 0) hg t x)

end SeedCore.V5.FaceB
