import SeedCore.V5.Sector.SpinUWave
import SeedCore.V5.Sector.SpinUFixed
import SeedCore.V5.Sector.SpinUScalar

/-!
# Równanie radialne na kracie

Najpierw rzutujemy dokładne równania lokalne. Niezmienniczość sektora
pozwoli później wyeliminować założenia dotyczące całej trajektorii.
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

variable {ι : Type} {n : Fin 3 → ℕ}

/-- Minimalne warunki dla projekcji równania; nie zakładamy tu niczego
o spinorach, ładunkach abelowych ani pędach elektrycznych. -/
structure AxialFields (s : World n ι) : Prop where
  links : ∀ a x, s.1.1.1 a x * Z = Z * s.1.1.1 a x
  higgs : ∀ x, Along (s.1.1.2 x)
  momentum : ∀ x, Along (s.2.1.2 x)

theorem Sector.axial {s : World n ι} (hs : Sector s) : AxialFields s :=
  ⟨hs.links, hs.higgs, hs.momentum⟩

def projection (s : World n ι) : Wave n :=
  (fun x => coord (s.1.1.2 x), fun x => coord (s.2.1.2 x))

/-- Stan o przestrzennie stałym promieniu r i zerowym pędzie Higgsa. -/
def Rest (s : World n ι) (r : ℝ) : Prop :=
  s.1.1.2 = (fun _ => r • fromSeed pole) ∧ s.2.1.2 = 0

theorem projection_rest {s : World n ι} {r : ℝ} (h : Rest s r) :
    projection s = atRest n r := by
  apply Prod.ext
  · funext x
    simp [projection, atRest, h.1, coord_smul, coord_pole]
  · funext x
    simp [projection, atRest, h.2, coord_zero]

theorem AxialFields.rest_iff {s : World n ι} (h : AxialFields s) (r : ℝ) :
    Rest s r ↔ projection s = atRest n r := by
  refine ⟨projection_rest,fun he => ⟨?_,?_⟩⟩
  · funext x
    have hr : coord (s.1.1.2 x) = r := congrFun (congrArg Prod.fst he) x
    exact (h.higgs x).reconstruct.trans (congrArg (fun t : ℝ => t • fromSeed pole) hr)
  · funext x
    have hz : coord (s.2.1.2 x) = 0 := congrFun (congrArg Prod.snd he) x
    exact (h.momentum x).reconstruct.trans (by rw [hz]; exact zero_smul _ _)

theorem Along.sq {K : Color} (h : Along K) : trPair K.val K.val = coord K ^ 2 := by
  obtain ⟨c,rfl⟩ := h
  rw [Submodule.coe_smul, trPair_smul_left, trPair_smul, coord_smul, coord_pole]
  have hp : trPair (fromSeed pole).val (fromSeed pole).val = 1 := coord_pole
  rw [hp]
  ring

theorem transport_pole {U : Mat2} (hu : IsUnitaryMat U) (hc : U * Z = Z * U) :
    U * Z * Uᴴ = Z ∧ Uᴴ * Z * U = Z := by
  constructor
  · rw [hc, Matrix.mul_assoc, hu.2, Matrix.mul_one]
  · rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, hu.1, Matrix.one_mul]

variable [∀ a, NeZero (n a)]

theorem projected_lap {s : World n ι} (hv : valid s) (h : AxialFields s) (x : Sites n) :
    trPair (adjointLaplacian s.1.1.1 s.1.1.2 x) Z =
      latticeDelta (projection s).1 x := by
  have ht (a : Fin 3) (y : Sites n) :=
    transport_pole (adjoint_unitary (hv a y)) (h.links a y)
  have he (a : Fin 3) (y : Sites n) :
      trPair (covariantDiff s.1.1.1 s.1.1.2 a y) Z =
        coord (s.1.1.2 (after a y)) - coord (s.1.1.2 y) := by
    rw [covariantDiff, trPair_sub_left, trPair_adjoint, (ht a y).2]
    rfl
  change trPair _ (fromSeed pole).val = _
  rw [trPair_laplacian]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hZ : (fromSeed pole).val = Z := rfl
  rw [hZ, (ht a (before a x)).1, he, he, after_before]
  rfl

variable [Fintype ι] {d : Model ι} {z : ℝ → World n ι}

omit [∀ a, NeZero (n a)] in
/-- Rzut źródła z tym samym znakiem i wagą co w równaniu Π. -/
def radialDrive (d : Model ι) (s : World n ι) : Profile n :=
  fun x => -(d.weight * ∑ i, sourceY d.mode (d.y i) (s.1.2.2 i x) (fromSeed pole))

theorem projected_rhs (d : Model ι) {s : World n ι} (hv : valid s) (h : AxialFields s)
    (x : Sites n) :
    phiRHS d s.1 x (fromSeed pole) =
      (waveSpeed d.c (projection s)).2 x + radialDrive d s x := by
  have hZ : (fromSeed pole).val = Z := rfl
  rw [phiRHS, hZ, projected_lap hv h, (h.higgs x).sq, sub_eq_add_neg]
  rfl

/-- U†U i det U są stałe na mocy samego pierwszego równania lokalnego. -/
theorem valid_from_higgs (hz : HiggsPath d z) (hv : valid (z 0)) (t : ℝ) : valid (z t) := by
  intro a x
  have hg := fixed_on_line (f := fun u => ((z u).1.1.1 a x)ᴴ * (z u).1.1.1 a x)
    (fun u => gram_rate ((hz u).1 a x)) t 0
  have he := fixed_on_line (f := fun u => ((z u).1.1.1 a x).det)
    (fun u => det_rate ((hz u).1 a x)) t 0
  have hu := hg.trans (hv a x).1
  exact ⟨hu,mul_eq_one_comm.mp hu,he.trans (hv a x).2.2⟩

theorem projected_equation (hz : HiggsPath d z) (hv : valid (z 0))
    (h : ∀ t, AxialFields (z t)) :
    Driven d.c (fun t => radialDrive d (z t)) (fun t => projection (z t)) := by
  intro t
  obtain ⟨_,hφ,hπ⟩ := hz t
  refine (derivative_prod_iff _ _ _).mpr ⟨hasDerivAt_pi.mpr fun x => ?_,
    hasDerivAt_pi.mpr fun x => ?_⟩
  · simp only [Prod.fst_add, add_zero]
    exact trPair_deriv_iff.mp (hφ x) (fromSeed pole)
  · have hh := hπ x (fromSeed pole)
    rw [projected_rhs d (valid_from_higgs hz hv t) (h t)] at hh
    exact hh

/-- Kryterium dla obu operatorów Yukawy, nawet bez podziału chiralnego.
Pełna stałość jest równoważna równowadze wymuszenia w każdym węźle. -/
theorem rest_iff_drive {r : ℝ} (hz : HiggsPath d z) (hv : valid (z 0))
    (h : ∀ t, AxialFields (z t)) (h0 : Rest (z 0) r) :
    (∀ t, Rest (z t) r) ↔ ∀ t x, radialDrive d (z t) x = restoring d.c r := by
  have he (t : ℝ) := (h t).rest_iff r
  simp only [he]
  exact driven_rigid_iff (projected_equation hz hv h) (projection_rest h0)

end SeedCore.V5.SpinU
