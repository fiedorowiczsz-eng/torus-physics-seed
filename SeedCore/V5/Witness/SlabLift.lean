import SeedCore.V5.Witness.SlabWorld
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
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Slab

open SeedCore.V5.Product SeedCore.V5.LightU
open SeedCore.L5_DiracMaxwellTwoSpecies

theorem held_spin (b : Mode) (m r q : ℝ) (a : Plane) (v : Amp)
    (Φ : Scalar twoSites) :
    op b m r 0 (parallelLink q (fun _ _ => 1) (sheet a)) Φ (colours v) =
      colours (twoH m r q a v) := by
  funext x i
  rw [fibre_hamiltonian]
  fin_cases i
  · simp only [colours,both_eval]
    exact congrFun (H_up m r q a v) x
  · simp only [colours,both_eval]
    exact congrFun (H_dn m r q a v) x

theorem member_W (m r q : ℝ) (a : Plane) (v : Amp) (i : Fin 2) :
    twoH m r (-(pol i) * q) a (members v i) = members (twoH m r (-q) a v) i := by
  have hh := twoH_neg m r (-q) a v
  rw [neg_neg] at hh
  fin_cases i <;> simp [pol,members,hh]

theorem member_h (c : Couplings) (b : Mode) (q : ℝ) (w : Variables)
    (hy : c.gY = 0) (i : Fin 2) :
    spinH (duo c b q) (atRest w).1 i =
      colours (members (twoH c.m c.r (-q) w.2.1 w.1) i) := by
  simp only [spinH,Model.y,duo,linksAt,atRest,hy,zero_mul,held_spin,member_W]

def toIso (i : Fin 2) : Amp →L[ℝ] DoubletField twoSites :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => colours (members v i)
      map_add' := by
        intro u v
        funext x j
        fin_cases i <;> fin_cases j <;>
          simp [colours,members,both_eval,flip,rev,plus,minus]
      map_smul' := by
        intro c v
        funext x j
        fin_cases i <;> fin_cases j <;>
          simp [colours,members,both_eval,flip,rev,plus,minus] }

theorem iso_complex (v : Amp) (i : Fin 2) (z : ℂ) :
    toIso i (z • v) = z • colours (members v i) := by
  change colours (members (z • v) i) = _
  funext x j
  fin_cases i <;> fin_cases j <;> simp [colours,members,both_eval,flip,rev,plus,minus]

theorem full_motion (c : Couplings) (b : Mode) (q : ℝ) {w : ℝ → Variables}
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (h : Dynamics c.m c.r q w) :
    Motion (duo c b q) (fun u => atRest (w u)) := by
  intro t
  have hp := packet_derivative c.m c.r q h t
  have hw := ((derivative_prod_iff _ _ _).mp hp).2
  obtain ⟨ha,he⟩ := (derivative_prod_iff _ _ _).mp hw
  have hψ := ((derivative_prod_iff _ _ _).mp (h t)).1
  have hs : HasDerivAt (fun u => (atRest (w u)).1.2.2)
      (fun i => (-Complex.I) • spinH (duo c b q) (atRest (w t)).1 i) t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    have ht := (toIso i).hasFDerivAt.comp_hasDerivAt t hψ
    refine ht.congr_deriv ?_
    rw [member_h _ _ _ _ hy]
    exact iso_complex _ _ _
  have elec : HasDerivAt (fun u => (atRest (w u)).2.2)
      (magnetic (atRest (w t)).1.2.1 - currentR (duo c b q) (atRest (w t)).1) t := by
    refine he.congr_deriv ?_
    funext j x
    rw [Pi.sub_apply,Pi.sub_apply,net_current]
    rfl
  have hf : HasDerivAt (fun u => (atRest (w u)).2.1)
      (forceU (duo c b q) (atRest (w t)).1) t := by
    rw [force_rest _ _ _ _ hy hv]
    exact hasDerivAt_const _ _
  have hu : HasDerivAt (fun u => (atRest (w u)).1.1)
      (speed (duo c b q) (atRest (w t))).1.1 t := by
    refine (hasDerivAt_const t ((atRest (w t)).1.1)).congr_deriv ?_
    apply Prod.ext
    · funext j x
      simp [atRest,speed,linkSpeed]
    · rfl
  exact (hu.prodMk (ha.prodMk hs)).prodMk (hf.prodMk elec)

end SeedCore.V5.Slab
