import SeedCore.V5.Unification.UniPointwise
import SeedCore.V5.Unification.UniFlavour
import SeedCore.V5.YangMills.B1YMProjection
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

open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem colour_vacuum_energy (c : Couplings) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    bosonic (n := n) c (fun _ _ => 1, fun _ => fromSeed pole, 0) = 0 := by
  have hh : wilson (n := n) (fun _ _ => 1) = 0 := by
    norm_num [wilson,wilsonPlaquetteAction,wilsonActionMat,plaquette,Matrix.trace_fin_two]
  have hs : spatial (n := n) (fun _ _ => 1) (fun _ => fromSeed pole) = 0 := by
    simp [spatial,covariantDiff,trPair]
  rw [bosonic,hh,hs]
  rcases hv with h|h <;> simp [quartic,h,seed_length pole_unit]

theorem single_energy (b : Mode) (m r q : ℝ) (A : LinkArray n)
    (Φ : Scalar n) (Ψ : DoubletField n) :
    (∑ x, (jrInner (Ψ x)
      (op b m r 0 (parallelLink q (fun _ _ => 1) A) Φ Ψ x)).re) =
    ∑ i, matterEnergy m r q A (fun x => Ψ x i) := by
  simp only [jrInner,fibre_hamiltonian,Complex.re_sum,matterEnergy]
  rw [Finset.sum_comm]

theorem copy_matter (c : Couplings) (b : Mode) (q : ℝ) (P D : DiracField n)
    (A E : LinkArray n) (hy : c.gY = 0) (i : Four) :
    matterTerm (quartet c b q) (frozen P D A E).1 i =
      matterEnergy c.m c.r (-(pol i.1) * q) A (if i.1 = 0 then P else D) := by
  simp only [matterTerm,spinH,linksAt,quartet,Model.y,hy,zero_mul,frozen,lock,single_energy]
  rw [Finset.sum_eq_single i.2]
  · by_cases hi : i.1 = 0 <;> simp [lockSpin,hi]
  · intro j _ hj
    simp [lockSpin,hj,matterEnergy,diracInner,pairInner]
  · simp

theorem frozen_exact_energy (c : Couplings) (b : Mode) (q : ℝ) (P D : DiracField n)
    (A E : LinkArray n) (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v ^ 2 = 1) :
    energy (quartet c b q) (frozen P D A E) = twoSpeciesTotalEnergy c.m c.r q D P A E := by
  have hvac : bosonic c (bare (frozen P D A E).1) = 0 := by
    have hr : radialField (1 : Sites n → ℝ) = fun _ => fromSeed pole := by
      funext x
      exact one_smul ℝ (fromSeed pole)
    change bosonic c ((fun _ _ => 1), radialField (1 : Sites n → ℝ),0) = 0
    rw [hr]
    exact colour_vacuum_energy c hv
  have hm : kinetic (frozen P D A E).2.1 = 0 := by
    have hr : radialField (0 : Sites n → ℝ) = 0 := by
      funext x
      exact zero_smul ℝ (fromSeed pole)
    change kinetic (0,radialField (0 : Sites n → ℝ)) = 0
    rw [hr]
    change kinetic (0 : Mom n) = 0
    simp [kinetic]
  rw [energy,vEnergy,hm]
  change 0 + (bosonic c (bare (frozen P D A E).1) +
    1 / 2 * ∑ i, matterTerm (quartet c b q) (frozen P D A E).1 i) + emEnergy A E = _
  rw [hvac]
  simp only [copy_matter c b q P D A E hy,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [pol,twoSpeciesTotalEnergy]
  ring

theorem joined_exact_energy (c : Couplings) (b : Mode) (q : ℝ) (P D : DiracField n)
    (A E : LinkArray n) (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v ^ 2 = 1)
    {u : SeedPair} (hu : normSq u = 1) :
    energy (quartet c b q) (frozen P D A E) =
      jrCoupledEnergy u c.m c.r 0 q (join u P D,A,E) :=
  (frozen_exact_energy c b q P D A E hy hv).trans
    (jrEnergy_twoSpecies hu c.m c.r q A E P D).symm

omit [∀ a, NeZero (n a)] in
theorem lock_particles (c : Couplings) (b : Mode) (q : ℝ) (P D : DiracField n)
    (A E : LinkArray n) (φ πh : Sites n → ℝ) :
    particles (quartet c b q) (lock P D A E φ πh) =
    (∑ x, diracDensity (P x)) + ∑ x, diracDensity (D x) := by
  have hz : diracDensity 0 = 0 := by simp [diracDensity,normSq]
  simp [particles,quartet,lock,Fintype.sum_prod_type,Fin.sum_univ_two,number,jrDensity,lockSpin,hz]
  ring

end SeedCore.V5.Product
