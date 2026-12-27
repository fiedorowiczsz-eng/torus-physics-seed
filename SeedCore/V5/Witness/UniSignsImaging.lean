import SeedCore.V5.Sector.UniSignsReadout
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

namespace SeedCore.V5.SignLock

open SeedCore.V5.Product SeedCore.V5.Product.Flavour SeedCore.V5.SpinU SeedCore.V5.PullGrid
open SeedCore.V5.B1Restrict (axis currentAligned densityAligned scalarBalanced)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode} {q : ℝ}

open SeedCore.V5.GaugeU SeedCore.V5.RadialU
open SeedCore.V5.B1Restrict (scalarBalanced_zero)

variable {u : SeedPair} (hu : normSq u = 1) {d : Model (Fin 2)}

open SeedCore.L5_DiracMaxwellTwoSpecies

variable {h : Even (n 0)} {v : ℝ} {z : ℝ → Duo n}

/-- Everything here refers to the same physical pair of rotated flavours,
including the two projected, oppositely charged fields and their flux. -/
structure Experiment (h : Even (n 0)) (c : Couplings) (b : Mode)
    (q v : ℝ) (w : ℝ → Duo n) : Prop where
  certified : Certified (duo c b q) (view hu (duo c b q) (start h v)) 0 w
  unique_frame : Exact h c b q v ((view hu (duo c b q)).symm ∘ w)
  invariant : ∀ t, atAxis hu (duo c b q) (w t) = w t ∧ PhysicalSlice u (duo c b q) (w t)
  law : ∀ t, Law (duo c b q) (w t)
  fields : ∀ t, (w t).1.1.1 = (fun _ _ => 1) ∧ (w t).2.1 = 0 ∧
    (w t).1.1.2 = (fun _ => fromSeed u)
  matter : ∀ t, channel u 0 (w t) ≠ 0 ∧ channel u 1 (w t) ≠ 0
  neutral : ∀ t x, diracDensity (channel u 0 (w t) x) = diracDensity (channel u 1 (w t) x)
  maxwell : embeddedJRMaxwell u 0 0 0 q (picked u ∘ w) (fun t => (w t).1.2.1) (fun t => (w t).2.2)
  gauss : ∀ t, jrGauss u q 0 (picked u (w t),(w t).1.2.1,(w t).2.2) = 0
  energy : ∀ t, Product.energy (duo c b q) (w t) =
    twoSpeciesTotalEnergy c.m c.r q (channel u 1 (w t)) (channel u 0 (w t))
      (w t).1.2.1 (w t).2.2
  current : ∀ t a x, currentR (duo c b q) (w t).1 a x =
    q * twoSpeciesCurrent c.r q (w t).1.2.1 (channel u 1 (w t)) (channel u 0 (w t)) a x

theorem experiment (hr : c.r = 0) (hy : c.gY = 0) (hv : vacuum c)
    (hz : Exact h c b q v z) : Experiment hu h c b q v (view hu (duo c b q) ∘ z) := by
  let d := duo c b q
  have hc := hz.full.pair
  have hf (t : ℝ) : atAxis hu d (view hu d (z t)) = view hu d (z t) := by
    rw [atAxis_view,(hz.stays t).fixed_point]
  have hp (s : Duo n) : channel u 0 (view hu d s) = readP s := funext (read_rotated hu d 0 s)
  have hd (s : Duo n) : channel u 1 (view hu d s) = readD s := funext (read_rotated hu d 1 s)
  have he (t : ℝ) : (view hu d (z t)).1.2.1 = (z t).1.2.1 := view_potential hu _ _
  refine ⟨gauge_certified d (axisGauge (fun _ => hu)) 0 hc.certified,?_,
    fun t => ⟨hf t,physical_of_fixed hu hr hy hv (hf t)⟩,
    fun t => (GaugeU.law_iff d (axisGauge (fun _ => hu)) 0 _).mpr (hc.law t),?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Function.comp_def,Equiv.symm_apply_apply] using hz
  · intro t
    obtain ⟨hl,hm,hh⟩ := hc.vacuum t
    exact view_bosons hu d _ hl hm hh
  · intro t
    simpa only [Function.comp_apply,← hp (z t),← hd (z t)] using hc.present t
  · intro t x
    simpa only [Function.comp_apply,← hp (z t),← hd (z t)] using hc.neutral t x
  · simp only [Function.comp_def,picked_view,view_potential]
    exact hz.maxwell u hu
  · intro t
    simp only [Function.comp_apply,picked_view,view_potential]
    exact hz.gauss u hu t
  · intro t
    change Product.energy d (view hu d (z t)) = twoSpeciesTotalEnergy _ _ _
      (channel u 1 (view hu d (z t))) (channel u 0 (view hu d (z t))) (view hu d (z t)).1.2.1 _
    rw [hp,hd,he,view,rotate_energy]
    exact hc.energy_v4 t
  · intro t a x
    change currentR d (view hu d (z t)).1 a x = q * twoSpeciesCurrent c.r q
      (view hu d (z t)).1.2.1 (channel u 1 (view hu d (z t))) (channel u 0 (view hu d (z t))) a x
    rw [hp,hd,he]
    have hJ := GaugeU.currentR_invariant d (axisGauge (fun _ => hu)) 0 (z t).1
    exact (congrFun (congrFun hJ a) x).trans (hc.current t a x)

end SeedCore.V5.SignLock
