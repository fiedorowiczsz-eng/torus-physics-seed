import SeedCore.V5.Sector.UniSignsFrame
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

omit [∀ a, NeZero (n a)] in
include hu in
theorem rotated_link (U : Mat2) (he : U * Z = Z * U) :
    frame u * U * (frame u)ᴴ * blochHiggs u =
      blochHiggs u * (frame u * U * (frame u)ᴴ) := by
  let G := frame u
  have hm (X Y : Mat2) :
      G * X * Gᴴ * (G * Y * Gᴴ) = G * (X * Y) * Gᴴ := by
    rw [Matrix.mul_assoc (G * X), ← Matrix.mul_assoc Gᴴ, ← Matrix.mul_assoc Gᴴ,
      show Gᴴ * G = 1 from (frame_su2 hu).1, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have e : blochHiggs u = G * Z * Gᴴ := (rotated_generator hu).symm
  rw [e,hm,hm,he]

omit [∀ a, NeZero (n a)] in
theorem rotated_along {K : Color} (hk : Along K) :
    ∃ r : ℝ, adj (adjoint_unitary (frame_su2 hu)) K = r • fromSeed u := by
  obtain ⟨r,rfl⟩ := hk
  exact ⟨r,adj_pole hu r⟩

/-- Conditions stated in the actual frame of the colour fields. -/
structure PhysicalSlice (u : SeedPair) (d : Model (Fin 2)) (s : Duo n) : Prop where
  axial : ∀ a x, s.1.1.1 a x * blochHiggs u = blochHiggs u * s.1.1.1 a x
  electric : ∀ a x, ∃ r : ℝ, s.2.1.1 a x = r • fromSeed u
  higgs : ∀ x, ∃ r : ℝ, s.1.1.2 x = r • fromSeed u
  momentum : ∀ x, ∃ r : ℝ, s.2.1.2 x = r • fromSeed u
  aligned : ∀ i, densityAligned u (s.1.2.2 i) ∧
    currentAligned u d.c.r (linksAt d s.1 i) (s.1.2.2 i)
  balanced : ∀ i, scalarBalanced u d.c.lam d.c.v (d.y i) (s.1.2.2 i)

theorem physical_of_fixed (hr : d.c.r = 0) (hy : d.c.gY = 0) (hv : vacuum d.c)
    {s : Duo n} (hs : atAxis hu d s = s) : PhysicalSlice u d s := by
  obtain ⟨p,rfl⟩ := (view hu d).surjective s
  rw [atAxis_view,Equiv.apply_eq_iff_eq,fixed] at hs
  refine ⟨fun a x => rotated_link hu _ (hs.links a x),fun a x => rotated_along hu (hs.electric a x),
    fun x => rotated_along hu (hs.higgs x),fun x => rotated_along hu (hs.momentum x),
    fun i => aligned_rotate hu d p i (hs.density i) (hs.current d hr i),?_⟩
  intro i
  rw [Model.y,hy,zero_mul,scalarBalanced_zero hu]
  exact hv

/-- Free initial matter data in the fixed set. This statement concerns
axis preservation, without asserting that all axial links are constant. -/
theorem physical_axis (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    (hv : vacuum d.c) (s : Duo n) (hs : valid s) (hi : atAxis hu d s = s)
    (hφ : s.1.1.2 = fun _ => fromSeed u) (hπ : s.2.1.2 = 0) :
    ∃! z, Certified d s 0 z ∧ ∀ t, atAxis hu d (z t) = z t ∧
      PhysicalSlice u d (z t) ∧ (z t).1.1.2 = (fun _ => fromSeed u) ∧ (z t).2.1.2 = 0 := by
  obtain ⟨z,hz,huniq⟩ := certified_cauchy d s hs 0
  have h0 := hz.start
  subst s
  have hf := (initial_at hu hm hr hy hz.evolves 0).mp hi
  have hg := (frame_freeze hu hm hr hy hz.evolves hs hi hφ hπ).mpr hv
  exact ⟨z,⟨hz,fun t => ⟨hf t,physical_of_fixed hu hr hy hv (hf t),hg t⟩⟩,fun y h => huniq y h.1⟩

end SeedCore.V5.SignLock
