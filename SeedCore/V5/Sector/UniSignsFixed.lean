import SeedCore.V5.Sector.UniSigns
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

def Dual (X : IsoSpinor) := (X 0).1 = 0 ∧ (X 1).2 = 0

theorem dual_iff (X : IsoSpinor) : -twist X = X ↔ Dual X := by
  constructor
  · intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    rw [Pi.neg_apply,twist_zero] at h₀
    rw [Pi.neg_apply,twist_one,neg_neg] at h₁
    exact ⟨neg_pair_zero (congrArg Prod.fst h₀),neg_pair_zero (congrArg Prod.snd h₁)⟩
  · intro h
    funext j
    fin_cases j
    · change -twist X 0 = X 0
      rw [twist_zero]
      exact Prod.ext (by simp [chir,h.1]) (by simp [chir])
    · change -twist X 1 = X 1
      rw [twist_one,neg_neg]
      exact Prod.ext rfl (by simp [chir,h.2])

structure Shape (s : Duo n) : Prop where
  links : ∀ a x, s.1.1.1 a x * Z = Z * s.1.1.1 a x
  electric : ∀ a x, Along (s.2.1.1 a x)
  higgs : ∀ x, Along (s.1.1.2 x)
  momentum : ∀ x, Along (s.2.1.2 x)
  left : ∀ x, Split (s.1.2.2 0 x)
  right : ∀ x, Dual (s.1.2.2 1 x)

variable {s : Duo n}

omit [∀ a, NeZero (n a)] in
theorem Shape.signs (h : Shape s) (i : Fin 2) (x : Sites n) :
    sign i • twist (s.1.2.2 i x) = s.1.2.2 i x := by
  fin_cases i
  · simpa [sign,pol] using (twist_iff _).mpr (h.left x)
  · simpa [sign,pol] using (dual_iff _).mpr (h.right x)

omit [∀ a, NeZero (n a)] in
theorem fixed (s : Duo n) : mirror s = s ↔ Shape s := by
  constructor
  · intro h
    have hw (i : Fin 2) (x : Sites n) :
        sign i • twist (s.1.2.2 i x) = s.1.2.2 i x :=
      congrArg (fun w : Duo n => w.1.2.2 i x) h
    refine ⟨fun a x => (reflect_iff _).mp (congrArg (fun w : Duo n => w.1.1.1 a x) h),
      fun a x => (reflectC_iff _).mp (congrArg (fun w : Duo n => w.2.1.1 a x) h),
      fun x => (reflectC_iff _).mp (congrArg (fun w : Duo n => w.1.1.2 x) h),
      fun x => (reflectC_iff _).mp (congrArg (fun w : Duo n => w.2.1.2 x) h),?_,?_⟩
    · intro x
      exact (twist_iff _).mp (by simpa [sign,pol] using hw 0 x)
    · intro x
      exact (dual_iff _).mp (by simpa [sign,pol] using hw 1 x)
  · intro h
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext rfl ?_))
      (Prod.ext (Prod.ext ?_ ?_) rfl)
    · exact funext fun a => funext fun x => (reflect_iff _).mpr (h.links a x)
    · exact funext fun x => (reflectC_iff _).mpr (h.higgs x)
    · exact funext fun i => funext (h.signs i)
    · exact funext fun a => funext fun x => (reflectC_iff _).mpr (h.electric a x)
    · exact funext fun x => (reflectC_iff _).mpr (h.momentum x)

omit [∀ a, NeZero (n a)] in
theorem Shape.orthogonal (h : Shape s) (i : Fin 2) (x : Sites n) :
    diracInner (s.1.2.2 i x 0) (s.1.2.2 i x 1) = 0 := by
  fin_cases i
  · exact (h.left x).orthogonal
  · obtain ⟨hl,hr⟩ := h.right x
    simp [diracInner,hl,hr,pairInner]

end SeedCore.V5.SignLock
