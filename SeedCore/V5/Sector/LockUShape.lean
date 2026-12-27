import SeedCore.V5.Sector.LockUProjection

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
namespace SeedCore.V5.LockU

/-! Exact fixed-space parametrisation.  Each *actual* doublet has one
occupied colour. The two independent Dirac fields below carry different
first flavour labels and are not the two colours of a single doublet. -/

variable {n : Fin 3 → ℕ}

def readP (X : Four → DoubletField n) : DiracField n := fun x => X (0,0) x 0
def readD (X : Four → DoubletField n) : DiracField n := fun x => X (1,0) x 0
def amplitude (Φ : Scalar n) : Sites n → ℝ := fun x => coord (Φ x)

theorem readP_lockSpin (P D : DiracField n) : readP (lockSpin P D) = P := rfl
theorem readD_lockSpin (P D : DiracField n) : readD (lockSpin P D) = D := rfl

theorem amplitude_radial (φ : Sites n → ℝ) : amplitude (radialField φ) = φ :=
  funext fun x => coord_radial (φ x)

theorem scalarMap_radial (k : Mirror) (φ : Sites n → ℝ) :
    scalarMap k (radialField φ) = radialField φ :=
  funext fun x => rotateH_axis k (φ x)

theorem radial_of_scalarMap {Φ : Scalar n} (h : scalarMap .z Φ = Φ) :
    Φ = radialField (amplitude Φ) := by
  funext x
  have he := congrFun h x
  rw [scalarMap_apply, rotateH_apply] at he
  simp [parity] at he
  exact radial_of_rotate_z he

theorem spinMapF_lockSpin (k : Mirror) (P D : DiracField n) :
    spinMapF k (lockSpin P D) = lockSpin P D := by
  funext i x j
  rw [spinMapF_apply]
  cases k
  · rw [spinMat_z]
    change (if j = i.2 then lockSpin P D i x j else -lockSpin P D i x j) = _
    by_cases h : j = i.2
    · rw [ite_eq_left h]
    · simp [lockSpin, h]
  · rw [spinMat_x]
    change (if flipIndex j = flipIndex i.2 then (if i.1 = 0 then P x else D x) else 0) = _
    simp only [(Function.Involutive.injective flip_twice).eq_iff, lockSpin]

theorem support_of_spinMapF {X : Four → DoubletField n} (h : spinMapF .z X = X)
    (i : Four) (x : Sites n) {j : Fin 2} (hj : j ≠ i.2) : X i x j = 0 := by
  have he := congrFun (congrFun (congrFun h i) x) j
  rw [spinMapF_apply, spinMat_z, ite_eq_right hj] at he
  exact zero_of_neg_fixed he

theorem lockSpin_of_spinMapF {X : Four → DoubletField n} (h : ∀ k, spinMapF k X = X) :
    X = lockSpin (readP X) (readD X) := by
  have hx (a : Fin 2) (x : Sites n) : X (a,1) x 1 = X (a,0) x 0 := by
    have he := congrFun (congrFun (congrFun (h .x) (a,0)) x) 0
    rw [spinMapF_apply, spinMat_x] at he
    exact he
  funext i x j
  rw [lockSpin]
  split
  · rename_i he
    subst j
    rcases i with ⟨a,d⟩
    fin_cases a <;> fin_cases d
    · rfl
    · exact hx 0 x
    · rfl
    · exact hx 1 x
  · rename_i hn
    exact support_of_spinMapF (h .z) i x hn

def Central (U : Links n) : Prop := ∀ a x, U a x = U a x 0 0 • (1 : Mat2)

variable {s : World n Four}

theorem Fixed.config (h : Fixed s) (k : Mirror) : configMap k s.1 = s.1 :=
  congrArg Prod.fst (h k)

theorem Fixed.mom (h : Fixed s) (k : Mirror) : momMap k s.2.1 = s.2.1 :=
  congrArg (fun y : World n Four => y.2.1) (h k)

theorem Fixed.central (h : Fixed s) : Central s.1.1.1 := by
  intro a x
  exact central_of_rotated fun k => congrArg (fun y : World n Four => y.1.1.1 a x) (h k)

theorem Fixed.sign (h : Fixed s) (hv : valid s) (a : Fin 3) (x : Sites n) :
    s.1.1.1 a x = 1 ∨ s.1.1.1 a x = -1 := central_sign (h.central a x) (hv a x)

theorem Fixed.electric_zero (h : Fixed s) : s.2.1.1 = 0 := by
  funext a x
  exact zero_of_rotateC fun k => congrArg (fun y : World n Four => y.2.1.1 a x) (h k)

theorem Fixed.higgs (h : Fixed s) : s.1.1.2 = radialField (amplitude s.1.1.2) :=
  radial_of_scalarMap (congrArg (fun y : World n Four => y.1.1.2) (h .z))

theorem Fixed.piH (h : Fixed s) : s.2.1.2 = radialField (amplitude s.2.1.2) :=
  radial_of_scalarMap (congrArg (fun y : World n Four => y.2.1.2) (h .z))

theorem Fixed.spin (h : Fixed s) (k : Mirror) : spinMapF k s.1.2.2 = s.1.2.2 :=
  congrArg (fun y : World n Four => y.1.2.2) (h k)

theorem Fixed.spin_eq (h : Fixed s) :
    s.1.2.2 = lockSpin (readP s.1.2.2) (readD s.1.2.2) := lockSpin_of_spinMapF h.spin

/-- All components are accounted for. The two real Maxwell variables are free. -/
theorem fixed_iff (s : World n Four) :
    Fixed s ↔ Central s.1.1.1 ∧ s.2.1.1 = 0 ∧
      s.1.1.2 = radialField (amplitude s.1.1.2) ∧ s.2.1.2 = radialField (amplitude s.2.1.2) ∧
      s.1.2.2 = lockSpin (readP s.1.2.2) (readD s.1.2.2) := by
  refine ⟨fun h => ⟨h.central, h.electric_zero, h.higgs, h.piH, h.spin_eq⟩, ?_⟩
  rintro ⟨hU,hE,hΦ,hπ,hX⟩ k
  have hl : linksMap k s.1.1.1 = s.1.1.1 := by
    funext a x
    rw [linksMap_apply, hU a x, rotate_scalar]
  have he : electricMap k s.2.1.1 = s.2.1.1 := by rw [hE, map_zero]
  have hf : scalarMap k s.1.1.2 = s.1.1.2 := by rw [hΦ, scalarMap_radial]
  have hp : scalarMap k s.2.1.2 = s.2.1.2 := by rw [hπ, scalarMap_radial]
  have hs : spinMapF k s.1.2.2 = s.1.2.2 := by rw [hX, spinMapF_lockSpin]
  exact Prod.ext (Prod.ext (Prod.ext hl hf) (Prod.ext rfl hs))
    (Prod.ext (Prod.ext he hp) rfl)

theorem lock_fixed (P D : DiracField n) (A E : LinkArray n) (φ πh : Sites n → ℝ) :
    Fixed (lock P D A E φ πh) := by
  intro k
  have hu : linksMap (n := n) k (fun _ _ => 1) = fun _ _ => 1 :=
    funext fun _ => funext fun _ => rotate_one k
  exact Prod.ext (Prod.ext (Prod.ext hu (scalarMap_radial k φ))
    (Prod.ext rfl (spinMapF_lockSpin k P D)))
    (Prod.ext (Prod.ext (map_zero (electricMap k)) (scalarMap_radial k πh)) rfl)

theorem Fixed.eq_lock (h : Fixed s) (hu : s.1.1.1 = fun _ _ => 1) :
    s = lock (readP s.1.2.2) (readD s.1.2.2) s.1.2.1 s.2.2
      (amplitude s.1.1.2) (amplitude s.2.1.2) :=
  Prod.ext (Prod.ext (Prod.ext hu h.higgs) (Prod.ext rfl h.spin_eq))
    (Prod.ext (Prod.ext h.electric_zero h.piH) rfl)

theorem fixed_one_iff_lock (s : World n Four) :
    Fixed s ∧ s.1.1.1 = (fun _ _ => 1) ↔
      ∃ P D A E φ πh, s = lock P D A E φ πh := by
  constructor
  · rintro ⟨h,hu⟩
    exact ⟨_,_,_,_,_,_,h.eq_lock hu⟩
  · rintro ⟨P,D,A,E,φ,πh,rfl⟩
    exact ⟨lock_fixed P D A E φ πh, rfl⟩

end SeedCore.V5.LockU
