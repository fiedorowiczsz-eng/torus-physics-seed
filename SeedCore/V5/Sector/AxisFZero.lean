import SeedCore.V5.Sector.AxisFStatic
import SeedCore.V5.YangMills.B1RestrictUnique
import SeedCore.V5.YangMills.B1RestrictCapRegular

/-!
# Graniczny zapis równań z q = 0

Parametr q mnoży obie prawe strony w parze łącze–pole elektryczne.
Przy q = 0 tę parę można ustalić w czasie. Na danych z równoległym
Higgsem pozostaje problem spinowy. Jednoznaczność z równań kanonicznych
nadal porównuje ze wszystkimi rozwiązaniami o tych samych danych.
-/

set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open SeedCore.V5 SeedCore.V5.B1YM SeedCore.V5.B1Restrict
open SeedCore.V5.B1Bridge (unpack scalar_alg unpack_alg axisState axisPath axis_physical)
open SeedCore.V5.B1General (motion total)
open SeedCore.V5.B1Restrict.Regular (C11)

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

variable {u : SeedPair} {hu : normSq u = 1} {c : Couplings} {q : ℝ} {W : Links n → ℝ}
variable {s : Phase n} {y z : ℝ → Phase n}

open scoped Matrix.Norms.Elementwise in
/-- Norma współrzędnych użyta w 36A w twierdzeniu o jednoznaczności. -/
abbrev CoordinateRegular (W : Links n → ℝ) : Prop := C11 W

open scoped Matrix.Norms.Frobenius

variable [∀ a, NeZero (n a)]

theorem unrestricted_unique (hW : CoordinateRegular W)
    (hy : motion c W q y) (hz : motion c W q z) {t : ℝ} (hi : y t = z t) :
    y = z := by
  obtain ⟨hU,hE,hΦ,hπ,hY⟩ := Regular.canonical_unique hW hy hz (t := t)
    (by rw [hi]) (by rw [hi]) (by rw [hi]) (by rw [hi]) (by rw [hi])
  funext r
  refine Prod.ext (Prod.ext (congrFun hU r) (Prod.ext ?_ (congrFun hY r))) (Prod.ext ?_ ?_)
  · exact funext fun x => Subtype.ext (congrFun (congrFun hΦ r) x)
  · exact funext fun a => funext fun x => Subtype.ext (congrFun (congrFun (congrFun hE r) a) x)
  · exact funext fun x => Subtype.ext (congrFun (congrFun hπ r) x)

theorem Fix.propagates_any (hW : CoordinateRegular W) (hg : B1Restrict.Gauge.invariant W)
    (hc : Chiral c) (h : motion c W q z) {t₀ : ℝ} (h₀ : Fix hu (z t₀)) (t : ℝ) :
    Fix hu (z t) :=
  congrFun (unrestricted_unique hW (sigma_motion hu hg hc h) h (t := t₀) h₀) t

theorem static_motion (hW : CoordinateRegular W) (hy : c.gY = 0)
    (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (hs : Physical s) (h₀ : Fix hu s)
    (hΦ : s.1.2.1 = fun _ => fromSeed u) (hπ : s.2.2 = 0)
    {Y : ℝ → DoubletField n} (h : SpinFlow c s Y) :
    motion c W 0 (fun t => updateSpin s (Y t)) := by
  refine ⟨fun _ => hs,fun _ => unpack_alg _,fun _ => scalar_alg _,fun _ => scalar_alg _,
    ?_,?_,?_,?_,?_⟩
  · intro t a x
    simp only [neg_zero, Complex.ofReal_zero, zero_mul, zero_smul]
    exact MRate.const _ _
  · intro t x
    simp only [updateSpin,hπ]
    exact MRate.const _ _
  · intro t
    exact ⟨_,h t,(B1General.spin_iff W c (updateSpin s (Y t)) _).mpr rfl⟩
  · intro t K _ γ hγ
    refine ⟨_,Regular.left_derivative hW c.lam c.v c.m c.r c.gY
      (unpack s.2.1) (asMatrices s.1.2.1) (asMatrices s.2.2) (Y t) hγ,?_⟩
    rw [zero_mul]
    exact hasDerivAt_const t (edgePair K (unpack s.2.1))
  · intro t D _
    simp only [updateSpin,hΦ,hπ,hy]
    refine ⟨0,source_parallel_rate (w := fun _ => u) (fun _ => hu) hv W c.m c.r
      (h₀.stabilizes hs) (unpack s.2.1) (Y t) D,?_⟩
    rw [neg_zero]
    exact hasDerivAt_const t (sitePair D 0)

theorem static_sector (hW : CoordinateRegular W) (hg : B1Restrict.Gauge.invariant W)
    (hc : Chiral c) (hv : c.lam = 0 ∨ c.v ^ 2 = 1)
    (hs : Physical s) (h₀ : Fix hu s)
    (hΦ : s.1.2.1 = fun _ => fromSeed u) (hπ : s.2.2 = 0) :
    ∃ z, FullSector hu c W 0 s z := by
  obtain ⟨Y,⟨hi,h⟩,_⟩ := static_spin c s
  let z := fun t => updateSpin s (Y t)
  have he : z 0 = s := by simp only [z,hi,updateSpin]
  have hm : motion c W 0 z := static_motion hW hc.yukawa hv hs h₀ hΦ hπ h
  refine ⟨z,he,hm,fun _ h₁ h₂ => unrestricted_unique hW h₂ hm (h₁.trans he.symm),
    ?_,h.energy hi W,h.number hi,?_,?_⟩
  · intro t
    have hf := (show Fix hu (z 0) by rwa [he]).propagates_any hW hg hc hm t
    refine ⟨hf,hΦ,hπ,hf.stabilizes (hm.group t),hf.electric,hf.spin,?_,hf.density,?_⟩
    · rw [hc.wilson]
      exact hf.current
    · rw [hc.yukawa]
      exact (scalarBalanced_zero hu _ _ _).mpr hv
  · intro t x
    simp only [B1Bridge.G, z, updateSpin, zero_smul]
  · intro g
    exact B1Restrict.Gauge.rotate hg (G := g.val) g.property hm

theorem wilson_all (q : ℝ) (hc : Chiral c) (hv : c.lam = 0 ∨ c.v ^ 2 = 1)
    (hs : Physical s) (h₀ : Fix hu s)
    (hΦ : s.1.2.1 = fun _ => fromSeed u) (hπ : s.2.2 = 0) :
    ∃ z, FullSector hu c (wilsonEnergy q) q s z := by
  by_cases hq : q = 0
  · subst q
    exact static_sector (Regular.wilson_c11 0) (B1Restrict.Gauge.wilson_invariant 0)
      hc hv hs h₀ hΦ hπ
  exact wilson_sector hq hc hv hs h₀ hΦ hπ

theorem cap_all (q : ℝ) (hc : Chiral c) (hv : c.lam = 0 ∨ c.v ^ 2 = 1)
    (hs : Physical s) (h₀ : Fix hu s)
    (hΦ : s.1.2.1 = fun _ => fromSeed u) (hπ : s.2.2 = 0) :
    ∃ z, FullSector hu c (capEnergy q) q s z := by
  by_cases hq : q = 0
  · subst q
    exact static_sector (Regular.cap_c11 0) (B1Restrict.Gauge.cap_invariant 0)
      hc hv hs h₀ hΦ hπ
  exact cap_sector hq hc hv hs h₀ hΦ hπ


end SeedCore.V5.AxisF
