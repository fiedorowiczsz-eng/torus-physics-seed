import SeedCore.V5.Unification.UniData

/-!
For a fixed flavour the real phase dresses every hopping matrix. All Higgs
dependence lies in an on-site term, linear in the colour direction. Neither
identity uses a reduction of the spinor or a restriction on the links.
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
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.V5.B1YM SeedCore.V5.Product
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.LocalF

/-- Both choices of the spin operator are constant during the Higgs variation. -/
def sourceForm (b : Mode) (y : ℝ) (X : IsoSpinor) : Color →ₗ[ℝ] ℝ where
  toFun := sourceY b y X
  map_add' := by
    intro K L
    simp only [sourceY, Submodule.coe_add, actSpinor_add, jrInner_add, Complex.add_re, mul_add]
  map_smul' := by
    intro t K
    rw [sourceY, Submodule.coe_smul, ← Complex.coe_smul t, actSpinor_smul, jrInner_smul]
    simp only [sourceY, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, RingHom.id_apply, smul_eq_mul]
    exact mul_left_comm _ _ _

theorem sourceY_shift (b : Mode) (y : ℝ) (X : IsoSpinor) (A K : Color) (t : ℝ) :
    sourceY b y X (A + t • K) = sourceY b y X A + t * sourceY b y X K := by
  change sourceForm b y X (A + t • K) = _
  rw [map_add, map_smul]
  rfl

theorem onsiteY_pair (b : Mode) (y : ℝ) (X : IsoSpinor) (K : Color) :
    (jrInner X (onsiteY b y K X)).re = sourceY b y X K := by
  simp only [onsiteY, jrInner_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, sourceY]

variable {ι : Type} {n : Fin 3 → ℕ}

/-- Only the link and Higgs coordinates are varied. -/
def vary (w : Config n ι) (f : Fields n) : Config n ι := ((f.1, f.2.1), w.2)

theorem vary_bare (w : Config n ι) : vary w (bare w) = w := rfl

/-- Left multiplication at the chosen link commutes with dressing by the phase. -/
theorem parallelLink_replace (q : ℝ) (U : Links n) (A : LinkArray n)
    (a : Fin 3) (x : Sites n) (M : Mat2) :
    parallelLink q (replaceLink U a x (M * U a x)) A =
      replaceLink (parallelLink q U A) a x (M * parallelLink q U A a x) := by
  funext b y
  by_cases hb : b = a
  · subst b
    by_cases hy : y = x
    · subst y
      simp only [parallelLink, replaceLink, ite_true, Matrix.mul_smul]
    · simp [parallelLink, replaceLink, hy]
  · simp [parallelLink, replaceLink, hb]

theorem linksAt_linkCurve (d : Model ι) (w : Config n ι) (i : ι)
    (a : Fin 3) (x : Sites n) (K : Color) (t : ℝ) :
    linksAt d (vary w (linkCurve (bare w) a x K t)) i =
      replaceLink (linksAt d w i) a x (turn K.val t * linksAt d w i a x) :=
  parallelLink_replace (d.Q i) w.1.1 w.2.1 a x (turn K.val t)

variable [∀ a, NeZero (n a)]

/-- The JR energy at zero Yukawa coupling is independent of its Higgs argument. -/
theorem jrEnergy_zero_y (m r : ℝ) (U : Links n) (Φ Ψ : Sites n → Mat2) (X : DoubletField n) :
    jrEnergy m r 0 U Φ X = jrEnergy m r 0 U Ψ X := by
  simp only [jrEnergy_decomp, onsite, Complex.ofReal_zero, zero_smul]

/-- We can freeze the inactive JR Higgs argument to any fixed background. -/
theorem matterTerm_decomp (d : Model ι) (w : Config n ι) (i : ι) (Φ : Sites n → Mat2) :
    matterTerm d w i =
      jrEnergy d.c.m d.c.r 0 (linksAt d w i) Φ (w.2.2 i) +
        ∑ x, sourceY d.mode (d.y i) (w.2.2 i x) (w.1.2 x) := by
  rw [jrEnergy_zero_y _ _ _ Φ (asMatrices w.1.2)]
  simp only [matterTerm, spinH, op, Pi.add_apply, jrInner_add, Complex.add_re,
    onsiteY_pair, Finset.sum_add_distrib, jrEnergy]

/-- The single-flavour colour response already includes the full phase on the link. -/
theorem matterTerm_link_rate (d : Model ι) (w : Config n ι) (i : ι)
    (a : Fin 3) (x : Sites n) (K : Color) :
    HasDerivAt (fun t => matterTerm d (vary w (linkCurve (bare w) a x K t)) i)
      (jrCurrent K.val d.c.r (linksAt d w i) (w.2.2 i) a x) 0 := by
  simp only [matterTerm_decomp d _ i 0, linksAt_linkCurve]
  exact (jrEnergy_current K.val d.c.m d.c.r 0 (linksAt d w i) 0 (w.2.2 i) a x).add_const
    (∑ z, sourceY d.mode (d.y i) (w.2.2 i z) (w.1.2 z))

/-- The single-site Higgs increment is exact for every real step size. -/
theorem matterTerm_scalar_shift (d : Model ι) (w : Config n ι) (i : ι)
    (x : Sites n) (K : Color) (t : ℝ) :
    matterTerm d (vary w (scalarCurve (bare w) x K t)) i =
      matterTerm d w i + t * sourceY d.mode (d.y i) (w.2.2 i x) K := by
  have hz (X : IsoSpinor) : sourceY d.mode (d.y i) X 0 = 0 :=
    map_zero (sourceForm d.mode (d.y i) X)
  have he : (∑ z, sourceY d.mode (d.y i) (w.2.2 i z) ((scalarTest x K).2 z)) =
      sourceY d.mode (d.y i) (w.2.2 i x) K := by
    rw [Finset.sum_eq_single x]
    · simp [scalarTest]
    · intro z _ h
      simp [scalarTest, h, hz]
    · simp
  simp only [matterTerm_decomp d _ i 0, vary, scalarCurve, bare, Pi.add_apply,
    Pi.smul_apply, sourceY_shift, Finset.sum_add_distrib, ← Finset.mul_sum, he, add_assoc]
  rfl

theorem matterTerm_scalar_rate (d : Model ι) (w : Config n ι) (i : ι)
    (x : Sites n) (K : Color) :
    HasDerivAt (fun t => matterTerm d (vary w (scalarCurve (bare w) x K t)) i)
      (sourceY d.mode (d.y i) (w.2.2 i x) K) 0 := by
  simp only [matterTerm_scalar_shift]
  simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const
    (sourceY d.mode (d.y i) (w.2.2 i x) K)).const_add (matterTerm d w i)

end SeedCore.V5.LocalF
