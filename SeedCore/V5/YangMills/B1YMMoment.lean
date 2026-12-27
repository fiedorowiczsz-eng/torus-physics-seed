import SeedCore.V5.YangMills.B1YMCanonical
import SeedCore.V5.YangMills.B1YMNoether
import SeedCore.V5.YangMills.B1YMCovariance

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Działanie lokalnej grupy zachowuje formę Liouville'a i formę
kanoniczną. Na generatorze działania forma Liouville'a daje, z ustalonym
znakiem, dokładnie macierzowy ładunek Gaussa sparowany z tym generatorem. -/

variable {n : Fin 3 → ℕ}

def gaugeSpin (g : Gauge n) (v : DoubletField n) : DoubletField n :=
  fun x => isoActSpinor (g.val x) (v x)

def gaugeVector (g : Gauge n) (X : Variation n) : Variation n :=
  (gaugeMom g X.1,gaugeSpin g X.2.1,gaugeMom g X.2.2)

theorem spinArea_gauge (g : Gauge n) (v w : DoubletField n) :
    spinArea (gaugeSpin g v) (gaugeSpin g w) = spinArea v w := by
  simp only [spinArea_apply,gaugeSpin,jrInner_unitary (g.unitary _)]

theorem frameBracket_gauge (g : Gauge n) (p q : Mom n) :
    frameBracket (gaugeMom g p) (gaugeMom g q) = gaugeMom g (frameBracket p q) := by
  apply Prod.ext
  · funext a x
    exact bracket_gauge (g.unitary x) (p.1 a x) (q.1 a x)
  · funext x
    exact (map_zero (adjMap (g.unitary x))).symm

variable [∀ a, NeZero (n a)]

theorem velocity_gauge (g : Gauge n) (s : Phase n) (X : Variation n) :
    velocity (gauge g s) (gaugeVector g X) = gauge g (velocity s X) := by
  rw [velocity_apply,velocity_apply]
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  funext a x
  exact linkSpeed_gauge (g.unitary x) _ _ _

theorem liouville_gauge (g : Gauge n) (s : Phase n) (X : Variation n) :
    liouville (gauge g s) (gaugeVector g X) = liouville s X := by
  change metric (gaugeMom g s.2) (gaugeMom g X.1) +
    spinArea (gaugeSpin g X.2.1) (gaugeSpin g s.1.2.2) / 2 = _
  rw [metric_gauge,spinArea_gauge]
  rfl

theorem omega_gauge (g : Gauge n) (s : Phase n) (X Y : Variation n) :
    omega (gauge g s) (gaugeVector g X) (gaugeVector g Y) = omega s X Y := by
  simp only [omega,gauge_apply,gaugeVector,frameBracket_gauge,metric_gauge,spinArea_gauge]

omit [∀ a, NeZero (n a)] in
def gaugeMomentumRate (K : Scalar n) (p : Mom n) : Mom n :=
  ((fun a x => bracket (K x) (p.1 a x)),fun x => bracket (K x) (p.2 x))

def gaugeGenerator {s : Phase n} (h : Physical s) (K : Scalar n) : Variation n :=
  (orbitMom s.1 h.unitary K,Complex.I • spinAction K s.1.2.2,gaugeMomentumRate K s.2)

theorem gauge_generator_path {s : Phase n} (h : Physical s) (K : Scalar n) :
    ∃ g : ℝ → Gauge n, (∀ x, (g 0).val x = 1) ∧ gauge (g 0) s = s ∧
      HasDerivAt (fun t => gauge (g t) s) (velocity s (gaugeGenerator h K)) 0 := by
  choose Γ h0 hu hd using fun x => generator_curve (K x)
  let g : ℝ → Gauge n := fun t => ⟨fun x => Γ x t, fun x => hu x t⟩
  have he (x : Sites n) (A : Color) : adj ((g 0).unitary x) A = A := by
    apply Subtype.ext
    change Γ x 0 * A.val * (Γ x 0)ᴴ = _
    rw [h0, Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
  have hg : gauge (g 0) s = s := by
    refine Prod.ext (gaugeFields_at_one _ h0 s.1) (Prod.ext ?_ ?_)
    · exact funext fun a => funext fun x => he _ (s.2.1 a x)
    · exact funext fun x => he _ (s.2.2 x)
  refine ⟨g,h0,hg,?_⟩
  rw [velocity_apply]
  have ha (x : Sites n) (A : Color) :
      HasDerivAt (fun t => adj ((g t).unitary x) A) (bracket (K x) A) 0 :=
    adj_rate (fun t => adjoint_unitary (hu x t)) (h0 x) (hd x) A
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
  · refine (derivative_prod_iff _ _ _).mpr ⟨?_,(derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩⟩
    · exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
        orbit_link_rate (h0 x) (h0 (after a x)) (hd x) (hd (after a x)) (h.unitary a x)
    · exact hasDerivAt_pi.mpr fun x => ha x (s.1.2.1 x)
    · exact hasDerivAt_pi.mpr fun x => orbit_spin_rate (hd x) (s.1.2.2 x)
  · exact (derivative_prod_iff _ _ _).mpr
      ⟨hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => ha x (s.2.1 a x),
       hasDerivAt_pi.mpr fun x => ha x (s.2.2 x)⟩

/-- Znak przeciwny wynika z wyboru −i dla prędkości łącza oraz +i dla
generatora cechowania. Zmiana konwencji zmienia oba znaki konsekwentnie. -/
theorem liouville_gauss {s : Phase n} (hs : Physical s) (K : Scalar n) :
    liouville s (gaugeGenerator hs K) = -testGauss s K := by
  rw [testGauss_eq,flux_pair _ _ hs.unitary]
  simp only [liouville,gaugeGenerator]
  rw [spinArea_skew]
  simp only [spinArea_apply,Pi.smul_apply,spinAction,jrInner_smul,Complex.mul_im,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add]
  ring

end SeedCore.V5.B1YM
