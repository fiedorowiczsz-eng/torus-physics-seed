import SeedCore.V5.Sector.AxisFSymmetry
import SeedCore.V5.YangMills.B1YMMoment
import SeedCore.V5.YangMills.B1YMCovariance

/-!
# Postać kanoniczna i więzy

Σ zachowuje formę Liouville'a i formę symplektyczną 36A w trywializacji
lewej. Obliczamy jej działanie na prędkościach dowolnych krzywych, nie
tylko na trajektoriach. Macierz Gaussa obraca się w ramie węzła.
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
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

variable {w : Sites n → SeedPair}

def spinPhase (s : Phase n) : Phase n :=
  ((s.1.1, s.1.2.1, twistSpin (-Complex.I) s.1.2.2), s.2)

def spinVariation (X : Variation n) : Variation n :=
  (X.1, twistSpin (-Complex.I) X.2.1, X.2.2)

def frameGauge (hw : ∀ x, normSq (w x) = 1) : B1YM.Gauge n :=
  ⟨rotation w, rotation_group hw⟩

def sigmaVariation (hw : ∀ x, normSq (w x) = 1) (X : Variation n) : Variation n :=
  gaugeVector (frameGauge hw) (spinVariation X)

theorem spinPhase_rate {z : ℝ → Phase n} {V : Phase n} {t : ℝ} (hd : HasDerivAt z V t) :
    HasDerivAt (fun s => spinPhase (z s)) (spinPhase V) t := by
  obtain ⟨hf, hp⟩ := (derivative_prod_iff _ _ _).mp hd
  obtain ⟨hu, hr⟩ := (derivative_prod_iff _ _ _).mp hf
  obtain ⟨hΦ, hψ⟩ := (derivative_prod_iff _ _ _).mp hr
  exact (hu.prodMk (hΦ.prodMk (twistSpin_rate (-Complex.I) hψ))).prodMk hp

theorem spinPhase_area (X Y : DoubletField n) :
    spinArea (twistSpin (-Complex.I) X) (twistSpin (-Complex.I) Y) = spinArea X Y := by
  simp only [spinArea_apply, twistSpin, twistSpin_inner phase_unit]

theorem spinPhase_charge (X : IsoSpinor) :
    charge (onSpin (chi (-Complex.I)) X) = charge X := by
  apply color_ext
  intro K
  rw [charge_pair, charge_pair, ← onSpin_comm (chi_linear _), twistSpin_inner phase_unit]

variable [∀ a, NeZero (n a)]

theorem localSigma_factor (hw : ∀ x, normSq (w x) = 1) (s : Phase n) :
    localSigma hw s = gauge (frameGauge hw) (spinPhase s) := rfl

theorem localSigma_velocity (hw : ∀ x, normSq (w x) = 1) (s : Phase n) (X : Variation n) :
    velocity (localSigma hw s) (sigmaVariation hw X) = localSigma hw (velocity s X) := by
  rw [localSigma_factor, sigmaVariation, velocity_gauge, localSigma_factor,
    velocity_apply, velocity_apply]
  rfl

theorem sigmaVariation_involutive (hw : ∀ x, normSq (w x) = 1) :
    Function.Involutive (sigmaVariation hw) := by
  intro X
  have hs := axis_physical (n := n) pole_unit 1 0 0 0
  let s := axisState (n := n) pole 1 0 0 0
  have he := localSigma_velocity hw (localSigma hw s) (sigmaVariation hw X)
  rw [localSigma_involutive hw s, localSigma_velocity,
    localSigma_involutive hw (velocity s X)] at he
  exact velocity_injective hs he

theorem gauge_rate (g : B1YM.Gauge n) {z : ℝ → Phase n} {V : Phase n}
    {t : ℝ} (hd : HasDerivAt z V t) :
    HasDerivAt (fun s => gauge g (z s)) (gauge g V) t := by
  obtain ⟨hf, hp⟩ := (derivative_prod_iff _ _ _).mp hd
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
  · exact transform_deriv (X := Fields n) (gaugeFields g) hf
  · exact transform_deriv (X := Mom n) (gaugeMom g) hp

theorem localSigma_rate (hw : ∀ x, normSq (w x) = 1) {z : ℝ → Phase n}
    {X : Variation n} {t : ℝ} (hd : HasDerivAt z (velocity (z t) X) t) :
    HasDerivAt (fun s => localSigma hw (z s))
      (velocity (localSigma hw (z t)) (sigmaVariation hw X)) t := by
  rw [localSigma_velocity]
  exact gauge_rate (frameGauge hw) (spinPhase_rate hd)

theorem localSigma_liouville (hw : ∀ x, normSq (w x) = 1) (s : Phase n) (X : Variation n) :
    liouville (localSigma hw s) (sigmaVariation hw X) = liouville s X := by
  rw [localSigma_factor, sigmaVariation, liouville_gauge]
  simp only [liouville, spinPhase, spinVariation, spinPhase_area]

theorem localSigma_omega (hw : ∀ x, normSq (w x) = 1)
    (s : Phase n) (X Y : Variation n) :
    omega (localSigma hw s) (sigmaVariation hw X) (sigmaVariation hw Y) = omega s X Y := by
  rw [localSigma_factor, sigmaVariation, sigmaVariation, omega_gauge]
  simp only [omega, spinPhase, spinVariation, spinPhase_area]

theorem localSigma_gauss (hw : ∀ x, normSq (w x) = 1)
    {q : ℝ} (hq : q ≠ 0) (s : Phase n) (x : Sites n) :
    B1Bridge.G q (localSigma hw s) x =
      blochHiggs (w x) * B1Bridge.G q s x * blochHiggs (w x) := by
  have he : B1Bridge.G q (spinPhase s) x = B1Bridge.G q s x := by
    simp only [B1Bridge.G, spinPhase, twistSpin, spinPhase_charge]
  rw [localSigma_factor, B1Bridge.gauge_G hq, he]
  exact rotation_pair (w x) (w x) (B1Bridge.G q s x)

theorem localSigma_density (hw : ∀ x, normSq (w x) = 1)
    (s : Phase n) (x : Sites n) : jrDensity ((localSigma hw s).1.2.2 x) =
      jrDensity (s.1.2.2 x) := by
  have he := reflectSpin_inner (hw x) (s.1.2.2 x) (s.1.2.2 x)
  rw [jrInner_self, jrInner_self, Complex.ofReal_inj] at he
  rw [localSigma_spin]
  exact he

end SeedCore.V5.AxisF
