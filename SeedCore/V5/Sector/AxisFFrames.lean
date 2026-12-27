import SeedCore.V5.Sector.AxisFVacuum

/-!
# Zmiana ramy Hopfa jako sprzężenie całej inwolucji

Dla dowolnego pola jednostkowych osi wybieramy w każdym węźle ramę
SU(2) z pierwszą kolumną w. Obrócenie pełnego stanu z osi biegunowej
przenosi dokładnie zbiór punktów stałych oraz równoległą próżnię.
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

/-- Cechowanie przenoszące biegun na pole osi w. -/
def hopfGauge (hw : ∀ x, normSq (w x) = 1) : B1YM.Gauge n :=
  ⟨fun x => frame (w x),fun x => frame_su2 (hw x)⟩

theorem frame_mirror {p d : SeedPair} (hp : normSq p = 1) (hd : normSq d = 1) (M : Mat2) :
    blochHiggs p * (frame p * M * (frame d)ᴴ) * blochHiggs d =
      frame p * (blochHiggs pole * M * blochHiggs pole) * (frame d)ᴴ := by
  have he (v : SeedPair) (h : normSq v = 1) :
      blochHiggs v * frame v = frame v * blochHiggs pole := by
    rw [pole_matrix,higgs_in_frame h]
  have hh := congrArg Matrix.conjTranspose (he d hd)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    blochHiggs_hermitian, blochHiggs_hermitian] at hh
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he p hp]
  simp only [Matrix.mul_assoc,hh]

theorem frame_spin {p : SeedPair} (hp : normSq p = 1) (X : IsoSpinor) :
    reflectSpin p (isoActSpinor (frame p) X) =
      isoActSpinor (frame p) (reflectSpin pole X) := by
  rw [reflectSpin,reflectSpin,onSpin_comm (chi_linear 1),← actSpinor_mul,
    ← actSpinor_mul,higgs_in_frame hp,pole_matrix]

variable [∀ b, NeZero (n b)]

theorem gauge_undo (g : B1YM.Gauge n) (s : Phase n) :
    gauge g (gauge g.dagger s) = s := by
  have hd : g.dagger.dagger = g := by
    apply Subtype.ext
    funext x
    exact Matrix.conjTranspose_conjTranspose _
  have hm := gaugeMom_inverse g.dagger s.2
  rw [hd] at hm
  have hg : B1Restrict.Gauge.group g.val := g.property
  refine Prod.ext (Prod.ext (B1Restrict.Gauge.restores hg s.1.1) (Prod.ext ?_
    (B1Restrict.Gauge.restore_spin hg s.1.2.2))) hm
  funext x
  exact Subtype.ext (congrFun (B1Restrict.Gauge.restore_sites hg (asMatrices s.1.2.1)) x)

theorem gauge_injective (g : B1YM.Gauge n) : Function.Injective (gauge g) := by
  have hd : g.dagger.dagger = g := by
    apply Subtype.ext
    funext x
    exact Matrix.conjTranspose_conjTranspose _
  have he : Function.LeftInverse (gauge g.dagger) (gauge g) := by
    intro s
    have hh := gauge_undo g.dagger s
    rwa [hd] at hh
  exact he.injective

theorem sigma_in_frame (hw : ∀ x, normSq (w x) = 1) (s : Phase n) :
    localSigma hw (gauge (hopfGauge hw) s) =
      gauge (hopfGauge hw) (sigma pole_unit s) := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · funext a x
    rw [localSigma_link]
    simp only [gauge_apply,gaugeFields_apply,nonAbelianGaugeTransform,hopfGauge,sigma,localSigma_link]
    exact frame_mirror (hw x) (hw _) _
  · funext x
    apply Subtype.ext
    rw [localSigma_higgs]
    simp only [gauge_apply,gaugeFields_apply,adj,hopfGauge,sigma,localSigma_higgs]
    exact frame_mirror (hw x) (hw x) _
  · funext x
    rw [localSigma_spin]
    simp only [gauge_apply,gaugeFields_apply,hopfGauge,sigma,localSigma_spin]
    exact frame_spin (hw x) _
  · funext a x
    apply Subtype.ext
    rw [localSigma_electric]
    simp only [gauge_apply,gaugeMom_apply,adj,hopfGauge,sigma,localSigma_electric]
    exact frame_mirror (hw x) (hw x) _
  · funext x
    apply Subtype.ext
    rw [localSigma_momentum]
    simp only [gauge_apply,gaugeMom_apply,adj,hopfGauge,sigma,localSigma_momentum]
    exact frame_mirror (hw x) (hw x) _

theorem frame_fixed_iff (hw : ∀ x, normSq (w x) = 1) (s : Phase n) :
    LocalData w (gauge (hopfGauge hw) s) ↔ Fix pole_unit s := by
  rw [← localSigma_fixed_iff hw,sigma_in_frame,(gauge_injective (hopfGauge hw)).eq_iff]
  rfl

theorem frame_vacuum (hw : ∀ x, normSq (w x) = 1) {s : Phase n}
    (h : AtVacuum (fun _ => pole) s) : AtVacuum w (gauge (hopfGauge hw) s) := by
  constructor
  · funext x
    apply Subtype.ext
    simp only [gauge_apply,gaugeFields_apply,h.higgs,adj,hopfGauge]
    change frame (w x) * blochHiggs pole * (frame (w x))ᴴ = blochHiggs (w x)
    rw [pole_matrix,← higgs_in_frame (hw x), Matrix.mul_assoc,
      (frame_su2 (hw x)).2.1, Matrix.mul_one]
  · funext x
    apply Subtype.ext
    simp [gauge_apply,gaugeMom_apply,h.momentum,adj]


end SeedCore.V5.AxisF
