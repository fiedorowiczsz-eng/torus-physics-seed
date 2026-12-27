import SeedCore.V5.LiePotential.BchAAxial
import SeedCore.V5.YangMills.B1RestrictGauge

/-!
# Więz Gaussa podukładu osiowego

Czasowo zmienny Higgs jest dopuszczalny w centralizatorze Hᵤ.
Nie zakładamy zaniku prądów lub gęstości w kierunkach poprzecznych.
To prawo jednej składowej, bez twierdzenia o dynamicznym pozostawaniu na osi.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1Restrict.Gauge (ad ad_density)
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {u : SeedPair}

/-- Cechowanie osiowe zachowuje wartość więzu w każdym węźle. -/
theorem gauss_gauge (hu : normSq u = 1) (q : ℝ) (h b : Sites n → ℝ)
    (A E : LinkArray n) (Ψ : DoubletField n) :
    jrGauss u q b ((fun x => isoActSpinor (residual u q h x) (Ψ x)), gaugeLinks h A, E) =
      jrGauss u q b (Ψ,A,E) := by
  funext x
  have he := ad_density (adjoint_unitary (residual_stabilizes hu q h x).1)
    (blochHiggs u) (Ψ x)
  rw [ad, (residual_stabilizes hu q h x).2] at he
  simp only [jrGauss, jrChargeDensity, SeedCore.V5.B1Restrict.colourDensity] at he ⊢
  rw [he]

variable {m r gY q : ℝ} {A E : ℝ → LinkArray n}
variable {Φ : ℝ → Scalar n} {Ψ : ℝ → DoubletField n}

/-- Lokalny bilans ładunku dla dowolnych m,r,gY,q i Higgsa radialnego. -/
theorem charge_rate (hu : normSq u = 1)
    (hΦ : ∀ t x, Commute (blochHiggs u) (Φ t x).val)
    (hψ : jrEvolution m r gY (fun t => project q (axialField u (A t)))
      (fun t x => (Φ t x).val) Ψ) (t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => jrChargeDensity u q (Ψ s x))
      (-divergence (jrChargeCurrent u r q (project q (axialField u (A t))) (Ψ t)) x) t := by
  simp only [project_axis hu] at hψ ⊢
  have hc := jrCurrent_stabilizer_continuity (blochHiggs_hermitian u) m r gY (embed u q (A t))
    (fun i y => adjoint_unitary (embed_stabilizes hu q (A t) i y).1)
    (fun i y => (embed_stabilizes hu q (A t) i y).2)
    (fun y => (Φ t y).val) (fun y => herm _) (fun y => (hΦ t y).eq) (Ψ t) x
  have he (J : LinkArray n) : divergence ((-q) • J) x = (-q) * divergence J x := by
    simp only [divergence, diff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub]
  apply (((hψ t x).observable (blochHiggs_hermitian u)).const_mul (-q)).congr_deriv
  rw [jrCharge_eq_axis hu, he, ← mul_neg]
  exact congrArg ((-q) * ·) (eq_neg_of_add_eq_zero_left hc)

/-- Wystarczają równania JR i równanie elektryczne. Nie korzystamy z
równania dla A ani z ustalonej amplitudy Higgsa. Wybór b = 0 jest dozwolony. -/
theorem gauss_conserved (hu : normSq u = 1)
    (hΦ : ∀ t x, Commute (blochHiggs u) (Φ t x).val)
    (hψ : jrEvolution m r gY (fun t => project q (axialField u (A t)))
      (fun t x => (Φ t x).val) Ψ)
    (hE : ∀ t a x, HasDerivAt (fun s => E s a x)
      (magnetic (A t) a x - jrChargeCurrent u r q (project q (axialField u (A t))) (Ψ t) a x) t)
    (b : Sites n → ℝ) (s t : ℝ) :
    jrGauss u q b (Ψ s,A s,E s) = jrGauss u q b (Ψ t,A t,E t) := by
  funext x
  have hd (τ : ℝ) : HasDerivAt (fun v => jrGauss u q b (Ψ v,A v,E v) x) 0 τ := by
    let J := jrChargeCurrent u r q (project q (axialField u (A τ))) (Ψ τ)
    have hdiv : HasDerivAt (fun v => divergence (E v) x)
        (divergence (magnetic (A τ) - J) x) τ :=
      HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (hE τ a x).sub (hE τ a (before a x))
    have he : divergence (magnetic (A τ) - J) x =
        divergence (magnetic (A τ)) x - divergence J x := by
      unfold divergence diff
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => ?_
      simp only [Pi.sub_apply]
      ring
    rw [he, divergence_magnetic, zero_sub] at hdiv
    exact (hdiv.sub ((charge_rate hu hΦ hψ τ x).sub_const (q * b x))).congr_deriv (sub_self _)
  exact is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt) (fun τ => (hd τ).deriv) s t

end SeedCore.V5.BchA
