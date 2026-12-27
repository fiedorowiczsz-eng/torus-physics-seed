import SeedCore.V5.LiePotential.LieARadial
import SeedCore.V5.LiePotential.LieAFixed

/-!
# Zamknięty układ radialny z chiralną Yukawą

Równania na pięciu polach wyprowadzamy z nieograniczonego ruchu.
Dla danych symetrycznych rozwiązanie powstaje przez rzut pełnej orbity.
Jedyność porównujemy również z pełnymi trajektoriami spoza sektora.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM

variable {n : Fin 3 → ℕ} {u : SeedPair}

theorem paint_component (p : Mom n) (hp : AxialPair u p) :
    paint u (component (seedField u) p.1) = p.1 ∧
    paintSite u (readSite u p.2) = p.2 :=
  ⟨funext fun a => funext fun x => (hp.1 a x).symm,funext fun x => (hp.2 x).symm⟩

theorem radial_recover (s : Space n)
    (hX : AxialPair u s.1.1) (hP : AxialPair u s.2) :
    radialLift u (readRadial u s) = s := by
  have he : component (seedField u) (-s.2.1) = -component (seedField u) s.2.1 := by
    funext a x
    simp [component, trPair, neg_div]
  obtain ⟨h₁,h₂⟩ := paint_component _ hX
  obtain ⟨h₃,h₄⟩ := paint_component _ hP
  simp only [radialLift,readRadial,readAxis,state,electric,he,paint_neg,h₁,h₂,h₃,h₄,neg_neg]

theorem edge_rate_iff (hu : normSq u = 1) {f : ℝ → LinkArray n} {d : LinkArray n} {t : ℝ} :
    HasDerivAt (fun s => paint u (f s)) (paint u d) t ↔ HasDerivAt f d t := by
  have hc : component (seedField u) (paint u d) = d := component_seed hu d
  rw [paint_rate_iff hu, hc, and_iff_left rfl]

variable [∀ a, NeZero (n a)] {c : Couplings} {q : ℝ}

/-- JR w tle φH, równania Maxwella z tym samym prądem i fala skalarna
z lokalną siłą z potencjału czwartego stopnia oraz ze źródłem aksjalnym. -/
def RadialMotion (c : Couplings) (u : SeedPair) (q : ℝ) (z : ℝ → Radial n) : Prop :=
  jrEvolution c.m c.r c.gY (fun t => embed u q (z t).1.2.1)
    (fun t => asMatrices (paintSite u (z t).2.1)) (fun t => (z t).1.1) ∧
  ∀ t, HasDerivAt (fun s => (z s).1.2.1) (-(z t).1.2.2) t ∧
    HasDerivAt (fun s => (z s).2.1) (z t).2.2 t ∧
    HasDerivAt (fun s => (z s).1.2.2)
      (maxwellRate u c.r q (z t).1.1 (z t).1.2.1) t ∧
    HasDerivAt (fun s => (z s).2.2)
      (scalarAcceleration c u (z t).1.1 (z t).2.1) t

namespace Grading

variable (T : Grading n c)

theorem radial_fixed (hu : normSq u = 1) {s : Radial n}
    (hs : T.spinSymmetry u s.1.1 = s.1.1) :
    T.symmetry hu (radialLift u s) = radialLift u s := by
  have hb (A : LinkArray n) (φ : Sites n → ℝ) :
      rotateMom (seed_unitary hu) (paint u A,paintSite u φ) = (paint u A,paintSite u φ) :=
    Prod.ext (funext fun a => funext fun x => halfTurn_fixed hu (A a x))
      (funext fun x => halfTurn_fixed hu (φ x))
  rw [radialLift,state,← paint_neg,symmetry_apply]
  exact Prod.ext (Prod.ext (hb _ _) hs) (hb _ _)

theorem scalar_radial (hu : normSq u = 1) (q : ℝ) (s : Radial n)
    (hs : T.spinSymmetry u s.1.1 = s.1.1) :
    (momentumRate c q (radialConfig u s.1.1 s.1.2.1 s.2.1)).2 =
      paintSite u (scalarAcceleration c u s.1.1 s.2.1) := by
  have hv := vector_equivariant _ (T.preserves_symp hu) (T.preserves_energy hu q)
    (radialLift u s)
  rw [T.radial_fixed hu hs] at hv
  have hp := ((T.fixed_iff hu _).mp hv).2
  rw [← higgs_radial hu c q s.1.1 s.1.2.1 s.2.1]
  exact (paint_component _ hp).2.symm

theorem radial_iff (hu : normSq u = 1) (q : ℝ) (z : ℝ → Radial n)
    (hs : ∀ t, T.spinSymmetry u (z t).1.1 = (z t).1.1) :
    Dynamics c q (fun t => radialLift u (z t)) ↔ RadialMotion c u q z := by
  have he (t : ℝ) : electricRate c q
      ((paint u (z t).1.2.1, paintSite u (z t).2.1),(z t).1.1) =
      paint u (maxwellRate u c.r q (z t).1.1 (z t).1.2.1) :=
    (electric_radial hu c q _ _ _).trans ((electric_axis_iff hu c q _ _).mpr
      (pulled_of_aligned hu (T.aligned hu (hs t) q _).2))
  have hp (t : ℝ) : (momentumRate c q
      ((paint u (z t).1.2.1, paintSite u (z t).2.1),(z t).1.1)).2 =
      paintSite u (scalarAcceleration c u (z t).1.1 (z t).2.1) :=
    T.scalar_radial hu q (z t) (hs t)
  unfold radialLift
  rw [equations_iff]
  simp only [links_paint hu, axis_velocity_iff hu, he, hp, edge_rate_iff hu,
    site_rate_iff hu, RadialMotion]

/-- Żadne założenie o bilansie, wyrównaniu ani wartości φ w czasie.
Dozwolone są także niejednorodne położenia i prędkości początkowe. -/
theorem radial_global (hu : normSq u = 1) (q : ℝ) (s : Radial n)
    (hs : T.spinSymmetry u s.1.1 = s.1.1) :
    ∃ z : ℝ → Radial n, z 0 = s ∧ RadialMotion c u q z ∧
      (∀ t, T.spinSymmetry u (z t).1.1 = (z t).1.1) ∧
      orbit c q (radialLift u s) = (fun t => radialLift u (z t)) ∧
      ∀ y : ℝ → Space n, y 0 = radialLift u s → HamiltonTrajectory c q y →
        y = fun t => radialLift u (z t) := by
  let w := orbit c q (radialLift u s)
  let z := fun t => readRadial u (w t)
  have hw (t : ℝ) := (T.fixed_iff hu (w t)).mp (T.fixed_orbit hu q (T.radial_fixed hu hs) t)
  have he : w = fun t => radialLift u (z t) :=
    funext fun t => (radial_recover _ (hw t).1.1 (hw t).2).symm
  have hψ (t : ℝ) : T.spinSymmetry u (z t).1.1 = (z t).1.1 := (hw t).1.2
  have hd : Dynamics c q w := (orbit_spec c q _).2
  rw [he] at hd
  refine ⟨z,?_,(T.radial_iff hu q z hψ).mp hd,hψ,he,fun y h₀ h =>
    (((hamiltonTrajectory_iff _ _ _).mp h).eq_orbit h₀).trans he⟩
  exact (congrArg (readRadial u) (orbit_zero c q _)).trans (readRadial_lift hu s)

end Grading
end SeedCore.V5.LieA
