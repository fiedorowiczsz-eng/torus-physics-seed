import SeedCore.V5.FaceFlux.JacBJacobi

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace SeedCore.V5.JacB

open SeedCore.V5.B1YM
open SeedCore.V5.B1YM.Tilt
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.L5_EmbeddedJRMaxwell (derivative_prod_iff)

/-! Niezależny świadek, że reguły sprawdzane przed testem Jacobiego są
jednocześnie osiągalne. Używamy pochodnych wzdłuż krzywych fizycznych.
Na gładkich funkcjach otrzymujemy standardowy blok kanoniczny łączy i
Higgsa, rozszerzony o C i −C*. Blok spinorowy jest tu bierny.
Nie nadajemy pochodnym funkcji niegładkich interpretacji geometrycznej. -/

variable {n : Fin 3 → ℕ}

def gradMom (s : State n) (F : Obs n) : Mom n :=
  momentumDual.symm (fderiv ℝ (fun q => F (setMom s q)) s.phase.2)

theorem gradMom_electric (s : State n) (p : Mom n) : gradMom s (electric p) = p := by
  have he : (fun q => electric p (setMom s q)) = ⇑(metric p) :=
    funext fun q => metric_comm q p
  rw [gradMom, he, (metric p).hasFDerivAt.fderiv]
  exact momentumDual.symm_apply_apply p

theorem gradMom_magnetic (s : State n) (a : Fin 3) (x : Sites n) (T : Color) :
    gradMom s (magnetic a x T) = 0 := by
  change momentumDual.symm (fderiv ℝ (fun _ : Mom n => magnetic a x T s) s.phase.2) = 0
  rw [fderiv_const_apply, map_zero]

theorem gradMom_zero (s : State n) : gradMom s 0 = 0 := by
  change momentumDual.symm (fderiv ℝ (fun _ : Mom n => (0 : ℝ)) s.phase.2) = 0
  rw [fderiv_const_apply, map_zero]

/-- Wybór krzywej służy wyłącznie do obliczenia pochodnej w zerze. -/
def baseCurve (s : State n) (p : Mom n) : ℝ → Phase n :=
  Classical.choose (velocity_curve s.valid (p, 0, 0))

theorem baseCurve_spec (s : State n) (p : Mom n) :
    baseCurve s p 0 = s.phase ∧ (∀ t, Physical (baseCurve s p t)) ∧
      HasDerivAt (baseCurve s p) (velocity s.phase (p, 0, 0)) 0 :=
  Classical.choose_spec (velocity_curve s.valid (p, 0, 0))

variable [∀ a, NeZero (n a)]

def liftCurve (r : Side) (κ : ℝ) (s : State n) (p : Mom n) (t : ℝ) : State n :=
  ⟨((baseCurve s p t).1, s.phase.2), (baseCurve_spec s p).2.1 t,
    s.B + t • (κ • curl r s.valid p.1)⟩

omit [∀ a, NeZero (n a)] in
private theorem state_ext {s u : State n} (hp : s.phase = u.phase) (hb : s.B = u.B) :
    s = u := by
  rcases s with ⟨s, hs, B⟩
  rcases u with ⟨u, hu, D⟩
  change s = u at hp
  change B = D at hb
  subst u
  subst D
  rfl

theorem liftCurve_zero (r : Side) (κ : ℝ) (s : State n) (p : Mom n) :
    liftCurve r κ s p 0 = s := by
  apply state_ext
  · change ((baseCurve s p 0).1, s.phase.2) = s.phase
    rw [(baseCurve_spec s p).1]
  · change s.B + (0 : ℝ) • (κ • curl r s.valid p.1) = s.B
    rw [zero_smul, add_zero]

theorem liftCurve_rate (r : Side) (κ : ℝ) (s : State n) (p : Mom n) :
    HasDerivAt (fun t => (liftCurve r κ s p t).phase) (velocity s.phase (p, 0, 0)) 0 ∧
    HasDerivAt (fun t => (liftCurve r κ s p t).B) (κ • curl r s.valid p.1) 0 :=
  ⟨(((derivative_prod_iff _ _ _).mp (baseCurve_spec s p).2.2).1).prodMk
    (hasDerivAt_const _ s.phase.2), affine_path_rate _ _⟩

def horizontal (r : Side) (κ : ℝ) (s : State n) (p : Mom n) (F : Obs n) : ℝ :=
  deriv (fun t => F (liftCurve r κ s p t)) 0

theorem horizontal_electric (r : Side) (κ : ℝ) (s : State n) (p q : Mom n) :
    horizontal r κ s p (electric q) = 0 := by
  have h := momentum_rate (liftCurve_rate r κ s p).1 q
  rw [generator_omega] at h
  change HasDerivAt (fun t => electric q (liftCurve r κ s p t)) (metric 0 q) 0 at h
  rw [map_zero, _root_.zero_apply] at h
  exact h.deriv

theorem horizontal_magnetic (r : Side) (κ : ℝ) (s : State n) (p : Mom n)
    (a : Fin 3) (x : Sites n) (T : Color) :
    horizontal r κ s p (magnetic a x T) =
      κ * trPair (curl r s.valid p.1 a x).val T.val := by
  have hd := hasDerivAt_pi.mp (hasDerivAt_pi.mp (liftCurve_rate r κ s p).2 a) x
  have he := (colorMetric T).hasFDerivAt.comp_hasDerivAt 0 hd
  unfold horizontal magnetic
  simp only [trPair_comm _ T.val]
  refine he.deriv.trans ?_
  change trPair T.val ((κ • curl r s.valid p.1) a x).val = _
  rw [Pi.smul_apply, Pi.smul_apply, Submodule.coe_smul, trPair_smul]

theorem horizontal_zero (r : Side) (κ : ℝ) (s : State n) (p : Mom n) :
    horizontal r κ s p 0 = 0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv

def candidate (r : Side) (κ : ℝ) : Operation n :=
  fun F G s => horizontal r κ s (gradMom s G) F - horizontal r κ s (gradMom s F) G +
    metric s.phase.2 (frameBracket (gradMom s G) (gradMom s F))

theorem candidate_skew (r : Side) (κ : ℝ) (F G : Obs n) (s : State n) :
    candidate r κ F G s = -candidate r κ G F s := by
  rw [candidate, candidate, frameBracket_skew, map_neg]
  ring

theorem candidate_canonical (r : Side) (κ : ℝ) : Canonical (n := n) (candidate r κ) := by
  intro d x A D s
  rw [candidate, gradMom_electric, gradMom_electric, horizontal_electric, horizontal_electric,
    sub_zero, zero_add, atom_frame, canonical_electric]
  rfl

theorem candidate_mixed_value (r : Side) (κ : ℝ) (a : Fin 3) (x : Sites n)
    (T : Color) (p : Mom n) (s : State n) :
    candidate r κ (magnetic a x T) (electric p) s =
      κ * trPair (curl r s.valid p.1 a x).val T.val := by
  rw [candidate, gradMom_electric, gradMom_magnetic, horizontal_electric, horizontal_magnetic,
    frameBracket_zero, map_zero, sub_zero, add_zero]

theorem candidate_mixed (r : Side) (κ : ℝ) (a : Fin 3) (x : Sites n) (T : Color) :
    MixedOn (candidate r κ) r κ (fun _ => True) a x T :=
  fun A s _ => candidate_mixed_value r κ a x T (electricTest (edge r a) x A) s

theorem candidate_electric_zero (r : Side) (κ : ℝ) (p : Mom n) :
    candidate r κ (electric p) 0 = 0 := by
  funext s
  rw [candidate, gradMom_zero, horizontal_electric, horizontal_zero, frameBracket_skew,
    frameBracket_zero, neg_zero, map_zero, sub_zero, add_zero]
  rfl

/-- Suma Jacobiego na wybranej trójce dla konkretnego kandydata. -/
theorem candidate_jacobiator (r : Side) (κ : ℝ) {a : Fin 3} {x : Sites n}
    (h : after (crossDir r a) x ≠ x) (s : State n) :
    jacobiator (candidate r κ) (magnetic a x transverse) (atom r a x axisX)
      (atom r a x axisZ) s = κ * (orientation r * 4) := by
  apply jacobiator_on h (candidate_canonical r κ)
    (fun _ _ _ _ _ => candidate_skew _ _ _ _ _) _ (candidate_mixed r κ _ _ _) s trivial
  intro p F hF u _
  have hf : F = 0 := funext fun v => hF v trivial
  rw [hf, candidate_electric_zero]
  rfl

end SeedCore.V5.JacB
