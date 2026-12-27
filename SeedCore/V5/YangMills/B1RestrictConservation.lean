import SeedCore.V5.YangMills.B1RestrictLift

/-!
# Energia całkowita na osi dla dowolnej zwartej części magnetycznej

W teście siły wybieramy rzeczywistą drogę łączy przesuniętą w czasie.
Nie potrzebujemy dodatkowego założenia o gładkości funkcjonału W ani
przedłużenia jego różniczki poza grupę. Rachunek obejmuje trajektorie
z dowolnym gY, także przy obu obsadzonych liniach.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


variable {n : Fin 3 → ℕ} {u : SeedPair}

theorem shifted_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {d : X} {t : ℝ} :
    HasDerivAt (fun s => f (t + s)) d 0 ↔ HasDerivAt f d t := by
  constructor
  · intro h
    have hh : HasDerivAt (fun s => f (t + s)) d (t - t) := by rwa [sub_self]
    have he (s : ℝ) : t + (s - t) = s := by ring
    simpa only [Function.comp_def, he, one_smul] using!
      hh.scomp (h := fun y => y - t) t ((hasDerivAt_id' t).sub_const t)
  · intro h
    have hh : HasDerivAt f d (t + 0) := by rwa [add_zero]
    simpa only [Function.comp_def, one_smul] using!
      hh.scomp 0 ((hasDerivAt_id' (0 : ℝ)).const_add t)

theorem axisField_axisLinks (hu : normSq u = 1) (E : LinkArray n) :
    axisField u (axisLinks u E) = E := by
  funext a x
  rw [axisField, axisLinks, axis, axisSite, colourPair_smul_left,
    show colourPair (blochHiggs u) (blochHiggs u) = 1 from axis_self hu, mul_one]

theorem linkPair_time (K : LinkArray n) {E : ℝ → LinkArray n} {V : LinkArray n} {t : ℝ}
    (hv : HasDerivAt E V t) :
    HasDerivAt (fun s => linkPair K (E s)) (linkPair K V) t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun a _ => HasDerivAt.fun_sum (u := Finset.univ)
    fun x _ => (linkDeriv_vector.mpr hv a x).const_mul (K a x)

theorem kinetic_time (hu : normSq u = 1) {E : ℝ → LinkArray n} {V : LinkArray n} {t : ℝ}
    (hv : HasDerivAt E V t) :
    HasDerivAt (fun s => kinetic (axisLinks u (E s)) 0) (linkPair (E t) V) t := by
  simp only [kinetic_axis hu, linkPair]
  have h := linkDeriv_vector.mpr hv
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      (h a x).fun_mul (h a x)).div_const 2).congr_deriv ?_
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  ring

variable [∀ a, NeZero (n a)] {lam v m r gY q : ℝ} {W : GaugeAction n}
variable {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}

theorem canonical_E_rate (hu : normSq u = 1)
    (h : onAxis W u lam v m r gY q Ψ A E) (t : ℝ) :
    ∃ V, HasDerivAt E V t := by
  refine ⟨fun a x => deriv (fun s => E s a x) t, linkDeriv_vector.mp ?_⟩
  intro a x
  have hk := edgeTest_alg a x (axis_alg u)
  obtain ⟨γ,hγ⟩ := leftPath_exists (h.group t) hk
  obtain ⟨d,_,hd⟩ := h.force t _ hk γ hγ
  simp only [edgePair_axis, edgeTest_pair, axis_self hu, one_mul] at hd
  exact hd.differentiableAt.hasDerivAt

theorem time_test (h : onAxis W u lam v m r gY q Ψ A E) (t : ℝ) :
    LeftPath (embed u q (A t)) (axisLinks u ((-q) • E t))
      (fun s => embed u q (A (t + s))) := by
  refine ⟨by simp only [add_zero],fun s => h.group (t + s),?_⟩
  intro a x i j
  have he : Complex.I • (axisLinks u ((-q) • E t) a x * embed u q (A t) a x) =
      ((((-q : ℝ) : ℂ) * Complex.I) • (axisLinks u (E t) a x * embed u q (A t) a x)) := by
    rw [axisLinks, axisLinks, axisSite, axisSite, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul,
      ← mul_assoc, mul_comm Complex.I]
  rw [he]
  exact (shifted_derivative (f := fun s => embed u q (A s) a x i j)).mpr
    (h.linkVelocity t a x i j)

theorem links_time_rate (hu : normSq u = 1) (hq : q ≠ 0)
    (h : onAxis W u lam v m r gY q Ψ A E) {t : ℝ} {V : LinkArray n}
    (hv : HasDerivAt E V t) :
    HasDerivAt (fun s => fullEnergyWith W lam v m r gY (embed u q (A s))
      (axisLinks u (E t)) (constantHiggs u) 0 (Ψ t)) (-linkPair (E t) V) t := by
  let K := axisLinks u ((-q) • E t)
  have hk : AlgLinks K := fun a x => axisSite_alg u (((-q) • E t) a) x
  obtain ⟨d,hd,he⟩ := h.force t K hk _ (time_test h t)
  have hh : q * d = linkPair ((-q) • E t) V := by
    simp only [K, edgePair_axis, axisField_axisLinks hu] at he
    exact he.unique (linkPair_time _ hv)
  have he' : d = -linkPair (E t) V := by
    apply mul_left_cancel₀ hq
    rw [hh]
    simp only [linkPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc,
      neg_mul, mul_neg, Finset.sum_neg_distrib]
  apply shifted_derivative.mp
  exact hd.congr_deriv he'

/-- Wkład czasowej zmiany Ψ do pracy na chwilowej konfiguracji łączy
znika przy pełnej dynamice JR. -/
theorem matter_time_remainder (hu : normSq u = 1)
    (hd : jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u) Ψ)
    (t : ℝ) {V : LinkArray n} (ha : ∀ a x, HasDerivAt (fun s => A s a x) (-V a x) t) :
    HasDerivAt (fun s => jrEnergy m r gY (embed u q (A s)) (constantHiggs u) (Ψ s) -
      jrEnergy m r gY (embed u q (A s)) (constantHiggs u) (Ψ t)) 0 t := by
  have hc := isoDeriv_vector.mpr (hasDerivAt_const t (Ψ t))
  have hl := jrEnergy_links_rate hu m r gY q (constantHiggs u)
    (A := A) (dA := -V) hc ha
  have hf := hl.add_const (jrEnergy m r gY (embed u q (A t)) (constantHiggs u) (Ψ t))
  simp only [sub_add_cancel, Pi.neg_apply, neg_neg] at hf
  exact ((jrEnergy_work hu (E := V) hd t ha).fun_sub hf).congr_deriv (sub_self _)

def axisEnergy (W : GaugeAction n) (u : SeedPair) (lam v m r gY q : ℝ)
    (P : DoubletField n) (B Z : LinkArray n) : ℝ :=
  fullEnergyWith W lam v m r gY (embed u q B) (axisLinks u Z) (constantHiggs u) 0 P

theorem axis_energy_rate (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    (h : onAxis W u lam v m r gY q Ψ A E) (t : ℝ) :
    HasDerivAt (fun s => axisEnergy W u lam v m r gY q (Ψ s) (A s) (E s)) 0 t := by
  obtain ⟨V,hv⟩ := canonical_E_rate hu h t
  have ha := velocity_of_motion hu hq hc (canonical_E_continuous hu h) h.linkVelocity
  have hf := links_time_rate hu hq h hv
  have hk := kinetic_time hu hv
  have hm := matter_time_remainder hu (canonical_spin h) t (V := E t) (ha t)
  have he := ((hf.fun_add hk).fun_add hm).sub_const (kinetic (axisLinks u (E t)) 0)
  have hh : (fun s => axisEnergy W u lam v m r gY q (Ψ s) (A s) (E s)) = fun s =>
      fullEnergyWith W lam v m r gY (embed u q (A s)) (axisLinks u (E t)) (constantHiggs u) 0 (Ψ t) +
      kinetic (axisLinks u (E s)) 0 +
      (jrEnergy m r gY (embed u q (A s)) (constantHiggs u) (Ψ s) -
        jrEnergy m r gY (embed u q (A s)) (constantHiggs u) (Ψ t)) -
      kinetic (axisLinks u (E t)) 0 := by
    funext s
    unfold axisEnergy fullEnergyWith higgsMatter
    ring
  rw [hh]
  exact he.congr_deriv (by ring)

theorem axis_energy_constant (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    (h : onAxis W u lam v m r gY q Ψ A E) (s t : ℝ) :
    axisEnergy W u lam v m r gY q (Ψ s) (A s) (E s) =
      axisEnergy W u lam v m r gY q (Ψ t) (A t) (E t) :=
  is_const_of_deriv_eq_zero (fun y => (axis_energy_rate hu hq hc h y).differentiableAt)
    (fun y => (axis_energy_rate hu hq hc h y).deriv) s t

theorem axis_norm_constant (h : onAxis W u lam v m r gY q Ψ A E) (s t : ℝ) :
    (∑ x, jrDensity (Ψ s x)) = ∑ x, jrDensity (Ψ t x) :=
  jr_norm_conserved m r gY _ _ (fun _ _ => blochHiggs_hermitian u) Ψ (canonical_spin h) s t

theorem axis_energy_identity (hu : normSq u = 1) (W : GaugeAction n) (lam v m r gY q : ℝ)
    (P : DoubletField n) (B Z : LinkArray n) :
    axisEnergy W u lam v m r gY q P B Z =
      jrCoupledEnergy u m r gY q (P,B,Z) + higgsPotential (n := n) lam v (constantHiggs u) ↔
      W (embed u q B) = emEnergy B 0 := by
  have he : emEnergy B Z = linkPair Z Z / 2 + emEnergy B 0 := by
    rw [emEnergy_faces, emEnergy_faces, linkPair_zero_left]
    ring
  rw [axisEnergy, fullEnergyWith, kinetic_axis hu, higgsMatter, higgsSpatial_zero hu]
  simp only [jrCoupledEnergy, he]
  rw [show (fun _ : Sites n => blochHiggs u) = constantHiggs u from rfl]
  constructor <;> intro h <;> linarith

end SeedCore.V5.B1Restrict
