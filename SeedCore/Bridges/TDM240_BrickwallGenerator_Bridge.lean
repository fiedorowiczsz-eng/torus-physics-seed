import SeedCore.Spine
import SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge
import SeedCore.Bridges.TDM240_ContinuumDiracWalk_Bridge

/-!
# P3. Generator sześciu warstw z kierunkowymi sprzężeniami Clifforda

Wersja ta dodaje do mieszacza P6 dwa sektory chiralne, macierze osi i człon masowy.
Kolejność półkroków to X₀ X₁ Y₀ Y₁ Z₀ Z₁. Stałe pole z fazami ±(π/2+a·p)
reprezentuje mod Blocha z narzuconym skręceniem na brzegu. Różniczkujemy po czasie
w zerze, a następnie przechodzimy z a do zera przy ustalonym p. Nie utożsamiamy
tego modelu ze skalarnym cyklem P6 ani z pełną ewolucją M12.
-/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
noncomputable section
namespace SeedCore.Bridges.TDM240_BrickwallGenerator_Bridge

open SeedCore L2_Memory240
open SeedCore.Bridges.TDM240_CoupledEcho_VacuumBridge
open SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge
open SeedCore.Bridges.TDM240_ContinuumDiracWalk_Bridge
open Filter Topology

abbrev SpinField := Box240 → SeedBispinor

def diracMap (p q r m : ℝ) : SeedBispinor →ₗ[ℂ] SeedBispinor where
  toFun := seedWeylDiracOp p q r m
  map_add' u v := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp only [seedWeylDiracOp, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c u := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp only [seedWeylDiracOp, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul] <;> ring

def alphaX := diracMap 1 0 0 0
def alphaY := diracMap 0 1 0 0
def alphaZ := diracMap 0 0 1 0
def betaM := diracMap 0 0 0 1

/-- Two copies of the original beam mixer. -/
def mix4 (κ θ : ℝ) (u v : SeedBispinor) : SeedBispinor :=
  (gaugePairMix κ θ u.1 v.1, gaugePairMix κ θ u.2 v.2)

theorem mix4_formula (κ θ : ℝ) (u v : SeedBispinor) :
    mix4 κ θ u v = (Real.cos κ : ℂ) • u +
      (Complex.I * (Real.sin κ : ℂ) * L0_Seed.rot θ) • v := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp [mix4, gaugePairMix, mul_assoc]

theorem mix4_unitary (κ θ : ℝ) (u v : SeedBispinor) :
    bispinorNormSq (mix4 κ θ u v) + bispinorNormSq (mix4 κ (-θ) v u) =
    bispinorNormSq u + bispinorNormSq v := by
  simp only [mix4, bispinorNormSq]
  linarith [gaugePairMix_sum_normSq κ θ u.1 v.1, gaugePairMix_sum_normSq κ θ u.2 v.2]

def spinLayer (A : SeedBispinor →ₗ[ℂ] SeedBispinor) (P : Box240 → Box240)
    (θ : Box240 → ℝ) (κ : ℝ) (f : SpinField) (x : Box240) : SeedBispinor :=
  mix4 κ (θ x) (f x) (A (f (P x)))

/-- Both output sites of a bond have the original total norm. -/
theorem clifford_mixer_unitary (A : SeedBispinor →ₗ[ℂ] SeedBispinor)
    (hi : Function.Involutive A) (hn : ∀ u, bispinorNormSq (A u) = bispinorNormSq u)
    (κ θ : ℝ) (u v : SeedBispinor) :
    bispinorNormSq (mix4 κ θ u (A v)) + bispinorNormSq (mix4 κ (-θ) v (A u)) =
    bispinorNormSq u + bispinorNormSq v := by
  have he : A (mix4 κ (-θ) v (A u)) = mix4 κ (-θ) (A v) u := by
    rw [mix4_formula, map_add, map_smul, map_smul, hi u, mix4_formula]
  rw [← hn (mix4 κ (-θ) v (A u)), he, mix4_unitary, hn]

theorem layer_unitary (A : SeedBispinor →ₗ[ℂ] SeedBispinor)
    (hi : Function.Involutive A) (hn : ∀ u, bispinorNormSq (A u) = bispinorNormSq u)
    (P : Box240 ≃ Box240) (hp : Function.Involutive P)
    (θ : Box240 → ℝ) (ht : ∀ x, θ (P x) = -θ x) (κ : ℝ) (f : SpinField) :
    (∑ x, bispinorNormSq (spinLayer A P θ κ f x)) = ∑ x, bispinorNormSq (f x) := by
  let l := fun x => bispinorNormSq (spinLayer A P θ κ f x)
  let r := fun x => bispinorNormSq (f x)
  have he : (∑ x, (l x + l (P x))) = ∑ x, (r x + r (P x)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [l, r, spinLayer, hp x, ht x]
    exact clifford_mixer_unitary A hi hn κ (θ x) (f x) (f (P x))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp P l, Equiv.sum_comp P r] at he
  change (∑ x, l x) = ∑ x, r x
  linarith

def Jet (F : ℝ → SpinField) (u : SeedBispinor) (D : SpinField) : Prop :=
  ∀ x, F 0 x = u ∧ HasDerivAt (fun t => F t x) (D x) 0

def coeff (b θ : ℝ) : ℂ := Complex.I * (b : ℂ) * L0_Seed.rot θ

theorem layer_derivative (A : SeedBispinor →ₗ[ℂ] SeedBispinor) (P : Box240 → Box240)
    (θ : Box240 → ℝ) (b : ℝ) {F : ℝ → SpinField} {u : SeedBispinor} {D : SpinField}
    (h : Jet F u D) :
    Jet (fun t => spinLayer A P θ (t * b) (F t)) u
      (fun x => D x + coeff b (θ x) • A u) := by
  intro x
  constructor
  · simp [spinLayer, mix4_formula, (h x).1]
  · have hb : HasDerivAt (fun t : ℝ => t * b) b 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const b
    have hc : HasDerivAt (fun t : ℝ => (Real.cos (t * b) : ℂ)) 0 0 := by
      simpa using hb.cos.ofReal_comp
    have hs : HasDerivAt (fun t : ℝ => Complex.I * (Real.sin (t * b) : ℂ) * L0_Seed.rot (θ x))
        (coeff b (θ x)) 0 := by
      simpa [coeff] using (hb.sin.ofReal_comp.const_mul Complex.I).mul_const (L0_Seed.rot (θ x))
    let L := A.toContinuousLinearMap.restrictScalars ℝ
    have ha : HasDerivAt (fun t => A (F t (P x))) (A (D (P x))) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 (h (P x)).2
    have hc' := (hc.fun_smul (h x).2).fun_add (hs.fun_smul ha)
    simp only [spinLayer, mix4_formula]
    simpa [(h (P x)).1] using hc'

def axisAngle (odd : Box240 → Bool) (a p : ℝ) (x : Box240) : ℝ :=
  if odd x then -(a * p + Real.pi / 2) else a * p + Real.pi / 2

def sineMomentum (a p : ℝ) : ℝ := Real.sin (a * p) / a

theorem pair_coeff (odd : Box240 → Bool) (a p : ℝ) (x : Box240) :
    coeff (1 / (2 * a)) (axisAngle odd a p x) +
      coeff (1 / (2 * a)) (-axisAngle odd a p x) = -Complex.I * (sineMomentum a p : ℂ) := by
  unfold coeff L0_Seed.rot sineMomentum
  rw [Real.cos_neg, Real.sin_neg]
  have hc : Real.cos (axisAngle odd a p x) = -Real.sin (a * p) := by
    unfold axisAngle
    split <;> simp only [Real.cos_neg, Real.cos_add_pi_div_two]
  rw [hc]
  push_cast
  ring

def axisPair (A : SeedBispinor →ₗ[ℂ] SeedBispinor) (P Q : Box240 → Box240)
    (odd : Box240 → Bool) (a p t : ℝ) (f : SpinField) : SpinField :=
  spinLayer A Q (fun x => -axisAngle odd a p x) (t * (1 / (2 * a)))
    (spinLayer A P (axisAngle odd a p) (t * (1 / (2 * a))) f)

theorem axis_derivative (A : SeedBispinor →ₗ[ℂ] SeedBispinor) (P Q : Box240 → Box240)
    (odd : Box240 → Bool) (a p : ℝ) {F : ℝ → SpinField} {u : SeedBispinor} {D : SpinField}
    (h : Jet F u D) :
    Jet (fun t => axisPair A P Q odd a p t (F t)) u
      (fun x => D x + (-Complex.I * (sineMomentum a p : ℂ)) • A u) := by
  have h₁ := layer_derivative A P (axisAngle odd a p) (1/(2*a)) h
  have h₂ := layer_derivative A Q (fun x => -axisAngle odd a p x) (1/(2*a)) h₁
  simpa only [axisPair, add_assoc, ← add_smul, pair_coeff] using h₂


def oddX (x : Box240) := decide (x.1.val % 2 = 1)
def oddY (x : Box240) := decide (x.2.1.val % 2 = 1)
def oddZ (x : Box240) := decide (x.2.2.val % 2 = 1)

/-- Six oriented layers plus the local mass mixing. -/
def diracWalk (a px py pz m t : ℝ) (f : SpinField) : SpinField :=
  let X := axisPair alphaX partnerX partnerOddX oddX a px t f
  let Y := axisPair alphaY partnerY partnerOddY oddY a py t X
  let Z := axisPair alphaZ partnerZ partnerOddZ oddZ a pz t Y
  spinLayer betaM id (fun _ => 0) (t * (-m)) Z

theorem dirac_linear_combination (px py pz m : ℝ) (u : SeedBispinor) :
    seedWeylDiracOp px py pz m u =
      (px : ℂ) • alphaX u + (py : ℂ) • alphaY u +
      (pz : ℂ) • alphaZ u + (m : ℂ) • betaM u := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp [alphaX, alphaY, alphaZ, betaM, diracMap, seedWeylDiracOp] <;> ring

def generator (a px py pz m : ℝ) (u : SeedBispinor) :=
  seedWeylDiracOp (sineMomentum a px) (sineMomentum a py) (sineMomentum a pz) m u

/-- Derivative of the actual composition, first at a fixed lattice spacing. -/
theorem diracWalk_derivative (a px py pz m : ℝ) (u : SeedBispinor) (x : Box240) :
    HasDerivAt (fun t => diracWalk a px py pz m t (fun _ => u) x)
      ((-Complex.I) • generator a px py pz m u) 0 := by
  have h₀ : Jet (fun _ _ => u) u (fun _ => 0) := fun _ => ⟨rfl, hasDerivAt_const _ _⟩
  have hx := axis_derivative alphaX partnerX partnerOddX oddX a px h₀
  have hy := axis_derivative alphaY partnerY partnerOddY oddY a py hx
  have hz := axis_derivative alphaZ partnerZ partnerOddZ oddZ a pz hy
  have hm := layer_derivative betaM id (fun _ => 0) (-m) hz
  have hb : coeff (-m) 0 = -Complex.I * (m : ℂ) := by simp [coeff, L0_Seed.rot]
  simpa only [diracWalk, generator, dirac_linear_combination, smul_add, smul_smul, hb,
    zero_add] using (hm x).2

theorem sineMomentum_limit (p : ℝ) :
    Tendsto (fun a => sineMomentum a p) (𝓝[≠] (0 : ℝ)) (𝓝 p) := by
  have h := (hasDerivAt_id' (0 : ℝ)).mul_const p
  simpa [sineMomentum, smul_eq_mul, div_eq_mul_inv, mul_comm] using h.sin.tendsto_slope_zero

theorem generator_limit (px py pz m : ℝ) (u : SeedBispinor) :
    Tendsto (fun a => generator a px py pz m u) (𝓝[≠] (0 : ℝ))
      (𝓝 (seedWeylDiracOp px py pz m u)) := by
  simp only [generator, dirac_linear_combination]
  have axis (p : ℝ) (b : SeedBispinor) :
      Tendsto (fun a => (sineMomentum a p : ℂ) • b) (𝓝[≠] (0 : ℝ)) (𝓝 ((p : ℂ) • b)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (sineMomentum_limit p)).smul tendsto_const_nhds
  exact (((axis px (alphaX u)).add (axis py (alphaY u))).add (axis pz (alphaZ u))).add tendsto_const_nhds

/-- Long-wavelength limit of the time derivative of the walk (not convergence of all propagators). -/
theorem walk_generator_limit (px py pz m : ℝ) (u : SeedBispinor) (x : Box240) :
    Tendsto (fun a => deriv (fun t => diracWalk a px py pz m t (fun _ => u) x) 0)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((-Complex.I) • seedWeylDiracOp px py pz m u)) := by
  simp only [(diracWalk_derivative _ px py pz m u x).deriv]
  exact (generator_limit px py pz m u).const_smul _

theorem generator_dispersion (a px py pz m : ℝ) (u : SeedBispinor) :
    bispinorNormSq (generator a px py pz m u) =
      (sineMomentum a px ^ 2 + sineMomentum a py ^ 2 + sineMomentum a pz ^ 2 + m ^ 2) *
      bispinorNormSq u :=
  seedWeylDiracOp_norm_dispersion _ _ _ _ _

theorem dispersion_limit (px py pz m : ℝ) (u : SeedBispinor) :
    Tendsto (fun a => bispinorNormSq (generator a px py pz m u))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((px ^ 2 + py ^ 2 + pz ^ 2 + m ^ 2) * bispinorNormSq u)) := by
  simp only [generator_dispersion]
  exact (((((sineMomentum_limit px).pow 2).add ((sineMomentum_limit py).pow 2)).add
    ((sineMomentum_limit pz).pow 2)).add tendsto_const_nhds).mul tendsto_const_nhds

/-- At the zone boundary the uncorrected symbol has an additional zero. -/
theorem zone_boundary_zero {a : ℝ} (ha : a ≠ 0) : sineMomentum a (Real.pi / a) = 0 := by
  rw [sineMomentum, mul_div_cancel₀ _ ha, Real.sin_pi, zero_div]


theorem square_map (p q r m : ℝ) (u : SeedBispinor) :
    diracMap p q r m (diracMap p q r m u) =
    ((p ^ 2 + q ^ 2 + r ^ 2 + m ^ 2 : ℝ) : ℂ) • u := by
  rcases u with ⟨⟨l1, l2⟩, ⟨r1, r2⟩⟩
  change seedWeylDiracOp p q r m (seedWeylDiracOp p q r m ((l1,l2),(r1,r2))) = _
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [seedWeylDiracOp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_pow]
  · linear_combination -(q:ℂ)^2 * l1 * Complex.I_sq
  · linear_combination -(q:ℂ)^2 * l2 * Complex.I_sq
  · linear_combination -(q:ℂ)^2 * r1 * Complex.I_sq
  · linear_combination -(q:ℂ)^2 * r2 * Complex.I_sq

def IsCoin (A : SeedBispinor →ₗ[ℂ] SeedBispinor) : Prop :=
  Function.Involutive A ∧ ∀ u, bispinorNormSq (A u) = bispinorNormSq u

theorem unit_coin (p q r m : ℝ) (h : p ^ 2 + q ^ 2 + r ^ 2 + m ^ 2 = 1) :
    IsCoin (diracMap p q r m) := by
  constructor
  · intro u
    rw [square_map, h, Complex.ofReal_one, one_smul]
  · intro u
    change bispinorNormSq (seedWeylDiracOp p q r m u) = _
    rw [seedWeylDiracOp_norm_dispersion, h, one_mul]

theorem axis_unitary (A : SeedBispinor →ₗ[ℂ] SeedBispinor) (h : IsCoin A)
    (P Q : Box240 ≃ Box240) (hp : Function.Involutive P) (hq : Function.Involutive Q)
    (odd : Box240 → Bool) (ep : ∀ x, odd (P x) = !odd x) (eq : ∀ x, odd (Q x) = !odd x)
    (a p t : ℝ) (f : SpinField) :
    (∑ x, bispinorNormSq (axisPair A P Q odd a p t f x)) = ∑ x, bispinorNormSq (f x) := by
  have he : ∀ x, axisAngle odd a p (P x) = -axisAngle odd a p x := by
    intro x
    simp only [axisAngle, ep x]
    cases odd x <;> simp
  have ho : ∀ x, -axisAngle odd a p (Q x) = -(-axisAngle odd a p x) := by
    intro x
    simp only [axisAngle, eq x]
    cases odd x <;> simp
  unfold axisPair
  rw [layer_unitary A h.1 h.2 Q hq _ ho, layer_unitary A h.1 h.2 P hp _ he]

theorem diracWalk_unitary (a px py pz m t : ℝ) (f : SpinField) :
    (∑ x, bispinorNormSq (diracWalk a px py pz m t f x)) = ∑ x, bispinorNormSq (f x) := by
  have hx : IsCoin alphaX := unit_coin 1 0 0 0 (by norm_num)
  have hy : IsCoin alphaY := unit_coin 0 1 0 0 (by norm_num)
  have hz : IsCoin alphaZ := unit_coin 0 0 1 0 (by norm_num)
  have hm : IsCoin betaM := unit_coin 0 0 0 1 (by norm_num)
  have ex : ∀ x, oddX (partnerXEquiv x) = !oddX x := by
    have hh : ∀ t : Fin 6, decide ((flipEvenPair6 t).val % 2 = 1) = !(decide (t.val % 2 = 1)) := by
      decide +kernel
    intro ⟨i,j,k⟩
    exact hh i
  have ox : ∀ x, oddX (partnerOddXEquiv x) = !oddX x := by
    have hh : ∀ t : Fin 6, decide ((flipOddPair6 t).val % 2 = 1) = !(decide (t.val % 2 = 1)) := by
      decide +kernel
    intro ⟨i,j,k⟩
    exact hh i
  have ey : ∀ x, oddY (partnerYEquiv x) = !oddY x := by
    have hh : ∀ t : Fin 4, decide ((flipEvenPair4 t).val % 2 = 1) = !(decide (t.val % 2 = 1)) := by
      decide +kernel
    intro ⟨i,j,k⟩
    exact hh j
  have oy : ∀ x, oddY (partnerOddYEquiv x) = !oddY x := by
    have hh : ∀ t : Fin 4, decide ((flipOddPair4 t).val % 2 = 1) = !(decide (t.val % 2 = 1)) := by
      decide +kernel
    intro ⟨i,j,k⟩
    exact hh j
  have ez : ∀ x, oddZ (partnerZEquiv x) = !oddZ x := by
    have hh : ∀ t : Fin 10, decide ((flipEvenPair10 t).val % 2 = 1) = !(decide (t.val % 2 = 1)) := by
      decide +kernel
    intro ⟨i,j,k⟩
    exact hh k
  have oz : ∀ x, oddZ (partnerOddZEquiv x) = !oddZ x := by
    have hh : ∀ t : Fin 10, decide ((flipOddPair10 t).val % 2 = 1) = !(decide (t.val % 2 = 1)) := by
      decide +kernel
    intro ⟨i,j,k⟩
    exact hh k
  let X := axisPair alphaX partnerXEquiv partnerOddXEquiv oddX a px t f
  let Y := axisPair alphaY partnerYEquiv partnerOddYEquiv oddY a py t X
  let Z := axisPair alphaZ partnerZEquiv partnerOddZEquiv oddZ a pz t Y
  exact (layer_unitary betaM hm.1 hm.2 (Equiv.refl Box240) (fun _ => rfl) (fun _ => 0)
    (fun _ => (neg_zero : -(0:ℝ) = 0).symm) (t * (-m)) Z).trans
    ((axis_unitary alphaZ hz _ _ partnerZ_involutive partnerOddZ_involutive oddZ ez oz a pz t Y).trans
    ((axis_unitary alphaY hy _ _ partnerY_involutive partnerOddY_involutive oddY ey oy a py t X).trans
    (axis_unitary alphaX hx _ _ partnerX_involutive partnerOddX_involutive oddX ex ox a px t f)))

/-- Wilson mass on the three-axis symbol. We do not assume that it is already built into P6. -/
def wilsonMass (a r px py pz : ℝ) : ℝ :=
  (r / a) * ((1 - Real.cos (a * px)) + (1 - Real.cos (a * py)) + (1 - Real.cos (a * pz)))

theorem wilson_zero_iff {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (px py pz : ℝ) :
    wilsonMass a r px py pz = 0 ↔
      Real.cos (a * px) = 1 ∧ Real.cos (a * py) = 1 ∧ Real.cos (a * pz) = 1 := by
  rw [wilsonMass, mul_eq_zero, or_iff_right (div_pos hr ha).ne']
  have hx := Real.cos_le_one (a * px)
  have hy := Real.cos_le_one (a * py)
  have hz := Real.cos_le_one (a * pz)
  constructor
  · intro h
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨x, y, z⟩
    rw [x,y,z]
    ring

/-- At fixed momentum the Wilson correction disappears with the spacing. -/
theorem wilson_limit (r px py pz : ℝ) :
    Tendsto (fun a => wilsonMass a r px py pz) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have axis (p : ℝ) : Tendsto (fun a => (1 - Real.cos (a * p)) / a)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := (hasDerivAt_id' (0 : ℝ)).mul_const p
    have he := h.cos.tendsto_slope_zero.neg
    simp only [smul_eq_mul, zero_add, zero_mul, Real.cos_zero, Real.sin_zero, neg_zero] at he
    convert he using 2
    ring
  have h := (((axis px).add (axis py)).add (axis pz)).const_mul r
  simpa only [wilsonMass, add_zero, mul_zero, ← add_div, div_mul_eq_mul_div, mul_div_assoc] using h

/-- The extra mass term also works in the derivative of the six layers. -/
theorem wilson_walk_generator_limit (r px py pz m : ℝ) (u : SeedBispinor) (x : Box240) :
    Tendsto (fun a => deriv (fun t =>
      diracWalk a px py pz (m + wilsonMass a r px py pz) t (fun _ => u) x) 0)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((-Complex.I) • seedWeylDiracOp px py pz m u)) := by
  have hm : Tendsto (fun a => m + wilsonMass a r px py pz) (𝓝[≠] (0 : ℝ)) (𝓝 m) := by
    simpa only [add_zero] using (wilson_limit r px py pz).const_add m
  have vec {g : ℝ → ℝ} {d : ℝ} (h : Tendsto g (𝓝[≠] 0) (𝓝 d)) (b : SeedBispinor) :
      Tendsto (fun a => (g a : ℂ) • b) (𝓝[≠] (0 : ℝ)) (𝓝 ((d : ℂ) • b)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp h).smul tendsto_const_nhds
  simp only [(diracWalk_derivative _ px py pz _ u x).deriv, generator, dirac_linear_combination]
  exact ((((vec (sineMomentum_limit px) (alphaX u)).add (vec (sineMomentum_limit py) (alphaY u))).add
    (vec (sineMomentum_limit pz) (alphaZ u))).add (vec hm (betaM u))).const_smul _

/-- Exactly one zero of the massless corrected dispersion on the first Brillouin zone. -/
theorem wilson_unique_zero {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (px py pz : ℝ)
    (hx : |a * px| ≤ Real.pi) (hy : |a * py| ≤ Real.pi) (hz : |a * pz| ≤ Real.pi) :
    sineMomentum a px ^ 2 + sineMomentum a py ^ 2 + sineMomentum a pz ^ 2 +
      wilsonMass a r px py pz ^ 2 = 0 ↔ px = 0 ∧ py = 0 ∧ pz = 0 := by
  have axis (p : ℝ) (hb : |a * p| ≤ Real.pi) (hc : Real.cos (a * p) = 1) : p = 0 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hb
    have hp := Real.pi_pos
    have he := (Real.cos_eq_one_iff_of_lt_of_lt (x := a * p) (by linarith) (by linarith)).mp hc
    exact (mul_eq_zero.mp he).resolve_left ha.ne'
  constructor
  · intro h
    have hw : wilsonMass a r px py pz = 0 := by
      nlinarith [sq_nonneg (sineMomentum a px), sq_nonneg (sineMomentum a py),
        sq_nonneg (sineMomentum a pz)]
    obtain ⟨x, y, z⟩ := (wilson_zero_iff ha hr px py pz).mp hw
    exact ⟨axis px hx x, axis py hy y, axis pz hz z⟩
  · rintro ⟨rfl,rfl,rfl⟩
    simp [sineMomentum, wilsonMass]

end SeedCore.Bridges.TDM240_BrickwallGenerator_Bridge
