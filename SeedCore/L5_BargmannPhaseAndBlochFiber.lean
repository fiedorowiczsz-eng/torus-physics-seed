import SeedCore.L5_THooftProjectorAndResidualU1

/-!
# SeedCore.L5_BargmannPhaseAndBlochFiber — Jednoznaczność włókna Hopfa z `blochHiggs` i faza plakietkowa niezmiennika Bargmanna

Fala 16, Moduł 1 — zamyka wprost punkty §5.5(a) i §5.5(b) z `53_RAPORT_FALA15_U1_JR3D_MC4D.txt`:

1. **Jednoznaczność spinora na włóknie Hopfa z samego pola Higgsa `blochHiggs` (§5.5b):**
   - `blochHiggs_eq_imp_normSq_eq`: `blochHiggs u = blochHiggs v → normSq u = normSq v`.
   - **`blochHiggs_eq_iff_hopf_phase`**: dla DOWOLNYCH `u v : SeedPair` (w tym `u = 0`):
     `blochHiggs u = blochHiggs v ↔ ∃ χ : ℝ, v = rot χ • u`.
   - **`tHooftMonopoleCharge_determined_by_blochHiggs`**: jeśli `∀ y, blochHiggs (u y) = blochHiggs (v y)`
     oraz `∀ a y, tHooftInner U u a y ≠ 0`, to ładunki monopola ’t Hoofta obu pól są ŚCIŚLE RÓWNE
     (pełny formalny dowód, że ładunek ’t Hoofta zależy wyłącznie od pola Higgsa `blochHiggs`).
2. **Faza plakietkowa ’t Hoofta jako argument 4-wierzchołkowego niezmiennika Bargmanna rzutników `blochProj` (§5.5a):**
   - `tHooftPlaquetteTrace U u a b x`: ślad iloczynu 4 rzutników `blochProj` i 4 łączy `U` wokół plakietki `(a, b)` przy węźle `x`.
   - **`red_flux_tHooftLinkPhase_eq_arg_plaquetteTrace`**: przy nieznikających normach na 4 wierzchołkach
     i nieznikających 4 iloczynach krawędziowych wokół plakietki zachodzi ŚCISŁA równość (włącznie z brzegiem `±π`!):
     `red (flux (tHooftLinkPhase U u) a b x) = Complex.arg (tHooftPlaquetteTrace U u a b x)`.
   - **`tHooftMonopoleCharge_eq_bargmann_div`**: dyskretny ładunek monopola ’t Hoofta w komórce `x`
     równa się dywergencji przedniej samych faz plakietkowych `Complex.arg (tHooftPlaquetteTrace U u ...)` podzielonej przez `2π`
     — dając drugi, jawnie zależny wyłącznie od rzutników `blochProj` dowód niezmienniczości `SU(2)` i resztkowego `U(1)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_BargmannPhaseAndBlochFiber

open Real Finset
open SeedCore L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_MonopoleChargeBianchi
open SeedCore.L5_THooftProjectionAndDirac1D
open SeedCore.L5_THooftProjectorAndResidualU1
open Matrix
open scoped BigOperators

/-! ### 1. Jednoznaczność spinora wzdłuż włókna Hopfa z pola Higgsa `blochHiggs` -/

private lemma normSq_nonneg_aux (u : SeedPair) : 0 ≤ normSq u := by
  rw [normSq_re_im]
  positivity

private lemma eq_zero_of_normSq_eq_zero {u : SeedPair} (hu : normSq u = 0) : u = (0, 0) := by
  have hre := normSq_re_im u
  rw [hu] at hre
  have h1 : u.1.re = 0 := by nlinarith [sq_nonneg u.1.re, sq_nonneg u.1.im, sq_nonneg u.2.re, sq_nonneg u.2.im]
  have h2 : u.1.im = 0 := by nlinarith [sq_nonneg u.1.re, sq_nonneg u.1.im, sq_nonneg u.2.re, sq_nonneg u.2.im]
  have h3 : u.2.re = 0 := by nlinarith [sq_nonneg u.1.re, sq_nonneg u.1.im, sq_nonneg u.2.re, sq_nonneg u.2.im]
  have h4 : u.2.im = 0 := by nlinarith [sq_nonneg u.1.re, sq_nonneg u.1.im, sq_nonneg u.2.re, sq_nonneg u.2.im]
  exact Prod.ext (Complex.ext h1 h2) (Complex.ext h3 h4)

private lemma spinorAct_blochProj_self {u : SeedPair} (hu : normSq u ≠ 0) :
    spinorAct (blochProj u) u = u := by
  have hne : (normSq u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hlin (c : ℂ) (A : Mat2) (w : SeedPair) :
      spinorAct (c • A) w = c • spinorAct A w := by
    apply Prod.ext <;> simp [spinorAct, linearStep] <;> ring
  have hadd (A B : Mat2) (w : SeedPair) :
      spinorAct (A + B) w = spinorAct A w + spinorAct B w := by
    apply Prod.ext <;> simp [spinorAct, linearStep] <;> ring
  have h1 (w : SeedPair) : spinorAct (1 : Mat2) w = w := by
    apply Prod.ext <;> simp [spinorAct, linearStep]
  unfold blochProj
  rw [hlin, hadd, h1, hlin, blochHiggs_eigen_seed, smul_smul, inv_mul_cancel₀ hne, one_smul]
  apply Prod.ext <;> simp <;> ring

private lemma spinorAct_blochProj_apply {u : SeedPair} (hu : normSq u ≠ 0) (v : SeedPair) :
    spinorAct (blochProj u) v = ((pairInner u v) / (normSq u : ℂ)) • u := by
  have hne : (normSq u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hn : (normSq u : ℂ) = starRingEnd ℂ u.1 * u.1 + starRingEnd ℂ u.2 * u.2 := by
    have h := (pairInner_self u).symm
    simpa [pairInner, Complex.star_def] using h
  unfold blochProj
  rw [blochHiggs_explicit, Matrix.one_fin_two]
  apply Prod.ext <;>
  · simp only [spinorAct, linearStep, pairInner, Matrix.smul_apply, Matrix.add_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Complex.star_def]
    field_simp [hne]
    rw [hn]
    ring

private lemma normSq_smul_aux (c : ℂ) (u : SeedPair) :
    normSq (c • u) = ‖c‖ ^ 2 * normSq u := by
  have h1 : (normSq (c • u) : ℂ) = (‖c‖ ^ 2 * normSq u : ℝ) := by
    push_cast
    rw [← pairInner_self, ← pairInner_self]
    simp only [pairInner, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul']
    have hc : star c * c = (‖c‖ ^ 2 : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
    linear_combination (star u.1 * u.1 + star u.2 * u.2) * hc
  exact_mod_cast h1

private lemma rot_arg_of_norm_one {c : ℂ} (hc : ‖c‖ = 1) : rot (Complex.arg c) = c := by
  have h := Complex.norm_mul_exp_arg_mul_I c
  rw [hc, Complex.ofReal_one, one_mul, Complex.exp_mul_I] at h
  unfold rot
  simpa [mul_comm] using h

/-- Równość pól Higgsa `blochHiggs u = blochHiggs v` wymusza równość kwadratów norm `normSq u = normSq v`. -/
theorem blochHiggs_eq_imp_normSq_eq {u v : SeedPair} (h : blochHiggs u = blochHiggs v) :
    normSq u = normSq v := by
  have hsq : ((normSq u : ℂ) ^ 2) • (1 : Mat2) = ((normSq v : ℂ) ^ 2) • (1 : Mat2) := by
    rw [← blochHiggs_sq u, ← blochHiggs_sq v, h]
  have h00 := congrArg (fun M : Mat2 => (M 0 0).re) hsq
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    ← Complex.ofReal_pow, Complex.ofReal_re] at h00
  have hu := normSq_nonneg_aux u
  have hv := normSq_nonneg_aux v
  nlinarith

/-- **Jednoznaczność włókna Hopfa z pola Higgsa `blochHiggs`:**
dla DOWOLNYCH par Ziarna `u v : SeedPair` zachodzi równoważność
`blochHiggs u = blochHiggs v ↔ ∃ χ : ℝ, v = rot χ • u`. -/
theorem blochHiggs_eq_iff_hopf_phase (u v : SeedPair) :
    blochHiggs u = blochHiggs v ↔ ∃ χ : ℝ, v = rot χ • u := by
  constructor
  · intro h
    have hN : normSq u = normSq v := blochHiggs_eq_imp_normSq_eq h
    by_cases hu : normSq u = 0
    · have hv : normSq v = 0 := by linarith
      refine ⟨0, ?_⟩
      rw [eq_zero_of_normSq_eq_zero hu, eq_zero_of_normSq_eq_zero hv]
      apply Prod.ext <;> simp
    · have hv : normSq v ≠ 0 := by rw [← hN]; exact hu
      have hProj : blochProj u = blochProj v := by
        unfold blochProj; rw [h, hN]
      let c : ℂ := pairInner u v / (normSq u : ℂ)
      have hv_eq : v = c • u := by
        calc v = spinorAct (blochProj v) v := (spinorAct_blochProj_self hv).symm
          _ = spinorAct (blochProj u) v := by rw [hProj]
          _ = c • u := spinorAct_blochProj_apply hu v
      have hc_sq : ‖c‖ ^ 2 = 1 := by
        have hns := congrArg normSq hv_eq
        rw [normSq_smul_aux, hN] at hns
        have hpos : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg_aux v) (Ne.symm hv)
        nlinarith
      have hc_one : ‖c‖ = 1 := by
        have hnn : 0 ≤ ‖c‖ := norm_nonneg c
        nlinarith
      refine ⟨Complex.arg c, ?_⟩
      rw [rot_arg_of_norm_one hc_one]
      exact hv_eq
  · rintro ⟨χ, rfl⟩
    exact (blochHiggs_hopf_phase_invariant χ u).symm

section BargmannPlaquette
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- **Ładunek monopola ’t Hoofta zależy WYŁĄCZNIE od pola Higgsa `Φ = blochHiggs u`:**
jeśli dwa pola spinorowe `u, v : Sites n → SeedPair` generują to samo pole Higgsa
`∀ y, blochHiggs (u y) = blochHiggs (v y)` i iloczyny krawędziowe `tHooftInner U u a y` nie znikają,
to ich dyskretne ładunki monopola ’t Hoofta są identyczne w każdej komórce `x : Sites n`. -/
theorem tHooftMonopoleCharge_determined_by_blochHiggs (U : NonAbelianLinks n 2)
    (u v : Sites n → SeedPair)
    (hSameHiggs : ∀ y : Sites n, blochHiggs (u y) = blochHiggs (v y))
    (hNonzero : ∀ (a : Fin 3) (y : Sites n), tHooftInner U u a y ≠ 0)
    (x : Sites n) :
    latticeMonopoleCharge (tHooftLinkPhase U v) x =
      latticeMonopoleCharge (tHooftLinkPhase U u) x := by
  have hphase : ∀ y : Sites n, ∃ χ : ℝ, v y = rot χ • u y :=
    fun y => (blochHiggs_eq_iff_hopf_phase (u y) (v y)).mp (hSameHiggs y)
  choose χ hχ using hphase
  have hvEq : v = fun y => rot (χ y) • u y := funext hχ
  rw [hvEq]
  exact tHooftMonopoleCharge_residual_U1 U u hNonzero χ x

/-! ### 2. Faza plakietkowa ’t Hoofta = `arg` niezmiennika Bargmanna rzutników `blochProj` -/

/-- 4-wierzchołkowy ślad plakietkowy rzutników Blocha i łączy `SU(2)` (niezmiennik Bargmanna). -/
def tHooftPlaquetteTrace (U : NonAbelianLinks n 2) (u : Sites n → SeedPair)
    (a b : Fin 3) (x : Sites n) : ℂ :=
  Matrix.trace
    (blochProj (u x) * U a x *
     blochProj (u (after a x)) * U b (after a x) *
     blochProj (u (after a (after b x))) * (U a (after b x))ᴴ *
     blochProj (u (after b x)) * (U b x)ᴴ)

private lemma arg_div_ofReal_pos {z : ℂ} {r : ℝ} (hr : 0 < r) :
    Complex.arg (z / (r : ℂ)) = Complex.arg z := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.arg_ofReal_mul (inv_pos.mpr hr) z]

private lemma arg_star_coe_angle (z : ℂ) :
    (Complex.arg (star z) : Real.Angle) = -(Complex.arg z : Real.Angle) := by
  have hst : star z = starRingEnd ℂ z := rfl
  rw [hst, Complex.arg_conj]
  split_ifs with hpi
  · rw [hpi]
    exact (Real.Angle.neg_coe_pi).symm
  · rw [Real.Angle.coe_neg]

private lemma red_eq_of_coe_angle_eq {θ α : ℝ}
    (h1 : -Real.pi < α) (h2 : α ≤ Real.pi)
    (hAng : (θ : Real.Angle) = (α : Real.Angle)) : red θ = α := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hAng
  unfold red
  rw [toIocMod_eq_iff]
  refine ⟨⟨h1, by linarith⟩, k, ?_⟩
  rw [zsmul_eq_mul]
  linarith

/-- **Faza plakietkowa ’t Hoofta równa się dokładnie argumentowi 4-wierzchołkowego śladu rzutników Blocha:**
przy nieznikających normach na 4 wierzchołkach plakietki i nieznikających 4 iloczynach krawędziowych
zachodzi ŚCIŚLE `red (flux (tHooftLinkPhase U u) a b x) = Complex.arg (tHooftPlaquetteTrace U u a b x)`
(włącznie z brzegiem `±π`, bez dodatkowego wykluczania cięcia gałęziowego!). -/
theorem red_flux_tHooftLinkPhase_eq_arg_plaquetteTrace
    (U : NonAbelianLinks n 2) (u : Sites n → SeedPair) (a b : Fin 3) (x : Sites n)
    (hn0 : normSq (u x) ≠ 0)
    (hn1 : normSq (u (after a x)) ≠ 0)
    (hn2 : normSq (u (after a (after b x))) ≠ 0)
    (hn3 : normSq (u (after b x)) ≠ 0)
    (he0 : tHooftInner U u a x ≠ 0)
    (he1 : tHooftInner U u b (after a x) ≠ 0)
    (he2 : tHooftInner U u a (after b x) ≠ 0)
    (he3 : tHooftInner U u b x ≠ 0) :
    red (flux (tHooftLinkPhase U u) a b x) = Complex.arg (tHooftPlaquetteTrace U u a b x) := by
  have htr := blochProj_plaquette_trace hn0 hn1 hn2 hn3
    (U a x) (U b (after a x)) (U a (after b x)) (U b x)
  have hcomm : after b (after a x) = after a (after b x) :=
    SeedCore.L3_LatticeHodge.after_comm b a x
  have htr' : tHooftPlaquetteTrace U u a b x =
      (tHooftInner U u a x * tHooftInner U u b (after a x) *
        star (tHooftInner U u a (after b x)) * star (tHooftInner U u b x)) /
      (((normSq (u x) * normSq (u (after a x)) *
         normSq (u (after a (after b x))) * normSq (u (after b x))) : ℝ) : ℂ) := by
    unfold tHooftPlaquetteTrace tHooftInner
    rw [hcomm, htr]
    push_cast
    rfl
  have hrpos : 0 < normSq (u x) * normSq (u (after a x)) *
      normSq (u (after a (after b x))) * normSq (u (after b x)) := by
    have p0 : 0 < normSq (u x) := lt_of_le_of_ne (normSq_nonneg_aux _) (Ne.symm hn0)
    have p1 : 0 < normSq (u (after a x)) := lt_of_le_of_ne (normSq_nonneg_aux _) (Ne.symm hn1)
    have p2 : 0 < normSq (u (after a (after b x))) := lt_of_le_of_ne (normSq_nonneg_aux _) (Ne.symm hn2)
    have p3 : 0 < normSq (u (after b x)) := lt_of_le_of_ne (normSq_nonneg_aux _) (Ne.symm hn3)
    positivity
  have harg_eq : Complex.arg (tHooftPlaquetteTrace U u a b x) =
      Complex.arg (tHooftInner U u a x * tHooftInner U u b (after a x) *
        star (tHooftInner U u a (after b x)) * star (tHooftInner U u b x)) := by
    rw [htr', arg_div_ofReal_pos hrpos]
  have hst2 : star (tHooftInner U u a (after b x)) ≠ 0 := star_ne_zero.mpr he2
  have hst3 : star (tHooftInner U u b x) ≠ 0 := star_ne_zero.mpr he3
  have hAng :
      (Complex.arg (tHooftPlaquetteTrace U u a b x) : Real.Angle) =
        (flux (tHooftLinkPhase U u) a b x : Real.Angle) := by
    rw [harg_eq,
        Complex.arg_mul_coe_angle (mul_ne_zero (mul_ne_zero he0 he1) hst2) hst3,
        Complex.arg_mul_coe_angle (mul_ne_zero he0 he1) hst2,
        Complex.arg_mul_coe_angle he0 he1,
        arg_star_coe_angle, arg_star_coe_angle]
    unfold flux tHooftLinkPhase
    simp only [Real.Angle.coe_add, Real.Angle.coe_sub]
    abel
  exact red_eq_of_coe_angle_eq
    (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _) hAng.symm

/-- **Postać Bargmanna dyskretnego ładunku monopola ’t Hoofta w komórce `x`:**
przy nieznikających normach i iloczynach krawędziowych ładunek `latticeMonopoleCharge (tHooftLinkPhase U u) x`
jest równy dokładnie dywergencji przedniej samych argumentów 4-wierzchołkowych śladów rzutników `blochProj`
podzielonej przez `2π`. -/
theorem tHooftMonopoleCharge_eq_bargmann_div
    (U : NonAbelianLinks n 2) (u : Sites n → SeedPair)
    (hn : ∀ y : Sites n, normSq (u y) ≠ 0)
    (he : ∀ (a : Fin 3) (y : Sites n), tHooftInner U u a y ≠ 0)
    (x : Sites n) :
    latticeMonopoleCharge (tHooftLinkPhase U u) x =
      ((Complex.arg (tHooftPlaquetteTrace U u 1 2 (after 0 x)) -
        Complex.arg (tHooftPlaquetteTrace U u 1 2 x)) +
       (Complex.arg (tHooftPlaquetteTrace U u 2 0 (after 1 x)) -
        Complex.arg (tHooftPlaquetteTrace U u 2 0 x)) +
       (Complex.arg (tHooftPlaquetteTrace U u 0 1 (after 2 x)) -
        Complex.arg (tHooftPlaquetteTrace U u 0 1 x))) / (2 * Real.pi) := by
  have hface (a b : Fin 3) (y : Sites n) :
      red (flux (tHooftLinkPhase U u) a b y) = Complex.arg (tHooftPlaquetteTrace U u a b y) :=
    red_flux_tHooftLinkPhase_eq_arg_plaquetteTrace U u a b y
      (hn _) (hn _) (hn _) (hn _) (he _ _) (he _ _) (he _ _) (he _ _)
  unfold latticeMonopoleCharge dtDivB
  rw [hface 1 2 (after 0 x), hface 1 2 x,
      hface 2 0 (after 1 x), hface 2 0 x,
      hface 0 1 (after 2 x), hface 0 1 x]

end BargmannPlaquette

#print axioms blochHiggs_eq_imp_normSq_eq
#print axioms blochHiggs_eq_iff_hopf_phase
#print axioms tHooftMonopoleCharge_determined_by_blochHiggs
#print axioms red_flux_tHooftLinkPhase_eq_arg_plaquetteTrace
#print axioms tHooftMonopoleCharge_eq_bargmann_div

end SeedCore.L5_BargmannPhaseAndBlochFiber
