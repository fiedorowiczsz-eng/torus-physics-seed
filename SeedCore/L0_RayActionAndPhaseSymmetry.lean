import SeedCore.L0_Seed
import Mathlib.Analysis.Complex.Basic

/-!
# Fala 30B · I.1 · promienie i symetrie

Nierozróżnialność oznacza tutaj wspólną fazę o module jeden, z zachowaniem skali.
Para zerowa ma własną klasę. Odczyt `ray` zapisuje dwie ostatnie współrzędne
w jednym polu zespolonym. `direction` rozpakowuje je w kolejności X, Im C, Re C.
Zachowanie interwału każdej pary jest słabsze od zachowania zespolonego klina.
R41 opisuje jedną składową w ustalonej ramce, bez wyboru dynamiki pola.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace SeedCore.L0_RayActionAndPhaseSymmetry

open SeedCore.L0_Seed

def ray (u : SeedPair) : ℝ × ℂ := (blochX u, blochC u)
def direction (u : SeedPair) : ℝ × ℝ × ℝ := (blochX u, (blochC u).im, (blochC u).re)
def chordSq (u v : SeedPair) : ℝ := (blochX u - blochX v)^2 + ‖blochC u - blochC v‖^2
def hermitian (u v : SeedPair) : ℂ := star u.1 * v.1 + star u.2 * v.2

/-- R06. Kwadrat cięciwy uwzględnia również różnicę N. -/
theorem chord_interval (u v : SeedPair) :
    chordSq u v = (normSq u - normSq v)^2 + scalarInterval u v := by
  simp only [chordSq, scalarInterval, blochX, blochC, normSq, canonicalWedge,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- R06 · B33. Tożsamość hermitowska bez normalizacji i bez pola na kracie. -/
theorem chord_hermitian (u v : SeedPair) :
    chordSq u v = (normSq u + normSq v)^2 - 4*‖hermitian u v‖^2 := by
  rw [chord_interval]
  simp only [scalarInterval, hermitian, normSq, canonicalWedge,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- R06. Dla pary stanów jednostkowych cięciwa określa moduł iloczynu hermitowskiego. -/
theorem unit_chord (u v : SeedPair) (hu : normSq u=1) (hv : normSq v=1) :
    4*‖hermitian u v‖^2 = 4 - chordSq u v := by
  rw [chord_hermitian, hu, hv]
  ring

def PreservesPair (g : SeedPair → SeedPair) : Prop :=
  (∀ u, normSq (g u) = normSq u) ∧
  (∀ u v, scalarInterval (g u) (g v) = scalarInterval u v)

/-- R06. Zachowanie normy i interwału każdej pary zachowuje wszystkie cięciwy. -/
theorem chord_isometry {g : SeedPair → SeedPair} (h : PreservesPair g) (u v : SeedPair) :
    chordSq (g u) (g v) = chordSq u v := by
  rw [chord_interval, chord_interval, h.1, h.1, h.2]

/-- R06. Zerowa cięciwa jest równoważna zgodności obu odczytów. -/
theorem chord_zero_iff (u v : SeedPair) : chordSq u v = 0 ↔ ray u = ray v := by
  unfold chordSq ray
  constructor
  · intro h
    have a : (blochX u-blochX v)^2 = 0 := by
      linarith [sq_nonneg (blochX u-blochX v),sq_nonneg ‖blochC u-blochC v‖]
    have b : ‖blochC u-blochC v‖^2 = 0 := by linarith
    have ax : blochX u = blochX v := sub_eq_zero.mp (sq_eq_zero_iff.mp a)
    have bc : blochC u = blochC v :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp b))
    rw [ax,bc]
  · intro h
    rw [Prod.mk.inj h |>.1,Prod.mk.inj h |>.2]
    simp

/-- R06. Wspólna faza obu składowych, bez ilorazu przez rzeczywistą skalę. -/
def SameRay (u v : SeedPair) : Prop := ∃ z : ℂ, ‖z‖ = 1 ∧ v = z • u

private lemma scaled_norm (z : ℂ) (u : SeedPair) :
    normSq (z • u) = ‖z‖ ^ 2 * normSq u := by
  simp only [normSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul]
  ring

private lemma norm_zero_pair {u : SeedPair} (h : normSq u = 0) : u = 0 := by
  unfold normSq at h
  apply Prod.ext
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖u.2‖] : ‖u.1‖^2 = 0))
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖u.1‖] : ‖u.2‖^2 = 0))

private lemma dependent {u v : SeedPair} (hn : u ≠ 0) (h : canonicalWedge u v = 0) :
    ∃ z : ℂ, v = z • u := by
  have hw := sub_eq_zero.mp h
  by_cases a : u.1 = 0
  · have b : u.2 ≠ 0 := fun hb => hn (Prod.ext a hb)
    rw [a, zero_mul] at hw
    have j := (mul_eq_zero.mp hw.symm).resolve_left b
    exact ⟨v.2 / u.2, Prod.ext (by simp [a, j]) (by simp [b])⟩
  · refine ⟨v.1 / u.1, Prod.ext (by simp [a]) ?_⟩
    change v.2 = v.1 / u.1 * u.2
    field_simp
    linear_combination hw

/-- R06. Współrzędne Blocha są pełnym niezmiennikiem działania wspólnej fazy. -/
theorem ray_iff_phase (u v : SeedPair) : ray u = ray v ↔ SameRay u v := by
  rw [← chord_zero_iff, chord_interval]
  constructor
  · intro h
    have hi : 0 ≤ scalarInterval u v := by unfold scalarInterval; positivity
    have a : normSq u = normSq v :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (normSq u - normSq v)]))
    rw [a, sub_self, scalarInterval] at h
    have b : canonicalWedge u v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    by_cases hz : normSq u = 0
    · exact ⟨1, norm_one, by rw [norm_zero_pair hz, norm_zero_pair (a.symm.trans hz), smul_zero]⟩
    obtain ⟨z, rfl⟩ := dependent (fun hu => hz (by simp [hu, normSq])) b
    rw [scaled_norm] at a
    have e : ‖z‖ ^ 2 = 1 := mul_right_cancel₀ hz (a.symm.trans (one_mul _).symm)
    exact ⟨z, by nlinarith [norm_nonneg z], rfl⟩
  · rintro ⟨z,hz,rfl⟩
    have h : canonicalWedge u (z • u) = 0 := by
      simp only [canonicalWedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    simp [scaled_norm, hz, scalarInterval, h]

def phaseSetoid : Setoid SeedPair where
  r := SameRay
  iseqv :=
    ⟨fun _ => (ray_iff_phase _ _).mp rfl,
     fun h => (ray_iff_phase _ _).mp ((ray_iff_phase _ _).mpr h).symm,
     fun h k => (ray_iff_phase _ _).mp (((ray_iff_phase _ _).mpr h).trans
       ((ray_iff_phase _ _).mpr k))⟩

/-- R06. Na klasach fazowych każda izometria par indukuje jednoznaczną funkcję. -/
def induced (g : SeedPair → SeedPair) (h : PreservesPair g) :
    Quotient phaseSetoid → Quotient phaseSetoid :=
  Quotient.map g (fun u v huv => (ray_iff_phase _ _).mp ((chord_zero_iff _ _).mp
    ((chord_isometry h u v).trans ((chord_zero_iff _ _).mpr ((ray_iff_phase _ _).mpr huv)))))

def Admissible (g : SeedPair → SeedPair) (w : ℝ) : Prop :=
  PreservesPair g ∧ ∀ u, blochC (g u) = rot w ^ 2 * blochC u

def ReadsF (g : SeedPair → SeedPair) (w : ℝ) : Prop := ∀ u, ray (g u) = ray (F w u)
def ReadsQ (g : SeedPair → SeedPair) (w : ℝ) : Prop := ∀ u, ray (g u) = ray (Q w u)

/-- R07. Odbicie J komutuje z Q. -/
theorem J_commutes (w : ℝ) (u : SeedPair) : J (Q w u) = Q w (J u) := by
  apply Prod.ext <;> simp only [J,Q,star_add,star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I] <;> ring

/-- R07. Złożenie dwóch odbijających kroków na amplitudach. -/
theorem F_twice (w : ℝ) (u : SeedPair) : F w (F w u) = Q (2*w) u := by
  unfold F
  rw [J_commutes, J_twice, Q_add, two_mul]

/-- R07. Na pełnej formie Ω odbicie daje sprzężenie zespolone. -/
theorem F_wedge (w : ℝ) (u v : SeedPair) :
    canonicalWedge (F w u) (F w v) = star (canonicalWedge u v) := by
  unfold F
  rw [Q_preserves_wedge]
  simp only [J,canonicalWedge,star_sub,star_mul]
  linear_combination (star u.2 * star v.1 - star u.1 * star v.2) * Complex.I_sq

/-- R07. Zespolona forma zmienia się przy Ω=i, ale interwał pozostaje ten sam. -/
theorem F_interval (w : ℝ) (u v : SeedPair) :
    scalarInterval (F w u) (F w v) = scalarInterval u v := by
  rw [scalarInterval, scalarInterval, F_wedge, norm_star]

/-- R07. Odbijający krok spełnia warunki dla promieni. -/
theorem admissible_F (w : ℝ) : Admissible (F w) w :=
  ⟨⟨F_preserves_normSq w, F_interval w⟩, F_advances_blochC w⟩

/-- R06. Gałąź Q również należy do klasy dopuszczalnej. -/
theorem admissible_Q (w : ℝ) : Admissible (Q w) w :=
  ⟨⟨Q_preserves_normSq w, fun _ _ => by rw [scalarInterval, scalarInterval, Q_preserves_wedge]⟩,
    Q_advances_blochC w⟩

/-- R07. Próba na parze o Ω = i rozróżnia klin i jego sprzężenie. -/
theorem wedge_i (w : ℝ) :
    canonicalWedge (1,0) (0,Complex.I) = Complex.I ∧
    canonicalWedge (F w (1,0)) (F w (0,Complex.I)) = -Complex.I := by
  rw [F_wedge]
  simp [canonicalWedge]

/-- R07, R34. Rachunek kolejnych kroków na amplitudach, bez założenia okresu. -/
theorem iterate_Q (w : ℝ) (u : SeedPair) (k : ℕ) :
    (Q w)^[k] u = Q (k*w) u := by
  induction k with
  | zero => simp [Q_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Q_add]
    push_cast
    ring_nf

private theorem global_sign {g : SeedPair → SeedPair} {w : ℝ} (h : PreservesPair g)
    (hc : ∀ u, blochC (g u) = rot w ^ 2 * blochC u) :
    (∀ u, blochX (g u) = blochX u) ∨ (∀ u, blochX (g u) = -blochX u) := by
  have eq (u : SeedPair) : blochC (g u) = blochC (Q w u) := by
    rw [hc, Q_advances_blochC]
  have hq : PreservesPair (Q w) :=
    ⟨Q_preserves_normSq w, fun u v => by simp only [scalarInterval,Q_preserves_wedge]⟩
  have sqX (u : SeedPair) : blochX (g u)^2 = blochX u^2 := by
    have a := bloch_radius_identity (g u)
    have b := bloch_radius_identity (Q w u)
    rw [eq, h.1] at a
    rw [hq.1,Q_fixes_blochX] at b
    linarith
  let p : SeedPair := (1,1)
  have xp : blochX p = 2 := by norm_num [p,blochX]
  have prodX (u : SeedPair) : blochX (g p) * blochX (g u) = 2 * blochX u := by
    have e := (chord_isometry h p u).trans (chord_isometry hq p u).symm
    rw [chordSq,chordSq,eq,eq,Q_fixes_blochX,Q_fixes_blochX] at e
    have ep := sqX p
    rw [xp] at e ep
    linarith [sqX u]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sqX p) with a|a
  · left
    intro u
    have h' := prodX u
    rw [a,xp] at h'
    linarith
  · right
    intro u
    have h' := prodX u
    rw [a,xp] at h'
    linarith

/-- R06. Jeden wybór gałęzi na wszystkich promieniach. Wspólna faza pozostaje dowolna. -/
theorem two_branches {g : SeedPair → SeedPair} {w : ℝ} (h : PreservesPair g)
    (hc : ∀ u, blochC (g u) = rot w ^ 2 * blochC u) :
    (∀ u, ray (g u) = ray (Q w u)) ∨ (∀ u, ray (g u) = ray (F w u)) := by
  rcases global_sign h hc with a|a
  · left
    intro u
    rw [ray,ray, a, hc,Q_fixes_blochX,Q_advances_blochC]
  · right
    intro u
    rw [ray,ray, a, hc,F_negates_blochX,F_advances_blochC]

/-- R83. Stałość zerowej współrzędnej nie wymaga wyboru fazowego podniesienia. -/
theorem zero_axis {g : SeedPair → SeedPair} {w : ℝ} (h : PreservesPair g)
    (hc : ∀ u, blochC (g u) = rot w ^ 2 * blochC u)
    (u : SeedPair) (hu : blochX u = 0) (k : ℕ) :
    blochX (g^[k] u) = 0 := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases global_sign h hc with a|a
    · rw [a, ih]
    · rw [a, ih, neg_zero]

/-- R84. Wystarczy zgodność zamiany w jednym punkcie p=(1,1). -/
theorem swap_forces_Q {g : SeedPair → SeedPair} {w : ℝ} (h : PreservesPair g)
    (hc : ∀ u, blochC (g u) = rot w ^ 2 * blochC u)
    (hs : g (1,1) = (g (1,1)).swap) :
    ∀ u, ray (g u) = ray (Q w u) := by
  rcases two_branches h hc with a|a
  · exact a
  · let p : SeedPair := (1,1)
    have hh : (g p).1 = (g p).2 := congrArg Prod.fst hs
    have pos : blochX (g p) = normSq (g p) := by
      unfold blochX normSq
      rw [hh, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      ring
    have neg : blochX (g p) = blochX (F w p) := congrArg Prod.fst (a p)
    rw [F_negates_blochX] at neg
    rw [h.1] at pos
    norm_num [p, normSq, blochX] at pos neg
    linarith

/-- R06, R07. Nawet przy dowolnym doborze fazy w każdym punkcie gałąź F
na promieniach wyklucza zachowanie pełnego Ω na wszystkich parach. -/
theorem full_wedge_excludes_F {g : SeedPair → SeedPair} {w : ℝ} (hf : ReadsF g w) :
    ¬ ∀ u v, canonicalWedge (g u) (g v) = canonicalWedge u v := by
  intro hw
  have lift (u) : ∃ z : ℂ, ‖z‖ = 1 ∧ g u = z • F w u :=
    (ray_iff_phase _ _).mp (hf u).symm
  choose z _ hz using lift
  have h (u v) : z u * z v * star (canonicalWedge u v) = canonicalWedge u v := by
    refine Eq.trans ?_ (hw u v)
    rw [hz, hz, ← F_wedge w]
    simp only [canonicalWedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  let p : SeedPair := (1,0)
  let q : SeedPair := (0,1)
  let r : SeedPair := (1,1)
  let s : SeedPair := (Complex.I,1)
  have a : z p * z r = 1 := by simpa [canonicalWedge, p, r] using h p r
  have b : z p * z s = 1 := by simpa [canonicalWedge, p, s] using h p s
  have c : z q * z r = 1 := by simpa [canonicalWedge, q, r] using h q r
  have nz : z p ≠ 0 := left_ne_zero_of_mul_eq_one a
  have rs := mul_left_cancel₀ nz (a.trans b.symm)
  have e := h q s
  rw [← rs,c] at e
  have bad := congrArg Complex.im e
  norm_num [canonicalWedge,q,s,Complex.star_def] at bad

/-- R06. W klasie z ustalonym obrotem C pełny klin wybiera promienie Q. -/
theorem full_wedge_forces_Q {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (hw : ∀ u v, canonicalWedge (g u) (g v) = canonicalWedge u v) : ReadsQ g w :=
  (two_branches adm.1 adm.2).resolve_right (fun hf => full_wedge_excludes_F hf hw)

/-- Kontrola konwencji R06. Wiersze (1,2), (3,4) oraz dodatnie Y dla (1,i). -/
theorem coordinate_conventions :
    linearStep 1 2 3 4 (1,0) = (1,3) ∧ linearStep 1 2 3 4 (0,1) = (2,4) ∧
    (direction (1,Complex.I)).2.1 = 2 := by
  norm_num [linearStep,direction,blochC,Complex.star_def,Complex.mul_im]

/-- R83, R24. Wyznacznik trzech wektorów od początku układu, w kolejności X, Y, Z. -/
def det3 (a b c : ℝ × ℝ × ℝ) : ℝ :=
  a.1 * (b.2.1*c.2.2 - b.2.2*c.2.1) - a.2.1 * (b.1*c.2.2 - b.2.2*c.1) +
  a.2.2 * (b.1*c.2.1 - b.2.1*c.1)

def triangle (u v w : SeedPair) : ℂ := hermitian u v * hermitian v w * hermitian w u

def readTriple (g : SeedPair → SeedPair) (u : SeedPair) : ℂ := triangle u (g u) (g (g u))

/-- R83, R84, R26. Wyznacznik trzech różnic kierunków.
Wartość bezwzględna podzielona przez sześć daje objętość czworościanu. -/
def volume (a b c d : ℝ × ℝ × ℝ) : ℝ :=
  (b.1-a.1)*((c.2.1-a.2.1)*(d.2.2-a.2.2)-(c.2.2-a.2.2)*(d.2.1-a.2.1)) -
  (b.2.1-a.2.1)*((c.1-a.1)*(d.2.2-a.2.2)-(c.2.2-a.2.2)*(d.1-a.1)) +
  (b.2.2-a.2.2)*((c.1-a.1)*(d.2.1-a.2.1)-(c.2.1-a.2.1)*(d.1-a.1))

def test (g : SeedPair → SeedPair) (u : SeedPair) : ℝ :=
  volume (direction u) (direction (g u)) (direction (g (g u))) (direction (g (g (g u))))

set_option maxHeartbeats 3200000 in
/-- R83, R24. Znak wyznacza kolejność X, Im C, Re C. Nie wymaga normy jednostkowej. -/
theorem triple_volume (u v w : SeedPair) :
    4 * (triangle u v w).im = det3 (direction u) (direction v) (direction w) := by
  simp only [triangle, hermitian, det3, direction, blochC, blochX, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- R83. Kwadratura składowych stanu zeruje oś X. -/
theorem locked_state (z : ℂ) (c : ℝ) : blochX (z,Complex.I*(c:ℂ)*z)=0 := by
  simp only [blochX,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- R83. Oba sygnały znikają dla dowolnego odstępu próbek i dowolnej dopuszczalnej gałęzi. -/
theorem locked_stays_flat {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (hx : blochX u = 0) (k : ℕ) :
    blochX (g^[k] u) = 0 ∧ test (g^[k]) u = 0 ∧ (readTriple (g^[k]) u).im = 0 := by
  have eq := zero_axis adm.1 adm.2 u hx
  have e := triple_volume u (g^[k] u) (g^[k] (g^[k] u))
  refine ⟨eq k,?_,?_⟩
  · simp only [test,volume,direction,←Function.iterate_add_apply,eq,hx]
    ring
  · simp only [det3,direction,←Function.iterate_add_apply,eq,hx] at e
    unfold readTriple
    rw [←Function.iterate_add_apply]
    linarith only [e]

/-- R84. Wystarczy stałość X na każdym kroku. -/
theorem fixed_axis_flat {g : SeedPair → SeedPair} (h : ∀ u, blochX (g u) = blochX u)
    (u : SeedPair) (k : ℕ) : test (g^[k]) u = 0 := by
  have e (v : SeedPair) : blochX (g^[k] v) = blochX v := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',h,ih]
  simp only [test,volume,direction,e]
  ring

/-- R84. Ścisłe przemienianie z zamianą składowych wyklucza F i dodatnią objętość. -/
theorem exact_swap_excludes {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (hs : ∀ u, g u.swap = (g u).swap) :
    ReadsQ g w ∧ ¬ ReadsF g w ∧ ∀ u k, test (g^[k]) u = 0 := by
  have h := swap_forces_Q adm.1 adm.2 (hs (1,1))
  have a (v : SeedPair) : blochX (g v) = blochX v :=
    (congrArg Prod.fst (h v)).trans (Q_fixes_blochX w v)
  refine ⟨h,?_,fixed_axis_flat a⟩
  intro b
  have e : blochX (g (1,1)) = blochX (F w (1,1)) := congrArg Prod.fst (b (1,1))
  rw [a,F_negates_blochX] at e
  norm_num [blochX] at e

/-- R84. Po projekcji minus przy zamianie amplitud staje się niewidoczny. -/
theorem F_swap (w : ℝ) (u : SeedPair) :
    F w u.swap = -(F w u).swap ∧ ray (F w u.swap) = ray (F w u).swap := by
  have h : F w u.swap = -(F w u).swap := by
    apply Prod.ext <;> simp [F,Q,J]
  exact ⟨h,(ray_iff_phase _ _).mpr ⟨-1, by simp, by simp [h]⟩⟩

-- Jedna składowa zespolona. Argumenty (x,y) są już w jednej ramce.
abbrev Bilinear := (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) →ₗ[ℝ] ℝ
def cost (B : Bilinear) (x y : ℂ) : ℝ := B (x,y) (x,y)

private theorem parallelogram (B : Bilinear) (x y : ℂ) :
    cost B (x+y) (y+x) + cost B (x-y) (y-x) =
      2 * cost B x y + 2 * cost B y x := by
  change B ((x,y)+(y,x)) ((x,y)+(y,x)) + B ((x,y)-(y,x)) ((x,y)-(y,x)) = _
  simp only [cost, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

private theorem difference_only (B : Bilinear)
    (hs : ∀ x y, cost B x y = cost B y x)
    (hz : ∀ x, cost B x x = 0) (x y : ℂ) :
    cost B x y = cost B 0 (y-x) := by
  have p := parallelogram B x y
  have r := parallelogram B 0 (y-x)
  rw [add_comm y x, hz, hs y x] at p
  rw [zero_add,add_zero,hz,zero_sub,neg_sub,sub_zero,hs (y-x) 0] at r
  linarith

-- Test w punkcie 0 dla różnicy. Mnożenie przez i wystarcza w klasie kwadratowej.
private theorem quarter_turn (B : Bilinear)
    (hr : ∀ d, cost B 0 (Complex.I*d) = cost B 0 d) (d : ℂ) :
    cost B 0 d = cost B 0 1 * ‖d‖^2 := by
  have hi := hr 1
  rw [mul_one] at hi
  have hd := hr (1+Complex.I)
  rw [mul_add,mul_one,Complex.I_mul_I] at hd
  let e : ℂ × ℂ := (0,1)
  let f : ℂ × ℂ := (0,Complex.I)
  change B f f = B e e at hi
  change B (0,Complex.I+ -1) (0,Complex.I+ -1) = B (0,1+Complex.I) (0,1+Complex.I) at hd
  have hf : (0,Complex.I+ -1) = f-e := by simp [e,f,sub_eq_add_neg]
  have he : (0,1+Complex.I) = e+f := by simp [e,f]
  rw [hf,he] at hd
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at hd
  have cross : B e f + B f e = 0 := by linarith
  have h : ((0:ℂ),d) = d.re • e + d.im • f := by
    apply Prod.ext
    · simp [e,f]
    · change d = d.re • (1:ℂ) + d.im • Complex.I
      simp [Complex.real_smul]
  change B (0,d) (0,d) = B e e * ‖d‖^2
  rw [h,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hi]
  linear_combination d.re*d.im*cross

/-- R41. Symetria końców i ćwierćobrót ustalają kształt kosztu, pozostawiając skalę. -/
theorem quad_shape (B : Bilinear)
    (hs : ∀ x y, cost B x y = cost B y x)
    (hz : ∀ x, cost B x x = 0)
    (hp : ∀ x y, 0 ≤ cost B x y)
    (hr : ∀ d, cost B 0 (Complex.I*d) = cost B 0 d) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ U x y, cost B (U*x) y = a * ‖y-U*x‖^2 := by
  exact ⟨cost B 0 1, hp 0 1, fun U x y =>
    (difference_only B hs hz (U*x) y).trans (quarter_turn B hr (y-U*x))⟩

/-- R41. Dla nieujemnego kosztu z symetrią końców, zerową przekątną i niezmiennością
względem ćwierćobrotu dodatnią skalę zapewnia niezerowy koszt skoku 0 → 1. -/
theorem quad_positive (B : Bilinear)
    (hs : ∀ x y, cost B x y = cost B y x)
    (hz : ∀ x, cost B x x = 0)
    (hp : ∀ x y, 0 ≤ cost B x y) (hn : cost B 0 1 ≠ 0)
    (hr : ∀ d, cost B 0 (Complex.I*d) = cost B 0 d) :
    ∃ a : ℝ, 0 < a ∧ (∀ U x y, cost B (U*x) y = a * ‖y-U*x‖^2) ∧
        ∀ x y, cost B x y = 0 ↔ y = x := by
  have pos := lt_of_le_of_ne (hp 0 1) (Ne.symm hn)
  have hc (x y : ℂ) : cost B x y = cost B 0 1 * ‖y-x‖^2 :=
    (difference_only B hs hz x y).trans (quarter_turn B hr _)
  exact ⟨_,pos,fun U x y => hc (U*x) y,fun x y => by simp [hc x y, hn, sub_eq_zero]⟩

/-- R41. Wspólna faza obu końców obejmuje test ćwierćobrotu różnicy. -/
theorem common_phase_quarter (B : Bilinear)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∀ x y, cost B (z*x) (z*y) = cost B x y) (d : ℂ) :
    cost B 0 (Complex.I*d) = cost B 0 d := by
  simpa only [mul_zero] using h Complex.I Complex.norm_I 0 d

private def anisotropic : Bilinear :=
  let d : (ℂ × ℂ) →ₗ[ℝ] ℂ := LinearMap.snd ℝ ℂ ℂ - LinearMap.fst ℝ ℂ ℂ
  let a := Complex.reLm.comp d
  let b := Complex.imLm.comp d
  a.smulRight a + (2:ℝ) • b.smulRight b

private lemma anisotropic_cost (x y : ℂ) :
    cost anisotropic x y = (y-x).re^2 + 2*(y-x).im^2 := by
  change (y-x).re * (y-x).re + 2*((y-x).im * (y-x).im) = _
  ring

/-- R41. Bez symetrii fazowej istnieje dodatni poza przekątną koszt kwadratowy
o wartościach 1 i 2 na dwóch prostopadłych różnicach jednostkowych. -/
theorem quad_counterexample :
    ∃ B : Bilinear, (∀ x y, cost B x y = (y-x).re^2 + 2*(y-x).im^2) ∧
      (∀ x y, cost B x y = cost B y x) ∧ (∀ x y, 0 ≤ cost B x y) ∧
      (∀ x y, cost B x y = 0 ↔ x = y) ∧ cost B 0 1 = 1 ∧ cost B 0 Complex.I = 2 ∧
      ¬ ∃ a : ℝ, ∀ x y, cost B x y = a * ‖y-x‖^2 := by
  refine ⟨anisotropic,anisotropic_cost,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    simp only [anisotropic_cost,Complex.sub_re,Complex.sub_im]
    ring
  · intro x y
    rw [anisotropic_cost]
    positivity
  · intro x y
    rw [anisotropic_cost]
    constructor
    · intro h
      have r : (y-x).re = 0 := by nlinarith [sq_nonneg (y-x).im]
      have i : (y-x).im = 0 := by nlinarith [sq_nonneg (y-x).re]
      exact (sub_eq_zero.mp (Complex.ext r i)).symm
    · rintro rfl
      simp
  · norm_num [anisotropic_cost]
  · norm_num [anisotropic_cost]
  · rintro ⟨a,h⟩
    have e := h 0 1
    have f := h 0 Complex.I
    norm_num [anisotropic_cost] at e f
    linarith

#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.ray
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.direction
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.chordSq
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.hermitian
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.PreservesPair
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.SameRay
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.phaseSetoid
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.induced
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.Admissible
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.ReadsF
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.ReadsQ
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.det3
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.triangle
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.readTriple
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.volume
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.test
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.Bilinear
#print axioms SeedCore.L0_RayActionAndPhaseSymmetry.cost
#print axioms chord_interval
#print axioms chord_hermitian
#print axioms unit_chord
#print axioms chord_isometry
#print axioms chord_zero_iff
#print axioms ray_iff_phase
#print axioms J_commutes
#print axioms F_twice
#print axioms F_wedge
#print axioms F_interval
#print axioms admissible_F
#print axioms admissible_Q
#print axioms wedge_i
#print axioms iterate_Q
#print axioms two_branches
#print axioms zero_axis
#print axioms swap_forces_Q
#print axioms full_wedge_excludes_F
#print axioms full_wedge_forces_Q
#print axioms coordinate_conventions
#print axioms triple_volume
#print axioms locked_state
#print axioms locked_stays_flat
#print axioms fixed_axis_flat
#print axioms exact_swap_excludes
#print axioms F_swap
#print axioms quad_shape
#print axioms quad_positive
#print axioms common_phase_quarter
#print axioms quad_counterexample

end SeedCore.L0_RayActionAndPhaseSymmetry
