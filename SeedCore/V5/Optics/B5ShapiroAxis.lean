import SeedCore.L5_OpticalMaxwellLattice

/-!
Redukcja na dowolnej osi trójwymiarowego torusa. Wagi elektryczna
i magnetyczna mogą być różne i zmieniać się między kolejnymi warstwami.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice

abbrev Row (N : ℕ) := Fin N → ℝ

variable {N : ℕ} [NeZero N]

/-- Dodatni ważony laplasjan w konwencji SEED. `p i` należy do odcinka od
`i` do `i+1`. Znak wynika z `flux` oraz z równania `A' = -E`. -/
def rowCurl (p f : Row N) (i : Fin N) : ℝ :=
  (f i - f (i + 1)) / p i - (f (i - 1) - f i) / p (i - 1)

def rowForce (e p f : Row N) (i : Fin N) : ℝ := (e i)⁻¹ * rowCurl p f i

def rowStep (dt : ℝ) (e p : Row N) (s : Row N × Row N) : Row N × Row N :=
  let half := fun i => s.1 i - dt / 2 * s.2 i
  let nextE := fun i => s.2 i + dt * rowForce e p half i
  (fun i => half i - dt / 2 * nextE i, nextE)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Kierunek propagacji `d`, polaryzacja `b`. -/
def liftField (d b : Fin 3) (f : Row (n d)) : LinkArray n :=
  fun a x => if a = b then f (x d) else 0

def liftState (d b : Fin 3) (s : Row (n d) × Row (n d)) : LinkArray n × LinkArray n :=
  (liftField d b s.1, liftField d b s.2)

def layerE (d : Fin 3) (e : Row (n d)) : LinkArray n := fun _ x => e (x d)

def layerP (d : Fin 3) (p : Row (n d)) : PlaqWeight n := fun _ _ x => p (x d)

/-- Wystarczają dane aktywnej polaryzacji i stałość w kierunku `b`
jednej odwróconej orientacji plakietki. Inne składowe są dowolne. -/
structure Stratified (d b : Fin 3) (e p : Row (n d)) (ne : LinkArray n)
    (np : PlaqWeight n) : Prop where
  electric : ∀ x, ne b x = e (x d)
  magnetic : ∀ x, np b d x = p (x d)
  transverse : ∀ x, np d b (before b x) = np d b x

variable {d b : Fin 3} {e p : Row (n d)} {ne : LinkArray n} {np : PlaqWeight n}

theorem stratified_layers (h : d ≠ b) (e p : Row (n d)) :
    Stratified d b e p (layerE (n := n) d e) (layerP d p) where
  electric _ := rfl
  magnetic _ := rfl
  transverse x := by simp [layerP, before, h]

theorem liftField_injective (d b : Fin 3) :
    Function.Injective (liftField (n := n) d b) := by
  intro f g h
  funext i
  have he := congrFun (congrFun h b) (Function.update (0 : Sites n) d i)
  simpa [liftField] using he

theorem liftState_injective (d b : Fin 3) :
    Function.Injective (liftState (n := n) d b) := by
  intro s t h
  exact Prod.ext (liftField_injective d b (congrArg Prod.fst h))
    (liftField_injective d b (congrArg Prod.snd h))

theorem liftField_gauss (h : d ≠ b) (he : ∀ x, ne b x = e (x d)) (f : Row (n d)) :
    opticalGauss ne (liftField d b f) = 0 := by
  funext x
  unfold opticalGauss divergence
  apply Finset.sum_eq_zero
  intro a _
  by_cases hab : a = b
  · subst a
    simp [diff, liftField, he, before, h]
  · simp [diff, liftField, hab]

theorem liftField_curl (h : d ≠ b) (w : Stratified d b e p ne np) (f : Row (n d)) :
    opticalCurlB np (liftField d b f) = liftField d b (rowCurl p f) := by
  funext a x
  unfold opticalCurlB
  by_cases ha : a = b
  · subst a
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
    · rw [w.magnetic, w.magnetic]
      simp [flux, liftField, rowCurl, after, before, h]
    · intro c _ hc
      have hz (y : Sites n) : flux (liftField d b f) b c y = 0 := by
        simp [flux, liftField, after, h, Ne.symm hc]
      rw [hz, hz, zero_div, zero_div, sub_self]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · by_cases had : a = d
      · subst a
        rw [w.transverse]
        simp [flux, liftField, after, before, h]
      · simp [flux, liftField, after, Ne.symm had, ha]
    · intro c _ hc
      simp [flux, liftField, ha, hc]

theorem liftField_force (h : d ≠ b) (w : Stratified d b e p ne np) (f : Row (n d)) :
    (fun a x => (ne a x)⁻¹ * opticalCurlB np (liftField d b f) a x) =
      liftField d b (rowForce e p f) := by
  rw [liftField_curl h w]
  funext a x
  by_cases ha : a = b <;> simp [ha, liftField, rowForce, w.electric]

theorem layer_step (h : d ≠ b) (w : Stratified d b e p ne np) (dt : ℝ)
    (s : Row (n d) × Row (n d)) :
    opticalYeeStep dt ne np (liftState d b s) = liftState d b (rowStep dt e p s) := by
  have drift (f g : Row (n d)) :
      (fun a x => liftField (n := n) d b f a x - dt / 2 * liftField d b g a x) =
        liftField d b (fun i => f i - dt / 2 * g i) := by
    funext a x
    by_cases ha : a = b <;> simp [liftField, ha]
  have kick (g f : Row (n d)) :
      (fun a x => liftField d b g a x +
        dt * ((ne a x)⁻¹ * opticalCurlB np (liftField d b f) a x)) =
          liftField d b (fun i => g i + dt * rowForce e p f i) := by
    funext a x
    have hu := congrFun (congrFun (liftField_force h w f) a) x
    rw [hu]
    by_cases ha : a = b <;> simp [liftField, ha]
  unfold opticalYeeStep liftState rowStep
  dsimp only
  rw [drift]
  let f := fun i => s.1 i - dt / 2 * s.2 i
  have hk (a : Fin 3) (x : Sites n) := congrFun (congrFun (kick s.2 f) a) x
  dsimp only [f] at hk
  have hh (a : Fin 3) (x : Sites n) := congrFun (congrFun (drift s.1 s.2) a) x
  simp only [hk, hh]
  exact Prod.ext (drift _ _) rfl

/-- Równość pełnych stanów dla dowolnych danych profilu, wag i liczby kroków. -/
theorem layer_iter (h : d ≠ b) (w : Stratified d b e p ne np) (dt : ℝ)
    (s : Row (n d) × Row (n d)) (j : ℕ) :
    (opticalYeeStep dt ne np)^[j] (liftState d b s) =
      liftState d b ((rowStep dt e p)^[j] s) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', layer_step h w]

/-- Znikają obie dywergencje ważone. Dla `E` jest to prawo Gaussa. -/
theorem layer_iter_gauss (h : d ≠ b) (w : Stratified d b e p ne np) (dt : ℝ)
    (s : Row (n d) × Row (n d)) (j : ℕ) :
    let r := (opticalYeeStep dt ne np)^[j] (liftState d b s)
    opticalGauss ne r.1 = 0 ∧ opticalGauss ne r.2 = 0 := by
  dsimp only
  rw [layer_iter h w]
  exact ⟨liftField_gauss h w.electric _, liftField_gauss h w.electric _⟩

end SeedCore.V5.B5Shapiro
