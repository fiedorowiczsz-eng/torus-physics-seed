import SeedCore.L0_RayActionAndPhaseSymmetry
import SeedCore.L2_Memory240

/-!
# Fala 30B · I.4 · jedna orbita a wspólna historia

R34 mierzy amplitudy w jednej orbicie Q przy niezerowej tarczy.
R72 dopuszcza dowolne przygotowania i cały wspólny ciąg różnych operatorów.
Dekoder widzi kolejne współrzędne kierunku. Nie czyta fazy reprezentanta
ani odrębnego rejestru pamięci.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace SeedCore.L2_DirectionHistoryMemory

open SeedCore.L0_Seed SeedCore.L0_RayActionAndPhaseSymmetry SeedCore.L2_Memory240

/-- R34. Równe odczyty żywej tarczy w jednej orbicie Q pozostawiają jedynie
znak. Kąt może być dowolny, również poza próbkowaniem π/n. -/
theorem two_at_dial (w : ℝ) (u : SeedPair) (live : blochC u ≠ 0) (j : ℕ) :
    blochC ((Q w)^[j] u) = blochC u ↔ (Q w)^[j] u = u ∨ (Q w)^[j] u = -u := by
  have re (x : ℝ) : (rot x).re = Real.cos x := by
    simp only [rot, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have im (x : ℝ) : (rot x).im = Real.sin x := by
    simp only [rot, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
  rw [iterate_Q]
  constructor
  · intro h
    rw [Q_advances_blochC] at h
    have e : rot (j*w)^2 = 1^2 := by
      rw [one_pow]
      exact mul_right_cancel₀ live (h.trans (one_mul _).symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with a|a
    · left
      have c := congrArg Complex.re a
      have s := congrArg Complex.im a
      rw [re] at c
      rw [im] at s
      unfold Q
      rw [c,s]
      apply Prod.ext <;> simp
    · right
      have c := congrArg Complex.re a
      have s := congrArg Complex.im a
      rw [re] at c
      rw [im] at s
      unfold Q
      rw [c,s]
      apply Prod.ext <;> simp
  · rintro (e|e)
    · rw [e]
    · rw [e]
      have h : ray u = ray (-u) := (ray_iff_phase _ _).mpr ⟨-1, by simp, by simp⟩
      exact congrArg Prod.snd h.symm

/-- R34. Po jednym obiegu próbkowania π/n znak rzeczywiście się odwraca. -/
theorem flip_at_lap {n : ℕ} (hn : n ≠ 0) (u : SeedPair) (j : ℕ) :
    (Q (Real.pi/n))^[j+n] u = - (Q (Real.pi/n))^[j] u := by
  rw [add_comm,Function.iterate_add_apply,iterate_Q,
    mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by exact_mod_cast hn)]
  apply Prod.ext <;> simp [Q]

/-- R34. Obserwator niewrażliwy na znak widzi jeden wynik w chwilach powrotu. -/
theorem no_invariant_bit {B : Type*} (w : ℝ) (u : SeedPair) (live : blochC u ≠ 0)
    (read : SeedPair → B) (blind : ∀ v, read (-v)=read v) (j : ℕ)
    (returning : blochC ((Q w)^[j] u) = blochC u) :
    read ((Q w)^[j] u) = read u := by
  rcases (two_at_dial w u live j).mp returning with e|e
  · rw [e]
  · rw [e,blind]

/-- R34. Nawet przy dostępie do znaku nie da się wpisać dwóch bitów na jednej orbicie Q. -/
theorem no_four_writes (w : ℝ) (u : SeedPair) (live : blochC u ≠ 0)
    (read : SeedPair → HistoryBits) :
    ¬ ∀ b, ∃ j, blochC ((Q w)^[j] u) = blochC u ∧ read ((Q w)^[j] u) = b := by
  intro h
  obtain ⟨j,hj,e⟩ := h (!(read u).1, !(read (-u)).2)
  rcases (two_at_dial w u live j).mp hj with eq|eq
  · rw [eq] at e
    simpa using congrArg Prod.fst e
  · rw [eq] at e
    simpa using congrArg Prod.snd e

-- R72. Dopuszczamy ciąg g₀,g₁,…, wspólny dla wszystkich przygotowań.
def state (g : ℕ → SeedPair → SeedPair) (u : SeedPair) : ℕ → SeedPair
  | 0 => u
  | t+1 => g t (state g u t)
def record (g : ℕ → SeedPair → SeedPair) (u : SeedPair) (t : ℕ) := ray (state g u t)

/-- R72. Wystarcza spotkanie w jednej chwili, również późniejszej niż start. -/
theorem record_rigid {g : ℕ → SeedPair → SeedPair} (h : ∀ k, PreservesPair (g k))
    (u v : SeedPair) (j : ℕ) (hit : record g u j = record g v j) :
    record g u = record g v := by
  have e (k : ℕ) : chordSq (state g u k) (state g v k) = chordSq u v := by
    induction k with
    | zero => rfl
    | succ k ih => rw [state,state,chord_isometry (h k),ih]
  have z := (chord_zero_iff _ _).mpr hit
  rw [e] at z
  funext k
  exact (chord_zero_iff _ _).mp ((e k).trans z)

/-- R72. Przy tych samych N i C jedyne możliwe historie to historie u i J u. -/
theorem at_most_two_records {g : ℕ → SeedPair → SeedPair} (h : ∀ k, PreservesPair (g k))
    (u v : SeedPair) (hn : normSq v = normSq u) (hc : blochC v = blochC u) :
    record g v = record g u ∨ record g v = record g (J u) := by
  rcases r72_single_ray_at_most_two u v hn hc with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl (record_rigid h v u 0 (Prod.ext a b))
  · exact Or.inr (record_rigid h v (J u) 0 (Prod.ext a b))

/-- R72. Cała historia jako funkcja odczytu początkowego. Wybór reprezentanta
nie wpływa na wynik dzięki zachowaniu interwału. -/
theorem history_factors {g : ℕ → SeedPair → SeedPair} (h : ∀ k, PreservesPair (g k)) :
    ∃ trace : (ℝ × ℂ) → ℕ → ℝ × ℂ, ∀ u, trace (ray u) = record g u := by
  classical
  refine ⟨fun p => if e : ∃ v, ray v = p then record g e.choose else 0, fun u => ?_⟩
  have e : ∃ v, ray v = ray u := ⟨u,rfl⟩
  simp only [dite_eq_left e]
  exact record_rigid h _ _ 0 e.choose_spec

/-- R72. Każdy dekoder historii kierunków da się złożyć z odczytem w chwili 0. -/
theorem no_two_bits_on_history {g : ℕ → SeedPair → SeedPair} (h : ∀ k, PreservesPair (g k))
    (u : SeedPair) (decode : (ℕ → ℝ × ℂ) → HistoryBits) :
    ¬ ∀ b, ∃ v, normSq v = normSq u ∧ blochC v = blochC u ∧ decode (record g v) = b := by
  obtain ⟨trace,eq⟩ := history_factors h
  intro t
  apply r72_no_two_bits_on_single_dial u (decode ∘ trace)
  intro b
  obtain ⟨v,hv,hc,he⟩ := t b
  exact ⟨v,hv,hc,(congrArg decode (eq v)).trans he⟩

-- R72. Ten krok potrafi użyć fazy reprezentanta.
def phaseSwitch (u : SeedPair) : SeedPair := if u.1.re < 0 then J u else u
def readSigns (s : ℕ → ℝ × ℂ) : Bool × Bool :=
  (decide (0 < (s 0).1), decide (0 < (s 1).1))

/-- R72. Reguła ze sprzężeniem zwrotnym z fazy zachowuje N i C. -/
theorem switch_preserves (u : SeedPair) :
    normSq (phaseSwitch u) = normSq u ∧ blochC (phaseSwitch u) = blochC u := by
  unfold phaseSwitch
  split
  · exact ⟨J_preserves_normSq u, J_fixes_blochC u⟩
  · exact ⟨rfl,rfl⟩

/-- R72. Wspólne dane początkowe czterech przygotowań. -/
theorem fixed_preparation : normSq (1,2)=5 ∧ blochC (1,2) = -3 := by
  norm_num [normSq,blochC, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- R72. Wystarczają odczyty znaków X w chwilach 0 i 1. -/
theorem four_words :
    ∀ b : Bool × Bool, ∃ v, normSq v = normSq (1,2) ∧ blochC v = blochC (1,2) ∧
        readSigns (record (fun _ => phaseSwitch) v) = b := by
  rintro ⟨i,j⟩
  cases i <;> cases j
  · use (1,-2)
    norm_num [readSigns,record,state,ray,phaseSwitch,normSq,blochX,blochC,
      Complex.star_def, Complex.mul_re, Complex.mul_im]
  · use (-1,2)
    norm_num [readSigns,record,state,ray,phaseSwitch,normSq,blochC,J_negates_blochX]
    norm_num [blochX,Complex.star_def,Complex.mul_re,Complex.mul_im]
  · use (-1,-2)
    norm_num [readSigns,record,state,ray,phaseSwitch,normSq,blochC,J_negates_blochX]
    norm_num [blochX,Complex.star_def,Complex.mul_re,Complex.mul_im]
  · use (1,2)
    norm_num [readSigns,record,state,ray,phaseSwitch,normSq,blochX,blochC,
      Complex.star_def, Complex.mul_re, Complex.mul_im]

/-- R72. Przełącznik fazowy narusza warunek dla par. -/
theorem interval_failure : ¬ PreservesPair phaseSwitch := by
  intro h
  exact no_two_bits_on_history (g := fun _ => phaseSwitch) (fun _ => h) (1,2) readSigns four_words

/-- R72. Przygotowania (1,2) i (−1,−2) zaczynają z tym samym promieniem.
Po kroku ich interwał rośnie z 0 do 64. -/
theorem switch_separates :
    scalarInterval (1,2) (-1,-2) = 0 ∧
    scalarInterval (phaseSwitch (1,2)) (phaseSwitch (-1,-2)) = 64 := by
  norm_num [scalarInterval,canonicalWedge,phaseSwitch,J,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.star_def,Complex.mul_re,Complex.mul_im]

/-- R72. Jeden wspólny operator, cztery słowa. Same N i C nie wystarczają. -/
theorem four_words_counterexample :
    (∀ v, normSq (phaseSwitch v) = normSq v ∧ blochC (phaseSwitch v) = blochC v) ∧
    ¬ PreservesPair phaseSwitch ∧
    ∀ b : HistoryBits, ∃ v, normSq v = 5 ∧ blochC v = -3 ∧
      readSigns (record (fun _ => phaseSwitch) v) = b := by
  refine ⟨switch_preserves,interval_failure,fun b => ?_⟩
  obtain ⟨v,h,k,e⟩ := four_words b
  exact ⟨v,h.trans fixed_preparation.1,k.trans fixed_preparation.2,e⟩

def normalize (p : ℝ × ℂ) : ℝ × ℝ × ℝ :=
  let r := Real.sqrt (p.1^2 + ‖p.2‖^2)
  (p.1/r,p.2.im/r,p.2.re/r)

/-- R72. Normalizacja jest określona na każdym niezerowym stanie. -/
theorem unit_direction (u : SeedPair) (hu : 0 < normSq u) :
    let p := normalize (ray u)
    p.1^2 + p.2.1^2 + p.2.2^2 = 1 := by
  simp only [normalize,ray,bloch_radius_identity,Real.sqrt_sq hu.le,div_pow,← add_div]
  apply (div_eq_iff (pow_ne_zero 2 hu.ne')).mpr
  rw [one_mul,← bloch_radius_identity,← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- R72. To samo ograniczenie dla dekodera jednostkowych kierunków XYZ.
Dla u = 0 normalizacja Lean daje umownie zero. -/
theorem normalized_no_two_bits {g : ℕ → SeedPair → SeedPair}
    (h : ∀ k, PreservesPair (g k)) (u : SeedPair) (decode : (ℕ → ℝ × ℝ × ℝ) → HistoryBits) :
    ¬ ∀ b, ∃ v, normSq v = normSq u ∧ blochC v = blochC u ∧
      decode (normalize ∘ record g v) = b :=
  no_two_bits_on_history h u (fun trace => decode (normalize ∘ trace))

/-- R72. Bez zachowania interwału cztery słowa pozostają rozróżnialne
również po normalizacji wszystkich odczytów do sfery jednostkowej. -/
theorem normalized_four_words (b : HistoryBits) :
    ∃ v, normSq v = 5 ∧ blochC v = -3 ∧
      let d := normalize ∘ record (fun _ => phaseSwitch) v
      (∀ k, (d k).1^2 + (d k).2.1^2 + (d k).2.2^2 = 1) ∧
      (decide (0 < (d 0).1), decide (0 < (d 1).1)) = b := by
  obtain ⟨v,hv,hc,he⟩ := four_words_counterexample.2.2 b
  let g : ℕ → SeedPair → SeedPair := fun _ => phaseSwitch
  have hn (k : ℕ) : normSq (state g v k) = 5 := by
    induction k with
    | zero => exact hv
    | succ k ih => exact (switch_preserves _).1.trans ih
  have hp (k : ℕ) : 0 < normSq (state g v k) := by rw [hn]; norm_num
  have sign (k : ℕ) :
      0 < (normalize (record g v k)).1 ↔ 0 < (record g v k).1 := by
    simp only [normalize,record,ray,bloch_radius_identity,Real.sqrt_sq (hp k).le]
    exact div_pos_iff_of_pos_right (hp k)
  refine ⟨v,hv,hc,fun k => unit_direction _ (hp k),?_⟩
  change (decide (0 < (normalize (record g v 0)).1),
    decide (0 < (normalize (record g v 1)).1)) = b
  simp only [sign]
  exact he

#print axioms SeedCore.L2_DirectionHistoryMemory.state
#print axioms SeedCore.L2_DirectionHistoryMemory.record
#print axioms SeedCore.L2_DirectionHistoryMemory.phaseSwitch
#print axioms SeedCore.L2_DirectionHistoryMemory.readSigns
#print axioms SeedCore.L2_DirectionHistoryMemory.normalize
#print axioms two_at_dial
#print axioms flip_at_lap
#print axioms no_invariant_bit
#print axioms no_four_writes
#print axioms record_rigid
#print axioms at_most_two_records
#print axioms history_factors
#print axioms no_two_bits_on_history
#print axioms switch_preserves
#print axioms fixed_preparation
#print axioms four_words
#print axioms interval_failure
#print axioms switch_separates
#print axioms four_words_counterexample
#print axioms unit_direction
#print axioms normalized_no_two_bits
#print axioms normalized_four_words

end SeedCore.L2_DirectionHistoryMemory
