import SeedCore.L5_EmbeddedJRMaxwell

/-!
# Jednorodne dane zachowują zerowy strumień

Na dowolnej kracie komutacja z każdym przesunięciem jednostkowym
oraz jednoznaczność rozwiązania dają konkretną klasę danych startowych
z niezmiennie zerową rotacją, także przy przepływie energii między polami.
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

open SeedCore.L3_LatticeHodge (after_before_comm after_comm)
open SeedCore.L4_DiracWilsonWellPosed (diracMaxwell_global_well_posed)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m r q : ℝ}

def slide (b : Fin 3) (A : LinkArray n) : LinkArray n := fun a x => A a (after b x)

def slideState (b : Fin 3) (s : State n) : State n :=
  (fun x => s.1 (after b x), slide b s.2.1, slide b s.2.2)

theorem dw_slide (m r q : ℝ) (b : Fin 3) (P : DiracField n) (A : LinkArray n) (x : Sites n) :
    diracWilsonH m r q (slide b A) (fun y => P (after b y)) x =
      diracWilsonH m r q A P (after b x) := by
  simp only [diracWilsonH, weylKin, massWilsonOp, wilsonLap, covDiff, gridLink, slide,
    after_before_comm b, after_comm b]

theorem current_slide (r q : ℝ) (b : Fin 3) (P : DiracField n)
    (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    diracWilsonCurrent r q (slide b A) (fun y => P (after b y)) a x =
      diracWilsonCurrent r q A P a (after b x) := by
  simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
    gridLink, slide, after_comm b]

theorem flux_slide (b : Fin 3) (A : LinkArray n) (a c : Fin 3) (x : Sites n) :
    flux (slide b A) a c x = flux A a c (after b x) := by
  simp only [flux, slide, after_comm b]

theorem magnetic_slide (b : Fin 3) (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    magnetic (slide b A) a x = magnetic A a (after b x) := by
  simp only [magnetic, coDiv, diff, flux_slide, after_before_comm]

theorem slide_dynamics (b : Fin 3) {P : ℝ → DiracField n} {A E : ℝ → LinkArray n}
    (hd : DiracMaxwellDynamics m r q P A E) :
    DiracMaxwellDynamics m r q (fun t x => P t (after b x))
      (fun t => slide b (A t)) (fun t => slide b (E t)) := by
  refine ⟨?_,fun t a x => hd.2.1 t a (after b x),?_⟩
  · intro t x
    simp only [dw_slide]
    exact hd.1 t (after b x)
  · intro t a x
    rw [magnetic_slide, current_slide]
    exact hd.2.2 t a (after b x)

/-- Każda symetria translacyjna startu przechodzi na całą drogę. -/
theorem slide_persists {s : ℝ → State n} (hd : DiracMaxwellDynamics m r q
    (fun t => (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2))
    (b : Fin 3) (h₀ : slideState b (s 0) = s 0) (t : ℝ) :
    slideState b (s t) = s t := by
  have he : (fun y => slideState b (s y)) = s :=
    (diracMaxwell_global_well_posed m r q (s 0).1 (s 0).2.1 (s 0).2.2).unique
      ⟨h₀, slide_dynamics b hd⟩ ⟨rfl, hd⟩
  exact congrFun he t

theorem uniform_flux {A : LinkArray n} (h : ∀ b, slide b A = A) : flux A = 0 := by
  have he (a b : Fin 3) (x : Sites n) : A a (after b x) = A a x :=
    congrFun (congrFun (h b) a) x
  funext a b x
  rw [flux, he, he]
  simp

/-- Wystarczający warunek wyrażony wyłącznie przez dane startowe. -/
theorem homogeneous_flat {s : ℝ → State n} (hd : DiracMaxwellDynamics m r q
    (fun t => (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2))
    (h₀ : ∀ b, slideState b (s 0) = s 0) (t : ℝ) :
    flux (s t).2.1 = 0 ∧ flux (s t).2.2 = 0 := by
  have h (b) := slide_persists (s := s) hd b (h₀ b) t
  exact ⟨uniform_flux (fun b => congrArg (fun z : State n => z.2.1) (h b)),
    uniform_flux (fun b => congrArg (fun z : State n => z.2.2) (h b))⟩

end SeedCore.V5.B1Restrict
