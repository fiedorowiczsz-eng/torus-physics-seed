import SeedCore.V5.YangMills.B1RestrictReconstruction
import SeedCore.V5.YangMills.B1RestrictVelocity
import SeedCore.V5.YangMills.B1RestrictWilson

/-!
# Domknięta dynamika osiowa bez potencjału rzeczywistego w stanie

Do łączy, pędu i fermionów dokładamy jedynie rzeczywisty strumień.
Równania są lokalne i nie wymagają wyboru gałęzi w czasie. Ich zgodność
z rozwiązaniami L5 dowodzimy, odtwarzając potencjał przez całkowanie E.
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


variable {n : Fin 3 → ℕ} {u : SeedPair} {m r gY q : ℝ}

structure FieldState (n : Fin 3 → ℕ) where
  psi : DoubletField n
  links : NonAbelianLinks n 2
  electric : LinkArray n
  field : Faces n

theorem FieldState.equal {y z : FieldState n} (hp : y.psi = z.psi) (hu : y.links = z.links)
    (he : y.electric = z.electric) (hf : y.field = z.field) : y = z := by
  cases y
  cases z
  congr

variable [∀ a, NeZero (n a)]

def observe (u : SeedPair) (q : ℝ) (s : JRState n) : FieldState n :=
  ⟨s.1,embed u q s.2.1,s.2.2,flux s.2.1⟩

/-- Kryteria sprawdzalne na samym stanie. W przypadku neutralnym wszystkie
łącza w obrazie osadzenia są tożsamościami. -/
def validField (u : SeedPair) (q : ℝ) (z : FieldState n) : Prop :=
  (∀ a x, IsSU2Mat (z.links a x) ∧
    z.links a x * blochHiggs u * (z.links a x)ᴴ = blochHiggs u) ∧
  (q = 0 → z.links = embed u q 0) ∧
  (∀ a b x, plaquette z.links a b x = hopfRot (q * z.field a b x) u) ∧
    closedFaces z.field ∧ zeroMeans z.field

theorem valid_observe (hu : normSq u = 1) (q : ℝ) (s : JRState n) :
    validField u q (observe u q s) := by
  refine ⟨embed_stabilizes hu q s.2.1,?_,plaquette_embed hu q s.2.1,
    flux_closed s.2.1,flux_zeroMeans s.2.1⟩
  rintro rfl
  funext a x
  simp [observe, embed]

theorem validField_iff (hu : normSq u = 1) (q : ℝ) (z : FieldState n) :
    validField u q z ↔ ∃ B, embed u q B = z.links ∧ flux B = z.field := by
  constructor
  · rintro ⟨hU,h₀,hF,hc,hm⟩
    by_cases hq : q = 0
    · obtain ⟨A,hA⟩ := (flux_range_iff _).mpr ⟨hc,hm⟩
      refine ⟨A,?_,hA⟩
      rw [h₀ hq,hq]
      funext a x
      simp [embed]
    · exact (prescribed_flux_iff hu hq hU z.field).mpr ⟨hF,hc,hm⟩
  · rintro ⟨B,hB,hF⟩
    have he : z = observe u q (z.psi,B,z.electric) := FieldState.equal rfl hB.symm rfl hF.symm
    rw [he]
    exact valid_observe hu q _

/-- Równania JR, ruch łączy, prawo Faradaya i równanie Ampère'a.
Żadne z równań nie odwołuje się do potencjału na nakryciu. -/
def fieldMotion (u : SeedPair) (m r gY q : ℝ) (z : ℝ → FieldState n) : Prop :=
  jrEvolution m r gY (fun t => (z t).links) (fun _ _ => blochHiggs u) (fun t => (z t).psi) ∧
  axialMotion u q (fun t => (z t).links) (fun t => (z t).electric) ∧
  (∀ t a b x, HasDerivAt (fun s => (z s).field a b x) (-flux (z t).electric a b x) t) ∧
  ∀ t a x, HasDerivAt (fun s => (z s).electric a x)
    (coDiv (z t).field a x - jrChargeCurrent u r q (z t).links (z t).psi a x) t

theorem observe_motion (hu : normSq u = 1) {s : ℝ → JRState n} (hd : follows u m r gY q s) :
    fieldMotion u m r gY q (fun t => observe u q (s t)) := by
  refine ⟨hd.1,motion_of_velocity hu q hd.2.1,?_,hd.2.2⟩
  intro t a b x
  have hh := flux_derivative (A := fun y => (s y).2.1) (D := -(s t).2.2) (hd.2.1 t) a b x
  rw [flux_neg] at hh
  exact hh

theorem faraday_unique {A E : ℝ → LinkArray n} {B : ℝ → Faces n}
    (h₀ : flux (A 0) = B 0)
    (hA : ∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t)
    (hB : ∀ t a b x, HasDerivAt (fun s => B s a b x) (-flux (E t) a b x) t) (t : ℝ) :
    flux (A t) = B t := by
  funext a b x
  have hh (s) : HasDerivAt (fun y => flux (A y) a b x - B y a b x) 0 s := by
    have hf := flux_derivative (A := A) (D := -E s) (hA s) a b x
    rw [flux_neg] at hf
    exact (hf.fun_sub (hB s a b x)).congr_deriv (sub_self _)
  have he := is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt)
    (fun s => (hh s).deriv) t 0
  rw [h₀, sub_self] at he
  exact sub_eq_zero.mp he

/-- Dowolny reprezentant zgodnego stanu początkowego wyznacza dokładnie
jedną trajektorię L5 dającą zadane pola. Obejmuje również q = 0. -/
theorem field_lift (hu : normSq u = 1) {z : ℝ → FieldState n}
    (hd : fieldMotion u m r gY q z) {B : LinkArray n}
    (hU : embed u q B = (z 0).links) (hF : flux B = (z 0).field) :
    ∃! s : ℝ → JRState n, s 0 = ((z 0).psi,B,(z 0).electric) ∧ follows u m r gY q s ∧
      ∀ t, observe u q (s t) = z t := by
  let E := fun t => (z t).electric
  have hc : Continuous E := continuous_pi fun a => continuous_pi fun x =>
    continuous_iff_continuousAt.mpr fun t => (hd.2.2.2 t a x).continuousAt
  let A := liftedPotential B E
  have h₀ : A 0 = B := liftedPotential_start _ _
  have ha := liftedPotential_rate B hc
  have he : ∀ t, embed u q (A t) = (z t).links :=
    embed_follows_motion hu hd.2.1 ((congrArg (embed u q) h₀).trans hU) ha
  have hf : ∀ t, flux (A t) = (z t).field :=
    faraday_unique (B := fun s => (z s).field) ((congrArg flux h₀).trans hF) ha hd.2.2.1
  let s : ℝ → JRState n := fun t => ((z t).psi,A t,E t)
  have hs : s 0 = ((z 0).psi,B,(z 0).electric) := by simp only [s, h₀, E]
  have hs' : follows u m r gY q s := by
    refine ⟨?_,ha,?_⟩
    · simp only [s,he]
      exact hd.1
    · intro t a x
      simp only [s,magnetic,he,hf]
      exact hd.2.2.2 t a x
  refine ⟨s,⟨hs,hs',fun t => FieldState.equal rfl (he t) rfl (hf t)⟩,?_⟩
  rintro y ⟨hy,hy',_⟩
  exact (embeddedJRMaxwell_global hu m r gY q _).unique ⟨hy,hy'⟩ ⟨hs,hs'⟩

end SeedCore.V5.B1Restrict
