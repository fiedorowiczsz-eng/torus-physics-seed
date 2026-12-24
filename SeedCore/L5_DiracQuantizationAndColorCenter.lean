import SeedCore.L5_BargmannChargeAndTwistedJR
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import SeedCore.L0_SU2Characterization
import SeedCore.L5_SU3YangMillsDynamics

/-!
# Ładunek monopola, jednoznaczność fazy i centrum SU(3)

`Monopol.unit_charge` realizuje jednostkowy ładunek na `torus3` przy
niezerowych iloczynach t’Hoofta. `Probe` nakłada dodatkowy warunek
jednoznaczności fazy dla wszystkich takich konfiguracji. Przy `g₀, ℏ ≠ 0`
jest on równoważny `q = z ℏ / (2 g₀)` dla pewnego `z : ℤ`. Sam ładunek
magnetyczny nie wymusza tej przesłanki. Wyniki `L5_SolitonNoGo` dotyczące
ciągłej rodziny ładunków klasycznych pozostają w mocy.

W podanym układzie ładunków równanie sześcienne zależy od mieszanego.
Dla trzech kolorów otrzymujemy `y = 1/6`. Zgodność faz trypletu o wagach
`2/3` i `-1/3` korzysta z dodatkowej drogi `C` do centrum SU(3).
Kolor jest osobnym czynnikiem grupowym, SU(3) ⊄ SU(2).
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_DiracQuantizationAndColorCenter

/-! ## Okres fazy i równania anomalii w ustalonym układzie ładunków -/

namespace Ladunek

open SeedCore.L0_Seed (SeedPair)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian SeedCore.L5_THooftProjectionAndDirac1D
open SeedCore.L5_BargmannChargeAndTwistedJR

def phase (w φ : ℝ) : ℂ := Complex.exp (Complex.I * ((w * φ : ℝ) : ℂ))
def Good (w : ℝ) : Prop := Function.Periodic (phase w) (2*Real.pi)

/-- Okres `2π` fazy jest równoważny całkowitości wagi. -/
theorem quantize (w : ℝ) : Good w ↔ ∃ z : ℤ, w = z := by
  constructor
  · intro h
    have h0 := h 0
    simp only [phase,zero_add,mul_zero,Complex.ofReal_zero,Complex.exp_zero,
      Complex.exp_eq_one_iff] at h0
    obtain ⟨z,hz⟩ := h0
    refine ⟨z,?_⟩
    have h' : (w * (2 * Real.pi) : ℝ) = (z : ℝ) * (2 * Real.pi) := by
      apply Complex.ofReal_injective
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [hz]
      push_cast
      ring
    exact mul_right_cancel₀ (by positivity : 2*Real.pi ≠ 0) h'
  · rintro ⟨z,rfl⟩ φ
    unfold phase
    rw [show Complex.I * (((z : ℝ) * (φ + 2 * Real.pi) : ℝ) : ℂ) =
        Complex.I * (((z : ℝ) * φ : ℝ) : ℂ) + (z : ℂ) * (2 * Real.pi * Complex.I)
        by push_cast; ring,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem charge_lattice (q g ℏ : ℝ) (hg : g ≠ 0) (hh : ℏ ≠ 0) :
    Good (2*q*g/ℏ) ↔ ∃ z : ℤ, q = (z : ℝ)*ℏ/(2*g) := by
  rw [quantize]
  refine exists_congr fun z => ?_
  constructor <;> intro he <;> field_simp at he ⊢ <;> linarith

theorem down_quark (e g ℏ : ℝ) :
    Good (2*(-e/3)*g/ℏ) ↔ ∃ z : ℤ, 2*e*g/ℏ = 3*(z:ℝ) := by
  rw [quantize]
  have hid : 2*(-e/3)*g/ℏ = -(2*e*g/ℏ)/3 := by ring
  rw [hid]
  constructor <;> rintro ⟨z,hz⟩ <;> refine ⟨-z,?_⟩ <;> push_cast <;> linarith

theorem mismatch (e g ℏ : ℝ) (h : 2*e*g/ℏ = 1) : ¬ Good (2*(-e/3)*g/ℏ) := by
  rw [down_quark, h]
  rintro ⟨z,hz⟩
  have he : (1:ℤ) = 3*z := by exact_mod_cast hz
  omega

/-- Ładunek topologiczny `m` może być zerowy. Jednostkę `g₀` podajemy niezależnie. -/
theorem with_monopole {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
    (U : NonAbelianLinks n 2) (u : Sites n → SeedPair)
    (he : ∀ a y, tHooftInner U u a y ≠ 0) (x : Sites n) (q g₀ ℏ : ℝ) :
    ∃ m : ℤ, bargmannMonopoleCharge U u x = m ∧
       (Good (2*q*(g₀*bargmannMonopoleCharge U u x)/ℏ) ↔
         ∃ z : ℤ, (2*q*g₀/ℏ)*(m:ℝ) = z) := by
  obtain ⟨m,hm⟩ := (bargmannMonopoleCharge_eq_tHooft U u he x).2.1
  refine ⟨m,hm,?_⟩
  rw [hm,quantize,show 2*q*(g₀*(m:ℝ))/ℏ = 2*q*g₀/ℏ * (m:ℝ) by ring]

def mixed (n y : ℝ) := -1/2 + n*y
def cubic (n y : ℝ) := 2*(-1/2:ℝ)^3 + 1 + n*(2*y^3 + (-(y+1/2))^3 + (-(y-1/2))^3)

/-- W tej parametryzacji drugie równanie nie daje niezależnego ograniczenia. -/
theorem dependence (n y : ℝ) : cubic n y = -(3/2)*mixed n y := by unfold cubic mixed; ring

theorem anomaly (n y : ℝ) (hn : 0 < n) :
    (mixed n y = 0 ∧ cubic n y = 0) ↔ y = 1/(2*n) := by
  rw [dependence]
  unfold mixed
  constructor
  · rintro ⟨h,_⟩
    field_simp
    linarith
  · intro h
    rw [h]
    constructor <;> field_simp <;> ring

end Ladunek

/-! ## Regularne osadzenie i warunek sondy na wszystkich kostkach torusa -/

namespace Monopol

open SeedCore.L5_DiracQuantizationAndColorCenter.Ladunek
open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_MonopoleChargeBianchi SeedCore.L5_MonopoleBianchiBridge
open SeedCore.L5_THooftProjectionAndDirac1D SeedCore.L5_THooftProjectorAndResidualU1
open SeedCore.L5_BargmannChargeAndTwistedJR

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def embed (A : LinkArray n) : NonAbelianLinks n 2 := fun a x => SeedCore.L0_SU2Characterization.U (fourierPhase (A a x)) 0
def north (n : Fin 3 → ℕ) : Sites n → SeedPair := fun _ => (1,0)

omit [∀ a, NeZero (n a)] in
theorem su2 (A : LinkArray n) (a : Fin 3) (x : Sites n) : IsSU2Mat (embed A a x) := by
  apply SeedCore.L0_SU2Characterization.matrix_ok
  rw [zero_mul,add_zero,mul_comm,fourierPhase_eq,rot_star_mul_self]

theorem inner (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    tHooftInner (embed A) (north n) a x = fourierPhase (A a x) := by
  simp [embed, SeedCore.L0_SU2Characterization.U, north,tHooftInner,pairInner,spinorAct,linearStep]

theorem regular (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    tHooftInner (embed A) (north n) a x ≠ 0 := by
  rw [inner]
  exact Complex.exp_ne_zero _

theorem lift_charge (A : LinkArray n) (x : Sites n) :
    bargmannMonopoleCharge (embed A) (north n) x = latticeMonopoleCharge A x := by
  rw [(bargmannMonopoleCharge_eq_tHooft _ _ (regular A) x).1]
  let k := fun (a : Fin 3) (y : Sites n) => -toIocDiv Real.two_pi_pos (-Real.pi) (A a y)
  have he : tHooftLinkPhase (embed A) (north n) =
      fun a y => A a y + ((0 : Sites n → ℝ) (after a y) - (0 : Sites n → ℝ) y) +
        (k a y : ℝ) * (2 * Real.pi) := by
    funext a y
    simp only [tHooftLinkPhase,inner,fourierPhase,Complex.arg_exp,Complex.mul_im,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,Complex.ofReal_re,Pi.zero_apply,
      sub_self,k,Int.cast_neg]
    have hh := sub_red (A a y)
    unfold red at hh
    linarith
  rw [he]
  exact latticeMonopoleCharge_gradient_shift A 0 k x

/-- Świadek na `torus3` ma regularne łącza i ładunek +1 w kostce 0. -/
theorem unit_charge :
    ∃ U : NonAbelianLinks torus3 2, (∀ a x, IsSU2Mat (U a x)) ∧
      (∀ a x, tHooftInner U (north torus3) a x ≠ 0) ∧
      bargmannMonopoleCharge U (north torus3) 0 = 1 := by
  let A := seedLinkPhase torusHedgehog
  exact ⟨embed A,su2 A,regular A,(lift_charge A 0).trans torusHedgehog_charge_zero_eq_one⟩

def Probe (w : ℝ) : Prop :=
  ∀ (U : NonAbelianLinks torus3 2) (u : Sites torus3 → SeedPair),
    (∀ a x, IsSU2Mat (U a x)) → (∀ a x, tHooftInner U u a x ≠ 0) →
      ∀ x, Good (w * bargmannMonopoleCharge U u x)

theorem all_probes (w : ℝ) : Probe w ↔ ∃ z : ℤ, w = z := by
  constructor
  · intro h
    obtain ⟨U,hu,hr,hm⟩ := unit_charge
    have hh := h U _ hu hr 0
    rwa [hm,mul_one,quantize] at hh
  · rintro ⟨z,rfl⟩ U u _ hr x
    obtain ⟨k,hk⟩ := (bargmannMonopoleCharge_eq_tHooft U u hr x).2.1
    rw [quantize,hk]
    exact ⟨z*k, by push_cast; rfl⟩

/-- Jednoznaczność fazy w `Probe` jest dodatkowym postulatem dla sprzężenia sondy. -/
theorem probe_lattice (q g ℏ : ℝ) (hg : g ≠ 0) (hh : ℏ ≠ 0) :
    Probe (2*q*g/ℏ) ↔ ∃ z : ℤ, q = (z : ℝ)*ℏ/(2*g) := by
  rw [all_probes, ← quantize,charge_lattice q g ℏ hg hh]

end Monopol

/-! ## Wybrana droga w SU(3) i zgodność faz trypletu -/

namespace Kolor

open SeedCore.L5_DiracQuantizationAndColorCenter.Ladunek Matrix
open SeedCore.L5_SU3YangMillsDynamics

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ
def wt : Fin 3 → ℝ := ![1/3,1/3,-2/3]
def C (t : ℝ) : M3 := diagonal fun i => phase (wt i) t
def ζ : ℂ := phase (1/3) (2*Real.pi)
def colored (w t : ℝ) : M3 := phase w t • C t

theorem freq (a b t : ℝ) : phase a t * phase b t = phase (a+b) t := by
  simp only [phase,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ang (w t s : ℝ) : phase w (t+s) = phase w t * phase w s := by
  simp only [phase,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem zeroAngle (w : ℝ) : phase w 0 = 1 := by simp [phase]

theorem zeroFreq (t : ℝ) : phase 0 t = 1 := by simp [phase]

theorem conjPhase (w t : ℝ) : star (phase w t) = phase (-w) t := by
  unfold phase
  rw [Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  push_cast
  ring

theorem isColor (t : ℝ) : IsSU3Mat (C t) := by
  have adj : (C t)ᴴ = diagonal fun i => phase (-(wt i)) t := by
    ext i j : 2
    by_cases h : i = j
    · subst j
      simp only [C,conjTranspose_apply,diagonal_apply_eq,conjPhase]
    · simp [C,conjTranspose_apply,h,Ne.symm h]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [adj,C,diagonal_mul_diagonal]
    simp only [freq,neg_add_cancel,zeroFreq,diagonal_one]
  · rw [adj,C,diagonal_mul_diagonal]
    simp only [freq,add_neg_cancel,zeroFreq,diagonal_one]
  · rw [C,det_diagonal,Fin.prod_univ_three,freq,freq]
    have h : wt 0 + wt 1 + wt 2 = 0 := by norm_num [wt]
    rw [h,zeroFreq]

theorem hom (t s : ℝ) : C (t+s) = C t * C s := by
  simp only [C,diagonal_mul_diagonal,ang]

theorem unit : C 0 = 1 := by simp only [C,zeroAngle,diagonal_one]

theorem endpoint (w : ℝ) : phase w (2*Real.pi) = 1 ↔ ∃ z : ℤ, w = z := by
  rw [← quantize]
  constructor
  · intro h t
    rw [ang,h,mul_one]
  · intro h
    simpa only [zero_add,zeroAngle] using h 0

theorem order : ζ^3 = 1 ∧ ζ ≠ 1 := by
  constructor
  · unfold ζ
    rw [pow_succ,sq,freq,freq,endpoint]
    exact ⟨1,by norm_num⟩
  · intro h
    obtain ⟨z,hz⟩ := (endpoint (1/3)).mp h
    have h' : (1:ℤ) = 3*z := by
      exact_mod_cast (show (1:ℝ) = 3*(z:ℝ) by linarith)
    omega

theorem central_end : C (2*Real.pi) = ζ • (1:M3) := by
  have h : ∀ i, phase (wt i) (2*Real.pi) = ζ := by
    intro i
    fin_cases i
    · rfl
    · rfl
    · change phase (-2/3) _ = _
      rw [show (-2/3:ℝ) = 1/3 + (-1) by norm_num,← freq]
      have h := (endpoint (-1)).mpr ⟨-1, by norm_num⟩
      rw [h,mul_one]
      rfl
  ext i j : 2
  by_cases he : i = j
  · subst j
    simp [C,h]
  · simp [C,he]

/-- Wybrana droga koloru przesuwa kryterium całkowitości o 1/3. -/
theorem criterion (w : ℝ) :
    Function.Periodic (colored w) (2*Real.pi) ↔ ∃ z : ℤ, w+1/3 = z := by
  have h (t : ℝ) :
      colored w (t+2*Real.pi) = phase (w+1/3) (2*Real.pi) • colored w t := by
    rw [colored,colored,ang,hom,central_end,mul_smul_comm,mul_one,smul_smul,
      smul_smul,← freq]
    unfold ζ
    apply congrArg (fun z : ℂ => z • C t)
    ring
  rw [← endpoint]
  constructor
  · intro hp
    have hz := hp 0
    rw [h] at hz
    have hv : colored w 0 = 1 := by rw [colored,unit,zeroAngle,one_smul]
    rw [hv] at hz
    have h00 := congrArg (fun A : M3 => A 0 0) hz
    simpa using h00
  · intro he t
    rw [h,he,one_smul]

theorem anomaly_and_colour (y : ℝ) :
    (mixed 3 y = 0 ∧ cubic 3 y = 0) →
      Function.Periodic (colored (y + 1/2)) (2*Real.pi) ∧
      Function.Periodic (colored (y - 1/2)) (2*Real.pi) ∧ Good (-1) := by
  intro ha
  have hy := (anomaly 3 y (by norm_num)).mp ha
  rw [hy,criterion,criterion,quantize]
  exact ⟨⟨1, by norm_num⟩,⟨0, by norm_num⟩,⟨-1, by norm_num⟩⟩

theorem path_cont : Continuous C := by
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  unfold phase
  fun_prop

open SeedCore.L0_Seed SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_MonopoleChargeBianchi
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_MonopoleBianchiBridge SeedCore.L5_THooftProjectionAndDirac1D
open SeedCore.L5_THooftProjectorAndResidualU1 SeedCore.L5_BargmannChargeAndTwistedJR

/-- W każdej kostce o ładunku `m` wybraną drogę koloru parametryzujemy przez `m t`. -/
def ColorProbe (w : ℝ) : Prop :=
  ∀ (U : NonAbelianLinks torus3 2) (u : Sites torus3 → SeedPair),
    (∀ a x, IsSU2Mat (U a x)) → (∀ a x, tHooftInner U u a x ≠ 0) →
      ∀ x, Function.Periodic (fun t => colored w (bargmannMonopoleCharge U u x * t)) (2*Real.pi)

theorem all_colours (w : ℝ) :
    ColorProbe w ↔ ∃ z : ℤ, w + 1/3 = z := by
  rw [← criterion]
  constructor
  · intro h
    obtain ⟨U,hu,hr,hm⟩ := Monopol.unit_charge
    simpa only [hm,one_mul] using h U _ hu hr 0
  · intro h U u _ hr x t
    obtain ⟨m,hm⟩ := (bargmannMonopoleCharge_eq_tHooft U u hr x).2.1
    dsimp only
    rw [hm,mul_add]
    exact h.int_mul m _

/-- Dla trzech kolorów warunek anomalii wystarcza do zgodności obu trypletów i singletu. -/
theorem multiplet (y : ℝ) (h : mixed 3 y = 0 ∧ cubic 3 y = 0) :
    ColorProbe (y + 1/2) ∧ ColorProbe (y - 1/2) ∧ Monopol.Probe (-1) := by
  rw [all_colours,all_colours,Monopol.all_probes, ← criterion, ← criterion, ← quantize]
  exact anomaly_and_colour y h

end Kolor

/-! ## Kontrola aksjomatów -/

#print axioms Ladunek.quantize
#print axioms Ladunek.charge_lattice
#print axioms Ladunek.down_quark
#print axioms Ladunek.mismatch
#print axioms Ladunek.with_monopole
#print axioms Ladunek.dependence
#print axioms Ladunek.anomaly
#print axioms Monopol.su2
#print axioms Monopol.inner
#print axioms Monopol.regular
#print axioms Monopol.lift_charge
#print axioms Monopol.unit_charge
#print axioms Monopol.all_probes
#print axioms Monopol.probe_lattice
#print axioms Kolor.freq
#print axioms Kolor.ang
#print axioms Kolor.zeroAngle
#print axioms Kolor.zeroFreq
#print axioms Kolor.conjPhase
#print axioms Kolor.isColor
#print axioms Kolor.hom
#print axioms Kolor.unit
#print axioms Kolor.endpoint
#print axioms Kolor.order
#print axioms Kolor.central_end
#print axioms Kolor.criterion
#print axioms Kolor.anomaly_and_colour
#print axioms Kolor.path_cont
#print axioms Kolor.all_colours
#print axioms Kolor.multiplet

end SeedCore.L5_DiracQuantizationAndColorCenter
