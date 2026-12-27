import SeedCore.V5.Charge.ChargeCFundamental

/-!
# Izospin z krotnością Diraca

Komutant SU(2) na IsoSpinor to dokładnie JEDEN endomorfizm spinu
działający tak samo na obie linie. Samo SU(2) nie usuwa krotności
spinowej. Zakaz przeciwnych faz na całych liniach P i D jest mocniejszy,
bo dla przekształcenia działającego na liniach przez skalary wystarcza
nawet sama ekwiwariantność, bez zakładania liniowości.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix

abbrev Internal := Module.End ℂ IsoSpinor
abbrev SpinEnd := Module.End ℂ DiracSpinor

/-- Niezależność obu czynników iloczynu prostego w reprezentacji materii. -/
def ColourEquivariant (T : IsoSpinor → IsoSpinor) : Prop :=
  ∀ G, IsSU2Mat G → ∀ X, T (isoActSpinor G X) = isoActSpinor G (T X)

theorem spin_linear (F : SpinEnd) : SpinLinear F := by
  intro c d p v
  rw [map_add, map_smul, map_smul]

/-- Endomorfizm ograniczony do pierwszej linii, z rzutem na tę linię. -/
def firstBlock (T : Internal) : SpinEnd where
  toFun p := T ![p,0] 0
  map_add' p d := by
    have e : (![p+d,0] : IsoSpinor) = ![p,0] + ![d,0] := by
      funext i
      fin_cases i <;> simp
    rw [e, map_add]
    rfl
  map_smul' c p := by
    have e : (![c • p,0] : IsoSpinor) = c • ![p,0] := by
      funext i
      fin_cases i <;> simp
    rw [e, map_smul]
    rfl

theorem exchange_first (p : DiracSpinor) :
    isoActSpinor exchange ![p,0] = ![0,p] := by
  funext i
  fin_cases i <;> simp [actSpinor_apply, exchange]

theorem quarter_first (p : DiracSpinor) :
    isoActSpinor quarter ![p,0] = Complex.I • ![p,0] := by
  funext i
  fin_cases i <;> simp [actSpinor_apply, quarter, diag₂]

theorem equivariant_first {T : Internal} (h : ColourEquivariant T) (p : DiracSpinor) :
    T ![p,0] = ![firstBlock T p,0] := by
  have e := h _ quarter_su2 ![p,0]
  rw [quarter_first, map_smul] at e
  have e1 := congrFun e 1
  rw [Pi.smul_apply, actSpinor_apply, show quarter 1 0 = 0 from rfl,
    show quarter 1 1 = -Complex.I from rfl, zero_smul, zero_add] at e1
  have hi : Complex.I - -Complex.I ≠ 0 := by
    rw [sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hz : T ![p,0] 1 = 0 := (smul_eq_zero.mp
    (show (Complex.I - -Complex.I) • T ![p,0] 1 = 0 by rw [sub_smul, e1, sub_self])).resolve_left hi
  funext i
  fin_cases i
  · rfl
  · exact hz

theorem equivariant_spin {T : Internal} (h : ColourEquivariant T) (X : IsoSpinor) :
    T X = onSpin (firstBlock T) X := by
  have e : X = ![X 0,0] + ![0,X 1] := by
    funext i
    fin_cases i <;> simp
  have h2 : T ![0,X 1] = ![0,firstBlock T (X 1)] := by
    rw [← exchange_first, h _ exchange_su2, equivariant_first h, exchange_first]
  calc
    T X = T ![X 0,0] + T ![0,X 1] := (congrArg T e).trans (map_add T _ _)
    _ = _ := by
      rw [equivariant_first h, h2]
      funext i
      fin_cases i <;> simp [onSpin]

theorem colour_commutant (T : Internal) :
    ColourEquivariant T ↔ ∃! F : SpinEnd, ∀ X, T X = onSpin F X := by
  constructor
  · intro h
    refine ⟨firstBlock T, equivariant_spin h, ?_⟩
    intro F hF
    apply LinearMap.ext
    intro p
    exact (congrFun (hF ![p,0]) 0).symm
  · rintro ⟨F,hF,_⟩ G _ X
    rw [hF, hF, onSpin_comm (spin_linear F)]

/-- Klasyfikacja działa w każdej ramie Hopfa. -/
theorem equivariant_mix {T : Internal} (h : ColourEquivariant T) (u : SeedPair)
    (P D : DiracSpinor) :
    T (mix u P D) = mix u (firstBlock T P) (firstBlock T D) := by
  rw [equivariant_spin h, onSpin_mix (spin_linear _)]

theorem act_injective {G : Mat2} (hG : Gᴴ * G = 1) : Function.Injective (isoActSpinor G) := by
  intro X Y e
  have h := congrArg (isoActSpinor Gᴴ) e
  rwa [← actSpinor_mul, ← actSpinor_mul, hG, actSpinor_one, actSpinor_one] at h

/-- Nieliniowe T także nie rozdzieli całych linii izospinu na dwa różne
skalarnie działające znaki. Badamy wszystkie amplitudy, nie wybraną parę. -/
theorem line_weights_eq {T : IsoSpinor → IsoSpinor} (h : ColourEquivariant T)
    {u : SeedPair} (hu : normSq u = 1) {z w : ℂ}
    (hs : ∀ P D, T (mix u P D) = mix u (z • P) (w • D)) : z = w := by
  have base (P D : DiracSpinor) : T ![P,D] = ![z • P,w • D] := by
    apply act_injective (frame_su2 hu).1
    rw [← h _ (frame_su2 hu), ← mix_as_iso, ← mix_as_iso, hs]
  let p : DiracSpinor := ((1,0),0)
  have he := h _ exchange_su2 ![p,0]
  rw [exchange_first, base, base, smul_zero, smul_zero, exchange_first] at he
  simpa [p] using (congrArg (fun X : IsoSpinor => (X 1).1.1) he.symm)

/-- Dla żądania L5 w całej grupie addytywnej testujemy jeden parametr
osiągający ćwierć obrotu. Nie jest potrzebna regularność T w t. -/
theorem no_opposite_action {T : ℝ → IsoSpinor → IsoSpinor}
    (h : ∀ t, ColourEquivariant (T t)) {u : SeedPair} (hu : normSq u = 1) {q : ℝ}
    (hs : ∀ t P D, T t (mix u P D) =
      mix u (fourierPhase (-q * t) • P) (fourierPhase (q * t) • D)) : q = 0 := by
  by_contra hq
  let t := (Real.pi / 2) / q
  have ht : q * t = Real.pi / 2 := by unfold t; field_simp
  have he := line_weights_eq (h t) hu (hs t)
  rw [neg_mul, ht, fourierPhase_eq, fourierPhase_eq, rot, rot,
    Real.sin_neg, Real.cos_neg, Real.cos_pi_div_two, Real.sin_pi_div_two] at he
  have hi := congrArg Complex.im he
  norm_num at hi

theorem no_opposite_generator {Q : IsoSpinor → IsoSpinor}
    (h : ColourEquivariant Q) {u : SeedPair} (hu : normSq u = 1) {q : ℝ}
    (hs : ∀ P D, Q (mix u P D) = mix u ((-(q : ℂ)) • P) ((q : ℂ) • D)) : q = 0 := by
  have e := congrArg Complex.re (line_weights_eq h hu hs)
  simp only [Complex.neg_re, Complex.ofReal_re] at e
  linarith

end SeedCore.V5.ChargeC
