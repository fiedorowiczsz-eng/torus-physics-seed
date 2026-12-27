import SeedCore.V5.Charge.ChargeCDetect
import SeedCore.V5.Charge.ChargeCAxial

/-!
# Stałe pole Higgsa nie jest potrzebne, aby wydobyć składową koloru

Ustalamy dowolną konfigurację Φ. Operator T może zależeć od tej
konfiguracji i od węzła. Wystarczy zgodność z sześcioma polami łączy
różniącymi się na jednej osi, dla spinorów stałych. Nie zakładamy
przemienności T z SU(2) przy tym ustalonym Φ.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {Y : DiracSpinor → DiracSpinor} {m r g : ℝ} {a : Fin 3}
variable {Φ : Sites n → Mat2} {T : Sites n → Internal}

/-- Trzy osie koloru i ich przeciwne znaki, na jednej osi przestrzennej. -/
def SixLinks (M : Mat2) : Prop := TestAxis M ∨ TestAxis (-M)

theorem SixLinks.physical {M : Mat2} (h : SixLinks M) : IsSU2Mat M := by
  rcases h with hp | hn
  · exact hp.skew.1
  · simpa only [neg_neg] using negative_su2 hn.skew.1

/-- Wystarczają stałe spinory na kracie i sześć konfiguracji łączy. -/
def AxisTest (Y : DiracSpinor → DiracSpinor) (m r g : ℝ) (a : Fin 3)
    (Φ : Sites n → Mat2) (T : Sites n → Internal) : Prop :=
  ∀ M : Mat2, SixLinks M → ∀ X x,
    T x (fullH Y m r g (probeLink n a M) Φ (fun _ => X) x) =
      fullH Y m r g (probeLink n a M) Φ (fun z => T z X) x

theorem probe_at_background (Y : DiracSpinor → DiracSpinor) (m r g : ℝ) (a : Fin 3)
    (M : Mat2) (Φ : Sites n → Mat2) (Ψ : DoubletField n) (x : Sites n) :
    fullH Y m r g (probeLink n a M) Φ Ψ x -
      fullH Y m r g (probeLink n a (-M)) Φ Ψ x = twoEnds r a M Ψ x := by
  rw [← variable_probe Y m r g,full_hopping,full_hopping,full_hopping,full_hopping,
    add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]

omit [∀ a, NeZero (n a)] in
theorem difference_onto (r : ℝ) (a : Fin 3) (Z : IsoSpinor) :
    ∃ X : IsoSpinor, onSpin (hop r 1 a) X - onSpin (hop r (-1) a) X = Z := by
  let c := -2 * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero
  refine ⟨onSpin (alphaSpin a) (c⁻¹ • Z),?_⟩
  funext i
  simp only [Pi.sub_apply,onSpin,Pi.smul_apply,hop_difference,alpha_involution]
  exact smul_inv_smul₀ hc _

theorem skew_ends {M : Mat2} (hm : SkewLink M) (r : ℝ) (a : Fin 3)
    (Ψ : DoubletField n) (x : Sites n) :
    twoEnds r a M Ψ x = isoActSpinor M
      (onSpin (hop r 1 a) (Ψ (after a x)) - onSpin (hop r (-1) a) (Ψ (before a x))) := by
  rw [twoEnds,hm.2,act_negative,act_subtract,sub_eq_add_neg]

/-- Wspólny izospin po obu stronach skoku jest wnioskiem. Działa
także dla r = ±1 i jeśli oba końce mają ten sam adres. -/
theorem bonds_colour (x : Sites n) (h : ∀ M, TestAxis M → ∀ X,
    T x (twoEnds r a M (fun _ => X) x) = twoEnds r a M (fun z => T z X) x) :
    ColourEquivariant (T x) := by
  apply colour_of_three
  intro Z
  obtain ⟨X,rfl⟩ := difference_onto r a Z
  refine ⟨onSpin (hop r 1 a) (T (after a x) X) -
    onSpin (hop r (-1) a) (T (before a x) X),fun M hm => ?_⟩
  have he := h M hm X
  rw [skew_ends hm.skew,skew_ends hm.skew] at he
  exact he

theorem AxisTest.colour (h : AxisTest Y m r g a Φ T) (x : Sites n) :
    ColourEquivariant (T x) := by
  apply bonds_colour (r := r) (a := a)
  intro M hm X
  have hn : SixLinks (-M) := Or.inr (by rw [neg_neg]; exact hm)
  have he := congrArg₂ (· - ·) (h M (Or.inl hm) X x) (h (-M) hn X x)
  rw [← map_sub,probe_at_background,probe_at_background] at he
  exact he

/-- Ustalone Φ może być arbitralną funkcją węzła. Z tego wniosku
można korzystać osobno dla każdego tła, nawet gdy zmienia się T. -/
theorem fixed_background_colour
    (h : ∀ U : NonAbelianLinks n 2, (∀ b z, IsSU2Mat (U b z)) →
      ∀ (Ψ : DoubletField n) (x : Sites n),
      T x (fullH Y m r g U Φ Ψ x) = fullH Y m r g U Φ (fun z => T z (Ψ z)) x)
    (x : Sites n) : ColourEquivariant (T x) := by
  have ha : AxisTest Y m r g 0 Φ T :=
    fun M hm X => h _ (probe_su2 n 0 hm.physical) (fun _ => X)
  exact ha.colour x

/-- Pełna klasyfikacja jednostajnego komutantu bez osobnej hipotezy
o komutowaniu z kolorem. Obejmuje obydwie macierze Yukawy. -/
theorem bare_centralizer (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] {Q : Internal}
    (hl : SpinLinear Y) (hm : MixesWeyl Y) :
    (∀ U : NonAbelianLinks n 2, (∀ b z, IsSU2Mat (U b z)) →
      ∀ V : Sites n → Mat2, (∀ z, IsSu2Alg (V z)) → ∀ (Ψ : DoubletField n) (x : Sites n),
      Q (fullH Y m r g U V Ψ x) = fullH Y m r g U V (fun z => Q (Ψ z)) x) ↔
      NormalForm m r g Q := by
  rw [← symmetry_iff_normal (n := n) hl hm]
  refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
  exact fixed_background_colour (n := n) (Y := Y) (m := m) (r := r) (g := g)
    (T := fun _ => Q) (Φ := 0) (fun U hu => h U hu 0 (fun _ => zero_alg)) 0

end SeedCore.V5.ChargeC
