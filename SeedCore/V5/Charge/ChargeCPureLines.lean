import SeedCore.V5.Charge.ChargeCAction
import SeedCore.V5.Charge.ChargeCPencil

/-!
# Wystarczają czyste stany dwóch dowolnych linii koloru

Nie korzystamy z liniowości badanego działania, ortogonalności
kolumn, założonej normalizacji ani wartości działania na sumach.
Można nawet zmieniać obie linie wraz z parametrem. Po normalizacji
kolumn porównujemy ich osobne stany z tym samym wektorem wzorcowym.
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

/-- Amplituda Diraca p umieszczona na dowolnej kolumnie koloru. -/
def pureColumn (u : SeedPair) (p : DiracSpinor) : IsoSpinor := ![u.1 • p,u.2 • p]

theorem normalized_line {a : SeedPair} (ha : a ≠ 0) :
    ∃ (u : SeedPair) (c : ℂ), normSq u = 1 ∧ c ≠ 0 ∧
      ∀ p : DiracSpinor, pureColumn a (c • p) = mix u p 0 := by
  let r := Real.sqrt (normSq a)
  have hn : 0 < normSq a := by
    by_cases h : a.1 = 0
    · have h' : a.2 ≠ 0 := fun e => ha (Prod.ext h e)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr h') 2)
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr h) 2) (sq_nonneg _)
  have hr : 0 < r := Real.sqrt_pos.mpr hn
  have hr' : r^2 = ‖a.1‖^2 + ‖a.2‖^2 := Real.sq_sqrt hn.le
  let u : SeedPair := (a.1 * (r : ℂ)⁻¹, a.2 * (r : ℂ)⁻¹)
  refine ⟨u,(r : ℂ)⁻¹,?_,inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),?_⟩
  · simp only [u,normSq,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    field_simp
    linarith
  · intro p
    funext j
    fin_cases j
    · exact (mul_smul a.1 (r : ℂ)⁻¹ p).symm.trans (mix_column u p).1.symm
    · exact (mul_smul a.2 (r : ℂ)⁻¹ p).symm.trans (mix_column u p).2.symm

theorem column_probe {T : IsoSpinor → IsoSpinor} (h : ColourEquivariant T)
    {a : SeedPair} (ha : a ≠ 0) {z : ℂ}
    (hs : ∀ p, T (pureColumn a p) = z • pureColumn a p) :
    T leftProbe = z • leftProbe := by
  obtain ⟨u,c,hu,_,he⟩ := normalized_line ha
  have hh := hs (c • ((1,0),0))
  rw [he,mix_as_iso, h _ (frame_su2 hu),← act_scale] at hh
  exact act_injective (frame_su2 hu).1 hh

theorem pure_weights_eq {T : IsoSpinor → IsoSpinor} (h : ColourEquivariant T)
    {a b : SeedPair} (ha : a ≠ 0) (hb : b ≠ 0) {z w : ℂ}
    (hp : ∀ p, T (pureColumn a p) = z • pureColumn a p)
    (hd : ∀ p, T (pureColumn b p) = w • pureColumn b p) : z = w :=
  unit_inner_cancel left_unit ((column_probe h ha hp).symm.trans (column_probe h hb hd))

/-- Ustalone wagi działają tylko na osiach. Brak hipotez o wartościach
na stanach mieszanych lub o niezależności wyboru kolumn od t. -/
theorem no_opposite_any_lines {T : ℝ → IsoSpinor → IsoSpinor}
    (hc : ∀ t, ColourEquivariant (T t)) {q : ℝ}
    (h : ∀ t, ∃ a b : SeedPair, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ p, T t (pureColumn a p) = phase (-q) t • pureColumn a p) ∧
      (∀ p, T t (pureColumn b p) = phase q t • pureColumn b p)) : q = 0 := by
  have he : -q = q := by
    apply phase_unique
    intro t
    obtain ⟨a,b,ha,hb,hp,hd⟩ := h t
    exact pure_weights_eq (hc t) ha hb hp hd
  linarith

theorem nonzero_column {B C : Mat2} (hb : C * B = 1) (j : Fin 2) :
    (B 0 j,B 1 j) ≠ (0 : SeedPair) := by
  intro hn
  have he := congrFun (congrFun hb j) j
  have h0 : B 0 j = 0 := congrArg Prod.fst hn
  have h1 : B 1 j = 0 := congrArg Prod.snd hn
  simp [Matrix.mul_apply,Fin.sum_univ_two,h0,h1] at he

theorem arbitrary_pure_basis {T : IsoSpinor → IsoSpinor} (hc : ColourEquivariant T)
    {B C : Mat2} (hb : C * B = 1) {z w : ℂ}
    (hp : ∀ p : DiracSpinor, T (isoActSpinor B ![p,0]) = isoActSpinor B ![z • p,0])
    (hd : ∀ p : DiracSpinor, T (isoActSpinor B ![0,p]) = isoActSpinor B ![0,w • p]) : z = w := by
  have h₀ (p : DiracSpinor) : isoActSpinor B ![p,0] = pureColumn (B 0 0,B 1 0) p := by
    funext j
    fin_cases j <;> simp [actSpinor_apply,pureColumn]
  have h₁ (p : DiracSpinor) : isoActSpinor B ![0,p] = pureColumn (B 0 1,B 1 1) p := by
    funext j
    fin_cases j <;> simp [actSpinor_apply,pureColumn]
  apply pure_weights_eq hc (nonzero_column hb 0) (nonzero_column hb 1)
  · intro p
    rw [← h₀,hp,← act_scale]
    congr 1
    funext j
    fin_cases j <;> simp
  · intro p
    rw [← h₁,hd,← act_scale]
    congr 1
    funext j
    fin_cases j <;> simp

end SeedCore.V5.ChargeC
