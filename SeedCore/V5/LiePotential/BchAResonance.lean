import SeedCore.V5.LiePotential.BchAAxes
import SeedCore.V5.LiePotential.BchARigidity
import SeedCore.V5.LiePotential.BchASpectral

/-!
# Dokładny zakres tożsamości exp(X+Y) = exp(X)exp(Y)

Poza jednoczesnym trafieniem obu łączy do centrum równość wymusza
przemienność generatorów. W centrum mogą wystąpić rezonanse. Podajemy
parę nieprzemiennych generatorów, dla której wszystkie trzy eksponenty
są równe jedynce.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

open SeedCore.V5.B1Restrict (algebra_centralizer)
variable {A B : Color} {q : ℝ} {M : Mat2}

def IsSign (M : Mat2) : Prop := M = 1 ∨ M = -1

theorem centralizer_commutative (hm : IsSU2Mat M) (hn : ¬ IsSign M)
    (ha : Commute A.val M) (hb : Commute B.val M) : Commute A.val B.val := by
  obtain ⟨u,hu,t,ht,rfl⟩ := noncentral_hopf hm (fun h => hn (.inl h)) (fun h => hn (.inr h))
  rw [commute_hopf_iff hu ht] at ha hb
  rw [(algebra_centralizer hu A.property).mp ha, (algebra_centralizer hu B.property).mp hb]
  exact ((Commute.refl _).smul_left _).smul_right _

theorem cross_commute (h : Commute (A + B).val (link q A * link q B)) :
    Commute B.val (link q A) := by
  have hu := adjoint_unitary (link_su2 q A)
  have hv := adjoint_unitary (link_su2 q B)
  have hb := self_commutes_link q B
  have hA := sum_centralizer hu hv (self_commutes_link q A) hb h
  have hB := (h.sub_left hA).eq
  rw [Submodule.coe_add,add_sub_cancel_left,Matrix.mul_assoc (link q A) (link q B) B.val,
    ← hb.eq] at hB
  have he := congrArg (fun X => X * (link q B)ᴴ) hB
  change B.val * link q A = link q A * B.val
  simpa only [Matrix.mul_assoc,hv.2,Matrix.mul_one] using he

theorem bch_off_centre (hn : ¬ IsSign (link q A) ∨ ¬ IsSign (link q B)) :
    link q (A+B) = link q A * link q B ↔ Commute A.val B.val := by
  refine ⟨fun h => ?_,link_add q⟩
  have hs : Commute (A+B).val (link q A * link q B) := by
    rw [← h]
    exact self_commutes_link q _
  rcases hn with ha | hb
  · exact centralizer_commutative (link_su2 q A) ha (self_commutes_link q A) (cross_commute hs)
  have he := commute_of_sum (q := q) (A := A) (B := B) rfl rfl hs
  rw [add_comm A B,he.eq] at hs
  exact centralizer_commutative (link_su2 q B) hb (cross_commute hs) (self_commutes_link q B)

/-- Kryterium w centrum odpowiada dokładnie mnożeniu znaków w SU(2). -/
theorem bch_exact (q : ℝ) (A B : Color) :
    link q (A+B) = link q A * link q B ↔ Commute A.val B.val ∨
      (IsSign (link q B) ∧ ((link q A = 1 ∧ link q (A+B) = link q B) ∨
        (link q A = -1 ∧ link q (A+B) = -link q B))) := by
  constructor
  · intro h
    by_cases hn : ¬ IsSign (link q A) ∨ ¬ IsSign (link q B)
    · exact Or.inl ((bch_off_centre hn).mp h)
    push Not at hn
    refine Or.inr ⟨hn.2,?_⟩
    rcases hn.1 with h₁ | h₁
    · exact Or.inl ⟨h₁, by rw [h,h₁,Matrix.one_mul]⟩
    exact Or.inr ⟨h₁, by rw [h,h₁,Matrix.neg_mul,Matrix.one_mul]⟩
  · rintro (hc | ⟨_,⟨h₁,h⟩ | ⟨h₁,h⟩⟩)
    · exact link_add q hc
    · rw [h,h₁,Matrix.one_mul]
    rw [h,h₁,Matrix.neg_mul,Matrix.one_mul]

def reflected : SeedPair := (4/5,3/5)

theorem reflected_unit : normSq reflected = 1 := by norm_num [normSq,reflected,norm_div]

theorem resonant_sum (t : ℝ) :
    (14*t) • fromSeed north + (25*t) • fromSeed tilt = (25*t) • fromSeed reflected := by
  apply Subtype.ext
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    norm_num [fromSeed,Complex.real_smul,blochHiggs_explicit,north,tilt,reflected] <;> ring

theorem resonant_noncommute {t : ℝ} (ht : t ≠ 0) :
    ¬ Commute ((14*t) • fromSeed north).val ((25*t) • fromSeed tilt).val := by
  intro hc
  have h := hc.eq
  have hn : (14*t) ≠ 0 := mul_ne_zero (by norm_num) ht
  have hm : (25*t) ≠ 0 := mul_ne_zero (by norm_num) ht
  rw [Submodule.coe_smul,Submodule.coe_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_comm (25*t) (14*t),
    smul_right_inj hn,smul_right_inj hm] at h
  exact axes_noncommute h

theorem full_rotation {u : SeedPair} (hu : normSq u = 1) (k : ℤ) :
    link 1 ((k * (2 * Real.pi)) • fromSeed u) = 1 := by
  rw [link_axis hu,one_mul]
  have h : hopfRot 0 u = 1 := by simp [hopfRot]
  rw [← h]
  exact (hopf_eq_iff_mod hu _ _).mpr ⟨k,by ring⟩

theorem resonant_example :
    let A := (14*(2*Real.pi)) • fromSeed north
    let B := (25*(2*Real.pi)) • fromSeed tilt
    ¬ Commute A.val B.val ∧ link 1 A = 1 ∧ link 1 B = 1 ∧ link 1 (A+B) = 1 := by
  refine ⟨resonant_noncommute (by positivity),?_,?_,?_⟩
  · simpa using full_rotation north_unit 14
  · simpa using full_rotation tilt_unit 25
  · rw [resonant_sum]
    simpa using full_rotation reflected_unit 25

end SeedCore.V5.BchA
