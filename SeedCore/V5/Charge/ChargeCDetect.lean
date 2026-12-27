import SeedCore.V5.Charge.ChargeCProbes

/-!
# Od trzech skośnie hermitowskich macierzy łączy do pełnego koloru

Jeśli T(MX) = M V dla trzech ustalonych skośnie hermitowskich M w SU(2),
przy V zależnym od X, ale niezależnym od M, to T komutuje z całym SU(2).
Wystarczą odpowiednie iloczyny dwóch osi i ich rozpiętość zespolona.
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

def SkewLink (M : Mat2) : Prop := IsSU2Mat M ∧ Mᴴ = -M

theorem quarter_skew : SkewLink quarter := ⟨quarter_su2,quarter_dagger⟩

theorem exchange_skew : SkewLink exchange := by
  refine ⟨exchange_su2,?_⟩
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [exchange,Matrix.conjTranspose_apply]

theorem skew_mul {M N : Mat2} (hm : SkewLink M) (hn : SkewLink N) (he : N*M = -(M*N)) :
    SkewLink (M*N) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Nᴴ,hm.1.1,Matrix.mul_one,hn.1.1]
  · rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc M,hn.1.2.1,Matrix.mul_one,hm.1.2.1]
  · rw [Matrix.det_mul,hm.1.2.2,hn.1.2.2,mul_one]
  · rw [conjTranspose_mul,hm.2,hn.2,neg_mul_neg,he]

theorem exchange_quarter : exchange * quarter = -(quarter * exchange) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [exchange,quarter,diag₂,Matrix.mul_apply,Fin.sum_univ_two]

def TestAxis (M : Mat2) : Prop := M = quarter ∨ M = exchange ∨ M = quarter * exchange

theorem TestAxis.skew {M : Mat2} (h : TestAxis M) : SkewLink M := by
  rcases h with rfl | rfl | rfl
  · exact quarter_skew
  · exact exchange_skew
  · exact skew_mul quarter_skew exchange_skew exchange_quarter

theorem colour_span (M : Mat2) :
    ∃ a b c d : ℂ, M = a • (1 : Mat2) + b • quarter + c • exchange + d • (quarter * exchange) := by
  refine ⟨(M 0 0 + M 1 1)/2, Complex.I * (M 1 1 - M 0 0)/2, (M 1 0 - M 0 1)/2,
    Complex.I * (M 1 0 + M 0 1)/2,?_⟩
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [exchange,quarter,diag₂] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem colour_of_two {T : Internal}
    (hq : ∀ X, T (isoActSpinor quarter X) = isoActSpinor quarter (T X))
    (he : ∀ X, T (isoActSpinor exchange X) = isoActSpinor exchange (T X)) :
    ColourEquivariant T := by
  intro M _ X
  obtain ⟨a,b,c,d,rfl⟩ := colour_span M
  simp only [actSpinor_add,actSpinor_smul,actSpinor_mul,actSpinor_one,map_add,map_smul,hq,he]

/-- Przeplatanie względem skośnie hermitowskich łączy wystarcza do
komutowania z całym kolorem. Nie znamy z góry V ani jego liniowości. -/
theorem colour_of_three {T : Internal}
    (h : ∀ X, ∃ V, ∀ M : Mat2, TestAxis M → T (isoActSpinor M X) = isoActSpinor M V) :
    ColourEquivariant T := by
  have act {M N : Mat2} (hn : TestAxis N) (hmn : TestAxis (M*N) ∨ TestAxis (-(M*N)))
      (X : IsoSpinor) :
      T (isoActSpinor M X) = isoActSpinor M (T X) := by
    let Z := isoActSpinor Nᴴ X
    have hz : isoActSpinor N Z = X := by
      rw [show Z = isoActSpinor Nᴴ X from rfl,← actSpinor_mul,hn.skew.1.2.1,actSpinor_one]
    obtain ⟨V,hv⟩ := h Z
    have hmul : T (isoActSpinor (M*N) Z) = isoActSpinor (M*N) V := by
      rcases hmn with he | he
      · exact hv _ he
      · simpa only [act_negative,map_neg,neg_inj] using hv _ he
    rw [← hz, ← actSpinor_mul,hmul,hv _ hn,actSpinor_mul]
  have hq : TestAxis quarter := Or.inl rfl
  have he : TestAxis exchange := Or.inr (Or.inl rfl)
  have hk : TestAxis (quarter * exchange) := Or.inr (Or.inr rfl)
  exact colour_of_two (act he (Or.inl hk))
    (act hq (Or.inr (by rw [exchange_quarter,neg_neg]; exact hk)))

end SeedCore.V5.ChargeC
