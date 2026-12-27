import SeedCore.V5.Charge.ChargeCHiggsEnergy

/-!
# Komutant liniowy pojedynczego rzeczywistego trypletu

Samo komutowanie z SU(2) daje rzeczywisty skalar. Dla generatora
zachowującego długość odpowiedni skalar musi być zerem. Dla
dowolnych działań zachowujących długość wynik adjoint_neutral
jest już dostępny bez hipotezy o liniowości.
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
open SeedCore.V5.B1YM
open scoped Matrix.Norms.Frobenius

/-- Skalar rzeczywisty komutuje z reprezentacją dołączoną. -/
theorem adjoint_rescale (c : ℝ) : AdjointEquivariant (fun A => c • A) := by
  intro G hG A
  apply Subtype.ext
  simp only [adj,Submodule.coe_smul,Matrix.mul_smul,Matrix.smul_mul]

theorem pole_color_ne : fromSeed pole ≠ 0 := by
  have he : (fromSeed pole).val * (fromSeed pole).val = 1 := by
    simp [fromSeed,blochHiggs_sq,pole_unit]
  intro hz
  rw [hz] at he
  simp at he

theorem adjoint_line {T : Color → Color} (h : AdjointEquivariant T) (A : Color) :
    ∃ c : ℝ, T A = c • A := by
  by_cases ha : A = 0
  · exact ⟨0,by rw [ha,adjoint_zero h,zero_smul]⟩
  obtain ⟨a,M,hM,hs,hA⟩ := generator_unit_axis (K := A.val) A.property
  let L : Color := ⟨M,hM⟩
  have he : A = a • L := Subtype.ext (hA.trans (Complex.coe_smul a L.val))
  have hn : a ≠ 0 := fun h0 => ha (by rw [he,h0,zero_smul])
  refine ⟨trPair L.val (T (a • L)).val / a,?_⟩
  rw [he,smul_smul,div_mul_cancel₀ _ hn]
  exact adjoint_parallel h L hs a

/-- Dwa kierunki własne o różnych wartościach nie mogą mieć
niezerowej sumy będącej trzecim wektorem własnym, chyba że jeden
z nich znika. Nie korzystamy z wyboru bazy trypletu. -/
theorem common_axis_factor {T : Color →ₗ[ℝ] Color} {A : Color} (ha : A ≠ 0)
    {k : ℝ} (hk : T A = k • A) (B : Color) {b c : ℝ}
    (hb : T B = b • B) (hc : T (A+B) = c • (A+B)) : T B = k • B := by
  by_cases h : k = b
  · exact h.symm ▸ hb
  have hv : (k-c) • A = (c-b) • B := by
    rw [map_add,hk,hb,smul_add] at hc
    calc
      _ = k • A - c • A := by module
      _ = c • B - b • B := sub_eq_sub_iff_add_eq_add.mpr (hc.trans (add_comm _ _))
      _ = _ := by module
  have he : k • ((k-c) • A) = b • ((k-c) • A) := by
    calc
      _ = T ((k-c) • A) := by rw [map_smul,hk,smul_comm]
      _ = b • ((k-c) • A) := by rw [hv,map_smul,hb,smul_comm]
  have hz : (k-c) • A = 0 := by
    by_contra hn
    exact h ((smul_left_inj hn).mp he)
  have heq := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right ha)
  rw [map_add,hk,← heq,smul_add] at hc
  exact add_left_cancel hc

theorem adjoint_linear_iff (T : Color →ₗ[ℝ] Color) :
    AdjointEquivariant T ↔ ∃! k : ℝ, ∀ A, T A = k • A := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := adjoint_line h (fromSeed pole)
    refine ⟨k,fun B => ?_,fun b hb => (smul_left_inj pole_color_ne).mp
      ((hb _).symm.trans hk)⟩
    obtain ⟨b,hb⟩ := adjoint_line h B
    obtain ⟨c,hc⟩ := adjoint_line h (fromSeed pole+B)
    exact common_axis_factor pole_color_ne hk B hb hc
  · rintro ⟨k,hk,_⟩
    rw [show (T : Color → Color) = fun A => k • A from funext hk]
    exact adjoint_rescale k

/-- Warunek styczności do sfer w jednym niezerowym punkcie
wystarcza dla rzeczywistego liniowego generatora. -/
theorem adjoint_generator_zero {T : Color →ₗ[ℝ] Color} (h : AdjointEquivariant T)
    {A : Color} (ha : A ≠ 0) (ht : trPair A.val (T A).val = 0) : T = 0 := by
  obtain ⟨k,hk,_⟩ := (adjoint_linear_iff T).mp h
  rw [hk,Submodule.coe_smul,trPair_smul] at ht
  have hz := (mul_eq_zero.mp ht).resolve_right (trPair_pos ha).ne'
  exact LinearMap.ext fun B => by rw [hk,hz,zero_smul]; rfl

end SeedCore.V5.ChargeC
