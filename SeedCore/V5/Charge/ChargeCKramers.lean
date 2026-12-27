import SeedCore.V5.Charge.ChargeCPolar
import SeedCore.L4_DiracKramersAndWilsonSelection

/-!
# Granica regularności. Nieliniowe kodowanie pojedynczego spinora

Partner Kramersa ma właściwą normę i jest ortogonalny, ale niesie
sprzężoną fazę. Mnożymy go przez z / conj z, gdzie z jest pierwszą
niezerową współrzędną spinora w ustalonej bazie. Dostajemy mapę
jednorodną zespolenie, lecz bez różniczki w zerze. Nie jest to
podniesienie dynamiki.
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
open SeedCore.L4_DiracKramersAndWilsonSelection.Kramers (T orthogonal)

/-- Pierwsza dostępna współrzędna, z wartością 0 w próżni. -/
def leadingPair (p : SeedPair) : ℂ := if p.1 = 0 then p.2 else p.1

def leading (p : DiracSpinor) : ℂ :=
  if p.1 = 0 then leadingPair p.2 else leadingPair p.1

theorem leadingPair_zero (p : SeedPair) : leadingPair p = 0 ↔ p = 0 := by
  by_cases h : p.1 = 0 <;> simp [leadingPair,h,Prod.ext_iff]

theorem leading_zero (p : DiracSpinor) : leading p = 0 ↔ p = 0 := by
  by_cases h : p.1 = 0 <;> simp [leading,h,leadingPair_zero,Prod.ext_iff]

theorem leadingPair_smul (c : ℂ) (p : SeedPair) :
    leadingPair (c • p) = c * leadingPair p := by
  by_cases hc : c = 0
  · simp [hc,leadingPair]
  · by_cases hp : p.1 = 0 <;> simp [leadingPair,hp,hc]

theorem leading_smul (c : ℂ) (p : DiracSpinor) : leading (c • p) = c * leading p := by
  by_cases hc : c = 0
  · simp [hc,leading_zero]
  · by_cases hp : p.1 = 0 <;> simp [leading,hp,hc,leadingPair_smul]

def adjustment (p : DiracSpinor) : ℂ := leading p / star (leading p)

theorem adjustment_unit {p : DiracSpinor} (hn : p ≠ 0) :
    star (adjustment p) * adjustment p = 1 := by
  have he := mt (leading_zero p).mp hn
  have hc : star (leading p) ≠ 0 := star_ne_zero.mpr he
  rw [adjustment,star_div₀,star_star]
  field_simp

theorem adjustment_smul (c : ℂ) (p : DiracSpinor) :
    adjustment (c • p) * star c = c * adjustment p := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [adjustment,leading_smul,star_mul',mul_div_mul_comm,adjustment,mul_right_comm,
      div_mul_cancel₀ _ (star_ne_zero.mpr hc)]

def partner (p : DiracSpinor) := adjustment p • T p

theorem partner_smul (c : ℂ) (p : DiracSpinor) : partner (c • p) = c • partner p := by
  have he : T (c • p) = star c • T p := by
    apply Prod.ext <;> simp only [T,Prod.smul_fst,Prod.smul_snd,kramers_smul]
  rw [partner,partner,he,smul_smul,smul_smul,adjustment_smul]

theorem partner_orthogonal (p : DiracSpinor) : diracInner p (partner p) = 0 := by
  rw [partner,spin_scale_right,orthogonal,mul_zero]

theorem partner_density (p : DiracSpinor) : diracDensity (partner p) = diracDensity p := by
  by_cases hp : p = 0
  · simp [hp,partner,adjustment,(leading_zero 0).mpr rfl]
  have ht : diracDensity (T p) = diracDensity p := by simp [T,diracDensity,kramers_normSq]
  apply Complex.ofReal_injective
  rw [partner,← diracInner_self,spin_scale_left,spin_scale_right,← mul_assoc,adjustment_unit hp,
    one_mul,diracInner_self,ht]

def packed (p : DiracSpinor) : IsoSpinor := ![p,partner p]

theorem packed_injective : Function.Injective packed :=
  fun _ _ he => congrFun he 0

theorem packed_smul (c : ℂ) (p : DiracSpinor) : packed (c • p) = c • packed p := by
  funext i
  fin_cases i <;> simp [packed,partner_smul]

theorem packed_zero : packed 0 = 0 := by simpa using packed_smul 0 0

theorem packed_number (p : DiracSpinor) : jrDensity (packed p) = 2 * diracDensity p := by
  simp [jrDensity,Fin.sum_univ_two,packed,partner_density,two_mul]

theorem packed_charge (p : DiracSpinor) : charge (packed p) = 0 := by
  apply color_ext
  intro K
  have ho : diracInner (partner p) p = 0 := by
    have hc : star (diracInner p (partner p)) = diracInner (partner p) p := by
      simp only [diracInner,pairInner,star_add,star_mul,star_star]
    rw [← hc,partner_orthogonal,star_zero]
  have ht := traceless K
  rw [trace_fin_two] at ht
  have he : jrInner (packed p) (isoActSpinor K.val (packed p)) = 0 := by
    simp only [jrInner,Fin.sum_univ_two,packed,Matrix.cons_val_zero,Matrix.cons_val_one,
      actSpinor_apply,spin_sum_right,spin_scale_right,partner_orthogonal,ho,mul_zero,
      add_zero,zero_add,diracInner_self,partner_density,← add_mul,ht,zero_mul]
  rw [charge_pair,he]
  simp [trPair]

end SeedCore.V5.ChargeC
