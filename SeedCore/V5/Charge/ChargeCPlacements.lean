import SeedCore.V5.Charge.ChargeCRegularCode

/-!
# Konstrukcje osiągające granicę dla pełnych danych

Na jednej komórce stosujemy dwie linie w odrębnych smakach.
Na dowolnej kracie działają dwie prostopadłe kopie każdego znaku.
Oba włożenia materii są zespolono-liniowe i zachowują prąd
elektryczny także dla danych niespełniających prawa Gaussa.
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
open SeedCore.V5.Product
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {ι : Type} {d : Model ι} {q : ℝ} {i j k l : ι}

def linePlacement (d : Model ι) (i j : ι) : IsoSpinor →ₗ[ℂ] Multiplet ι where
  toFun := placeLines d i j
  map_add' X Y := by
    funext a
    by_cases ha : a = i
    · simp [placeLines,ha,scaleLine,smul_add,mix_add]
    by_cases hb : a = j
    · subst a
      simp [placeLines,ha,scaleLine,smul_add,mix_add]
    simp [placeLines,ha,hb]
  map_smul' c X := by
    funext a
    by_cases ha : a = i
    · simp [placeLines,ha,scaleLine,smul_comm (lineScale d : ℂ) c,mix_smul]
    by_cases hb : a = j
    · subst a
      simp [placeLines,ha,scaleLine,smul_comm (lineScale d : ℂ) c,mix_smul]
    simp [placeLines,ha,hb]

theorem lines_phase (hi : d.Q i = -q) (hj : d.Q j = q) (t : ℝ) (X : IsoSpinor) (a : ι) :
    placeLines d i j (turnDW q t X) a = phase (d.Q a) t • placeLines d i j X a := by
  by_cases ha : a = i
  · subst a
    simp [placeLines,turnDW,hi,scaleLine,smul_comm (lineScale d : ℂ) (phase (-q) t),mix_smul]
  by_cases hb : a = j
  · subst a
    simp [placeLines,turnDW,hj,ha,scaleLine,smul_comm (lineScale d : ℂ) (phase q t),mix_smul]
  simp [placeLines,ha,hb]

def copyPlacement (d : Model ι) (u : SeedPair) (i j k l : ι) :
    IsoSpinor →ₗ[ℂ] Multiplet ι :=
  (pairCopies d u i j).comp (LinearMap.proj 0) +
    (pairCopies d u k l).comp (LinearMap.proj 1)

theorem copyPlacement_eq (d : Model ι) (u : SeedPair) (i j k l : ι) (X : IsoSpinor) :
    copyPlacement d u i j k l X = pairCopies d u i j (X 0) + pairCopies d u k l (X 1) := rfl

variable [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem lines_regular_code [Subsingleton (Sites n)] (hq : q ≠ 0)
    (hi : d.Q i = -q) (hj : d.Q j = q) (Φ : Scalar n) :
    RegularCode d q Φ (siteWorld (placeLines d i j) Φ) := by
  have hij : i ≠ j := by
    rintro rfl
    exact hq (by linarith)
  refine siteWorld_code ⟨(linePlacement d i j).restrictScalars ℝ,fun _ => rfl⟩
    (lines_phase hi hj) ?_ ?_ (lines_current_lift hq hi hj Φ) ?_
  · intro X
    rw [jrDensity,Fin.sum_univ_two]
    simpa only [one_mul] using lines_weighted d hij X (fun _ => 1)
  · intro X
    rw [lines_weighted d hij X d.Q,hi,hj]
    ring
  · intro s
    funext a x
    have hh := lines_match hij hi hj a (readPair x s) (readPair (after a x) s) (s.2.1 a x)
    simp only [readPair,LinearMap.coe_mk,AddHom.coe_mk,Matrix.cons_val_zero,
      Matrix.cons_val_one,signal_DW] at hh
    rw [siteWorld,dataWorld,signal_JR,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,twoSpeciesCurrent]
    exact hh.trans (by ring)

theorem copy_regular_code {u : SeedPair} (hu : normSq u = 1) (hq : q ≠ 0)
    (hij : i ≠ j) (hi : d.Q i = -q) (hj : d.Q j = -q)
    (hkl : k ≠ l) (hk : d.Q k = q) (hl : d.Q l = q) (Φ : Scalar n) :
    RegularCode d q Φ (siteWorld (copyPlacement d u i j k l) Φ) := by
  have hn := copies_carry (u := u) hi hj
  have hp := copies_carry (u := u) hk hl
  refine siteWorld_code ⟨(copyPlacement d u i j k l).restrictScalars ℝ,fun _ => rfl⟩
    ?_ ?_ ?_ (copy_current_lift hu hq hij hi hj hkl hk hl Φ) ?_
  · intro t X a
    simp only [copyPlacement_eq,Pi.add_apply,turnDW,Matrix.cons_val_zero,Matrix.cons_val_one,
      hn t,hp t,smul_add]
  · intro X
    have hs := sum_disjoint hq hn hp (fun _ Y => jrDensity Y)
      (fun _ => (density_zero_iff _).mpr rfl) (X 0) (X 1)
    simp only [copyPlacement_eq,Pi.add_apply,hs]
    rw [mul_add,copies_number hu hij,copies_number hu hkl,jrDensity,
      Fin.sum_univ_two]
  · intro X
    have hs := sum_disjoint hq hn hp (fun a Y => d.Q a * jrDensity Y)
      (by intro a; rw [(density_zero_iff _).mpr rfl,mul_zero]) (X 0) (X 1)
    simp only [copyPlacement_eq,Pi.add_apply,hs]
    rw [mul_add,copies_density hu hij hi hj,copies_density hu hkl hk hl]
    ring
  · exact fun s => copyData_current hu hq hij hi hj hkl hk hl Φ s.1.2 s.1.1 s.2.1 s.2.2

end SeedCore.V5.ChargeC
