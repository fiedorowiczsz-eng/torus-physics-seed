import SeedCore.V5.Charge.ChargeCColour

/-!
# Komutant kinetyki Diraca w bazie Weyla

Trzy macierze alfa generują rozszczepienie L/R przez swój iloczyn.
Na każdej połówce dwie macierze Pauliego już wyznaczają skalar.
Masa beta i macierz axial łączą obie połówki i utożsamiają skalary.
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

/-- Współczynnik kinetyczny w SEED, bez czynnika −is i części Wilsona. -/
def alphaSpin (a : Fin 3) (p : DiracSpinor) : DiracSpinor :=
  (pauli a p.1, -pauli a p.2)

/-- Dwa skalary na spinie, niezależne od indeksu izospinu. -/
def weylScale (l r : ℂ) (p : DiracSpinor) : DiracSpinor := (l • p.1, r • p.2)

theorem weyl_linear (l r : ℂ) : SpinLinear (weylScale l r) := by
  intro c d p v
  apply Prod.ext <;> simp only [weylScale, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_add, smul_comm l c, smul_comm l d, smul_comm r c, smul_comm r d]

theorem weyl_equal (c : ℂ) (p : DiracSpinor) : weylScale c c p = c • p := rfl

theorem alpha_product (p : DiracSpinor) :
    alphaSpin 0 (alphaSpin 1 (alphaSpin 2 p)) = Complex.I • (p.1,-p.2) := by
  apply Prod.ext <;> apply Prod.ext <;> simp [alphaSpin, pauli, linearStep]

/-- Wersja na przestrzeni pary SEED, z liniowością zapisaną punktowo. -/
theorem pauli_scalar (F : SeedPair → SeedPair)
    (hF : ∀ (z w : ℂ) (p q : SeedPair), F (z • p + w • q) = z • F p + w • F q)
    (h : ∀ a p, F (pauli a p) = pauli a (F p)) :
    ∃ c : ℂ, ∀ p : SeedPair, F p = c • p := by
  have hz := h 2 (1,0)
  have hx := h 0 (1,0)
  simp [pauli, linearStep] at hz hx
  have hy := congrArg Prod.snd hz
  change (F (1,0)).2 = -(F (1,0)).2 at hy
  have h0 : (F (1,0)).2 = 0 := by
    apply (mul_eq_zero.mp (show (2 : ℂ) * (F (1,0)).2 = 0 by linear_combination hy)).resolve_left
    exact two_ne_zero
  refine ⟨(F (1,0)).1, fun p => ?_⟩
  have e : p = p.1 • ((1,0) : SeedPair) + p.2 • ((0,1) : SeedPair) := by simp
  calc
    F p = p.1 • F (1,0) + p.2 • F (0,1) := (congrArg F e).trans (hF _ _ _ _)
    _ = _ := by
      rw [hx]
      apply Prod.ext <;> simp [h0,mul_comm]

/-- Trzy kierunki przestrzenne rozdzielają dwie reprezentacje Weyla. -/
theorem alpha_commutant {F : SpinEnd}
    (h : ∀ a p, F (alphaSpin a p) = alphaSpin a (F p)) :
    ∃ l r : ℂ, ∀ p, F p = weylScale l r p := by
  have split (p : DiracSpinor) : F (p.1,-p.2) = ((F p).1,-(F p).2) := by
    apply (smul_right_inj Complex.I_ne_zero).mp
    rw [← map_smul, ← alpha_product, h, h, h, alpha_product]
  have neg_zero_vec (p : SeedPair) (hp : p = -p) : p = 0 := by
    apply (smul_eq_zero_iff_right (two_ne_zero : (2 : ℂ) ≠ 0)).mp
    rw [two_smul, ← neg_eq_iff_add_eq_zero, ← hp]
  have left (p : SeedPair) : (F (p,0)).2 = 0 := by
    apply neg_zero_vec
    simpa using congrArg Prod.snd (split (p,0))
  have right (p : SeedPair) : (F (0,p)).1 = 0 := by
    apply neg_zero_vec
    have e : ((0,-p) : DiracSpinor) = -((0,p) : DiracSpinor) := by simp
    have he := split (0,p)
    change F (0,-p) = _ at he
    rw [e, map_neg] at he
    exact (congrArg Prod.fst he).symm
  have hp0 (a : Fin 3) : pauli a 0 = 0 := by fin_cases a <;> simp [pauli, linearStep]
  obtain ⟨l,hl⟩ := pauli_scalar (fun p => (F (p,0)).1)
    (by
      intro c d p q
      simpa using congrArg Prod.fst (spin_linear F c d (p,0) (q,0)))
    (by
      intro a p
      simpa [alphaSpin, hp0] using congrArg Prod.fst (h a (p,0)))
  obtain ⟨r,hr⟩ := pauli_scalar (fun p => (F (0,p)).2)
    (by
      intro c d p q
      simpa using congrArg Prod.snd (spin_linear F c d (0,p) (0,q)))
    (by
      intro a p
      have e : ((0,-pauli a p) : DiracSpinor) = -((0,pauli a p) : DiracSpinor) := by simp
      have he := h a (0,p)
      simp only [alphaSpin, hp0, e, map_neg] at he
      exact neg_injective (congrArg Prod.snd he))
  refine ⟨l,r,fun p => ?_⟩
  have e : p = (p.1,0) + (0,p.2) := by simp
  calc
    F p = F (p.1,0) + F (0,p.2) := (congrArg F e).trans (map_add F _ _)
    _ = _ := by
      apply Prod.ext <;> simp [left, right, hl, hr, weylScale]

theorem beta_forces_equal {l r : ℂ}
    (h : ∀ p, weylScale l r (betaSpin p) = betaSpin (weylScale l r p)) : l = r := by
  simpa [weylScale,betaSpin] using congrArg (fun p : DiracSpinor => p.1.1) (h (0,(1,0)))

theorem axial_forces_equal {l r : ℂ}
    (h : ∀ p, weylScale l r (axial p) = axial (weylScale l r p)) : l = r := by
  have e := congrArg (fun p : DiracSpinor => p.2.1) (h ((1,0),0))
  simp [weylScale,axial] at e
  apply mul_left_cancel₀ Complex.I_ne_zero
  exact e.symm.trans (mul_comm _ _)

end SeedCore.V5.ChargeC
