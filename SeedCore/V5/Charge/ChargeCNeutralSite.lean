import SeedCore.V5.Charge.ChargeCBalance

/-!
# Dokładny zakres neutralności dla generatora zależnego od węzła

Poza zakresem skalarności istnieje generator spełniający Q(x)² = I.
Na tym samym niezerowym polu w każdym węźle zerują się oba momenty,
lecz prędkość działania na nim jest wszędzie niezerowa. Tutaj
rozpatrujemy operator przy A = 0 i dane w jednej chwili.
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
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)
open SeedCore.V5.B1Restrict (gaussLaw)

variable {i j : Fin 5}

theorem flip_missing (h : i ≠ j) (k : Fin 5) :
    gammaFlip k (missingPair i j) = missingPair i j ∨
      gammaFlip k (missingPair i j) = -missingPair i j := by
  by_cases hi : k = i
  · subst k
    right
    apply LinearMap.ext
    intro p
    simp only [gammaFlip,LinearMap.comp_apply,missing_apply,map_smul,gamma_twice,
      LinearMap.neg_apply,gamma_anti h.symm p,smul_neg]
  by_cases hj : k = j
  · subst k
    right
    apply LinearMap.ext
    intro p
    simp only [gammaFlip,LinearMap.comp_apply,missing_apply,map_smul,gamma_twice,
      LinearMap.neg_apply,gamma_anti h.symm p,smul_neg]
  exact Or.inl (gammaFlip_fixed.mpr (missing_commutes hi hj))

theorem iterated_sign {F L : SpinEnd} {a : Fin 3} (k : ℕ)
    (hf : spinFlip a F = F ∨ spinFlip a F = -F) (hl : L = F ∨ L = -F) :
    (spinFlip a)^[k] L = F ∨ (spinFlip a)^[k] L = -F := by
  induction k with
  | zero => exact hl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with he | he
    · rwa [he]
    · have hneg : spinFlip a (-F) = -spinFlip a F := by
        apply LinearMap.ext
        intro p
        simp only [spinFlip_apply,LinearMap.neg_apply,alpha_negate]
      rw [he,hneg]
      rcases hf with h | h <;> simp [h]

theorem balanced_extension (h : i ≠ j) {n : Fin 3 → ℕ} (x : Sites n) :
    BalancedInvolution (spinExtension (missingPair i j) x) := by
  have hf (a : Fin 3) : spinFlip a (missingPair i j) = missingPair i j ∨
      spinFlip a (missingPair i j) = -missingPair i j := by
    fin_cases a
    · exact flip_missing h 0
    · exact flip_missing h 1
    · exact flip_missing h 2
  have hs : latticeSpin x (missingPair i j) = missingPair i j ∨
      latticeSpin x (missingPair i j) = -missingPair i j :=
    iterated_sign _ (hf 0) (iterated_sign _ (hf 1) (iterated_sign _ (hf 2) (Or.inl rfl)))
  rw [spinExtension]
  rcases hs with he | he
  · rw [he]
    exact balanced_missing h
  · rw [he]
    exact (balanced_missing h).negated

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m r g : ℝ} {b : Mode}

theorem balanced_generator (h : ¬ ScalarRange n b m r g) :
    ∃ Q : Sites n → Internal, PointwiseCommutant (massOp b) m r g Q ∧
      (∀ x, HermitianCharge (Q x)) ∧ ∀ x, BalancedInvolution (Q x) := by
  by_cases hr : r = 0
  · subst r
    have hh : ¬ FourActive n b m g := by simpa [ScalarRange] using h
    unfold FourActive at hh
    push Not at hh
    obtain ⟨i,j,hij,hi,hj⟩ := hh
    have ho : OriginSpin n (massOp b) m g (missingPair i j) := by
      apply origin_iff_active.mpr
      exact fun _ hk => gammaFlip_fixed.mpr (missing_commutes
        (fun e => hi (e ▸ hk)) (fun e => hj (e ▸ hk)))
    exact ⟨_,pointwise_iff.mpr (ho.extend (mode_anti b)),(missing_hermitian hij).extension,
      balanced_extension hij⟩
  · obtain ⟨ht,hh,_⟩ := wilson_nonscalar (b := b) (n := n) (m := m) (g := g)
      hr (by simpa [ScalarRange,hr] using h)
    exact ⟨_,ht,hh,balanced_parity⟩

/-- Przy braku skalarności wystarczają zerowe pola elektryczne, stałe
pole fermionów i dowolnie zadane tło łączy oraz Higgsa. W drugą stronę
już sam abelowy Gauss wyklucza obsadzenie generatora. -/
theorem site_neutral_iff (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) :
    (∃ (Q : Sites n → Internal) (Ψ : DoubletField n) (E : LinkArray n),
      PointwiseCommutant (massOp b) m r g Q ∧ (∀ x, HermitianCharge (Q x)) ∧
      (∀ x, Q x (Ψ x) ≠ 0) ∧ (∀ x, divergence E x = chargeDensity (Q x) (Ψ x)) ∧
      gaussLaw 1 0 U 0 Φ 0 Ψ) ↔ ¬ ScalarRange n b m r g := by
  constructor
  · rintro ⟨Q,Ψ,E,ht,hh,hn,hg,_⟩ hs
    have he := (site_total_iff hs ht hh Ψ E).mp (by simp [hg])
    apply hn 0
    rcases he with he | he <;> simp [he]
  · intro hn
    obtain ⟨Q,ht,hh,hq⟩ := balanced_generator hn
    refine ⟨Q,fun _ => balancedWeyl 1 1,0,ht,hh,fun x => (hq x).active,?_,
      balanced_gauss _ _ U Φ⟩
    intro x
    simp [divergence,diff,chargeDensity,(hq x).2]

end SeedCore.V5.ChargeC
