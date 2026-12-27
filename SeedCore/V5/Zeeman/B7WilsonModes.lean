import SeedCore.V5.Zeeman.B7WilsonBase

/-!
# B7.2. Kiedy wektor chiralny jest stanem własnym

Równanie wymusza osobno zerowanie bloku kinetycznego i równanie własne
masy z Wilsonem. Nie wymaga to komutowania tych dwóch bloków.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B7Wilson

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open scoped BigOperators Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem covDiff_smul (q : ℝ) (A : LinkArray n) (a : Fin 3) (c : ℂ)
    (u : WeylField n) (x : Sites n) :
    covDiff q A a (c • u) x = c • covDiff q A a u x := by
  unfold covDiff
  rw [Pi.smul_apply, Pi.smul_apply, smul_comm _ c, smul_comm (gridLink _ _ _ _) c,
    ← smul_sub, smul_comm _ c]

theorem weylKin_smul (s q : ℝ) (A : LinkArray n) (c : ℂ) (u : WeylField n) (x : Sites n) :
    weylKin s q A (c • u) x = c • weylKin s q A u x := by
  unfold weylKin
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [covDiff_smul, pauli_smul, smul_comm _ c]

theorem weylKin_minus (q : ℝ) (A : LinkArray n) (u : WeylField n) (x : Sites n) :
    weylKin (-1) q A u x = -weylKin 1 q A u x := by
  unfold weylKin
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

theorem wilsonLap_smul (q : ℝ) (A : LinkArray n) (c : ℂ) (u : WeylField n) (x : Sites n) :
    wilsonLap q A (c • u) x = c • wilsonLap q A u x := by
  unfold wilsonLap
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.smul_apply, smul_sub]
  rw [smul_comm (2 : ℂ) c, smul_comm (star _) c, smul_comm (gridLink _ _ _ _) c]

theorem massWilsonOp_smul (m r q : ℝ) (A : LinkArray n) (c : ℂ) (u : WeylField n)
    (x : Sites n) :
    massWilsonOp m r q A (c • u) x = c • massWilsonOp m r q A u x := by
  unfold massWilsonOp
  rw [Pi.smul_apply, wilsonLap_smul, smul_comm (m : ℂ) c, smul_comm ((r / 2 : ℝ) : ℂ) c,
    smul_add]

theorem diracWilsonH_pack (m r q : ℝ) (A : LinkArray n) (s : ℝ) (u : WeylField n)
    (x : Sites n) :
    diracWilsonH m r q A (pack s u) x =
      (weylKin 1 q A u x + (s : ℂ) • massWilsonOp m r q A u x,
       -((s : ℂ) • weylKin 1 q A u x) + massWilsonOp m r q A u x) := by
  change (weylKin 1 q A u x + massWilsonOp m r q A ((s : ℂ) • u) x,
    weylKin (-1) q A ((s : ℂ) • u) x + massWilsonOp m r q A u x) = _
  rw [massWilsonOp_smul, weylKin_minus, weylKin_smul]

private theorem blocks {s : ℝ} (hs : s ^ 2 = 1) (E : ℝ) (k w u : SeedPair) :
    (k + (s : ℂ) • w, -((s : ℂ) • k) + w) =
        (E : ℂ) • (u, (s : ℂ) • u) ↔
      k = 0 ∧ w = ((s * E : ℝ) : ℂ) • u := by
  have he : (E : ℂ) • (s : ℂ) • u = ((s * E : ℝ) : ℂ) • u := by
    rw [smul_smul, mul_comm, Complex.ofReal_mul]
  have h2 (z : SeedPair) : (s : ℂ) • (s : ℂ) • z = z := by
    rw [smul_smul, sign_sq hs, one_smul]
  simp only [Prod.smul_mk, Prod.mk.injEq, he]
  constructor
  · rintro ⟨hl, hr⟩
    have hh := congrArg (fun z : SeedPair => (s : ℂ) • z) hr
    change (s : ℂ) • (-((s : ℂ) • k) + w) = (s : ℂ) • ((s * E : ℝ) : ℂ) • u at hh
    rw [smul_add, smul_neg, h2, ← he, smul_comm (s : ℂ) (E : ℂ), h2] at hh
    have hk : k = -k := add_right_cancel (hl.trans hh.symm)
    have hz : (2 : ℂ) • k = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hk
    have h0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    refine ⟨h0, ?_⟩
    simpa only [h0, smul_zero, neg_zero, zero_add] using hr
  · rintro ⟨rfl, rfl⟩
    rw [← he, smul_comm (s : ℂ) (E : ℂ), h2, smul_zero, neg_zero, zero_add, zero_add]
    exact ⟨rfl, rfl⟩

theorem pack_eigen_iff (m r q : ℝ) (A : LinkArray n) (E : ℝ) {s : ℝ}
    (hs : s ^ 2 = 1) (u : WeylField n) :
    Eigen m r q A E (pack s u) ↔
      weylKin 1 q A u = 0 ∧ massWilsonOp m r q A u = ((s * E : ℝ) : ℂ) • u := by
  unfold Eigen
  constructor
  · intro h
    have hpt (x : Sites n) :=
      (blocks hs E (weylKin 1 q A u x) (massWilsonOp m r q A u x) (u x)).mp
        ((diracWilsonH_pack m r q A s u x).symm.trans (congrFun h x))
    exact ⟨funext fun x => (hpt x).1, funext fun x => (hpt x).2⟩
  · rintro ⟨hk, hw⟩
    funext x
    rw [diracWilsonH_pack]
    exact (blocks hs E _ _ (u x)).mpr ⟨congrFun hk x, congrFun hw x⟩

theorem chiral_eigen_iff (m r q : ℝ) (A : LinkArray n) (E : ℝ) {s : ℝ}
    (hs : s ^ 2 = 1) {Ψ : DiracField n} (hc : Chiral s Ψ) :
    Eigen m r q A E Ψ ↔
      weylKin 1 q A (left Ψ) = 0 ∧
        massWilsonOp m r q A (left Ψ) = ((s * E : ℝ) : ℂ) • left Ψ := by
  exact (iff_of_eq (congrArg (Eigen m r q A E) hc.eq_pack)).trans
    (pack_eigen_iff m r q A E hs (left Ψ))

/-- Jawny warunek widmowy dla niezerowego r. -/
theorem mass_eigen_iff_lap {r : ℝ} (hr : r ≠ 0) (m q : ℝ) (A : LinkArray n)
    (L : ℝ) (u : WeylField n) :
    massWilsonOp m r q A u = (L : ℂ) • u ↔
      wilsonLap q A u = ((2 * (L - m) / r : ℝ) : ℂ) • u := by
  have hc : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by exact div_ne_zero hr (by norm_num))
  have hs : ((r / 2 : ℝ) : ℂ) * ((2 * (L - m) / r : ℝ) : ℂ) = (L : ℂ) - (m : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    field_simp
  have hf : massWilsonOp m r q A u = (m : ℂ) • u + ((r / 2 : ℝ) : ℂ) • wilsonLap q A u := rfl
  rw [hf, add_comm, ← eq_sub_iff_add_eq, ← sub_smul, ← hs, mul_smul]
  exact smul_right_inj hc

theorem chiral_exists_iff (m r q : ℝ) (A : LinkArray n) (E : ℝ) {s : ℝ}
    (hs : s ^ 2 = 1) :
    (∃ Ψ : DiracField n, Ψ ≠ 0 ∧ Chiral s Ψ ∧ Eigen m r q A E Ψ) ↔
      ∃ u : WeylField n, u ≠ 0 ∧ weylKin 1 q A u = 0 ∧
        massWilsonOp m r q A u = ((s * E : ℝ) : ℂ) • u := by
  constructor
  · rintro ⟨Ψ, hn, hc, he⟩
    refine ⟨left Ψ, ?_, (chiral_eigen_iff m r q A E hs hc).mp he⟩
    exact (pack_ne_zero_iff s _).mp (fun h => hn (hc.eq_pack.trans h))
  · rintro ⟨u, hn, hk, hw⟩
    exact ⟨pack s u, (pack_ne_zero_iff s _).mpr hn, chiral_pack hs u,
      (pack_eigen_iff m r q A E hs u).mpr ⟨hk, hw⟩⟩

end SeedCore.V5.B7Wilson
