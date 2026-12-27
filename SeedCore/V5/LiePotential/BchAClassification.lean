import SeedCore.V5.LiePotential.BchABijection
import SeedCore.V5.LiePotential.BchAOffAxis

/-!
# Dokładny zakres symetrii energii dla ustalonego cechowania

Na kracie z dwiema czynnymi osiami pozostają wyłącznie stałe obroty.
Jeśli co najwyżej jedna oś jest czynna, dodatkowo wolno zmieniać znaki
lokalnie przy q ≠ 0. Ciągłość nie wchodzi do definicji Preserves.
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

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {q : ℝ} {a b : Fin 3} {g : Gauge n}

def Thin (n : Fin 3 → ℕ) : Prop := ∀ i j, 1 < n i → 1 < n j → i = j

def KeepsZero (q : ℝ) (g : Gauge n) : Prop :=
  ∀ A : Potential n, energy A = 0 → ∃ B, Lifts q g A B ∧ energy B = 0

theorem Preserves.keepsZero (h : Preserves q g) : KeepsZero q g := by
  intro A hA
  obtain ⟨B,hB,he⟩ := h A
  exact ⟨B,hB,he.trans hA⟩

theorem neutral_constant (hg : KeepsZero 0 g) : ∀ x, g.val x = g.val 0 := by
  obtain ⟨B,hB,_⟩ := hg 0 energy_zero
  apply constant_of_edges
  intro i x
  have he : jump g i x = 1 := by
    simpa [jump,project,nonAbelianGaugeTransform,link_neutral] using
      (congrFun (congrFun hB i) x).symm
  have h := jump_cancel g i x
  rw [he,Matrix.one_mul] at h
  exact h.symm

theorem loop_commutes (hq : q ≠ 0) (hg : KeepsZero q g) (ha : n a = 1)
    (b : Fin 3) (x : Sites n) {M : Mat2} (hm : IsSU2Mat M) :
    Commute (jump g b x) M := by
  let y := after b x
  let W := (g.val y)ᴴ * M * g.val y
  have hw : IsSU2Mat W := su2_mul (su2_mul (su2_dagger (g.property y)) hm) (g.property y)
  obtain ⟨X,hX⟩ := link_surjective hq hw
  obtain ⟨B,hB,hz⟩ := hg (fun _ _ => X) ((energy_zero_iff _).mpr (by simp [curl]))
  have h₀ := (curl_zero_iff _ _ _ _).mp ((energy_zero_iff _).mp hz a b x)
  rw [collapsed ha,add_left_inj] at h₀
  have hl (z : Sites n) : link q (B a z) = g.val z * W * (g.val z)ᴴ := by
    simpa only [project,nonAbelianGaugeTransform,collapsed ha,hX] using
      congrFun (congrFun hB a) z
  have h₁ : jump g b x * M * (jump g b x)ᴴ = M := by
    calc
      _ = g.val x * W * (g.val x)ᴴ := by
        simp only [jump,y,W,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = _ := by
        rw [← hl,h₀,hl]
        exact undo_endpoint (g.property y) (g.property y) M
  have hj := jump_su2 g b x
  change jump g b x * M = M * jump g b x
  rw [← Matrix.mul_one (jump g b x * M), ← hj.1, ← Matrix.mul_assoc, h₁]

theorem loop_central (hq : q ≠ 0) (hg : KeepsZero q g) (ha : n a = 1) : CentralJumps g := by
  intro b x
  by_contra! h
  obtain ⟨u,hu,t,ht,hJ⟩ := noncentral_hopf (jump_su2 g b x) h.1 h.2
  obtain ⟨v,hv,hn⟩ := transverse_axis hu
  have hc := loop_commutes hq hg ha b x (hopf_su2 hv (Real.pi / 2))
  rw [hJ,commute_hopf_iff hv (by simp)] at hc
  exact hn ((commute_hopf_iff hu ht _).mp hc.symm).symm

theorem thin_bijection (hq : q ≠ 0) (ht : Thin n) (hc : CentralJumps g) :
    ∃ F : Potential n ≃ Potential n, ∀ A, Lifts q g A (F A) ∧ energy (F A) = energy A := by
  obtain ⟨F,hF,hloop⟩ := central_bijection hq hc
  refine ⟨F,fun A => ⟨hF A,?_⟩⟩
  let T := adjMap (g.unitary 0)
  have he (i j : Fin 3) (x : Sites n) : curl (F A) i j x = adj (g.unitary 0) (curl A i j x) := by
    change curl (F A) i j x = T (curl A i j x)
    by_cases hi : n i = 1
    · simp only [curl,T,collapsed hi,map_sub,map_add,hloop A i _ hi]
      abel
    by_cases hj : n j = 1
    · simp only [curl,T,collapsed hj,map_sub,map_add,hloop A j _ hj]
      abel
    have hij := ht i j (by have := NeZero.ne (n i); omega)
      (by have := NeZero.ne (n j); omega)
    subst j
    simp [curl]
  simp only [energy,he,adj,trPair_conjugate (g.unitary 0)]

theorem thin_suffices (hq : q ≠ 0) (ht : Thin n) (hc : CentralJumps g) : Preserves q g := by
  obtain ⟨F,hF⟩ := thin_bijection hq ht hc
  exact fun A => ⟨F A,hF A⟩

/-- Klasyfikacja także dla okresów jeden, ładunku zerowego i całkowicie
dowolnych wyborów logarytmów zależnych od całej konfiguracji. -/
theorem preserves_iff (q : ℝ) (g : Gauge n) :
    Preserves q g ↔ (∀ x, g.val x = g.val 0) ∨ (q ≠ 0 ∧ Thin n ∧ CentralJumps g) := by
  constructor
  · intro hg
    by_cases hq : q = 0
    · subst q
      exact Or.inl (neutral_constant hg.keepsZero)
    by_cases h : Thin n
    · obtain ⟨i,hi⟩ := SeedCore.V5.B1Restrict.other_axis 0
      have he : n 0 = 1 ∨ n i = 1 := by
        by_contra! hne
        exact hi (h 0 i (by have := NeZero.ne (n 0); omega)
          (by have := NeZero.ne (n i); omega))
      exact Or.inr ⟨hq,h,he.elim (loop_central hq hg.keepsZero) (loop_central hq hg.keepsZero)⟩
    unfold Thin at h
    push Not at h
    obtain ⟨i,j,hi,hj,hij⟩ := h
    exact Or.inl ((preserves_two_axes hq hij hi hj g).mp hg)
  · rintro (hc | ⟨hq,ht,hc⟩)
    · exact global_lift q g hc
    exact thin_suffices hq ht hc

/-- W tej geometrii samo istnienie wyniku dla każdego wejścia jest
równoważne istnieniu jednej bijekcji zachowującej energię. -/
theorem preserves_bijective_iff (q : ℝ) (g : Gauge n) :
    (∃ F : Potential n ≃ Potential n, ∀ A, Lifts q g A (F A) ∧ energy (F A) = energy A) ↔
      Preserves q g := by
  constructor
  · rintro ⟨F,hF⟩ A
    exact ⟨F A,hF A⟩
  · intro h
    rcases (preserves_iff q g).mp h with hg | ⟨hq,ht,hc⟩
    · obtain ⟨F,_,hF⟩ := constant_bijection q g hg
      exact ⟨F,hF⟩
    exact thin_bijection hq ht hc

end SeedCore.V5.BchA
