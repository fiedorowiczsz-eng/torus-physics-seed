import SeedCore.V5.Zeeman.B7WilsonFluxNecessity
import SeedCore.V5.Zeeman.B7WilsonPlanes

/-!
# B7.2. Dokładne kryterium odpowiedzi chiralnych stanów własnych w tle zerowym

Strumień przez płytki o parzystych długościach obu osi może dać wkład
tylko przez współczynnik naprzemienny w obu osiach. Dla każdej takiej
składowej podajemy jawny stan z niezerowym wkładem, ze znaną energią.
Mowa o elementach macierzowych w przestrzeni własnej. Wybór gałęzi
wymaga odrębnego warunku rzutowanego Hellmanna–Feynmana.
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
variable {m r q E s : ℝ} {a b : Fin 3} {u v : Fin 3 → ℝ} {U V : DiracField n}

omit [∀ a, NeZero (n a)] in
theorem chiral_mix (hU : Chiral s U) (hV : Chiral s V) (z : ℂ) :
    Chiral s (U + z • V) := by
  change betaD U + z • betaD V = (s : ℂ) • (U + z • V)
  unfold Chiral at hU hV
  rw [hU, hV, smul_add, smul_comm z (s : ℂ)]

omit [∀ a, NeZero (n a)] in
theorem innerD_add_left (X Y Z : DiracField n) :
    innerD (X + Y) Z = innerD X Z + innerD Y Z := by
  rw [← innerD_star, innerD_add, star_add, innerD_star, innerD_star]

theorem imaginary_mix (r q : ℝ) (D : LinkArray n)
    (hu : innerD U (dH r q 0 D U) = 0) (hv : innerD V (dH r q 0 D V) = 0)
    (z : ℝ) (h : innerD U (dH r q 0 D V) = (z : ℂ) * Complex.I) :
    innerD (U + Complex.I • V) (dH r q 0 D (U + Complex.I • V)) = -2 * (z : ℂ) := by
  have hh : innerD V (dH r q 0 D U) = star (innerD U (dH r q 0 D V)) := by
    rw [innerD_star, dH_hermitian]
  have hl : dH r q 0 D (U + Complex.I • V) =
      dH r q 0 D U + Complex.I • dH r q 0 D V := by
    rw [← dOperator_apply, map_add, map_smul, dOperator_apply, dOperator_apply]
  rw [hl, innerD_add_left, innerD_smul_left, innerD_add, innerD_add, innerD_smul, innerD_smul,
    hu, hv, hh, h]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination 2 * (z : ℂ) * Complex.I_sq

def pairSigns (a b : Fin 3) (z : ℝ) (c : Fin 3) : ℝ :=
  if c = a then -1 else if c = b then 1 else z

theorem pairSigns_sum (hab : a ≠ b) (z : ℝ) : ∑ i, pairSigns a b z i = z := by
  obtain ⟨c,hca,hcb⟩ := (show ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j by decide) a b
  have hcomp : ({a,b,c} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [hab, Ne.symm hca, Ne.symm hcb])
  rw [← hcomp]
  simp [hab, Ne.symm hca, Ne.symm hcb, pairSigns, hca, hcb, Ne.symm hab]

omit [∀ a, NeZero (n a)] in
theorem pairSigns_allowed (ha : Even (n a)) (b : Fin 3) {z : ℝ}
    (hz : z = 1 ∨ z = -1 ∧ ∀ c, Even (n c)) : Allowed n (pairSigns a b z) := by
  refine ⟨fun c => ?_, fun c hc => ?_⟩
  · have hh : z = 1 ∨ z = -1 := hz.imp_right And.left
    unfold pairSigns
    split_ifs <;> simp [hh]
  · rcases hz with rfl | ⟨_,h⟩
    · by_cases h : c = a
      · rwa [h]
      · norm_num [pairSigns,h] at hc
    · exact h c

def witness (n : Fin 3 → ℕ) (s z : ℝ) (a b : Fin 3) : DiracField n :=
  plane n s (pairSigns a b z) + Complex.I • plane n s (pairSigns b a z)

theorem witness_response (r q : ℝ) (D : LinkArray n) (hs : s ^ 2 = 1)
    (hab : a ≠ b) (ha : Even (n a)) (hb : Even (n b)) {z : ℝ}
    (hz : z = 1 ∨ z = -1 ∧ ∀ c, Even (n c)) :
    innerD (witness n s z a b) (dH r q 0 D (witness n s z a b)) =
      ((-2 * r * q * s * alternatingFlux D a b : ℝ) : ℂ) := by
  let X := plane n s (pairSigns a b z)
  let Y := plane n s (pairSigns b a z)
  have cx : Chiral s X := plane_chiral _ hs _
  have cy : Chiral s Y := plane_chiral _ hs _
  have hx : Corner (pairSigns a b z) X := plane_corner s (pairSigns_allowed ha b hz)
  have hy : Corner (pairSigns b a z) Y := plane_corner s (pairSigns_allowed hb a hz)
  have hxx : innerD X (dH r q 0 D X) = 0 := by
    rw [corner_element r q D hs cx cx hx hx]
    simp
  have hyy : innerD Y (dH r q 0 D Y) = 0 := by
    rw [corner_element r q D hs cy cy hy hy]
    simp
  have hxy : innerD X (dH r q 0 D Y) = ((r*q*s*alternatingFlux D a b : ℝ) : ℂ) * Complex.I := by
    have hz0 : diracInner (X 0) (Y 0) = 2 := by
      unfold X Y
      rw [plane_zero, plane_zero]
      norm_num [diracInner, pairInner, sign_sq hs]
    have hrest (c : Fin 3) (hca : c ≠ a) (hcb : c ≠ b) :
        pairSigns a b z c = pairSigns b a z c := by simp [pairSigns,hca,hcb]
    rw [corner_flux_element r q D hs cx cy hx hy (plane_ne s _) (plane_ne s _) hab
        (by simp [pairSigns]) (by simp [pairSigns, hab]) (by simp [pairSigns, Ne.symm hab])
        (by simp [pairSigns]) hrest, hz0]
    push_cast
    ring
  unfold witness
  rw [imaginary_mix r q D hxx hyy _ hxy]
  push_cast
  ring

theorem witness_eigen (q : ℝ) (hs : s ^ 2 = 1) (hab : a ≠ b)
    (ha : Even (n a)) (hb : Even (n b)) {z : ℝ}
    (hz : z = 1 ∨ z = -1 ∧ ∀ c, Even (n c)) (hE : s*E = m+r*(3-z)) :
    Chiral s (witness n s z a b) ∧ Eigen m r q 0 E (witness n s z a b) := by
  have hx : Eigen m r q 0 E (plane n s (pairSigns a b z)) :=
    plane_eigen q hs (pairSigns_allowed ha b hz) (by rwa [pairSigns_sum hab])
  have hy : Eigen m r q 0 E (plane n s (pairSigns b a z)) :=
    plane_eigen q hs (pairSigns_allowed hb a hz) (by rwa [pairSigns_sum (Ne.symm hab)])
  exact ⟨chiral_mix (plane_chiral _ hs _) (plane_chiral _ hs _) _, hx.add (hy.smul _)⟩

theorem free_response_iff (m r q E : ℝ) (D : LinkArray n) {s : ℝ} (hs : s ^ 2 = 1) :
    (∃ Ψ : DiracField n, Ψ ≠ 0 ∧ Chiral s Ψ ∧ Eigen m r q 0 E Ψ ∧
      innerD Ψ (dH r q 0 D Ψ) ≠ 0) ↔
      r ≠ 0 ∧ q ≠ 0 ∧ HasAlternatingFlux D ∧
        (s*E = m+2*r ∨ s*E = m+4*r ∧ ∀ c, Even (n c)) := by
  constructor
  · rintro ⟨Ψ,_,hc,he,hd⟩
    exact free_flux_necessary hs hc he hd
  · rintro ⟨hr,hq,⟨a,b,hab,ha,hb,hf⟩,hE⟩
    obtain ⟨z,hz,hzE⟩ : ∃ z : ℝ, (z = 1 ∨ z = -1 ∧ ∀ c, Even (n c)) ∧ s*E = m+r*(3-z) := by
      rcases hE with h | ⟨h,h'⟩
      · exact ⟨1,Or.inl rfl,by rw [h]; ring⟩
      · exact ⟨-1,Or.inr ⟨rfl,h'⟩,by rw [h]; ring⟩
    obtain ⟨hc,he⟩ := witness_eigen q hs hab ha hb hz hzE
    have hd : innerD (witness n s z a b) (dH r q 0 D (witness n s z a b)) ≠ 0 := by
      rw [witness_response r q D hs hab ha hb hz, Complex.ofReal_ne_zero]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr) hq)
        (sign_ne hs)) hf
    refine ⟨witness n s z a b,?_,hc,he,hd⟩
    intro hn
    apply hd
    simp [hn, innerD, diracInner, pairInner]

/-- Po zapomnieniu energii jedynym warunkiem geometrycznym jest właściwa
składowa strumienia. Wystarcza powłoka sE = m + 2r. -/
theorem free_response_some_energy_iff (m r q : ℝ) (D : LinkArray n) {s : ℝ} (hs : s ^ 2 = 1) :
    (∃ (E : ℝ) (Ψ : DiracField n), Ψ ≠ 0 ∧ Chiral s Ψ ∧ Eigen m r q 0 E Ψ ∧
      innerD Ψ (dH r q 0 D Ψ) ≠ 0) ↔ r ≠ 0 ∧ q ≠ 0 ∧ HasAlternatingFlux D := by
  constructor
  · rintro ⟨E,h⟩
    obtain ⟨hr,hq,hf,_⟩ := (free_response_iff m r q E D hs).mp h
    exact ⟨hr,hq,hf⟩
  · rintro ⟨hr,hq,hf⟩
    refine ⟨s*(m+2*r),(free_response_iff m r q _ D hs).mpr ⟨hr,hq,hf,Or.inl ?_⟩⟩
    rw [← mul_assoc, ← sq, hs, one_mul]

end SeedCore.V5.B7Wilson
