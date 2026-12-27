import SeedCore.V5.Zeeman.B7WilsonAlternation
import SeedCore.V5.Zeeman.B7WilsonCorners

/-!
# B7.2. Konieczność naprzemiennego strumienia przy A = 0

Dla elementu między dwoma charakterami o tej samej energii znaki równe
nie wnoszą wkładu. Pozostaje jedna para różnych znaków. Iloczyn lokalny
jest wielokrotnością charakteru naprzemiennego tej pary osi.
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
variable {m r q E s : ℝ} {U V : DiracField n} {u v : Fin 3 → ℝ}

private theorem local_star (X Y : DiracSpinor) :
    star (diracInner X Y) = diracInner Y X := by
  rw [diracInner, diracInner, star_add, pairInner_conj, pairInner_conj]

private theorem local_smul (t : ℂ) (X Y : DiracSpinor) :
    diracInner X (t • Y) = t * diracInner X Y := by
  simp only [diracInner, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right, mul_add]

private theorem corner_forward (q : ℝ) (D : LinkArray n)
    (hV : Chiral s V) (hv : Corner v V) (U : DiracField n) (a : Fin 3) (x : Sites n) :
    star (dLink q 0 D a x) * diracInner (U x) (betaD V (after a x)) =
      -(q : ℂ) * D a x * Complex.I * s * v a * diracInner (U x) (V x) := by
  unfold Chiral at hV
  rw [hV, Pi.smul_apply, (hv.2 a).apply, local_smul, local_smul, dLink, gridLink_zero, mul_one]
  simp only [star_mul, show ∀ z : ℝ, star (z : ℂ) = z by simp,
    show star Complex.I = -Complex.I by simp, Complex.ofReal_mul]
  ring

theorem corner_element (r q : ℝ) (D : LinkArray n) (hs : s ^ 2 = 1)
    (hU : Chiral s U) (hV : Chiral s V) (hu : Corner u U) (hv : Corner v V) :
    innerD U (dH r q 0 D V) =
      ((r/2 : ℝ) : ℂ) * q * s * Complex.I *
        ∑ x, (∑ c, (D c x : ℂ) * ((v c : ℂ) - u c)) * diracInner (U x) (V x) := by
  rw [chiral_dH_form r q 0 D hs hU hV]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold wilsonForward
  simp only [star_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
  rw [corner_forward q D hV hv, corner_forward q D hU hu]
  simp only [star_mul, local_star, star_neg, show ∀ z : ℝ, star (z : ℂ) = z by simp,
    show star Complex.I = -Complex.I by simp]
  ring

theorem corner_overlap (hu : Corner u U) (hv : Corner v V)
    {a b : Fin 3} (hab : a ≠ b) (ha : Even (n a)) (hb : Even (n b))
    (hua : u a = -1) (hva : v a = 1) (hub : u b = 1) (hvb : v b = -1)
    (hrest : ∀ c, c ≠ a → c ≠ b → u c = v c) (x : Sites n) :
    diracInner (U x) (V x) = (checker a b x : ℂ) * diracInner (U 0) (V 0) := by
  refine checker_factor hab ha hb (fun y => diracInner (U y) (V y)) ?_ x
  intro c y
  have hh : diracInner (U (after c y)) (V (after c y)) =
      (u c : ℂ) * ((v c : ℂ) * diracInner (U y) (V y)) := by
    rw [(hu.2 c).apply, (hv.2 c).apply, ← local_star, local_smul, star_mul, local_star,
      local_smul]
    simp [mul_comm]
  rw [hh]
  by_cases h : c = a
  · subst c
    simp [hua,hva]
  by_cases h' : c = b
  · subst c
    simp [hub,hvb]
  rw [ite_eq_right (not_or.mpr ⟨h,h'⟩), hrest c h h']
  rcases hv.1 c with e | e <;> simp [e]

omit [∀ a, NeZero (n a)] in
private theorem pair_weight (D : LinkArray n) {a b : Fin 3} (hab : a ≠ b)
    (hua : u a = -1) (hva : v a = 1) (hub : u b = 1) (hvb : v b = -1)
    (hrest : ∀ c, c ≠ a → c ≠ b → u c = v c) (x : Sites n) :
    (∑ c, (D c x : ℂ) * ((v c : ℂ) - u c)) = 2 * ((D a x : ℂ) - D b x) := by
  have hsub : ({a,b} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · simp [hab, hua, hva, hub, hvb]
    ring
  · intro c _ h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    rw [hrest c h.1 h.2, sub_self, mul_zero]

/-- Wzór na element pozadiagonalny przez strumień v4, ze znakiem ustalonym
przez wybór osi a, na której pierwszy charakter zmienia znak. -/
theorem corner_flux_element (r q : ℝ) (D : LinkArray n) (hs : s ^ 2 = 1)
    (hU : Chiral s U) (hV : Chiral s V) (hu : Corner u U) (hv : Corner v V)
    (nu : U ≠ 0) (nv : V ≠ 0) {a b : Fin 3} (hab : a ≠ b)
    (hua : u a = -1) (hva : v a = 1) (hub : u b = 1) (hvb : v b = -1)
    (hrest : ∀ c, c ≠ a → c ≠ b → u c = v c) :
    innerD U (dH r q 0 D V) =
      ((r/2 : ℝ) : ℂ) * q * s * Complex.I *
        ((alternatingFlux D a b : ℂ) * diracInner (U 0) (V 0)) := by
  have ha := hu.even_of_minus nu hua
  have hb := hv.even_of_minus nv hvb
  rw [corner_element r q D hs hU hV hu hv, alternatingFlux_eq D hab ha hb]
  apply congrArg (fun z : ℂ => ((r/2 : ℝ) : ℂ) * q * s * Complex.I * z)
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_sub,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, pair_weight D hab hua hva hub hvb hrest,
    corner_overlap hu hv hab ha hb hua hva hub hvb hrest]
  ring

theorem free_flux_necessary {Ψ : DiracField n} (hs : s ^ 2 = 1)
    (hc : Chiral s Ψ) (he : Eigen m r q 0 E Ψ) {D : LinkArray n}
    (hd : innerD Ψ (dH r q 0 D Ψ) ≠ 0) :
    r ≠ 0 ∧ q ≠ 0 ∧ HasAlternatingFlux D ∧
      (s*E = m+2*r ∨ s*E = m+4*r ∧ ∀ c, Even (n c)) := by
  obtain ⟨hr,hq,_⟩ := (chiral_dH_ne_iff r q 0 D hs hc).mp hd
  refine ⟨hr,hq,?_⟩
  obtain ⟨X,Y,x,y,nx,ny,cx,cy,ex,ey,hx,hy,hxy⟩ := select_pair hs hc he hd
  have hsum : ∑ i, x i = ∑ i, y i := by
    have hh := (hx.energy hs nx cx ex).symm.trans (hy.energy hs ny cy ey)
    have h := mul_left_cancel₀ hr (add_left_cancel hh)
    linarith
  have hne : x ≠ y := by
    rintro rfl
    apply hxy
    rw [corner_element r q D hs cx cy hx hy]
    simp
  obtain ⟨a,b,hab,hxa,hya,hxb,hyb,hrest⟩ := equal_weight_signs hx.1 hy.1 hsum hne
  have ha := hx.even_of_minus nx hxa
  have hb := hy.even_of_minus ny hyb
  refine ⟨⟨a,b,hab,ha,hb,?_⟩,?_⟩
  · intro hz
    apply hxy
    rw [corner_flux_element r q D hs cx cy hx hy nx ny hab hxa hya hxb hyb hrest, hz,
      Complex.ofReal_zero, zero_mul, mul_zero]
  · have hn : Ψ ≠ 0 := by
      intro hz
      apply hd
      simp [hz, innerD, diracInner, pairInner]
    rcases free_nonzero_middle hs hn hc he hd with hj | hj
    · exact Or.inl hj
    refine Or.inr ⟨hj,fun c => ?_⟩
    by_cases hca : c = a
    · rwa [hca]
    by_cases hcb : c = b
    · rwa [hcb]
    have hcomp : ({a,b,c} : Finset (Fin 3)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hab, Ne.symm hca, Ne.symm hcb])
    have hh := hx.energy hs nx cx ex
    rw [← hcomp] at hh
    simp [hab, Ne.symm hca, Ne.symm hcb, hxa, hxb] at hh
    apply hx.even_of_minus nx
    rcases hx.1 c with hp | hp
    · rw [hp] at hh
      exfalso
      apply hr
      linarith
    · exact hp

end SeedCore.V5.B7Wilson
