import SeedCore.L5_MonopoleChargeBianchi
import SeedCore.L5_GeorgiGlashowSpectrum

/-!
# SeedCore.L5_MonopoleBianchiBridge — Most `cubeCharge ↔ latticeMonopoleCharge`, wymuszenie antymonopola na 3-torusie i jednoznaczność modu zerowego JR (indeks = 1)

Fala 13, Moduł 1 — zamyka wprost wszystkie otwarte uwagi audytowe z `41_RAPORT_FALA12_BIANCHI_SPECTRUM_JR.txt` (§5.3, §5.4 i §5.9):

1. **Formalny most między ładunkiem kostki (`cubeCharge`) a ładunkiem kratowym z `flux_bianchi_zero` (`latticeMonopoleCharge`):**
   - `seedLinkPhase u a x := Complex.arg (pairInner (u x) (u (after a x)))` — pole łączy U(1) Berry'ego/Hopfa na dowolnym 3-torusie `Sites n`.
   - `localCube u x` — ograniczenie pola `u : Sites n → SeedPair` do lokalnej kostki jednostkowej przy węźle `x`.
   - **`facePhase_localCube_eq_flux`**: każda z 6 ścian lokalnej kostki ma zorientowaną fazę równą dokładnie `± flux (seedLinkPhase u)`.
   - **`latticeMonopoleCharge_seedLinkPhase_eq_cubeCharge`**: poza cięciem gałęziowym `red = π` na trzech ścianach bazowych zachodzi ŚCISŁA równość `latticeMonopoleCharge (seedLinkPhase u) x = cubeCharge (localCube u x)`.
2. **Konstruktywny świadek na okresowym 3-torusie `3×3×3` wymuszający antymonopol (§5.4):**
   - `torusHedgehog : Sites torus3 → SeedPair` — osadzenie `seedHedgehog` na okresowym 3-torusie `3×3×3`.
   - **`torusHedgehog_charge_zero_eq_one`**: `latticeMonopoleCharge (seedLinkPhase torusHedgehog) 0 = 1`.
   - **`exists_torus_monopole_forces_antimonopole`**: na okresowym 3-torusie obecność komórki o ładunku `+1` wymusza (przez `sum_latticeMonopoleCharge_eq_zero`) istnienie innej komórki `y ≠ 0` o ładunku ujemnym `< 0`.
3. **Jednoznaczność modu zerowego Jackiwa–Rebbiego w 1D (formalny indeks = 1, §5.9):**
   - **`jr1d_zero_mode_unique`**: każde rozwiązanie `g'(x) = -v tanh(κ x) g(x)` spełnia `∀ x, g x = g 0 * jr1dZeroMode v κ x`.
   - W połączeniu z `jr1d_opposite_chirality_no_decay` przestrzeń rozwiązań zanikających ma wymiar dokładnie `1` dla dodatniej i `0` dla przeciwnej chiralności (`jr1d_index_one_summary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_MonopoleBianchiBridge

open Real Finset
open SeedCore L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_MonopoleChargeBianchi
open SeedCore.L5_GeorgiGlashowSpectrum
open scoped BigOperators

/-! ### 1. Redukcja fazy dla kąta przeciwnego poza cięciem `red θ = π` -/

theorem red_neg_of_ne_pi {θ : ℝ} (h : red θ ≠ Real.pi) : red (-θ) = -red θ := by
  have hmem := red_mem θ
  have hlt : red θ < Real.pi := lt_of_le_of_ne (by linarith [hmem.2]) h
  have hgt : -Real.pi < red θ := hmem.1
  have hsub := sub_red θ
  unfold red at hlt hgt hsub ⊢
  rw [toIocMod_eq_iff]
  refine ⟨⟨by linarith, by linarith⟩, -toIocDiv two_pi_pos (-Real.pi) θ, ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  linarith

/-! ### 2. Most `localCube ↔ seedLinkPhase` na dowolnym 3-torusie `Sites n` -/

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Pole łączy `U(1)` Berry'ego/Hopfa wygenerowane z pola par Ziarna `u : Sites n → SeedPair`. -/
def seedLinkPhase (u : Sites n → SeedPair) : LinkArray n :=
  fun a x => Complex.arg (pairInner (u x) (u (after a x)))

/-- Wierzchołek 3-torusa `Sites n` przesunięty od `x` o wektor binarny `c : Fin 3 → Fin 2`. -/
def localSite (x : Sites n) (c : Fin 3 → Fin 2) : Sites n :=
  let x0 := if c 0 = 1 then after 0 x else x
  let x1 := if c 1 = 1 then after 1 x0 else x0
  if c 2 = 1 then after 2 x1 else x1

/-- Ograniczenie pola `u : Sites n → SeedPair` do lokalnej kostki jednostkowej przy węźle `x`. -/
def localCube (u : Sites n → SeedPair) (x : Sites n) : (Fin 3 → Fin 2) → SeedPair :=
  fun c => u (localSite x c)

private lemma localSite_edge_step (x : Sites n) (l : Fin 3 × Fin 2 × Fin 2) :
    localSite x (edgeVertex l 1) = after l.1 (localSite x (edgeVertex l 0)) := by
  obtain ⟨k, a, b⟩ := l
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [localSite, edgeVertex, SeedCore.L3_LatticeHodge.after_comm] <;>
    exact SeedCore.L3_LatticeHodge.after_comm _ _ _

private lemma seedEdgePhase_localCube (u : Sites n → SeedPair) (x : Sites n)
    (l : Fin 3 × Fin 2 × Fin 2) :
    seedEdgePhase (localCube u x) l =
      seedLinkPhase u l.1 (localSite x (edgeVertex l 0)) := by
  unfold seedEdgePhase localCube seedLinkPhase
  rw [localSite_edge_step]

/-- **Każda z 6 ścian lokalnej kostki ma zorientowaną fazę równą dokładnie `± flux (seedLinkPhase u)`.** -/
theorem facePhase_localCube_eq_flux (u : Sites n → SeedPair) (x : Sites n) :
    facePhase cubeIncidence (seedEdgePhase (localCube u x)) (0, 0) = -flux (seedLinkPhase u) 1 2 x ∧
    facePhase cubeIncidence (seedEdgePhase (localCube u x)) (0, 1) = flux (seedLinkPhase u) 1 2 (after 0 x) ∧
    facePhase cubeIncidence (seedEdgePhase (localCube u x)) (1, 0) = -flux (seedLinkPhase u) 2 0 x ∧
    facePhase cubeIncidence (seedEdgePhase (localCube u x)) (1, 1) = flux (seedLinkPhase u) 2 0 (after 1 x) ∧
    facePhase cubeIncidence (seedEdgePhase (localCube u x)) (2, 0) = -flux (seedLinkPhase u) 0 1 x ∧
    facePhase cubeIncidence (seedEdgePhase (localCube u x)) (2, 1) = flux (seedLinkPhase u) 0 1 (after 2 x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [facePhase, seedEdgePhase_localCube, Fintype.sum_prod_type, Fin.sum_univ_three,
               Fin.sum_univ_two]
    simp [cubeIncidence, edgeVertex, localSite, flux, SeedCore.L3_LatticeHodge.after_comm]
    ring

/-- **Most `latticeMonopoleCharge ↔ cubeCharge` na dowolnym 3-torusie `Sites n`:**
jeśli strumienie na 3 ścianach bazowych przy węźle `x` nie leżą dokładnie na cięciu `red = π`,
to dyskretny ładunek DeGranda–Toussainta z `flux_bianchi_zero` równa się DOKŁADNIE
ładowi kostki `cubeCharge (localCube u x)`. -/
theorem latticeMonopoleCharge_seedLinkPhase_eq_cubeCharge (u : Sites n → SeedPair) (x : Sites n)
    (h0 : red (flux (seedLinkPhase u) 1 2 x) ≠ Real.pi)
    (h1 : red (flux (seedLinkPhase u) 2 0 x) ≠ Real.pi)
    (h2 : red (flux (seedLinkPhase u) 0 1 x) ≠ Real.pi) :
    latticeMonopoleCharge (seedLinkPhase u) x = cubeCharge (localCube u x) := by
  obtain ⟨hf00, hf01, hf10, hf11, hf20, hf21⟩ := facePhase_localCube_eq_flux u x
  unfold latticeMonopoleCharge dtDivB cubeCharge
  congr 1
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  rw [hf00, hf01, hf10, hf11, hf20, hf21,
      red_neg_of_ne_pi h0, red_neg_of_ne_pi h1, red_neg_of_ne_pi h2]
  ring

end Lattice

/-! ### 3. Konstruktywny świadek na okresowym 3-torusie `3×3×3` wymuszający antymonopol -/

def torus3 : Fin 3 → ℕ := fun _ => 3

instance torus3_neZero : ∀ a : Fin 3, NeZero (torus3 a) := fun _ => ⟨by simp [torus3]⟩

/-- Osadzenie świadka `seedHedgehog` w rogu `0` okresowego 3-torusa `3×3×3`. -/
def torusHedgehog (x : Sites torus3) : SeedPair :=
  if h : (x 0).val < 2 ∧ (x 1).val < 2 ∧ (x 2).val < 2 then
    seedHedgehog fun a =>
      ⟨(x a).val, by
        fin_cases a
        · exact h.1
        · exact h.2.1
        · exact h.2.2⟩
  else
    (1, 0)

private lemma localCube_torusHedgehog_zero :
    localCube torusHedgehog (0 : Sites torus3) = seedHedgehog := by
  funext c
  have hc (i : Fin 3) : c i = 0 ∨ c i = 1 := by
    generalize c i = t
    fin_cases t <;> simp
  have h0 : (localSite (0 : Sites torus3) c 0).val = (c 0).val := by
    rcases hc 0 with hc0 | hc0 <;> rcases hc 1 with hc1 | hc1 <;> rcases hc 2 with hc2 | hc2 <;>
      simp [localSite, hc0, hc1, hc2, after, torus3] <;> decide
  have h1 : (localSite (0 : Sites torus3) c 1).val = (c 1).val := by
    rcases hc 0 with hc0 | hc0 <;> rcases hc 1 with hc1 | hc1 <;> rcases hc 2 with hc2 | hc2 <;>
      simp [localSite, hc0, hc1, hc2, after, torus3] <;> decide
  have h2 : (localSite (0 : Sites torus3) c 2).val = (c 2).val := by
    rcases hc 0 with hc0 | hc0 <;> rcases hc 1 with hc1 | hc1 <;> rcases hc 2 with hc2 | hc2 <;>
      simp [localSite, hc0, hc1, hc2, after, torus3] <;> decide
  have hlt : (localSite (0 : Sites torus3) c 0).val < 2 ∧
             (localSite (0 : Sites torus3) c 1).val < 2 ∧
             (localSite (0 : Sites torus3) c 2).val < 2 := by
    rw [h0, h1, h2]; exact ⟨(c 0).isLt, (c 1).isLt, (c 2).isLt⟩
  unfold localCube torusHedgehog
  rw [dite_eq_left hlt]
  congr 1
  funext a
  apply Fin.ext
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

private lemma red_ne_pi_of_red_neg_eq {θ c : ℝ} (h : red (-θ) = c)
    (hc1 : -Real.pi < c) (hc2 : c < Real.pi) : red θ ≠ Real.pi := by
  have hneg : red θ = -c := by
    have h1 := red_neg_of_ne_pi (θ := -θ) (by rw [h]; exact hc2.ne)
    rw [neg_neg, h] at h1
    exact h1
  rw [hneg]
  linarith

/-- Na okresowym 3-torusie `3×3×3` komórka `0` pola `torusHedgehog` ma dokładny ładunek `+1`. -/
theorem torusHedgehog_charge_zero_eq_one :
    latticeMonopoleCharge (seedLinkPhase torusHedgehog) (0 : Sites torus3) = 1 := by
  obtain ⟨hf00, _, hf10, _, hf20, _⟩ := facePhase_localCube_eq_flux torusHedgehog (0 : Sites torus3)
  rw [localCube_torusHedgehog_zero] at hf00 hf10 hf20
  have hp := Real.pi_pos
  have hred_eq {x c : ℝ} (z : ℤ) (h1 : -Real.pi < c) (h2 : c ≤ Real.pi)
      (hx : x = c + z * (2 * Real.pi)) : red x = c := by
    unfold red
    rw [toIocMod_eq_iff]
    exact ⟨⟨h1, by linarith⟩, z, by rw [hx, zsmul_eq_mul]⟩
  have hface_edge (l : Fin 3 × Fin 2 × Fin 2) :
      seedEdgePhase seedHedgehog l =
        ![![![0, 0], ![Real.pi, 0]], ![![Real.pi, 0], ![0, 0]],
          ![![-(Real.pi / 2), 0], ![0, Real.pi / 2]]] l.1 l.2.1 l.2.2 := by
    obtain ⟨k, a, b⟩ := l
    fin_cases k <;> fin_cases a <;> fin_cases b <;>
      simp [seedEdgePhase, edgeVertex, seedHedgehog, pairInner, Complex.arg_neg_one,
            Complex.arg_I, Complex.arg_neg_I]
  have h00 : red (-flux (seedLinkPhase torusHedgehog) 1 2 0) = Real.pi / 2 := by
    rw [← hf00]
    simp only [facePhase, hface_edge, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [cubeIncidence]
    exact hred_eq (-1) (by linarith) (by linarith) (by push_cast; linarith)
  have h10 : red (-flux (seedLinkPhase torusHedgehog) 2 0 0) = Real.pi / 2 := by
    rw [← hf10]
    simp only [facePhase, hface_edge, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [cubeIncidence]
    exact hred_eq 0 (by linarith) (by linarith) (by push_cast; linarith)
  have h20 : red (-flux (seedLinkPhase torusHedgehog) 0 1 0) = 0 := by
    rw [← hf20]
    simp only [facePhase, hface_edge, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [cubeIncidence]
    exact hred_eq 1 (by linarith) (by linarith) (by push_cast; linarith)
  rw [latticeMonopoleCharge_seedLinkPhase_eq_cubeCharge torusHedgehog 0
        (red_ne_pi_of_red_neg_eq h00 (by linarith) (by linarith))
        (red_ne_pi_of_red_neg_eq h10 (by linarith) (by linarith))
        (red_ne_pi_of_red_neg_eq h20 (by linarith) (by linarith)),
      localCube_torusHedgehog_zero, cubeCharge_hedgehog]

/-- **Na okresowym 3-torusie monopol o ładunku `+1` formalnie wymusza obecność antymonopola (`< 0`):**
z `torusHedgehog_charge_zero_eq_one` i `sum_latticeMonopoleCharge_eq_zero` wynika istnienie innego
węzła `y ≠ 0` o ściśle ujemnym ładunku topologicznym. -/
theorem exists_torus_monopole_forces_antimonopole :
    ∃ (u : Sites torus3 → SeedPair) (y : Sites torus3),
      latticeMonopoleCharge (seedLinkPhase u) 0 = 1 ∧
      y ≠ 0 ∧
      latticeMonopoleCharge (seedLinkPhase u) y < 0 := by
  refine ⟨torusHedgehog, ?_⟩
  by_contra hno
  push Not at hno
  have hge : ∀ y : Sites torus3, y ≠ 0 → 0 ≤ latticeMonopoleCharge (seedLinkPhase torusHedgehog) y :=
    fun y hy => hno y torusHedgehog_charge_zero_eq_one hy
  have hsum := sum_latticeMonopoleCharge_eq_zero (seedLinkPhase torusHedgehog)
  have hsplit :
      (∑ x : Sites torus3, latticeMonopoleCharge (seedLinkPhase torusHedgehog) x) =
      latticeMonopoleCharge (seedLinkPhase torusHedgehog) 0 +
      ∑ x ∈ Finset.univ.erase (0 : Sites torus3),
        latticeMonopoleCharge (seedLinkPhase torusHedgehog) x := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Sites torus3))]
  have hrest :
      0 ≤ ∑ x ∈ Finset.univ.erase (0 : Sites torus3),
        latticeMonopoleCharge (seedLinkPhase torusHedgehog) x :=
    Finset.sum_nonneg fun y hy => hge y (Finset.ne_of_mem_erase hy)
  rw [hsplit, torusHedgehog_charge_zero_eq_one] at hsum
  linarith

/-! ### 4. Jednoznaczność modu zerowego Jackiwa–Rebbiego w 1D (formalny indeks = 1, §5.9) -/

/-- **Jednoznaczność modu zerowego Jackiwa–Rebbiego w 1D z dokładnością do stałej:**
każde rozwiązanie `g'(x) = -v tanh(κ x) g(x)` spełnia `∀ x, g x = g 0 * jr1dZeroMode v κ x`. -/
theorem jr1d_zero_mode_unique {v κ : ℝ} (hκ : κ ≠ 0) {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, HasDerivAt g (-(v * Real.tanh (κ * x)) * g x) x) (x : ℝ) :
    g x = g 0 * jr1dZeroMode v κ x := by
  have hprod_rate (s : ℝ) : HasDerivAt (fun t => g t * jr1dZeroMode (-v) κ t) 0 s := by
    have hd := (hg s).mul (jr1d_zero_mode_ode (-v) κ hκ s)
    refine hd.congr_deriv ?_
    ring
  have hconst : g x * jr1dZeroMode (-v) κ x = g 0 * jr1dZeroMode (-v) κ 0 :=
    is_const_of_deriv_eq_zero
      (fun s => (hprod_rate s).differentiableAt) (fun s => (hprod_rate s).deriv) x 0
  rw [jr1d_zero_mode_at_zero, mul_one] at hconst
  have hinv : jr1dZeroMode (-v) κ x * jr1dZeroMode v κ x = 1 := by
    unfold jr1dZeroMode
    rw [← Real.rpow_add (Real.cosh_pos _)]
    have hexp : -(-v / κ) + -(v / κ) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  calc g x = g x * (jr1dZeroMode (-v) κ x * jr1dZeroMode v κ x) := by rw [hinv, mul_one]
    _ = (g x * jr1dZeroMode (-v) κ x) * jr1dZeroMode v κ x := by ring
    _ = g 0 * jr1dZeroMode v κ x := by rw [hconst]

/-- **Podsumowanie indeksu topologicznego `1` w 1D modelu Jackiwa–Rebbiego (`v > 0, κ > 0`):**
(1) dodatnia chiralność ma dokładnie 1-wymiarową przestrzeń modu zerowego rozpiętą na `jr1dZeroMode v κ`
    z wykładniczym zanikiem `≤ 2^(v/κ) exp(-v|x|)`;
(2) przeciwna chiralność nie ma żadnego niezerowego rozwiązania zanikającego (`∀ x, |f 0| ≤ |f x|`). -/
theorem jr1d_index_one_summary {v κ : ℝ} (hv : 0 < v) (hκ : 0 < κ) :
    (∀ x, HasDerivAt (jr1dZeroMode v κ) (-(v * Real.tanh (κ * x)) * jr1dZeroMode v κ x) x) ∧
    (∀ x, jr1dZeroMode v κ x ≤ (2 : ℝ) ^ (v / κ) * Real.exp (-v * |x|)) ∧
    (∀ g : ℝ → ℝ, (∀ x, HasDerivAt g (-(v * Real.tanh (κ * x)) * g x) x) →
      ∀ x, g x = g 0 * jr1dZeroMode v κ x) ∧
    (∀ f : ℝ → ℝ, (∀ x, HasDerivAt f (v * Real.tanh (κ * x) * f x) x) →
      ∀ x, |f 0| ≤ |f x|) :=
  ⟨fun x => jr1d_zero_mode_ode v κ hκ.ne' x,
   fun x => jr1d_zero_mode_exp_decay hv hκ x,
   fun _ hg x => jr1d_zero_mode_unique hκ.ne' hg x,
   fun _ hf x => jr1d_opposite_chirality_no_decay hv hκ hf x⟩

#print axioms red_neg_of_ne_pi
#print axioms facePhase_localCube_eq_flux
#print axioms latticeMonopoleCharge_seedLinkPhase_eq_cubeCharge
#print axioms torusHedgehog_charge_zero_eq_one
#print axioms exists_torus_monopole_forces_antimonopole
#print axioms jr1d_zero_mode_unique
#print axioms jr1d_index_one_summary

end SeedCore.L5_MonopoleBianchiBridge
