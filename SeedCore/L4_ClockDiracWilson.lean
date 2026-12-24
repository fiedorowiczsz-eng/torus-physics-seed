import SeedCore.L4_DiracWilsonMaxwell
import SeedCore.L3_LinkTransport
import SeedCore.Bridges.Matter_ClockDirac_Bridge

/-!
# SeedCore.L4_ClockDiracWilson — spacer zegarowy a operator Diraca–Wilsona

Moduł spina trzy niezależnie zweryfikowane elementy:

* most `Matter_ClockDirac_Bridge` (cykl sześciu warstw P3 z dwoma przeciwnymi zegarami `Q`,
  którego generator czasowy ma masę `contrast κ u` bez masy wejściowej),
* operator `L4_DiracWilsonMaxwell.diracWilsonH` na torusie `Sites n`,
* koszt ogniwa `L3_LinkTransport.linkMismatchCost`.

## Co dokładnie jest udowodnione (i czego NIE twierdzimy)

1. `diracWilsonH_planeWave_eq_walkGenerator`: na modzie płaskim `k` przy `A = 0`
   operator `diracWilsonH (a·M) r q 0`, po zamianie chiralności `chiralSwap`, jest dokładnie równy
   `a ×` generatorowi spaceru `TDM240_BrickwallGenerator_Bridge.generator` z pędem
   `p_i = waveNum k i / a` i masą `M + wilsonMass a r p`.
2. `clock_cycle_eq_diracWilsonH_r_zero`: generator cyklu zegarowego (pochodna w `t = 0`)
   odpowiada DOKŁADNIE przypadkowi `r = 0` (naiwny symbol `sin p_a`) z masą kratową
   `a · contrast κ u`. Spacer zegarowy NIE generuje członu Wilsona.
3. `diracWilsonH_sub_clock_cycle` i `clock_cycle_ne_diracWilsonH_of_r_ne_zero`: dla `r ≠ 0`
   różnica to dokładnie `r ∑ (1 - cos θ_a)` razy mod płaski; jest niezerowa poza
   `∑ (1 - cos θ_a) = 0`. Człon Wilsona trzeba więc dodać z zewnątrz (jak robi to
   `wilson_walk_generator_limit` w moście P3, którego docstring mówi wprost:
   „We do not assume that it is already built into P6”).
4. `clock_walk_doublers`: w każdym z 8 narożników strefy Brillouina generator spaceru zegarowego
   jest identyczny jak w `p = 0` — spacer zegarowy ma podwajacze fermionowe; usuwa je dopiero
   `r > 0` (`L4_DiracWilsonMaxwell.wilson_eliminates_all_doublers`).
5. `wilsonSymbol_continuum_limit`: przy ustalonym pędzie fizycznym `p` i masie `M` przeskalowany
   symbol Diraca–Wilsona dąży (dla `a → 0`) do `seedWeylDiracOp p M`, niezależnie od `r`.
   To granica SYMBOLU (pojedynczego modu), a nie zbieżność propagatorów ani pełnej dynamiki.
6. `wilsonLap_energy_eq_linkCost` i `diracWilsonH_scalar_wilson_part_eq_linkCost`:
   `∑_x ⟨ψ(x), wilsonLap ψ (x)⟩` jest DOKŁADNIE sumą kosztów L3 `‖ψ(x+a) − U_a(x) ψ(x)‖²`
   po wszystkich ogniwach, z fazami łączy `U_a(x) = gridLink q A a x` operatora `diracWilsonH`;
   część Wilsona gęstości skalarnej `ψ̄ψ` (β = zamiana chiralności) to `(r/2) ×` ten koszt dla
   obu chiralności. `linkCost_local_gauge` daje niezmienniczość KAŻDEGO ogniwa przy lokalnym
   cechowaniu `ψ(x) ↦ e^{iqh(x)} ψ(x)`, `A_a(x) ↦ A_a(x) + h(x+a) − h(x)`.

Zgodnie z zasadą acykliczności ten moduł NIE importuje `L8_LegacyCompat`; zamiana chiralności
`chiralSwap` jest zdefiniowana lokalnie (jest to ta sama funkcja co `L8_LegacyCompat.weylSwap`).
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L4_ClockDiracWilson

open SeedCore L0_Seed SID_Canonical.Act0_UnifiedPrimitives
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L3_LinkTransport
open SeedAlternatives (phase_add)
open SeedCore.L2_Memory240 (Box240)
open SeedCore.Bridges.TDM240_ContinuumDiracWalk_Bridge (seedWeylDiracOp)
open SeedCore.Bridges.TDM240_BrickwallGenerator_Bridge
  (generator sineMomentum wilsonMass diracWalk_derivative sineMomentum_limit wilson_limit
    dirac_linear_combination)
open SeedCore.Bridges.Matter_ClockDirac_Bridge (cycle clock_generates_coupling)
open SeedCore.Bridges.Matter_ClockInertia_Bridge (contrast)
open Filter Topology
open scoped BigOperators

/-! ### 1. Lokalna zamiana chiralności -/

/-- Zamiana chiralności `(ψ_L, ψ_R) ↦ (ψ_R, ψ_L)`; w bazie Weyla jest to macierz `β = γ⁰`. -/
def chiralSwap (Ψ : DiracSpinor) : DiracSpinor := (Ψ.2, Ψ.1)

theorem chiralSwap_chiralSwap (Ψ : DiracSpinor) : chiralSwap (chiralSwap Ψ) = Ψ := rfl

theorem chiralSwap_smulDirac (c : ℂ) (Ψ : DiracSpinor) :
    chiralSwap (smulDirac c Ψ) = smulDirac c (chiralSwap Ψ) := rfl

/-- `chiralSwap` splata symbol `L4_DiracMaxwellBridge.diracSymbol` z operatorem mostu
`TDM240_ContinuumDiracWalk_Bridge.seedWeylDiracOp` (z pędem `sin p_a`). -/
theorem chiralSwap_diracSymbol (m : ℝ) (p : Fin 3 → ℝ) (Ψ : DiracSpinor) :
    chiralSwap (diracSymbol m p Ψ) =
      seedWeylDiracOp (Real.sin (p 0)) (Real.sin (p 1)) (Real.sin (p 2)) m (chiralSwap Ψ) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp [chiralSwap, diracSymbol, seedWeylDiracOp, Fin.sum_univ_three, pauli, linearStep] <;>
    ring

/-! ### 2. Symbol kratowy = `a ×` generator spaceru -/

theorem seedWeylDiracOp_smul (c px py pz m : ℝ) (u : DiracSpinor) :
    seedWeylDiracOp (c * px) (c * py) (c * pz) (c * m) u =
      (c : ℂ) • seedWeylDiracOp px py pz m u := by
  obtain ⟨⟨l1, l2⟩, ⟨r1, r2⟩⟩ := u
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [seedWeylDiracOp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Complex.ofReal_mul] <;> ring

/-- Przy bezwymiarowym pędzie kratowym `θ` i pędzie fizycznym `p = θ / a` symbol
Diraca–Wilsona z masą kratową `a·M` jest dokładnie `a ×` generatorem spaceru P3 z masą
`M + wilsonMass a r p` (Wilson dodany z zewnątrz do masy spaceru). -/
theorem walkGenerator_eq_wilsonSymbol {a : ℝ} (ha : a ≠ 0) (M r : ℝ) (θ : Fin 3 → ℝ)
    (Ψ : DiracSpinor) :
    (a : ℂ) • generator a (θ 0 / a) (θ 1 / a) (θ 2 / a)
        (M + wilsonMass a r (θ 0 / a) (θ 1 / a) (θ 2 / a)) (chiralSwap Ψ) =
      chiralSwap (diracSymbol (wilsonEffMass (a * M) r θ) θ Ψ) := by
  have hθ (i : Fin 3) : a * (θ i / a) = θ i := mul_div_cancel₀ (θ i) ha
  have hs (i : Fin 3) : a * sineMomentum a (θ i / a) = Real.sin (θ i) := by
    rw [sineMomentum, hθ, mul_div_cancel₀ _ ha]
  have hm : a * (M + wilsonMass a r (θ 0 / a) (θ 1 / a) (θ 2 / a)) =
      wilsonEffMass (a * M) r θ := by
    rw [wilsonMass, wilsonEffMass, Fin.sum_univ_three, hθ, hθ, hθ]
    field_simp
  rw [chiralSwap_diracSymbol, generator, ← seedWeylDiracOp_smul, hs, hs, hs, hm]

section Lattice
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]

/-- Pęd fizyczny modu płaskiego `k` przy stałej siatki `a`. -/
def physMomentum (a : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) : ℝ := waveNum (n := n) k i / a

/-- **Twierdzenie 1 (fala płaska, położeniowo).** -/
theorem diracWilsonH_planeWave_eq_walkGenerator {a : ℝ} (ha : a ≠ 0) (M r q : ℝ)
    (k : Fin 3 → ℤ) (Ψ₀ : DiracSpinor) (x : Sites n) :
    chiralSwap (diracWilsonH (a * M) r q 0 (fun y => smulDirac (planeWave k y) Ψ₀) x) =
      smulDirac (planeWave k x) ((a : ℂ) •
        generator a (physMomentum (n := n) a k 0) (physMomentum (n := n) a k 1)
          (physMomentum (n := n) a k 2)
          (M + wilsonMass a r (physMomentum (n := n) a k 0) (physMomentum (n := n) a k 1)
            (physMomentum (n := n) a k 2))
          (chiralSwap Ψ₀)) := by
  rw [diracWilsonH_free_planeWave, chiralSwap_smulDirac,
    ← walkGenerator_eq_wilsonSymbol ha M r]
  rfl

/-! ### 3. Cykl zegarowy: dokładnie przypadek `r = 0` -/

/-- Pochodna czasowa cyklu zegarowego na stałym polu to `-i ×` generator z masą `contrast κ u`. -/
theorem clock_cycle_hasDerivAt (d px py pz α κ : ℝ) (u : SeedPair) (w : DiracSpinor)
    (y : Box240) :
    HasDerivAt (fun t => cycle d px py pz α κ u t (fun _ => w) y)
      ((-Complex.I) • generator d px py pz (contrast κ u) w) 0 := by
  simp only [clock_generates_coupling]
  exact diracWalk_derivative d px py pz (contrast κ u) w y

/-- **Twierdzenie 2 (spięcie dla `r = 0`).** Mod płaski `diracWilsonH` z `r = 0` i masą kratową
`a · contrast κ u`, po zamianie chiralności, to dokładnie `a · i ×` pochodna cyklu zegarowego
(o kroku `a`, pędzie fizycznym modu `k`) na stałym polu `chiralSwap Ψ₀`. -/
theorem clock_cycle_eq_diracWilsonH_r_zero {a : ℝ} (ha : a ≠ 0) (α κ q : ℝ) (u : SeedPair)
    (k : Fin 3 → ℤ) (Ψ₀ : DiracSpinor) (x : Sites n) (y : Box240) :
    chiralSwap (diracWilsonH (a * contrast κ u) 0 q 0 (fun z => smulDirac (planeWave k z) Ψ₀) x) =
      smulDirac (planeWave k x) (((a : ℂ) * Complex.I) •
        deriv (fun t => cycle a (physMomentum (n := n) a k 0) (physMomentum (n := n) a k 1)
          (physMomentum (n := n) a k 2) α κ u t (fun _ => chiralSwap Ψ₀) y) 0) := by
  have h0 : wilsonMass a 0 (physMomentum (n := n) a k 0) (physMomentum (n := n) a k 1)
      (physMomentum (n := n) a k 2) = 0 := by
    simp [wilsonMass]
  rw [(clock_cycle_hasDerivAt _ _ _ _ _ _ _ _ _).deriv, smul_smul,
    show (a : ℂ) * Complex.I * -Complex.I = a by
      rw [mul_neg, mul_assoc, Complex.I_mul_I]; ring,
    diracWilsonH_planeWave_eq_walkGenerator ha, h0, add_zero]

theorem diracSymbol_sub_mass (m m' : ℝ) (θ : Fin 3 → ℝ) (Ψ : DiracSpinor) :
    diracSymbol m θ Ψ - diracSymbol m' θ Ψ = (((m - m' : ℝ)) : ℂ) • chiralSwap Ψ := by
  refine Prod.ext ?_ ?_ <;>
    simp only [diracSymbol, chiralSwap, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, Complex.ofReal_sub, sub_smul] <;> abel

/-- **Twierdzenie 3 (defekt Wilsona).** Dla dowolnego `r` różnica między `diracWilsonH` z tym `r`
a wynikiem cyklu zegarowego (z tymi samymi danymi zegara) to dokładnie
`r ∑ (1 - cos θ_a)` razy mod płaski. -/
theorem diracWilsonH_sub_clock_cycle {a : ℝ} (ha : a ≠ 0) (α κ r q : ℝ) (u : SeedPair)
    (k : Fin 3 → ℤ) (Ψ₀ : DiracSpinor) (x : Sites n) (y : Box240) :
    chiralSwap (diracWilsonH (a * contrast κ u) r q 0 (fun z => smulDirac (planeWave k z) Ψ₀) x) -
      smulDirac (planeWave k x) (((a : ℂ) * Complex.I) •
        deriv (fun t => cycle a (physMomentum (n := n) a k 0) (physMomentum (n := n) a k 1)
          (physMomentum (n := n) a k 2) α κ u t (fun _ => chiralSwap Ψ₀) y) 0) =
      smulDirac (planeWave k x)
        (((r * ∑ i : Fin 3, (1 - Real.cos (waveNum (n := n) k i)) : ℝ) : ℂ) • Ψ₀) := by
  rw [← clock_cycle_eq_diracWilsonH_r_zero ha α κ q u k Ψ₀ x y, diracWilsonH_free_planeWave,
    diracWilsonH_free_planeWave]
  have e : wilsonEffMass (a * contrast κ u) r (waveNum (n := n) k) -
      wilsonEffMass (a * contrast κ u) 0 (waveNum (n := n) k) =
      r * ∑ i : Fin 3, (1 - Real.cos (waveNum (n := n) k i)) := by
    simp [wilsonEffMass]
  have hd := diracSymbol_sub_mass (wilsonEffMass (a * contrast κ u) r (waveNum (n := n) k))
    (wilsonEffMass (a * contrast κ u) 0 (waveNum (n := n) k)) (waveNum (n := n) k) Ψ₀
  rw [e] at hd
  refine Prod.ext ?_ ?_
  · have h1 := congrArg Prod.snd hd
    simp only [chiralSwap, smulDirac, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd] at h1 ⊢
    rw [← smul_sub, h1]
  · have h2 := congrArg Prod.fst hd
    simp only [chiralSwap, smulDirac, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd] at h2 ⊢
    rw [← smul_sub, h2]

theorem planeWave_ne_zero (k : Fin 3 → ℤ) (x : Sites n) : planeWave k x ≠ 0 := by
  unfold planeWave
  refine Finset.prod_ne_zero_iff.mpr fun b _ => ?_
  unfold modePhase
  set g := (k b : ZMod (n b)) * ZMod.finEquiv (n b) (x b)
  have h : ZMod.stdAddChar g * ZMod.stdAddChar (-g) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact left_ne_zero_of_mul_eq_one h

/-- **Wniosek (spacer zegarowy nie daje Wilsona).** Gdy `r ≠ 0`, `Ψ₀ ≠ 0` i mod nie leży w
`∑ (1 - cos θ_a) = 0`, wynik `diracWilsonH` z `r` NIE jest równy wynikowi cyklu zegarowego. -/
theorem clock_cycle_ne_diracWilsonH_of_r_ne_zero {a : ℝ} (ha : a ≠ 0) (α κ r q : ℝ)
    (u : SeedPair) (k : Fin 3 → ℤ) (Ψ₀ : DiracSpinor) (x : Sites n) (y : Box240)
    (hr : r ≠ 0) (hk : ∑ i : Fin 3, (1 - Real.cos (waveNum (n := n) k i)) ≠ 0) (hΨ : Ψ₀ ≠ 0) :
    chiralSwap (diracWilsonH (a * contrast κ u) r q 0 (fun z => smulDirac (planeWave k z) Ψ₀) x) ≠
      smulDirac (planeWave k x) (((a : ℂ) * Complex.I) •
        deriv (fun t => cycle a (physMomentum (n := n) a k 0) (physMomentum (n := n) a k 1)
          (physMomentum (n := n) a k 2) α κ u t (fun _ => chiralSwap Ψ₀) y) 0) := by
  intro h
  have hd := diracWilsonH_sub_clock_cycle (n := n) ha α κ r q u k Ψ₀ x y
  rw [h, sub_self] at hd
  have hc : (planeWave k x * ((r * ∑ i : Fin 3, (1 - Real.cos (waveNum (n := n) k i)) : ℝ) : ℂ))
      ≠ 0 :=
    mul_ne_zero (planeWave_ne_zero k x) (Complex.ofReal_ne_zero.mpr (mul_ne_zero hr hk))
  apply hΨ
  have h1 := congrArg Prod.fst hd
  have h2 := congrArg Prod.snd hd
  simp only [smulDirac, Prod.smul_fst, Prod.smul_snd, smul_smul, Prod.fst_zero,
    Prod.snd_zero] at h1 h2
  exact Prod.ext ((smul_eq_zero.mp h1.symm).resolve_left hc)
    ((smul_eq_zero.mp h2.symm).resolve_left hc)

end Lattice

/-! ### 4. Podwajacze spaceru zegarowego i granica ciągła symbolu -/

/-- Narożnik strefy Brillouina: `p_i ∈ {0, π/a}`. -/
def cornerMomentum (a : ℝ) (s : Fin 3 → Bool) (i : Fin 3) : ℝ :=
  if s i then Real.pi / a else 0

/-- **Twierdzenie 4 (podwajacze przy `r = 0`).** We wszystkich 8 narożnikach strefy Brillouina
generator spaceru (więc i cyklu zegarowego, z dowolną masą) jest identyczny jak w `p = 0`. -/
theorem clock_walk_doublers {a : ℝ} (ha : a ≠ 0) (m : ℝ) (s : Fin 3 → Bool) (w : DiracSpinor) :
    generator a (cornerMomentum a s 0) (cornerMomentum a s 1) (cornerMomentum a s 2) m w =
      generator a 0 0 0 m w := by
  have hc (i : Fin 3) : sineMomentum a (cornerMomentum a s i) = 0 := by
    unfold cornerMomentum sineMomentum
    split_ifs <;> simp [mul_div_cancel₀ _ ha]
  have h0 : sineMomentum a 0 = 0 := by simp [sineMomentum]
  simp only [generator, hc, h0]

/-- **Twierdzenie 5 (granica ciągła symbolu).** Przy ustalonym pędzie fizycznym `p` i masie `M`
przeskalowany symbol Diraca–Wilsona (θ = a p, masa kratowa a M) dąży do `seedWeylDiracOp p M`
dla `a → 0`, niezależnie od parametru Wilsona `r`. -/
theorem wilsonSymbol_continuum_limit (M r : ℝ) (p : Fin 3 → ℝ) (Ψ : DiracSpinor) :
    Tendsto (fun a : ℝ => ((a : ℂ)⁻¹) •
        chiralSwap (diracSymbol (wilsonEffMass (a * M) r (fun i => a * p i)) (fun i => a * p i) Ψ))
      (𝓝[≠] (0 : ℝ)) (𝓝 (seedWeylDiracOp (p 0) (p 1) (p 2) M (chiralSwap Ψ))) := by
  have hev : (fun a : ℝ => generator a (p 0) (p 1) (p 2)
        (M + wilsonMass a r (p 0) (p 1) (p 2)) (chiralSwap Ψ)) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun a : ℝ => ((a : ℂ)⁻¹) •
        chiralSwap (diracSymbol (wilsonEffMass (a * M) r (fun i => a * p i))
          (fun i => a * p i) Ψ)) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : a ≠ 0 := ha
    have key := walkGenerator_eq_wilsonSymbol ha' M r (fun i => a * p i) Ψ
    have hp (i : Fin 3) : a * p i / a = p i := mul_div_cancel_left₀ (p i) ha'
    simp only [hp] at key
    rw [← key, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha'), one_smul]
  refine Tendsto.congr' hev ?_
  have hm : Tendsto (fun a => M + wilsonMass a r (p 0) (p 1) (p 2)) (𝓝[≠] (0 : ℝ)) (𝓝 M) := by
    simpa only [add_zero] using (wilson_limit r (p 0) (p 1) (p 2)).const_add M
  have vec {g : ℝ → ℝ} {c : ℝ} (h : Tendsto g (𝓝[≠] 0) (𝓝 c)) (b : DiracSpinor) :
      Tendsto (fun a => (g a : ℂ) • b) (𝓝[≠] (0 : ℝ)) (𝓝 ((c : ℂ) • b)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp h).smul tendsto_const_nhds
  simp only [generator, dirac_linear_combination]
  exact (((vec (sineMomentum_limit (p 0)) _).add (vec (sineMomentum_limit (p 1)) _)).add
    (vec (sineMomentum_limit (p 2)) _)).add (vec hm _)

/-! ### 5. Fazy łączy `diracWilsonH` jako transport `L3_LinkTransport` -/

section LinkCost
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]

/-- Całkowity koszt L3 pola pary na wszystkich ogniwach, z fazami `U_a(x) = gridLink q A a x`. -/
def wilsonLinkCost (q : ℝ) (A : LinkArray n) (ψ : Sites n → SeedPair) : ℝ :=
  ∑ a : Fin 3, ∑ x : Sites n,
    (linkMismatchCost 1 (gridLink q A a x) (ψ x).1 (ψ (after a x)).1 +
      linkMismatchCost 1 (gridLink q A a x) (ψ x).2 (ψ (after a x)).2)

theorem wilsonLinkCost_nonneg (q : ℝ) (A : LinkArray n) (ψ : Sites n → SeedPair) :
    0 ≤ wilsonLinkCost q A ψ := by
  unfold wilsonLinkCost linkMismatchCost
  positivity

private lemma ofReal_norm_sq (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = star w * w := by
  rw [Complex.star_def, Complex.conj_mul']
  push_cast
  ring

private lemma axis_scalar_cost (a : Fin 3) (U : Sites n → ℂ) (hU : ∀ x, star (U x) * U x = 1)
    (f : Sites n → ℂ) :
    (∑ x : Sites n, star (f x) *
        (2 * f x - star (U x) * f (after a x) - U (before a x) * f (before a x))) =
      ∑ x : Sites n, ((linkMismatchCost 1 (U x) (f x) (f (after a x)) : ℝ) : ℂ) := by
  have hshift : (∑ x : Sites n, star (f x) * (U (before a x) * f (before a x))) =
      ∑ x : Sites n, star (f (after a x)) * (U x * f x) := by
    rw [← Equiv.sum_comp (translation (n := n) a)]
    refine Finset.sum_congr rfl fun x _ => ?_
    change star (f (after a x)) * (U (before a (after a x)) * f (before a (after a x))) = _
    rw [before_after]
  have hsq : (∑ x : Sites n, star (f (after a x)) * f (after a x)) =
      ∑ x : Sites n, star (f x) * f x :=
    Equiv.sum_comp (translation (n := n) a) (fun x => star (f x) * f x)
  have hR : (∑ x : Sites n, ((linkMismatchCost 1 (U x) (f x) (f (after a x)) : ℝ) : ℂ)) =
      (∑ x : Sites n, star (f (after a x)) * f (after a x)) +
        (∑ x : Sites n, star (f x) * f x) -
        (∑ x : Sites n, star (f x) * (star (U x) * f (after a x))) -
        (∑ x : Sites n, star (f (after a x)) * (U x * f x)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [linkMismatchCost, one_mul, ofReal_norm_sq]
    simp only [star_sub, star_mul]
    linear_combination (star (f x) * f x) * hU x
  have hL : (∑ x : Sites n, star (f x) *
        (2 * f x - star (U x) * f (after a x) - U (before a x) * f (before a x))) =
      2 * (∑ x : Sites n, star (f x) * f x) -
        (∑ x : Sites n, star (f x) * (star (U x) * f (after a x))) -
        (∑ x : Sites n, star (f x) * (U (before a x) * f (before a x))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hL, hR, hshift, hsq]
  ring

/-- **Twierdzenie 6 (laplasjan Wilsona = koszt ogniw L3).** -/
theorem wilsonLap_energy_eq_linkCost (q : ℝ) (A : LinkArray n) (ψ : Sites n → SeedPair) :
    (∑ x : Sites n, pairInner (ψ x) (wilsonLap q A ψ x)) = (wilsonLinkCost q A ψ : ℂ) := by
  have hpt (x : Sites n) : pairInner (ψ x) (wilsonLap q A ψ x) =
      ∑ a : Fin 3, (star (ψ x).1 * (2 * (ψ x).1 - star (gridLink q A a x) * (ψ (after a x)).1 -
          gridLink q A a (before a x) * (ψ (before a x)).1) +
        star (ψ x).2 * (2 * (ψ x).2 - star (gridLink q A a x) * (ψ (after a x)).2 -
          gridLink q A a (before a x) * (ψ (before a x)).2)) := by
    simp only [wilsonLap, pairInner, Fin.sum_univ_three, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_comm, wilsonLinkCost]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := axis_scalar_cost a (gridLink q A a) (gridLink_unit q A a) (fun x => (ψ x).1)
  have h2 := axis_scalar_cost a (gridLink q A a) (gridLink_unit q A a) (fun x => (ψ x).2)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]

theorem wilsonLap_energy_re (q : ℝ) (A : LinkArray n) (ψ : Sites n → SeedPair) :
    (∑ x : Sites n, pairInner (ψ x) (wilsonLap q A ψ x)).re = wilsonLinkCost q A ψ := by
  rw [wilsonLap_energy_eq_linkCost, Complex.ofReal_re]

/-- **Twierdzenie 7 (część Wilsona gęstości skalarnej `ψ̄ψ`).** Z `β = chiralSwap`:
`∑_x ⟨βΨ(x), (H_DW − H_D) Ψ (x)⟩ = (r/2) (koszt L3 chiralności L + koszt L3 chiralności R)`. -/
theorem diracWilsonH_scalar_wilson_part_eq_linkCost (m r q : ℝ) (A : LinkArray n)
    (Ψ : DiracField n) :
    (∑ x : Sites n, diracInner (chiralSwap (Ψ x))
        (diracWilsonH m r q A Ψ x - diracH m q A Ψ x)) =
      (((r / 2) * (wilsonLinkCost q A (fun y => (Ψ y).1) +
        wilsonLinkCost q A (fun y => (Ψ y).2)) : ℝ) : ℂ) := by
  have hpt (x : Sites n) : diracInner (chiralSwap (Ψ x))
      (diracWilsonH m r q A Ψ x - diracH m q A Ψ x) =
      ((r / 2 : ℝ) : ℂ) * pairInner (Ψ x).2 (wilsonLap q A (fun y => (Ψ y).2) x) +
        ((r / 2 : ℝ) : ℂ) * pairInner (Ψ x).1 (wilsonLap q A (fun y => (Ψ y).1) x) := by
    have e : diracWilsonH m r q A Ψ x - diracH m q A Ψ x =
        (((r / 2 : ℝ) : ℂ) • wilsonLap q A (fun y => (Ψ y).2) x,
          ((r / 2 : ℝ) : ℂ) • wilsonLap q A (fun y => (Ψ y).1) x) := by
      refine Prod.ext ?_ ?_ <;>
        simp only [diracWilsonH, diracH, massWilsonOp, Prod.fst_sub, Prod.snd_sub] <;> abel
    rw [e, diracInner, chiralSwap, pairInner_smul_right, pairInner_smul_right]
  rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, wilsonLap_energy_eq_linkCost, wilsonLap_energy_eq_linkCost]
  push_cast
  ring

/-- **Twierdzenie 8 (lokalna niezmienniczość cechowania każdego ogniwa).** -/
theorem linkCost_local_gauge (c q : ℝ) (h : Sites n → ℝ) (A : LinkArray n) (a : Fin 3)
    (x : Sites n) (u v : ℂ) :
    linkMismatchCost c (gridLink q (gaugeLinks h A) a x) (fourierPhase (q * h x) * u)
        (fourierPhase (q * h (after a x)) * v) =
      linkMismatchCost c (gridLink q A a x) u v := by
  have hlink : gridLink q (gaugeLinks h A) a x =
      fourierPhase (q * h (after a x)) * gridLink q A a x * star (fourierPhase (q * h x)) := by
    unfold gridLink gaugeLinks
    rw [show q * (A a x + (h (after a x) - h x)) =
        q * h (after a x) + q * A a x + -(q * h x) by ring, phase_add, phase_add, phase_neg]
  have hunit : star (fourierPhase (q * h x)) * fourierPhase (q * h x) = 1 := by
    rw [fourierPhase_eq, rot_star_mul_self]
  have hnorm : ‖fourierPhase (q * h (after a x))‖ = 1 := by
    unfold fourierPhase
    exact Complex.norm_exp_ofReal_mul_I _
  unfold linkMismatchCost
  rw [hlink, show fourierPhase (q * h (after a x)) * v -
      fourierPhase (q * h (after a x)) * gridLink q A a x * star (fourierPhase (q * h x)) *
        (fourierPhase (q * h x) * u) =
      fourierPhase (q * h (after a x)) * (v - gridLink q A a x * u) by
    linear_combination (-(fourierPhase (q * h (after a x)) * gridLink q A a x * u)) * hunit,
    norm_mul, hnorm, one_mul]

end LinkCost

end SeedCore.L4_ClockDiracWilson

#print axioms SeedCore.L4_ClockDiracWilson.diracWilsonH_planeWave_eq_walkGenerator
#print axioms SeedCore.L4_ClockDiracWilson.clock_cycle_eq_diracWilsonH_r_zero
#print axioms SeedCore.L4_ClockDiracWilson.diracWilsonH_sub_clock_cycle
#print axioms SeedCore.L4_ClockDiracWilson.clock_cycle_ne_diracWilsonH_of_r_ne_zero
#print axioms SeedCore.L4_ClockDiracWilson.clock_walk_doublers
#print axioms SeedCore.L4_ClockDiracWilson.wilsonSymbol_continuum_limit
#print axioms SeedCore.L4_ClockDiracWilson.wilsonLap_energy_eq_linkCost
#print axioms SeedCore.L4_ClockDiracWilson.diracWilsonH_scalar_wilson_part_eq_linkCost
#print axioms SeedCore.L4_ClockDiracWilson.linkCost_local_gauge
