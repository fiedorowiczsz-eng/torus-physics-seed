import SeedCore.V5.Charge.ChargeCLocalAction

/-!
# Jedyność cechowania addytywnego przy ustalonym transporcie Product

W dowolnym węźle zmieniamy tylko lokalny parametr. Po zdjęciu fazy
danej transportem pozostaje symetria energii wsparta w jednym węźle.
Dwa kierunki skoku wymuszają jej trywialność. Dotyczy również dowolnych
nieliniowych działań na wielu smakach, nawet przy ustalonym Higgsie.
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

variable {ι : Type} [Fintype ι]
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d : Model ι}
variable {Φ : Scalar n} {R : LocalAction n ι}

/-- Drugi węzeł jest niezbędny do niezależnego doboru parametru.
Dowód wykorzystuje jedynie przejście od zera do czystego cechowania. -/
theorem LocalGaugeTest.unique (h : LocalGaugeTest d Φ R)
    {x y : Sites n} (hxy : x ≠ y) : R = localPhase d := by
  funext z t X
  obtain ⟨w,hw⟩ : ∃ w, z ≠ w := by
    by_cases hz : z = x
    · exact ⟨y,hz.symm ▸ hxy⟩
    · exact ⟨x,hz⟩
  let χ : Sites n → ℝ := fun v => if v = z then t else 0
  let F : Sites n → Multiplet ι → Multiplet ι :=
    fun v P i => star (phase (d.Q i) (χ v)) • R v (χ v) P i
  have hfix (v : Sites n) (hv : v ≠ z) (P : Multiplet ι) : F v P = P := by
    funext i
    simp only [F,χ,ite_eq_right hv,h.start,(phase_character _).start,star_one,one_smul]
  have hphase (i : ι) (s : ℝ) : phase (d.Q i) s * star (phase (d.Q i) s) = 1 :=
    (mul_comm _ _).trans ((phase_character _).unitary _)
  have he (U : Links n) (hU : ∀ a v, IsSU2Mat (U a v)) (Ψ : ι → DoubletField n) :
      vEnergy d ((U,Φ),0,siteMap F Ψ) = vEnergy d ((U,Φ),0,Ψ) := by
    have hc : localFields (localPhase d) χ (siteMap F Ψ) = localFields R χ Ψ := by
      funext i v
      simp only [localFields,localPhase,siteMap,F,smul_smul,hphase,one_smul]
    rw [← local_phase_energy d U Φ 0 χ (siteMap F Ψ),hc,h.energy χ U hU]
  have e := pinned_identity hw hfix he X
  funext i
  have hi := congrArg (fun V : Multiplet ι => phase (d.Q i) t • V i) e
  simpa only [F,χ,ite_true,smul_smul,hphase,one_smul,localPhase] using hi

theorem local_gauge_iff {x y : Sites n} (hxy : x ≠ y) :
    LocalGaugeTest d Φ R ↔ R = localPhase d :=
  ⟨fun h => h.unique hxy,fun he => he.symm ▸ local_phase_test d Φ⟩

theorem LocalGaugeTest.generator (h : LocalGaugeTest d Φ R) {x y : Sites n} (hxy : x ≠ y)
    (z : Sites n) (X : Multiplet ι) (i : ι) :
    HasDerivAt (fun t => R z t X i) (Complex.I • ((d.Q i : ℂ) • X i)) 0 := by
  rw [h.unique hxy]
  refine ((phase_rate (d.Q i) 0).smul_const (X i)).congr_deriv ?_
  rw [(phase_character _).start,mul_one,mul_smul]

/-- Żadne cechowanie w tej klasie nie odtworzy rozszczepienia na
całych P i D. Nie trzeba zakładać komutowania z SU(2). -/
theorem local_gauge_no_split {c : Model Unit} {S : LocalAction n Unit}
    (h : LocalGaugeTest c Φ S) {x y : Sites n} (hxy : x ≠ y)
    {u : Sites n → SeedPair} (hu : ∀ z, normSq (u z) = 1) {q : ℝ}
    (he : ∀ (χ : Sites n → ℝ) (P D : DiracField n),
      localFields S χ (fun _ => localJoin u P D) () =
        localJoin u (gaugeSpinor (-q) χ P) (gaugeSpinor q χ D)) : q = 0 := by
  apply (vector_product (c.Q ())).no_local_split hu
  rw [h.unique hxy] at he
  intro χ P D
  funext z
  simpa only [vector_formula,actSpinor_one,localFields,siteMap,localPhase] using
    congrFun (he χ P D) z

theorem single_local_dichotomy {c : Model Unit} {S : LocalAction n Unit}
    (h : LocalGaugeTest c Φ S) {x y : Sites n} (hxy : x ≠ y)
    {s : World n Unit} (hg : ∀ z, gaussR c s z = 0) :
    s.1.2.2 () = 0 ∨ (c.Q () = 0 ∧ ∀ z t X, S z t X = X) := by
  rcases ((model_single_iff c s).mp hg).2 with hq | h0
  · right
    refine ⟨hq,fun z t X => ?_⟩
    rw [h.unique hxy]
    funext i
    cases i
    rw [localPhase,hq,phase_zero,one_smul]
  · exact Or.inl h0

/-- Na samopętlach test energii nie mierzy d.Q. Działanie trywialne
przechodzi ten test nawet dla modelu z niezerowymi wagami ładunku. -/
theorem singleton_trivial_test [Subsingleton (Sites n)] (d : Model ι) (Φ : Scalar n) :
    LocalGaugeTest d Φ (fun _ _ X => X) := by
  refine ⟨fun _ _ => rfl,fun χ U _ Ψ => ?_⟩
  have he : gaugeLinks χ 0 = 0 := by
    funext a x
    simp [gaugeLinks,Subsingleton.elim (after a x) x]
  rw [he]
  rfl

end SeedCore.V5.ChargeC
