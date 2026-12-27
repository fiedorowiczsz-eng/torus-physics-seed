import SeedCore.V5.YangMills.B1RestrictCanonical
import SeedCore.V5.YangMills.B1RestrictRigidity
import SeedCore.V5.YangMills.B1RestrictDeparture
import SeedCore.V5.YangMills.B1RestrictWitness

/-!
# Skutek sił poprzecznych dla dowolnej trajektorii pełnej

Wnioski są lokalne w czasie. Obliczamy rzeczywiste prędkości pędów na
starcie i wykazujemy wyjście z warunków zamrożenia w dowolnie krótkim
przedziale dodatnim. Nie zakładamy osiowej postaci późniejszego rozwiązania.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


open Filter
open scoped Topology

variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

/-- Punktowy kierunek testowy pędu Higgsa. -/
def siteTest (x : Sites n) (K : Mat2) : Sites n → Mat2 :=
  fun y => if y = x then K else 0

theorem siteTest_alg (x : Sites n) {K : Mat2} (hK : IsSu2Alg K) :
    AlgSites (siteTest x K) := by
  intro y
  by_cases h : y = x
  · simpa only [siteTest, ite_eq_left h] using hK
  · simp [siteTest, h, IsSu2Alg]

theorem siteTest_residual (u : SeedPair) (lam v gY : ℝ) (P : DoubletField n)
    (x : Sites n) (K : Mat2) :
    (∑ y, scalarResidual u lam v gY P y (siteTest x K y)) =
      scalarResidual u lam v gY P x K := by
  rw [Finset.sum_eq_single x]
  · simp [siteTest]
  · intro y _ h
    simp [siteTest, h, scalarResidual, axis, colourPair_zero_left, source_zero]
  · simp

theorem MRate.congr_local {U V : ℝ → Mat2} {D : Mat2} {t : ℝ} (h : MRate U D t)
    (he : V =ᶠ[𝓝 t] U) : MRate V D t :=
  fun i j => (h i j).congr_of_eventuallyEq
    (he.mono fun _ eq => congrFun (congrFun eq i) j)

theorem local_centralizer {U : ℝ → Mat2} {H F : Mat2} {t : ℝ} {c : ℂ}
    (hc : c ≠ 0) (hU : IsSU2Mat (U t))
    (h : ∀ᶠ s in 𝓝 t, U s * H = H * U s)
    (hd : MRate U (c • (F * U t)) t) : F * H = H * F := by
  classical
  let V := fun s => if U s * H = H * U s then U s else U t
  have he : V =ᶠ[𝓝 t] U := h.mono fun _ hh => by simp only [V, ite_eq_left hh]
  have hh (s) : V s * H = H * V s := by
    unfold V
    split_ifs with hs
    · exact hs
    · exact h.self_of_nhds
  have ht := he.eq_of_nhds
  apply velocity_commutes (U := V) hc (by rwa [ht]) hh
  rw [ht]
  exact hd.congr_local he

variable [∀ a, NeZero (n a)] {lam v m r gY : ℝ}
variable {U F : ℝ → NonAbelianLinks n 2} {Φ PiH : ℝ → Sites n → Mat2}
variable {Ψ : ℝ → DoubletField n}

def startsAtPole (q : ℝ) (P : IsoSpinor) (U F : ℝ → NonAbelianLinks n 2)
    (Φ PiH : ℝ → Sites n → Mat2) (Ψ : ℝ → DoubletField n) : Prop :=
  U 0 = embed pole q 0 ∧ F 0 = 0 ∧ Φ 0 = constantHiggs pole ∧
    PiH 0 = 0 ∧ Ψ 0 = fun _ => P

/-- Wkład siły na wybranej krawędzi. -/
theorem crossed_speed (hq : q ≠ 0) (h : Canonical lam v m r gY q U F Φ PiH Ψ)
    (h₀ : startsAtPole q crossed U F Φ PiH Ψ) (x : Sites n) :
    HasDerivAt (fun s => edgePair (edgeTest 0 x transverse) (F s)) (q * 2) 0 := by
  obtain ⟨hu,hf,hΦ,hp,hψ⟩ := h₀
  have hk := edgeTest_alg 0 x transverse_alg
  obtain ⟨γ,hγ⟩ := leftPath_exists (h.group 0) hk
  obtain ⟨d,hd,he⟩ := h.force 0 _ hk γ hγ
  rw [hu] at hγ
  rw [hf,hΦ,hp,hψ] at hd
  have hh := hd.unique (full_left_rate pole_unit (wilson_gradient pole_unit hq 0)
    lam v m r gY 0 0 (fun _ => crossed) hk hγ)
  rw [edgeTest_pair, transverse_axis, zero_mul, zero_div, zero_add, edgeTest_current,
    transverse_current] at hh
  rwa [hh] at he

/-- Wkład pędu w wybranym węźle. Wynik nie zależy od wartości v, λ
ani wyboru energii magnetycznej. -/
theorem twisted_speed {W : GaugeAction n} (h : CanonicalFor W lam v m r gY q U F Φ PiH Ψ)
    (h₀ : startsAtPole q twisted U F Φ PiH Ψ) (x : Sites n) :
    HasDerivAt (fun s => sitePair (siteTest x transverse) (PiH s)) (-(gY * 2)) 0 := by
  obtain ⟨hu,hf,hΦ,hp,hψ⟩ := h₀
  obtain ⟨d,hd,he⟩ := h.source 0 _ (siteTest_alg x transverse_alg)
  rw [hu,hf,hΦ,hp,hψ] at hd
  have hh := hd.unique (full_higgs_rate W pole_unit lam v m r gY q 0 0 0
    (fun _ => twisted) (siteTest x transverse))
  rw [siteTest_residual, scalarResidual, transverse_axis, mul_zero, zero_add, twisted_axial] at hh
  rwa [hh] at he

/-- Osiowe łącza nie przetrwają na żadnym dodatnim przedziale. -/
theorem crossed_exits (hq : q ≠ 0) (h : Canonical lam v m r gY q U F Φ PiH Ψ)
    (h₀ : startsAtPole q crossed U F Φ PiH Ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ ¬∃ A : LinkArray n, embed pole q A = U t := by
  have hz : edgePair (edgeTest 0 (0 : Sites n) transverse) (F 0) = 0 := by
    simp [h₀.2.1, edgePair, sitePair, colourPair]
  obtain ⟨t,ht,ht',hn⟩ := speed_departure hz (crossed_speed hq h h₀ 0)
    (mul_ne_zero hq (by norm_num)) hε
  by_contra! hstay
  have hh : F t = axisLinks pole (fun a x => axis pole (F t a x)) := by
    funext a x
    have hc : (((-q : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hq)) Complex.I_ne_zero
    apply (algebra_centralizer pole_unit (h.electric t a x)).mp
    refine local_centralizer (U := fun s => U s a x) hc (h.group t a x) ?_ (h.linkVelocity t a x)
    refine Filter.eventually_of_mem (Ioo_mem_nhds ht ht') fun s hs => ?_
    obtain ⟨B,hB⟩ := hstay s hs.1 hs.2
    exact commutes_of_stabilizes (h.group s a x) (by
      rw [← hB]
      exact (embed_stabilizes pole_unit q B a x).2)
  apply hn
  rw [hh, edgePair_axis, edgeTest_pair, transverse_axis, zero_mul]

theorem twisted_exits (hg : gY ≠ 0) {W : GaugeAction n}
    (h : CanonicalFor W lam v m r gY q U F Φ PiH Ψ)
    (h₀ : startsAtPole q twisted U F Φ PiH Ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ Φ t ≠ constantHiggs pole := by
  have hz : sitePair (siteTest (0 : Sites n) transverse) (PiH 0) = 0 := by
    simp [h₀.2.2.2.1, sitePair, colourPair]
  obtain ⟨t,ht,ht',hn⟩ := speed_departure hz (twisted_speed h h₀ 0)
    (neg_ne_zero.mpr (mul_ne_zero hg (by norm_num))) hε
  by_contra! hstay
  have hh : PiH t = 0 := by
    funext x
    have he : (fun s => Φ s x) =ᶠ[𝓝 t] (fun _ => constantHiggs pole x) :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht ht') fun s hs =>
        congrFun (hstay s hs.1 hs.2) x
    exact (h.higgsVelocity t x).unique ((MRate.const _ t).congr_local he)
  apply hn
  simp [hh, sitePair, colourPair]

end SeedCore.V5.B1Restrict
