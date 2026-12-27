import SeedCore.V5.LiePotential.BchAProjection

/-!
# Osiowy więz Gaussa jest mapą momentu

Równość różniczkowa obowiązuje na dowolnej krzywej różniczkowalnej
w badanym punkcie. Następnie stosujemy ją do równania Hamiltona.
Nie potrzebujemy tutaj globalnego istnienia rozwiązania.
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

namespace Axis

open SeedCore.L5_EmbeddedJRMaxwell (derivative_prod_iff)
open SeedCore.V5.B1Restrict (linkPair_time)
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {u : SeedPair}

/-- W konwencji Ω(X_H,Y) = dH(Y) generator cechowania h jest polem
hamiltonowskim funkcji ∑ₓ h(x) G(x). Tło b jest stałe w czasie. -/
theorem moment_rate (u : SeedPair) (q : ℝ) (h b : Sites n → ℝ)
    {z : ℝ → State n} {Y : State n} {t : ℝ} (hd : HasDerivAt z Y t) :
    HasDerivAt (fun s => ∑ x, h x * constraint u q b (z s) x)
      (form (generator u q h (z t)) Y) t := by
  have hp := ((derivative_prod_iff _ _ _).mp hd).2
  have he := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp hp).2).1
  have hx := linkPair_time (spatialGradient h) he
  have hm := momentum_map_rate (z := fun s => matterState (z s)) (X := matterVector Y)
    (fun s => physical_matter (z s)) (matter_rate hd) (direction u q h)
  simp only [paired_constraint]
  refine ((hx.neg.add_const (∑ x, h x * (q * b x))).sub hm).congr_deriv ?_
  rw [form_generator,omega_skew (matterState (z t)) (matterVector Y),sub_neg_eq_add]

/-- Pełne równanie kanoniczne w jednym punkcie. -/
def HamiltonAt (H : State n → ℝ) (z Z : State n) : Prop :=
  ∃ D : State n →L[ℝ] ℝ, HasFDerivAt H D z ∧ ∀ Y, D Y = form Z Y

omit [∀ i, NeZero (n i)] in
theorem HamiltonAt.unique {H : State n → ℝ} {z Z W : State n} (hz : HamiltonAt H z Z)
    (hw : HamiltonAt H z W) : Z = W := by
  obtain ⟨D,hD,he⟩ := hz
  obtain ⟨F,hF,hf⟩ := hw
  have eq := hD.unique hF
  apply sub_eq_zero.mp
  apply form_nondegenerate
  intro Y
  rw [form_skew,sub_eq_add_neg,form_add,show -W = (-1 : ℝ) • W from (neg_one_smul ℝ W).symm,
    form_smul,form_skew Y Z,form_skew Y W,← he,← hf,eq]
  ring

theorem gauge_work (hu : normSq u = 1) (q : ℝ) (c : Couplings) (h : Sites n → ℝ)
    {z Z : State n} (hh : HamiltonAt (hamiltonian u q c) z Z) :
    form Z (generator u q h z) = 0 := by
  obtain ⟨D,hD,he⟩ := hh
  have hx : HasFDerivAt (hamiltonian u q c) D (act hu q ((0 : ℝ) • h) z) := by
    rw [zero_smul,act_zero]
    exact hD
  have hm := hx.comp_hasDerivAt 0 (generator_rate hu q h z)
  have hc : HasDerivAt (fun t : ℝ => hamiltonian u q c (act hu q (t • h) z))
      (D (generator u q h z)) 0 := hm
  simp only [act_energy] at hc
  rw [← he]
  exact hc.unique (hasDerivAt_const _ _)

theorem noether_rate (hu : normSq u = 1) (q : ℝ) (c : Couplings) (b : Sites n → ℝ)
    {z : ℝ → State n} {Z : State n} {t : ℝ} (hd : HasDerivAt z Z t)
    (hh : HamiltonAt (hamiltonian u q c) (z t) Z) (x : Sites n) :
    HasDerivAt (fun s => constraint u q b (z s) x) 0 t := by
  let h : Sites n → ℝ := fun y => if y = x then 1 else 0
  have he := moment_rate u q h b hd
  rw [form_skew,gauge_work hu q c h hh,neg_zero] at he
  simpa [h] using he

theorem noether_conserved (hu : normSq u = 1) (q : ℝ) (c : Couplings) (b : Sites n → ℝ)
    {z : ℝ → State n}
    (hh : ∀ t, ∃ Z, HasDerivAt z Z t ∧ HamiltonAt (hamiltonian u q c) (z t) Z)
    (s t : ℝ) : constraint u q b (z s) = constraint u q b (z t) := by
  funext x
  refine fixed_on_line (f := fun τ => constraint u q b (z τ) x) ?_ s t
  intro τ
  obtain ⟨Z,hZ,hH⟩ := hh τ
  exact noether_rate hu q c b hZ hH x

end Axis

end SeedCore.V5.BchA
