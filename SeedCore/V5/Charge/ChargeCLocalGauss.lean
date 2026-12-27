import SeedCore.V5.Charge.ChargeCRigidity
import SeedCore.V5.Charge.ChargeCGauss

/-!
# Kiedy jednoznaczność gatunku wynika z operatora

Dopuszczamy różne generatory hermitowskie Q(x). W podanych zakresach
położenie na kracie nie daje sposobu zneutralizowania naładowanej
materii przez zmianę znaku między węzłami.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m r g : ℝ} {Y : DiracSpinor → DiracSpinor}
variable {Q : Sites n → Internal}

/-- Dwa wystarczające warunki synchronizacji. Dla r ≠ 0 wystarczy
m + 3r ≠ 0 lub dowolna nieparzysta oś. -/
def Synchronizes (n : Fin 3 → ℕ) (m r : ℝ) : Prop :=
  (r ≠ 0 ∧ (m + 3*r ≠ 0 ∨ ∃ a : Fin 3, Odd (n a))) ∨ ∀ a : Fin 3, Odd (n a)

theorem SiteSymmetry.synchronized (h : SiteSymmetry Y m r g Q)
    (hs : Synchronizes n m r) :
    (∀ x, Q x = Q 0) ∧ Blocks Y m r g (Q 0) := by
  rcases hs with ⟨hr,hh⟩ | ho
  · exact h.blocks.uniform (hh.elim (h.blocks.same_if_mass hr) (h.blocks.same_if_odd hr))
  · exact h.odd_uniform ho

/-- Wniosek przy dowolnej przestrzennej zależności lokalnych generatorów.
Kryterium nie zakłada jednolitego znaku lokalnych wartości własnych. -/
theorem site_generator_gauss (h : SiteSymmetry Y m r g Q) (hy : MixesWeyl Y)
    (hs : Synchronizes n m r) (hnd : m ≠ 0 ∨ r ≠ 0 ∨ g ≠ 0)
    (hh : ∀ x, HermitianCharge (Q x)) {E : LinkArray n} {Ψ : DoubletField n}
    (hg : ∀ x, divergence E x = chargeDensity (Q x) (Ψ x)) :
    Ψ = 0 ∨ Q = 0 := by
  obtain ⟨he,hb⟩ := h.synchronized hs
  have hc : abelianGauss (Q 0) Ψ E = 0 := by
    funext x
    rw [abelianGauss,hg,he x,sub_self,Pi.zero_apply]
  rcases ((generator_gauss_iff (hb.normal hy) (hh 0) hnd Ψ E).mp hc).2 with hz | hz
  · exact Or.inr (funext fun x => (he x).trans hz)
  · exact Or.inl hz

end SeedCore.V5.ChargeC
