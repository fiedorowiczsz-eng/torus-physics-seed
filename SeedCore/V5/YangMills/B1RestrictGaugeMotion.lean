import SeedCore.V5.YangMills.B1RestrictGaugeEnergy
import SeedCore.V5.YangMills.B1RestrictGaugeVelocity

/-!
# Pełne ruchy w lokalnej ramie

Dowód obejmuje dowolne niezmiennicze działanie łączy, łącznie z energią
głównego kąta. Nie żąda globalnej regularności poza badaną trajektorią.
Transformacja G jest zależna od miejsca i niezależna od czasu.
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


namespace Gauge

variable {n : Fin 3 → ℕ} {G : GaugeField n 2}

theorem scalar_test (hG : group G) (D P : Sites n → Mat2) :
    sitePair D (sites G P) = sitePair (sites (back G) D) P := by
  have h := site_pair hG.unitary (sites (back G) D) P
  rwa [restore_sites hG] at h

theorem electric_test (hG : group G) (K F : NonAbelianLinks n 2) :
    edgePair K (edges G F) = edgePair (edges (back G) K) F := by
  have h := edge_pair hG.unitary (edges (back G) K) F
  rwa [restore_edges hG] at h

variable [∀ a, NeZero (n a)] {W : GaugeAction n}

theorem pull_left (hW : invariant W) (hG : group G) (lam v m r gY : ℝ)
    (U F : NonAbelianLinks n 2) (H P : Sites n → Mat2) (Y : DoubletField n) :
    fullEnergyWith W lam v m r gY U (edges G F) (sites G H) (sites G P) (spin G Y) =
      fullEnergyWith W lam v m r gY (nonAbelianGaugeTransform (back G) U) F H P Y := by
  have h := full_invariant hW hG.unitary lam v m r gY
    (nonAbelianGaugeTransform (back G) U) F H P Y
  rwa [restores hG] at h

theorem pull_scalar (hW : invariant W) (hG : group G) (lam v m r gY : ℝ)
    (U F : NonAbelianLinks n 2) (H P D : Sites n → Mat2) (Y : DoubletField n) (s : ℝ) :
    fullEnergyWith W lam v m r gY (nonAbelianGaugeTransform G U) (edges G F)
      (changeHiggs (sites G H) D s) (sites G P) (spin G Y) =
      fullEnergyWith W lam v m r gY U F (changeHiggs H (sites (back G) D) s) P Y := by
  have h := full_invariant hW hG.unitary lam v m r gY U F
    (changeHiggs H (sites (back G) D) s) P Y
  rwa [← scalar_line,restore_sites hG] at h

theorem pull_path (hG : group G) {U K : NonAbelianLinks n 2}
    {γ : ℝ → NonAbelianLinks n 2} (hγ : LeftPath (nonAbelianGaugeTransform G U) K γ) :
    LeftPath U (edges (back G) K) (fun s => nonAbelianGaugeTransform (back G) (γ s)) := by
  have hc := restores hG.inverse U
  rw [restore_group] at hc
  have hh := rotate_left hG.inverse hγ
  rwa [hc] at hh

variable {lam v m r gY q : ℝ}
variable {U F : ℝ → NonAbelianLinks n 2} {H P : ℝ → Sites n → Mat2}
variable {Y : ℝ → DoubletField n}

theorem transformed_spin (hG : group G) (h : CanonicalFor W lam v m r gY q U F H P Y)
    (t : ℝ) :
    ∃ w, HasDerivAt (fun s => spin G (Y s)) w t ∧
      spinHamilton (fullEnergyWith W lam v m r gY (nonAbelianGaugeTransform G (U t))
        (edges G (F t)) (sites G (H t)) (sites G (P t))) (spin G (Y t)) w := by
  obtain ⟨w,hw,hs⟩ := h.spin t
  refine ⟨spin G w,spin_rate hw G,?_⟩
  have hh := (full_spin_iff W lam v m r gY _ _ _ _ (h.scalar t) _ _).mp hs
  rw [full_spin_iff W lam v m r gY _ _ _ _ (preserves_sites hG (h.scalar t)), hh, spin_scalar]
  have he : spin G (jrDiracH m r gY (U t) (H t) (Y t)) =
      jrDiracH m r gY (nonAbelianGaugeTransform G (U t)) (sites G (H t)) (spin G (Y t)) :=
    funext fun x => (jrDiracH_su2_gauge_covariant m r gY G hG.unitary (U t) (H t) (Y t) x).symm
  rw [he]

set_option maxHeartbeats 500000 in
theorem rotate (hW : invariant W) (hG : group G)
    (h : CanonicalFor W lam v m r gY q U F H P Y) :
    CanonicalFor W lam v m r gY q (fun t => nonAbelianGaugeTransform G (U t))
      (fun t => edges G (F t)) (fun t => sites G (H t)) (fun t => sites G (P t))
      (fun t => spin G (Y t)) := by
  refine ⟨fun t => preserves_group hG (h.group t),fun t => preserves_edges hG (h.electric t),
    fun t => preserves_sites hG (h.scalar t),fun t => preserves_sites hG (h.momentum t),
    ?_,?_,transformed_spin hG h,?_,?_⟩
  · intro t a x
    have hh := transform_rate (h.linkVelocity t a x) (G x) (G (after a x))
    rw [left_transform (hG.unitary x)] at hh
    exact hh
  · intro t x
    exact transform_rate (h.higgsVelocity t x) (G x) (G x)
  · intro t K hK γ hγ
    obtain ⟨d,hd,he⟩ := h.force t _ (preserves_edges hG.inverse hK) _ (pull_path hG hγ)
    refine ⟨d,?_,?_⟩
    · simp only [pull_left hW hG]
      exact hd
    · simp only [electric_test hG]
      exact he
  · intro t D hD
    obtain ⟨d,hd,he⟩ := h.source t _ (preserves_sites hG.inverse hD)
    refine ⟨d,?_,?_⟩
    · simp only [pull_scalar hW hG]
      exact hd
    · simp only [scalar_test hG]
      exact he

theorem canonical_iff (hW : invariant W) (hG : group G)
    (lam v m r gY q : ℝ) (U F : ℝ → NonAbelianLinks n 2) (H P : ℝ → Sites n → Mat2)
    (Y : ℝ → DoubletField n) :
    CanonicalFor W lam v m r gY q (fun t => nonAbelianGaugeTransform G (U t))
      (fun t => edges G (F t)) (fun t => sites G (H t)) (fun t => sites G (P t))
      (fun t => spin G (Y t)) ↔ CanonicalFor W lam v m r gY q U F H P Y := by
  refine ⟨fun h => ?_,rotate hW hG⟩
  have hh := rotate hW hG.inverse h
  have hu := restores hG.inverse
  have he := restore_edges hG.inverse
  have hs := restore_sites hG.inverse
  have hy := restore_spin hG.inverse
  simp only [restore_group] at hu he hs hy
  simpa only [hu,he,hs,hy] using hh

end Gauge

end SeedCore.V5.B1Restrict
