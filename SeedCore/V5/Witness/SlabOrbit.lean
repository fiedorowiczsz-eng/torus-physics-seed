import SeedCore.V5.Witness.SlabCurrent
import SeedCore.V5.Unification.UniProjection
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Slab

open SeedCore.V5.Product SeedCore.V5.LightU
open SeedCore.L5_DiracMaxwellTwoSpecies

/-! The reduced trajectory is obtained from the full v4 ODE by a
tangent linear projection. Nothing is postulated at positive times. -/

abbrev Variables := Amp × Plane × Plane
abbrev PairState := State2 twoSites

def packet (w : Variables) : PairState :=
  ((up (flip w.1),up w.1),sheet w.2.1,sheet w.2.2)

def unpack (s : PairState) : Variables :=
  ((fun x => ((s.1.2 x).1.1,(s.1.2 x).2.1)),s.2.1 2,s.2.2 2)

theorem unpack_packet (w : Variables) : unpack (packet w) = w := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext x <;> simp [unpack,packet,sheet]

def sample : PairState →L[ℝ] Variables :=
  LinearMap.toContinuousLinearMap
    { toFun := unpack
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def inject : Variables →L[ℝ] PairState :=
  LinearMap.toContinuousLinearMap
    { toFun := packet
      map_add' := by
        intro w v
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · funext x
          simp [packet,up,plus,flip,rev]
        · funext x
          simp [packet,up,plus]
        · funext a x
          by_cases h : a = 2 <;> simp [packet,sheet,h]
        · funext a x
          by_cases h : a = 2 <;> simp [packet,sheet,h]
      map_smul' := by
        intro c w
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · funext x
          simp [packet,up,plus,flip,rev]
        · funext x
          simp [packet,up,plus]
        · funext a x
          by_cases h : a = 2 <;> simp [packet,sheet,h]
        · funext a x
          by_cases h : a = 2 <;> simp [packet,sheet,h] }

def dv (m r q : ℝ) (s : Variables) : Variables :=
  ((-Complex.I) • twoH m r (-q) s.2.1 s.1, -s.2.2,
    fun x => 2 * (s.2.1 x - s.2.1 (after 0 x)) - J r q s.2.1 s.1 x)

theorem tangent_packet (m r q : ℝ) (s : Variables) :
    chiralSpeed m r 0 q (packet s) = packet (dv m r q s) := by
  have hz := twoH_neg m r (-q) s.2.1 s.1
  rw [neg_neg] at hz
  simp only [chiralSpeed,neg_zero,chiralDW_zero,packet,H_up,hz,dv,speed2,sheet_magnetic,
    full_source]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · funext x
    simp [up,plus,flip,rev]
  · funext x
    simp [up,plus]
  · funext j x
    by_cases h : j = 2 <;> simp [sheet,h]
  · funext j x
    by_cases h : j = 2 <;> simp [sheet,h]

def Dynamics (m r q : ℝ) (w : ℝ → Variables) : Prop :=
  ∀ t, HasDerivAt w (dv m r q (w t)) t

theorem packet_derivative (m r q : ℝ) {w : ℝ → Variables} (hw : Dynamics m r q w) (t : ℝ) :
    HasDerivAt (fun u => packet (w u)) (chiralSpeed m r 0 q (packet (w t))) t := by
  rw [tangent_packet]
  exact inject.hasFDerivAt.comp_hasDerivAt t (hw t)

theorem paired_global (m r q : ℝ) (w₀ : Variables) :
    ∃! w : ℝ → Variables, w 0 = w₀ ∧ Dynamics m r q w := by
  obtain ⟨z,⟨h₀,hz⟩,hu⟩ := chiralSpeed_global m r 0 q (packet w₀)
  have he (t : ℝ) : packet (unpack (z t)) = z t := by
    refine projection_invariant (chiralSpeed_contDiff m r 0 q) (inject.comp sample) ?_ hz ?_ t
    · intro s
      change packet (unpack (chiralSpeed m r 0 q (packet (unpack s)))) = _
      rw [tangent_packet,unpack_packet]
      exact (tangent_packet m r q (unpack s)).symm
    · change packet (unpack (z 0)) = z 0
      rw [h₀,unpack_packet]
  refine ⟨fun t => unpack (z t),⟨by simp only [h₀,unpack_packet],?_⟩,?_⟩
  · intro t
    have hh := sample.hasFDerivAt.comp_hasDerivAt t (hz t)
    refine hh.congr_deriv ?_
    change unpack (chiralSpeed m r 0 q (z t)) = dv m r q (unpack (z t))
    conv_lhs => rw [← he t,tangent_packet,unpack_packet]
  · rintro w ⟨hw,hf⟩
    have hz' := hu _ ⟨congrArg packet hw,packet_derivative _ _ _ hf⟩
    funext t
    rw [← hz']
    exact (unpack_packet (w t)).symm

theorem old_equation {m r q : ℝ} {w : ℝ → Variables} (hw : Dynamics m r q w)
    {u : SeedPair} (hu : normSq u = 1) :
    embeddedJRMaxwell u m r 0 q (fun t => join u (up (w t).1) (up (flip (w t).1)))
      (fun t => sheet (w t).2.1) (fun t => sheet (w t).2.2) :=
  (chiralSpeed_iff_embedded hu m r 0 q (fun t => packet (w t))).mp
    (packet_derivative m r q hw)

theorem two_species {m r q : ℝ} {w : ℝ → Variables} (hw : Dynamics m r q w) :
    DiracMaxwellTwoSpecies m r q (fun t => up (flip (w t).1)) (fun t => up (w t).1)
      (fun t => sheet (w t).2.1) (fun t => sheet (w t).2.2) :=
  (embeddedJRMaxwell_iff_twoSpecies pole_unit m r q _ _ _ _).mp (old_equation hw pole_unit)

end SeedCore.V5.Slab
