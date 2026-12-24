import SeedCore.Bridges.Matter_InvariantMass_Bridge
import SeedCore.Bridges.TDM240_GlobalTransport_Bridge

/-!
An exact two-component subspace of the full six-layer walk. It is constant along X,
alternates along Z, and uses the pattern (A,B,-A,-B) along Y. A and B here are
amplitudes at different sites, not the two local spinor components.
The even and odd half-cycles may have different mixing angles. The unmodified
free walk is recovered at a=b=π/4, p=0. The twist p changes only odd Y links.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.Bridges.Matter_SpatialMode_Bridge
open SeedCore L0_Seed L2_Memory240
open SeedCore.Bridges.TDM240_CoexistingSites_Discharge
open SeedCore.Bridges.TDM240_CoupledEcho_VacuumBridge
open SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge
open SeedCore.Bridges.TDM240_GlobalTransport_Bridge
open SeedCore.Bridges.Matter_InvariantMass_Bridge

def yProfile (u : SeedPair) : Fin 4 → ℂ := ![u.1, u.2, -u.1, -u.2]
def zStripe : Fin 10 → ℂ := ![1,-1,1,-1,1,-1,1,-1,1,-1]

def wave (c : ℂ) (u : SeedPair) : Frame := fun s =>
  let x := slot240Equiv.symm s
  (c * zStripe x.2.2 * yProfile u x.2.1, 0)

def yTwist (p : ℝ) (x : Box240) := (![(-p),p,(-p),p] : Fin 4 → ℝ) x.2.1

theorem twist_anti (p : ℝ) (x : Box240) : yTwist p (partnerOddY x) = -yTwist p x := by
  obtain ⟨i,j,k⟩ := x
  fin_cases j <;> simp [yTwist,partnerOddY,flipOddPair4]

theorem wave_at (c : ℂ) (u : SeedPair) (x : Box240) :
    wave c u (slot240Equiv x) = (c * zStripe x.2.2 * yProfile u x.2.1, 0) := by
  simp [wave]

theorem faithful : Function.Injective (wave 1) := by
  intro u v h
  have ha := congrArg (fun f : Frame => (f (slot240Equiv (0,0,0))).1) h
  have hb := congrArg (fun f : Frame => (f (slot240Equiv (0,1,0))).1) h
  simp only [wave_at,show zStripe 0 = 1 from rfl,one_mul] at ha hb
  exact Prod.ext ha hb

theorem wave_scale (z : ℂ) (u : SeedPair) : wave 1 (z • u) = z • wave 1 u := by
  funext s
  obtain ⟨⟨i,j,k⟩,rfl⟩ := slot240Equiv.surjective s
  simp only [Pi.smul_apply,wave_at,Prod.smul_mk,smul_eq_mul,mul_zero]
  fin_cases j <;> simp [yProfile] <;> ring

theorem spin_invariant_zero (c : ℂ) (u : SeedPair) : rest (wave c u) = 0 := by
  apply (rest_zero_iff _).mpr
  intro i j
  simp [canonicalWedge,wave]

theorem even_z (k : Fin 10) : zStripe (flipEvenPair10 k) = -zStripe k := by
  fin_cases k <;> simp [zStripe,flipEvenPair10]

theorem odd_z (k : Fin 10) : zStripe (flipOddPair10 k) = -zStripe k := by
  fin_cases k <;> simp [zStripe,flipOddPair10]

theorem wave_x (P : Box240 → Box240) (h : ∀ x, (P x).2 = x.2) (a : ℝ) (u : SeedPair) :
    tdmAxisStep P a noPhase (wave 1 u) = wave (rot a) u := by
  funext s
  obtain ⟨x,rfl⟩ := slot240Equiv.surjective s
  simp only [tdmAxisStep,Equiv.symm_apply_apply,wave_at,h,gaugePairMix,noPhase,
    show rot 0 = 1 by simp [rot],one_mul]
  unfold rot
  exact Prod.ext (by dsimp;ring) (by dsimp;ring)

theorem wave_z (P : Box240 → Box240) (hy : ∀ x, (P x).2.1 = x.2.1)
    (hz : ∀ x, zStripe (P x).2.2 = -zStripe x.2.2) (a : ℝ) (u : SeedPair) :
    tdmAxisStep P a noPhase (wave (rot a) u) = wave 1 u := by
  funext s
  obtain ⟨x,rfl⟩ := slot240Equiv.surjective s
  have h : ((Real.cos a : ℂ) - Complex.I * (Real.sin a : ℂ)) * rot a = 1 := by
    have hh : (Real.cos a : ℂ)^2 + (Real.sin a : ℂ)^2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq a
    unfold rot
    linear_combination hh - (Real.sin a : ℂ)^2 * Complex.I_sq
  simp only [tdmAxisStep,Equiv.symm_apply_apply,wave_at,hy,hz,gaugePairMix,noPhase,
    show rot 0 = 1 by simp [rot],one_mul,mul_zero,add_zero]
  refine Prod.ext ?_ rfl
  dsimp only
  linear_combination zStripe x.2.2 * yProfile u x.2.1 * h

theorem wave_y (a : ℝ) (c : ℂ) (u : SeedPair) :
    tdmAxisStep partnerY a noPhase (wave c u) = wave c (Q a u) := by
  funext s
  obtain ⟨⟨i,j,k⟩,rfl⟩ := slot240Equiv.surjective s
  simp only [tdmAxisStep,Equiv.symm_apply_apply,wave_at,partnerY,gaugePairMix,noPhase,
    show rot 0 = 1 by simp [rot],one_mul,mul_zero,add_zero]
  fin_cases j <;> simp [yProfile,flipEvenPair4,Q] <;> ring

def shifted (b p : ℝ) (v : SeedPair) : SeedPair :=
  ((Real.cos b : ℂ) * v.1 - Complex.I * (Real.sin b : ℂ) * rot (-p) * v.2,
   (Real.cos b : ℂ) * v.2 - Complex.I * (Real.sin b : ℂ) * rot p * v.1)

theorem wave_odd_y (b p : ℝ) (c : ℂ) (u : SeedPair) :
    tdmAxisStep partnerOddY b (yTwist p) (wave c u) = wave c (shifted b p u) := by
  funext s
  obtain ⟨⟨i,j,k⟩,rfl⟩ := slot240Equiv.surjective s
  simp only [tdmAxisStep,Equiv.symm_apply_apply,wave_at,partnerOddY,gaugePairMix,
    mul_zero,add_zero]
  fin_cases j <;> simp [yTwist,yProfile,flipOddPair4,shifted] <;> ring

def modulated (a b p : ℝ) (f : Frame) : Frame :=
  let e := tdm3AxisGaugeEchoStep 0 a noPhase noPhase noPhase f
  let fx := tdmAxisStep partnerOddX b noPhase e
  let fy := tdmAxisStep partnerOddY b (yTwist p) fx
  tdmAxisStep partnerOddZ b noPhase fy

theorem norm_preserved (a b p : ℝ) (f : Frame) :
    (∑ x : Box240, normSq (modulated a b p f (slot240Equiv x))) =
    ∑ x : Box240, normSq (f (slot240Equiv x)) := by
  have hz : ∀ x : Box240, noPhase x = -noPhase x := by simp [noPhase]
  change (∑ x : Box240, normSq (tdmAxisStep partnerOddZEquiv b noPhase
    (tdmAxisStep partnerOddYEquiv b (yTwist p)
      (tdmAxisStep partnerOddXEquiv b noPhase
        (tdm3AxisGaugeEchoStep 0 a noPhase noPhase noPhase f))) (slot240Equiv x))) = _
  rw [tdmAxisStep_conserves_norm partnerOddZEquiv partnerOddZ_involutive b noPhase hz,
      tdmAxisStep_conserves_norm partnerOddYEquiv partnerOddY_involutive b (yTwist p) (twist_anti p),
      tdmAxisStep_conserves_norm partnerOddXEquiv partnerOddX_involutive b noPhase hz]
  exact tdm3AxisGaugeEchoStep_conserves_total_norm 0 a noPhase noPhase noPhase hz hz hz f

theorem unmodified (a : ℝ) (f : Frame) :
    modulated a a 0 f =
      tdmFullBrickwall3DCycle 0 a noPhase noPhase noPhase noPhase noPhase noPhase f := by
  have he : yTwist 0 = noPhase := by
    funext x
    obtain ⟨i,j,k⟩ := x
    fin_cases j <;> simp [yTwist,noPhase]
  simp only [tdmFullBrickwall3DCycle,modulated,he,Q_zero]

def symbol (a b p : ℝ) (u : SeedPair) := shifted b p (Q a u)

theorem spatial_reduction (a b p : ℝ) (u : SeedPair) :
    modulated a b p (wave 1 u) = wave 1 (symbol a b p u) := by
  unfold modulated tdm3AxisGaugeEchoStep
  simp only [Q_zero]
  rw [wave_x partnerX (fun _ => rfl), wave_y, wave_z partnerZ (fun _ => rfl)
    (fun x => even_z x.2.2), wave_x partnerOddX (fun _ => rfl), wave_odd_y,
    wave_z partnerOddZ (fun _ => rfl) (fun x => odd_z x.2.2)]
  rfl

theorem at_centre (a b : ℝ) (u : SeedPair) : symbol a b 0 u = Q (a-b) u := by
  have he : ∀ v, shifted b 0 v = Q (-b) v := by
    intro v
    apply Prod.ext <;> simp [shifted,Q,rot] <;> ring
  rw [symbol,he,Q_add,show -b + a = a - b by ring]

theorem free_mode_fixed (u : SeedPair) : freeCycle (wave 1 u) = wave 1 u := by
  rw [freeCycle,← unmodified,spatial_reduction,at_centre,sub_self,Q_zero]

def sequence : List (ℝ × ℝ) → Frame → Frame
  | [], f => f
  | (a,b) :: xs, f => sequence xs (modulated a b 0 f)

def accumulated (xs : List (ℝ × ℝ)) := (xs.map (fun x => x.1 - x.2)).sum

theorem variable_geometry (xs : List (ℝ × ℝ)) (u : SeedPair) :
    sequence xs (wave 1 u) = wave 1 (Q (accumulated xs) u) := by
  induction xs generalizing u with
  | nil => simp [sequence,accumulated,Q_zero]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [sequence,spatial_reduction,at_centre,ih,Q_add]
    simp only [accumulated,List.map_cons,List.sum_cons,add_comm (a-b)]

theorem opposite_pairs_cancel (a b : ℝ) (u : SeedPair) :
    sequence [(a,b),(b,a)] (wave 1 u) = wave 1 u := by
  rw [variable_geometry,show accumulated [(a,b),(b,a)] = 0 by
    simp [accumulated],Q_zero]

end SeedCore.Bridges.Matter_SpatialMode_Bridge
