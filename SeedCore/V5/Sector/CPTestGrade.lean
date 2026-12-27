import SeedCore.V5.Sector.CPTestFull

/-!
# Dodatkowa inwolucja chiralna w pełnej teorii

Znak składowych Weyla Γ(L,R) = (L,−R) działa na obu kolorach.
Przy m = r = gY = 0 przeskok Diraca komutuje z Γ i nie ma wyrazów
mieszających. W tej części nie potrzeba żadnej symetrii energii W.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open SeedCore.V5.B1Change (delta delta_pair vel Solves vector energy)
open SeedCore.V5.B1Restrict.Regular (C11)
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1General (motion total regular_cap regular_wilson regular_correction
  rescale correction conjugacy scale_total global_zero)
open SeedCore.V5.B1Bridge (units dilate)
open SeedCore.V5.B1Restrict (wilsonEnergy capEnergy faceSum)

namespace Grade

def sign (v : DiracSpinor) : DiracSpinor := (v.1,-v.2)

theorem linear : SpinLinear sign := by
  intro c d p v
  simp [sign,add_comm]

def act (X : IsoSpinor) : IsoSpinor := onSpin sign X

theorem twice (X : IsoSpinor) : act (act X) = X := by
  funext i
  simp [act,onSpin,sign]

theorem act_add (X Y : IsoSpinor) : act (X+Y) = act X + act Y :=
  map_add (spinMap linear) X Y

theorem act_sum (F : Fin 3 → IsoSpinor) : act (∑ a, F a) = ∑ a, act (F a) :=
  map_sum (spinMap linear) F Finset.univ

theorem act_smul (c : ℂ) (X : IsoSpinor) : act (c • X) = c • act X := by
  funext i
  simp [act,onSpin,sign]

theorem act_inner (X Y : IsoSpinor) : jrInner (act X) (act Y) = jrInner X Y := by
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp [act,onSpin,sign,diracInner,pairInner]

theorem act_iso (M : Mat2) (X : IsoSpinor) :
    act (isoActSpinor M X) = isoActSpinor M (act X) := onSpin_comm linear _ _

theorem act_hop (s : ℝ) (a : Fin 3) (X : IsoSpinor) :
    act (onSpin (hop 0 s a) X) = onSpin (hop 0 s a) (act X) := by
  funext i
  simp [act,onSpin,sign,hop,pauli_neg]

theorem onsite_zero (M : Mat2) (X : IsoSpinor) : onsite 0 0 0 M X = 0 := by
  simp [onsite]

variable {n : Fin 3 → ℕ}

def cfg (w : Fields n) : Fields n := (w.1,w.2.1,fun x => act (w.2.2 x))

def pull (n : Fin 3 → ℕ) : Pull n where
  fields := cfg
  moment _ _ := id
  group h := h
  onto _ _ := Function.surjective_id
  iso _ _ _ _ := rfl
  config := by
    intro w hw p
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact funext fun _ => (map_zero (spinMap linear)).symm
  deriv := by
    intro w v t hd
    obtain ⟨hl,hr⟩ := (derivative_prod_iff _ _ _).mp hd
    obtain ⟨hs,hp⟩ := (derivative_prod_iff _ _ _).mp hr
    refine (derivative_prod_iff _ _ _).mpr ⟨hl,(derivative_prod_iff _ _ _).mpr ⟨hs,?_⟩⟩
    exact hasDerivAt_pi.mpr fun x =>
      (spinMap linear).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp hp x)
  rate _ _ hp := hp

theorem scales : (pull n).Scales := by
  intro a s
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  exact funext fun _ => ((spinMap linear).map_smul a _).symm

theorem involutive : Function.Involutive (pull n).onData := by
  intro s
  apply Subtype.ext
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun _ => twice _))) rfl

variable [∀ a, NeZero (n a)] {c : Couplings} {W : Links n → ℝ} {q : ℝ}

theorem dirac_eq (hm : c.m = 0) (hr : c.r = 0) (hg : c.gY = 0) (w : Fields n) (x : Sites n) :
    dirac c (cfg w) x = act (dirac c w x) := by
  simp only [dirac,cfg,hm,hr,hg,jrDiracH_hopping,onsite_zero,zero_add,act_smul,act_sum,
    act_add,act_iso,act_hop]

theorem preserves (hm : c.m = 0) (hr : c.r = 0) (hg : c.gY = 0) :
    (pull n).Preserves c W := by
  constructor
  · intro w _
    have he : matter c (cfg w) = matter c w := by
      refine Finset.sum_congr rfl fun x _ => ?_
      change (jrInner (act (w.2.2 x)) (dirac c (cfg w) x)).re = _
      rw [dirac_eq hm hr hg,act_inner]
      rfl
    change potential c (cfg w) + W w.1 = _
    rw [potential,he]
    rfl
  · intro w hw p
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext x
    change (-Complex.I) • dirac c (cfg w) x = act ((-Complex.I) • dirac c w x)
    rw [dirac_eq hm hr hg,act_smul]

theorem symmetry (hq : q ≠ 0) (hW : C11 W) (hm : c.m = 0) (hr : c.r = 0) (hg : c.gY = 0) :
    Symmetry c W q (pull n).onData := by
  apply Pull.symmetry hq hW scales
  exact preserves hm hr (show c.gY / q = 0 by rw [hg,zero_div])

end Grade
end SeedCore.V5.CPTest
