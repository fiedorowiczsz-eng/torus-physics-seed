import SeedCore.V5.Sector.CPTestCanonical
import SeedCore.V5.Sector.CPTestLattice

/-!
# Translacja całego układu YM–Higgs–JR

Wszystkie pięć zmiennych pełnej teorii Wilsona przestawiamy tą samą
permutacją. Dowód działa również z poprawką energii zależną od łączy,
o ile jest niezmiennicza na fizycznych łączach. Nie ograniczamy gY.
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

open scoped Fin.CommRing

namespace YMShift

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def links (d : Sites n) (U : Links n) : Links n := fun a x => U a (x + d)

def cfg (d : Sites n) (w : Fields n) : Fields n :=
  (links d w.1,fun x => w.2.1 (x+d),fun x => w.2.2 (x+d))

def mom (d : Sites n) (p : Mom n) : Mom n :=
  (fun a x => p.1 a (x+d),fun x => p.2 (x+d))

theorem sum (d : Sites n) (f : Sites n → ℝ) : ∑ x, f (x+d) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight d) f

theorem mom_metric (d : Sites n) (p q : Mom n) :
    metric (mom d p) (mom d q) = metric p q := by
  rw [metric_apply, metric_apply, momentumForm, momentumForm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) ?_
  · exact sum d (fun x => trPair (p.1 a x).val (q.1 a x).val)
  · exact sum d (fun x => trPair (p.2 x).val (q.2 x).val)

omit [∀ a, NeZero (n a)] in
theorem cfg_deriv (d : Sites n) {w : ℝ → Fields n} {v : Fields n} {t : ℝ}
    (h : HasDerivAt w v t) : HasDerivAt (fun s => cfg d (w s)) (cfg d v) t := by
  obtain ⟨hu,hr⟩ := (derivative_prod_iff _ _ _).mp h
  obtain ⟨hp,hs⟩ := (derivative_prod_iff _ _ _).mp hr
  exact (derivative_prod_iff _ _ _).mpr
    ⟨hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
        hasDerivAt_pi.mp (hasDerivAt_pi.mp hu a) (x+d),
      (derivative_prod_iff _ _ _).mpr
      ⟨hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mp hp (x+d),
       hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mp hs (x+d)⟩⟩

omit [∀ a, NeZero (n a)] in
theorem mom_deriv (d : Sites n) {p : ℝ → Mom n} {v : Mom n} {t : ℝ}
    (h : HasDerivAt p v t) : HasDerivAt (fun s => mom d (p s)) (mom d v) t := by
  obtain ⟨he,hp⟩ := (derivative_prod_iff _ _ _).mp h
  exact (derivative_prod_iff _ _ _).mpr
    ⟨hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
        hasDerivAt_pi.mp (hasDerivAt_pi.mp he a) (x+d),
     hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mp hp (x+d)⟩

def pull (d : Sites n) : Pull n where
  fields := cfg d
  moment _ _ := mom d
  group h a x := h a (x+d)
  onto _ _ p := ⟨mom (-d) p,by simp [mom, add_neg_cancel_right]⟩
  iso _ _ := mom_metric d
  config _ _ _ := rfl
  deriv := cfg_deriv d
  rate _ _ hp := mom_deriv d hp

theorem twice {d : Sites n} (hd : d+d = 0) (s : Phase n) (hs : Physical s) :
    (pull d).act ((pull d).act s hs) ((pull d).physical hs) = s := by
  have hl : links d (links d s.1.1) = s.1.1 := by
    funext a x
    simp [links,add_assoc,hd]
  simp [Pull.act,pull,cfg,hl,mom,add_assoc,hd]

theorem half_twice (i : Fin 3) (he : Even (n i)) (s : Phase n) (hs : Physical s) :
    (pull (half n i)).act ((pull (half n i)).act s hs) ((pull (half n i)).physical hs) = s :=
  twice (half_properties i he).2 s hs

theorem plaquette_eq (d : Sites n) (U : Links n) (a b : Fin 3) (x : Sites n) :
    wilsonPlaquetteAction (links d U) a b x = wilsonPlaquetteAction U a b (x+d) := by
  simp only [wilsonPlaquetteAction, plaquette, links, shift_after]

theorem dirac_eq (d : Sites n) (c : Couplings) (w : Fields n) (x : Sites n) :
    dirac c (cfg d w) x = dirac c w (x+d) := by
  simp only [dirac, cfg, jrDiracH_hopping, asMatrices, links, shift_before, shift_after]

theorem potential_eq (d : Sites n) (c : Couplings) (w : Fields n) :
    potential c (cfg d w) = potential c w := by
  have hw : wilson (cfg d w).1 = wilson w.1 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [cfg, plaquette_eq]
    exact sum d (fun x => wilsonPlaquetteAction w.1 a (a+1) x / 2)
  have hs : spatial (cfg d w).1 (cfg d w).2.1 = spatial w.1 w.2.1 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [cfg, covariantDiff, links, shift_after]
    exact sum d (fun x => trPair (covariantDiff w.1 w.2.1 a x)ᴴ
      (covariantDiff w.1 w.2.1 a x) / 2)
  have hq : quartic c (cfg d w).2.1 = quartic c w.2.1 :=
    sum d (fun x => c.lam * (trPair (w.2.1 x).val (w.2.1 x).val - c.v ^ 2) ^ 2)
  have hm : matter c (cfg d w) = matter c w := by
    change (∑ x, (jrInner (w.2.2 (x+d)) (dirac c (cfg d w) x)).re) = _
    simp only [dirac_eq]
    exact sum d (fun x => (jrInner (w.2.2 x) (dirac c w x)).re)
  rw [potential, bosonic, hw, hs, hq, hm]
  rfl

theorem preserves (d : Sites n) (c : Couplings) {W : Links n → ℝ}
    (hW : ∀ U, (∀ a x, IsSU2Mat (U a x)) → W (links d U) = W U) :
    (pull d).Preserves c W := by
  constructor
  · intro w hw
    exact congrArg₂ (· + ·) (potential_eq d c w) (hW _ hw)
  · intro w _ p
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext x
    exact congrArg ((-Complex.I) • ·) (dirac_eq d c w x)

end YMShift
end SeedCore.V5.CPTest
