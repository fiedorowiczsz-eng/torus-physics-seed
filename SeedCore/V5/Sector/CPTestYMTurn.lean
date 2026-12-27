import SeedCore.V5.Sector.CPTestCanonical

/-!
# Obrót w przestrzeni kolorów

H_u jest hermitowską inwolucją unitarną. Jej działanie na izospinorze
oznacza obrót SU(2) i H_u z dodatkową wspólną fazą −i. W sprzężeniu
macierzy faza znika. Tutaj działamy na wszystkich zmiennych 36A.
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

namespace YMTurn

variable {n : Fin 3 → ℕ} {K : Mat2}

def links (K : Mat2) (U : Links n) : Links n := fun a x => K * U a x * Kᴴ

def cfg (h : IsUnitaryMat K) (w : Fields n) : Fields n :=
  (links K w.1,fun x => adj h (w.2.1 x),fun x => isoActSpinor K (w.2.2 x))

def mom (h : IsUnitaryMat K) (p : Mom n) : Mom n :=
  (fun a x => adj h (p.1 a x),fun x => adj h (p.2 x))

theorem cfg_group (h : IsUnitaryMat K) {w : Fields n} (hw : GroupFields w) :
    GroupFields (cfg h w) := by
  intro a x
  have hu := isUnitaryMat_mul (isUnitaryMat_mul h (adjoint_unitary (hw a x)))
    (isUnitaryMat_conjTranspose h)
  refine ⟨hu.1,hu.2,?_⟩
  change (K * w.1 a x * Kᴴ).det = 1
  rw [det_mul,det_mul,(hw a x).2.2,mul_one,← det_mul,h.2,det_one]

theorem mom_twice (h : IsUnitaryMat K) (hk : Kᴴ = K) (p : Mom n) :
    mom h (mom h p) = p := by
  have ha (E : Color) : adj h (adj h E) = E := by
    apply Subtype.ext
    have hh := congrArg Subtype.val (adj_inverse h E)
    simp only [adj,hk] at hh ⊢
    exact hh
  simp only [mom,ha]

theorem cfg_twice (h : IsUnitaryMat K) (hk : Kᴴ = K) (w : Fields n) :
    cfg h (cfg h w) = w := by
  have hh : K * K = 1 := by simpa only [hk] using h.1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext a x
    simp only [cfg,links,hk]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hh,Matrix.one_mul,Matrix.mul_assoc,hh,
      Matrix.mul_one]
  · exact congrArg Prod.snd (mom_twice h hk (0,w.2.1))
  · funext x
    simp only [cfg,← actSpinor_mul,hh,actSpinor_one]

theorem cfg_deriv (h : IsUnitaryMat K) {w : ℝ → Fields n} {v : Fields n} {t : ℝ}
    (hd : HasDerivAt w v t) : HasDerivAt (fun s => cfg h (w s)) (cfg h v) t := by
  obtain ⟨hu,hr⟩ := (derivative_prod_iff _ _ _).mp hd
  obtain ⟨hp,hs⟩ := (derivative_prod_iff _ _ _).mp hr
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,(derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩⟩
  · exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
      ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hu a) x).const_mul K).mul_const Kᴴ
  · exact hasDerivAt_pi.mpr fun x =>
      (adjMap h).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp hp x)
  · exact hasDerivAt_pi.mpr fun x =>
      (isoTensor K).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp hs x)

def pull (h : IsUnitaryMat K) (hk : Kᴴ = K) : Pull n where
  fields := cfg h
  moment _ _ := mom h
  group := cfg_group h
  onto _ _ p := ⟨mom h p,mom_twice h hk p⟩
  iso := by
    intro w hw p q
    simp only [metric_apply,momentumForm,mom,adj,trPair_conjugate h]
  config := by
    intro w hw p
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · funext a x
      exact linkSpeed_gauge h K _ _
    · funext x
      exact (map_zero (isoTensor K)).symm
  deriv := cfg_deriv h
  rate := by
    intro w p v t hw hu hp
    obtain ⟨he,hπ⟩ := (derivative_prod_iff _ _ _).mp hp
    refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
    · exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
        (adjMap h).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hasDerivAt_pi.mp he a) x)
    · exact hasDerivAt_pi.mpr fun x =>
        (adjMap h).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp hπ x)

theorem twice (h : IsUnitaryMat K) (hk : Kᴴ = K) (s : Phase n) (hs : Physical s) :
    (pull h hk).act ((pull h hk).act s hs) ((pull h hk).physical hs) = s :=
  Prod.ext (cfg_twice h hk s.1) (mom_twice h hk s.2)

variable [∀ a, NeZero (n a)]

theorem plaquette_eq (h : IsUnitaryMat K) (U : Links n) (a b : Fin 3) (x : Sites n) :
    wilsonPlaquetteAction (links K U) a b x = wilsonPlaquetteAction U a b x :=
  wilsonPlaquetteAction_gauge_invariant (fun _ => K) (fun _ => h) U a b x

theorem dirac_eq (h : IsUnitaryMat K) (c : Couplings) (w : Fields n) (x : Sites n) :
    dirac c (cfg h w) x = isoActSpinor K (dirac c w x) :=
  jrDiracH_su2_gauge_covariant c.m c.r c.gY (fun _ => K) (fun _ => h) w.1
    (asMatrices w.2.1) w.2.2 x

theorem potential_eq (h : IsUnitaryMat K) (c : Couplings) (w : Fields n) :
    potential c (cfg h w) = potential c w := by
  have he (a : Fin 3) (x : Sites n) : covariantDiff (cfg h w).1 (cfg h w).2.1 a x =
      K * covariantDiff w.1 w.2.1 a x * Kᴴ := by
    simp only [cfg,covariantDiff,links,adj,conjugate_dagger,conjugate_product h,
      conjugate_difference]
  have hw : wilson (cfg h w).1 = wilson w.1 := by simp only [wilson,cfg,plaquette_eq h]
  have hs : spatial (cfg h w).1 (cfg h w).2.1 = spatial w.1 w.2.1 := by
    simp only [spatial,he,conjugate_dagger,trPair_conjugate h]
  have hq : quartic c (cfg h w).2.1 = quartic c w.2.1 := by
    simp only [quartic,cfg,adj,trPair_conjugate h]
  have hm : matter c (cfg h w) = matter c w := by
    refine Finset.sum_congr rfl fun x _ => ?_
    change (jrInner (isoActSpinor K (w.2.2 x)) (dirac c (cfg h w) x)).re = _
    rw [dirac_eq,jrInner_unitary h]
    rfl
  rw [potential,bosonic,hw,hs,hq,hm]
  rfl

theorem preserves (h : IsUnitaryMat K) (hk : Kᴴ = K) (c : Couplings) {W : Links n → ℝ}
    (hW : ∀ U, (∀ a x, IsSU2Mat (U a x)) → W (links K U) = W U) :
    (pull h hk).Preserves c W := by
  constructor
  · intro w hw
    exact congrArg₂ (· + ·) (potential_eq h c w) (hW _ hw)
  · intro w hw p
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · funext a x
      exact linkSpeed_gauge h K _ _
    · funext x
      change (-Complex.I) • dirac c (cfg h w) x = isoActSpinor K ((-Complex.I) • dirac c w x)
      rw [dirac_eq,isoAct_complex]

end YMTurn
end SeedCore.V5.CPTest
