import SeedCore.V5.LiePotential.LieAParity
import SeedCore.V5.LiePotential.LieAFrame

/-!
# Dwa mody o równych gęstościach i prądach

Łączymy mod stały i mod o znaku naprzemiennym w dodatniej przestrzeni
własnej β. Ich częstości różnią się o 6r. W drugim gatunku zamieniamy
współrzędne z jednym minusem. Iloczyn mieszany spinorów przestaje być
zerem, choć ładunek i prąd elektryczny znikają identycznie.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM (Couplings)
open SeedCore.L5_DiracMaxwellTwoSpecies

namespace SpinModes

variable {n : Fin 3 → ℕ}

def low (m t : ℝ) : ℂ := fourierPhase (-m * t)

def high (m r t : ℝ) (x : Sites n) : ℂ := (paritySign x : ℂ) * low (m+6*r) t

def rest (a b : ℂ) : DiracSpinor := ((a,b),(a,b))

def P (m r t : ℝ) (x : Sites n) := rest (low m t) (high m r t x)

def D (m r t : ℝ) (x : Sites n) := rest (high m r t x) (-low m t)

theorem low_rate (m t : ℝ) :
    HasDerivAt (low m) (-Complex.I * (m * low m t)) t := by
  unfold low
  simp only [fourierPhase_eq]
  have h := (hasDerivAt_rot (-m*t)).scomp t ((hasDerivAt_id' t).const_mul (-m))
  refine h.congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  ring

theorem high_rate (m r t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => high m r s x) (-Complex.I * ((m+6*r : ℝ) * high m r t x)) t := by
  refine ((low_rate (m+6*r) t).const_mul (paritySign x : ℂ)).congr_deriv ?_
  rw [high]
  ring

theorem density (m r t : ℝ) (x : Sites n) :
    diracDensity (P m r t x) = diracDensity (D m r t x) := by
  simp only [P,D,rest,diracDensity,normSq,norm_neg]
  ring

theorem beat_phase (m r t : ℝ) :
    star (low m t) * low (m+6*r) t = fourierPhase (-(6*r*t)) := by
  rw [low,low,← phase_neg,fourierPhase,fourierPhase,fourierPhase,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mixed (m r t : ℝ) (x : Sites n) :
    diracInner (P m r t x) (D m r t x) =
      -4 * Complex.I * (paritySign x : ℂ) * (Real.sin (6*r*t) : ℂ) := by
  let z := star (low m t) * low (m+6*r) t
  have hh : diracInner (P m r t x) (D m r t x) = 2 * (paritySign x : ℂ) * (z - star z) := by
    simp only [P,D,rest,diracInner,pairInner,high,z,star_mul,Complex.conj_conj,Complex.star_def,
      Complex.conj_ofReal]
    ring
  rw [hh,show z = _ from beat_phase m r t,phase_difference,Real.sin_neg,Complex.ofReal_neg]
  ring

variable [∀ a, NeZero (n a)]

theorem neutral (m r q t : ℝ) :
    twoSpeciesGauss (n := n) q (D m r t) (P m r t) 0 = 0 := by
  funext x
  simp [twoSpeciesGauss,density,divergence,diff]

theorem current (m r q t : ℝ) :
    twoSpeciesCurrent (n := n) r q 0 (D m r t) (P m r t) = 0 := by
  funext a x
  have hr (u v w z : ℂ) :
      pairInner (v,-u) (z,-w) = pairInner (u,v) (w,z) := by
    simp only [pairInner,star_neg]
    ring
  simp [twoSpeciesCurrent,diracWilsonCurrent,diracCurrent,chiralLinkCurrent,wilsonLinkCurrent,
    gridLink_zero,P,D,rest,hr]

theorem rest_operator (m r q : ℝ) (f : DiracField n) (x : Sites n) (u v w z : ℂ)
    (hx : f x = rest u v) (ha : ∀ a, f (after a x) = rest w z)
    (hb : ∀ a, f (before a x) = rest w z) :
    diracWilsonH m r q 0 f x =
      rest (m*u + 3*r*(u-w)) (m*v + 3*r*(v-z)) := by
  have hk (s : ℝ) (g : Sites n → SeedPair) (hg : ∀ a, g (after a x) = g (before a x)) :
      weylKin s q 0 g x = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have hp : pauli a 0 = 0 := by simpa only [sub_self] using pauli_sub a (u,v) (u,v)
    rw [covDiff,gridLink_zero,gridLink_zero,star_one,one_smul,one_smul,hg,sub_self,smul_zero,
      hp,smul_zero]
  have h₁ := hk 1 (fun y => (f y).1) (fun a => by rw [ha,hb])
  have h₂ := hk (-1) (fun y => (f y).2) (fun a => by rw [ha,hb])
  rw [diracWilsonH,h₁,h₂,zero_add,zero_add]
  simp only [massWilsonOp,wilsonLap,gridLink_zero,star_one,one_smul,hx,ha,hb,rest,
    Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      smul_eq_mul,Complex.ofReal_div,Complex.ofReal_ofNat] <;> ring

theorem operator_P (he : ∀ a, Even (n a)) (m r q t : ℝ) (x : Sites n) :
    diracWilsonH m r q 0 (P m r t) x =
      rest (m * low m t) ((m+6*r : ℝ) * high m r t x) := by
  rw [rest_operator m r q (P m r t) x (low m t) (high m r t x) (low m t) (-high m r t x) rfl]
  · congr 1 <;> push_cast <;> ring
  · intro a
    simp [P,high,parity_after he]
  · intro a
    simp [P,high,parity_before he]

theorem operator_D (he : ∀ a, Even (n a)) (m r q t : ℝ) (x : Sites n) :
    diracWilsonH m r q 0 (D m r t) x =
      rest ((m+6*r : ℝ) * high m r t x) (m * (-low m t)) := by
  rw [rest_operator m r q (D m r t) x (high m r t x) (-low m t) (-high m r t x) (-low m t) rfl]
  · congr 1 <;> push_cast <;> ring
  · intro a
    simp [D,high,parity_after he]
  · intro a
    simp [D,high,parity_before he]

theorem evolution (he : ∀ a, Even (n a)) (m r q : ℝ) :
    DiracMaxwellTwoSpecies (n := n) m r q (D m r) (P m r) 0 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t x
    rw [Pi.zero_apply,operator_D he]
    have hn := (low_rate m t).neg
    rw [show -(-Complex.I * (m * low m t)) = -Complex.I * (m * (-low m t)) by ring] at hn
    exact ⟨high_rate m r t x,hn,high_rate m r t x,hn⟩
  · intro t x
    rw [Pi.zero_apply,operator_P he]
    exact ⟨low_rate m t,high_rate m r t x,low_rate m t,high_rate m r t x⟩
  · intro t a x
    simp only [Pi.zero_apply,neg_zero]
    exact hasDerivAt_const _ _
  · intro t a x
    have hz : magnetic (n := n) 0 = 0 :=
      (SeedCore.V5.B1Restrict.magnetic_eq_zero_iff _).mpr (by funext a b x; exact flux_zero _ _ _)
    simp only [Pi.zero_apply,hz,current,mul_zero,sub_zero]
    exact hasDerivAt_const _ _

end SpinModes
end SeedCore.V5.LieA
