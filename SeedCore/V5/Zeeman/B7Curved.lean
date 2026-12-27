import SeedCore.V5.Zeeman.B7Field
import SeedCore.L5_JRChiralReduction

/-!
Applying the implicit function theorem to actual frozen SEED operators.
The bare mass and the two metric arrays are varied separately. There is
no incoming function of eigenvalues or eigenvectors in either theorem.
-/
set_option autoImplicit false
noncomputable section

open scoped InnerProductSpace ContDiff Topology
open Filter
open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_CurvedJRAndLandauG2
open SeedCore.L5_LandauAbsAndHellmannFeynman SeedCore.L5_SpinorLLLAndChiralHF
open SeedCore.V5.B7Rel

namespace SeedCore.V5.B7Field
variable {n : Fin 3 → ℕ}

open SeedCore.L5_JRChiralReduction
open scoped Matrix

def SimpleAt (A : FieldOp n) (E : ℝ) (u : DoubletField n) :=
  pair u u = 1 ∧ A u = (E : ℂ) • u ∧
  ∀ w, A w = (E : ℂ) • w → ∃ c : ℂ, c • u = w

theorem affine {H : ℝ → FieldOp n} {a E : ℝ} {u : DoubletField n}
    (h : ∀ s, Symmetric (H s)) (D : FieldOp n)
    (hd : ∀ s w, H s w = H a w + (s-a) • D w) (hs : SimpleAt (H a) E u) :
    ∃ e v, FieldBranch ω H a E u e v ∧ HasDerivAt e (pair u (D u)).re a ∧
      ((deriv e a : ℝ) : ℂ) = pair u (D u) := by
  have hh (w : DoubletField n) : ContDiffAt ℝ ω (fun s => H s w) a := by
    rw [show (fun s => H s w) = fun s => H a w + (s-a) • D w by funext s; exact hd s w]
    fun_prop
  have ht : HasDerivAt (fun s => H s u) (D u) a := by
    rw [show (fun s => H s u) = fun s => H a u + (s-a) • D u by funext s; exact hd s u]
    simpa using (((hasDerivAt_id' a).sub_const a).smul_const (D u)).const_add (H a u)
  obtain ⟨e,v,hb,hf,hg⟩ := rellich (k := ω) (by decide) hh h hs.1 hs.2.1 hs.2.2
  rw [ht.deriv] at hf hg
  exact ⟨e,v,hb,hf,hg⟩

def betaLapse (α : ScalarField n) (u : DoubletField n) : DoubletField n :=
  fun x => (α x : ℂ) • betaAct (u x)

theorem scalar_real (s : ℝ) (u : DoubletField n) : s • u = (s:ℂ) • u :=
  (algebraMap_smul ℂ s u).symm

theorem beta_value (α : ScalarField n) (u : DoubletField n) {σ : ℝ}
    (hc : ∀ x, betaAct (u x) = (σ:ℂ) • u x) :
    (pair u (betaLapse α u)).re = σ * ∑ x, α x * jrDensity (u x) := by
  simp only [pair,betaLapse,hc,jrInner_smul,jrInner_self,Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
  ring

variable [∀ a, NeZero (n a)]

theorem mass (m r gY E : ℝ) (α : ScalarField n) (w : LinkArray n)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x)
    (u : DoubletField n) (hs : SimpleAt (curvedJrDiracH m r gY α w U Φ) E u) :
    ∃ e v, FieldBranch ω (fun s => curvedJrDiracH s r gY α w U Φ) m E u e v ∧
      HasDerivAt e (pair u (betaLapse α u)).re m ∧
      ((deriv e m : ℝ) : ℂ) = pair u (betaLapse α u) := by
  refine affine (fun s => curvedJrDiracH_hermitian s r gY α w U Φ hΦ)
    (betaLapse α) ?_ hs
  intro s y
  rw [scalar_real]
  funext x i
  rw [curvedJrDiracH_mass_shift s m,Complex.ofReal_mul,mul_smul]
  rfl

theorem chiral_mass (m r gY E : ℝ) (α : ScalarField n) (w : LinkArray n)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x)
    (u : DoubletField n) (hs : SimpleAt (curvedJrDiracH m r gY α w U Φ) E u)
    {σ : ℝ} (hc : ∀ x, betaAct (u x) = (σ:ℂ) • u x) :
    ∃ e v, FieldBranch ω (fun s => curvedJrDiracH s r gY α w U Φ) m E u e v ∧
      HasDerivAt e (σ * ∑ x, α x * jrDensity (u x)) m := by
  obtain ⟨e,v,hb,hf,_⟩ := mass m r gY E α w U Φ hΦ u hs
  rw [beta_value α u hc] at hf
  exact ⟨e,v,hb,hf⟩

def geometry (m r gY : ℝ) (α₀ α₁ : ScalarField n) (w₀ w₁ : LinkArray n)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (s : ℝ) : FieldOp n :=
  curvedJrDiracH m r gY (fun x => (1-s) * α₀ x + s * α₁ x)
    (fun a x => (1-s) * w₀ a x + s * w₁ a x) U Φ

theorem interpolation (m r gY E : ℝ) (α₀ α₁ : ScalarField n) (w₀ w₁ : LinkArray n)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x)
    (u : DoubletField n) (hs : SimpleAt (curvedJrDiracH m r gY α₀ w₀ U Φ) E u) :
    let D : FieldOp n := fun y => curvedJrDiracH m r gY α₁ w₁ U Φ y -
      curvedJrDiracH m r gY α₀ w₀ U Φ y
    ∃ e v, FieldBranch ω (geometry m r gY α₀ α₁ w₀ w₁ U Φ) 0 E u e v ∧
      HasDerivAt e (pair u (D u)).re 0 ∧ ((deriv e 0 : ℝ) : ℂ) = pair u (D u) := by
  intro D
  have hz : geometry m r gY α₀ α₁ w₀ w₁ U Φ 0 = curvedJrDiracH m r gY α₀ w₀ U Φ := by
    simp [geometry]
  refine affine (H := geometry m r gY α₀ α₁ w₀ w₁ U Φ)
    (fun s => curvedJrDiracH_hermitian _ _ _ _ _ _ _ hΦ) D ?_ (by rw [hz]; exact hs)
  intro s y
  rw [hz,sub_zero]
  let x₀ := curvedJrDiracH m r gY α₀ w₀ U Φ y
  let x₁ := curvedJrDiracH m r gY α₁ w₁ U Φ y
  have hj : geometry m r gY α₀ α₁ w₀ w₁ U Φ s y = (1-s) • x₀ + s • x₁ := by
    rw [scalar_real,scalar_real]
    funext x i
    exact curvedJrDiracH_affine _ _ _ _ _ _ _ _ _ _ _ x i
  rw [hj]
  change (1-s) • x₀ + s • x₁ = x₀ + s • (x₁-x₀)
  rw [sub_smul,one_smul,smul_sub]
  abel

end SeedCore.V5.B7Field
