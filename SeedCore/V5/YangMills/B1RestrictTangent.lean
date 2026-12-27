import SeedCore.L5_EmbeddedJRMaxwell

/-!
# Różniczkowanie łączy

Styczna iK U odpowiada mnożeniu z lewej. Wszystkie drogi wymagane
w testach wariacyjnych mają realizacje wewnątrz SU(2). Rachunek
składowych nie wymaga wyboru normy na przestrzeni macierzy.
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

variable {n : Fin 3 → ℕ} {u : SeedPair}

/-- Pochodna każdej współrzędnej macierzy zespolonej. -/
def MRate (A : ℝ → Mat2) (V : Mat2) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => A s i j) (V i j) t

namespace MRate
variable {A B : ℝ → Mat2} {V W : Mat2} {t : ℝ}

theorem const (C : Mat2) (t : ℝ) : MRate (fun _ => C) 0 t :=
  fun i j => hasDerivAt_const t (C i j)

theorem unique (h : MRate A V t) (h' : MRate A W t) : V = W := by
  ext i j : 2
  exact (h i j).unique (h' i j)

theorem add (h : MRate A V t) (g : MRate B W t) :
    MRate (fun s => A s + B s) (V + W) t :=
  fun i j => (h i j).add (g i j)

theorem sub (h : MRate A V t) (g : MRate B W t) :
    MRate (fun s => A s - B s) (V - W) t :=
  fun i j => (h i j).sub (g i j)

theorem mul (h : MRate A V t) (g : MRate B W t) :
    MRate (fun s => A s * B s) (V * B t + A t * W) t := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (h i k).mul (g k j)

theorem mul_const (h : MRate A V t) (C : Mat2) :
    MRate (fun s => A s * C) (V * C) t := by
  simpa only [Matrix.mul_zero, add_zero] using h.mul (const C t)

theorem adj (h : MRate A V t) : MRate (fun s => (A s)ᴴ) Vᴴ t :=
  fun i j => (h j i).star

theorem trace (h : MRate A V t) :
    HasDerivAt (fun s => (A s).trace) V.trace t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h i i

theorem trace_re (h : MRate A V t) :
    HasDerivAt (fun s => (A s).trace.re) V.trace.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h.trace

theorem real_smul {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d t) (C : Mat2) :
    MRate (fun s => (f s : ℂ) • C) ((d : ℂ) • C) t :=
  fun i j => (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h).mul_const (C i j)

theorem line (C D : Mat2) : MRate (fun s : ℝ => C + (s : ℂ) • D) D 0 := by
  simpa only [Complex.ofReal_one, one_smul, zero_add] using
    (const C 0).add (real_smul (hasDerivAt_id' (0 : ℝ)) D)

theorem adj_turn {K U : Mat2} (hK : IsSu2Alg K)
    (h : MRate A (Complex.I • (K * U)) t) :
    MRate (fun s => (A s)ᴴ) ((-Complex.I) • (Uᴴ * K)) t := by
  simpa only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hK.1,
    Complex.star_def, Complex.conj_I] using h.adj

theorem isoAct (h : MRate A V t) (X : IsoSpinor) :
    IsoDeriv (fun s => isoActSpinor (A s) X) (isoActSpinor V X) t := by
  intro i
  simp only [actSpinor_apply]
  exact SpinDeriv.iff_vector.mpr
    (((h i 0).smul_const (X 0)).add ((h i 1).smul_const (X 1)))

theorem bond (h : MRate A V t) (r : ℝ) (a : Fin 3) (X Y : IsoSpinor) :
    HasDerivAt (fun s => (jrBond r a (A s) X Y).re) (jrBond r a V X Y).re t := by
  have hc : IsoDeriv (fun _ => X) 0 t :=
    fun i => SpinDeriv.iff_vector.mpr (hasDerivAt_const t (X i))
  have hz (Z : IsoSpinor) : jrInner 0 Z = 0 := by
    simp [jrInner, diracInner, pairInner]
  have hs := hc.inner (h.isoAct (onSpin (hop r 1 a) Y))
  rw [hz, zero_add] at hs
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hs

end MRate

theorem su2_product {M N : Mat2} (hM : IsSU2Mat M) (hN : IsSU2Mat N) : IsSU2Mat (M * N) := by
  have h := isUnitaryMat_mul (U := M) (V := N) ⟨hM.1,hM.2.1⟩ ⟨hN.1,hN.2.1⟩
  exact ⟨h.1, h.2, by rw [Matrix.det_mul, hM.2.2, hN.2.2, one_mul]⟩

/-- Wszystkie obroty są rzeczywistymi krzywymi w grupie. -/
def LeftPath (U K : NonAbelianLinks n 2) (γ : ℝ → NonAbelianLinks n 2) : Prop :=
  γ 0 = U ∧ (∀ t a x, IsSU2Mat (γ t a x)) ∧ ∀ a x,
    MRate (fun s => γ s a x) (Complex.I • (K a x * U a x)) 0

def AlgLinks (K : NonAbelianLinks n 2) : Prop := ∀ a x, IsSu2Alg (K a x)

theorem leftPath_exists {U K : NonAbelianLinks n 2} (hU : ∀ a x, IsSU2Mat (U a x))
    (hK : AlgLinks K) : ∃ γ, LeftPath U K γ := by
  choose c L hL hs he using fun a x => generator_unit_axis (hK a x)
  refine ⟨fun t a x => turn (L a x) (c a x * t) * U a x, ?_, ?_, ?_⟩
  · funext a x
    simp only [mul_zero, turn_zero, Matrix.one_mul]
  · exact fun t a x => su2_product (turn_su2 (hL a x) (hs a x) _) (hU a x)
  · intro a x
    have h : MRate (fun t => turn (L a x) (c a x * t)) (Complex.I • K a x) 0 := by
      rw [he a x]
      exact turn_tangent _ _
    rw [← Matrix.smul_mul]
    exact h.mul_const _

/-- Pochodna obrotu z rzeczywistym kątem wzdłuż pojedynczego łącza w stabilizatorze. -/
theorem hopf_rate (hu : normSq u = 1) {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt f d t) :
    MRate (fun s => hopfRot (f s) u)
      (((d : ℂ) * Complex.I) • (blochHiggs u * hopfRot (f t) u)) t := by
  have ht : MRate (fun s => hopfRot s u) (Complex.I • blochHiggs u) 0 := by
    intro i j
    simpa only [one_mul, Complex.ofReal_one, one_smul, turn_hopf hu,
      Matrix.smul_apply, smul_eq_mul] using
      turn_tangent (blochHiggs u) 1 i j
  have he (s : ℝ) : hopfRot (f s - f t) u * hopfRot (f t) u = hopfRot (f s) u := by
    rw [hopf_add hu, sub_add_cancel]
  have hv := ht.mul_const (hopfRot (f t) u)
  rw [Matrix.smul_mul] at hv
  intro i j
  have hh := hv i j
  rw [← sub_self (f t)] at hh
  have hc := hh.scomp t (h.sub_const (f t))
  simpa only [Function.comp_def, he, Complex.real_smul, Matrix.smul_apply,
    smul_eq_mul, mul_assoc] using hc

/-- Równanie kinematyczne dla łączy na podniesieniu A. -/
theorem embed_velocity (hu : normSq u = 1) (q : ℝ)
    {A : ℝ → LinkArray n} {E : LinkArray n} {t : ℝ}
    (h : ∀ a x, HasDerivAt (fun s => A s a x) (-E a x) t) (a : Fin 3) (x : Sites n) :
    MRate (fun s => embed u q (A s) a x)
      ((((-q * E a x : ℝ) : ℂ) * Complex.I) • (blochHiggs u * embed u q (A t) a x)) t := by
  rw [neg_mul, ← mul_neg]
  exact hopf_rate hu ((h a x).const_mul q)

end SeedCore.V5.B1Restrict
