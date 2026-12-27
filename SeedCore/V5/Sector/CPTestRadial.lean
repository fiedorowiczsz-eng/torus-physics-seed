import SeedCore.V5.Sector.CPTestFull
import SeedCore.V5.YangMills.B1YMComponents

/-!
# Zamiana radialnego Higgsa na stałą wartość równowagi

Jeżeli U zachowuje K, a Φ w każdym węźle jest wielokrotnością K,
składowa siły od gradientu Higgsa na każdym łączu znika. Przy gY = 0
można więc zastąpić parę Φ, p przez stałe K, 0, gdy K jest w równowadze
potencjału. Stwierdzenie nie wymaga płaskich łączy ani jednorodnej materii.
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

namespace Radial

variable {n : Fin 3 → ℕ} {K : Color} {U : Links n} {Φ : Scalar n}

def Parallel (K : Color) (Φ : Scalar n) : Prop := ∀ x, ∃ t : ℝ, Φ x = t • K

def Stable (K : Color) (U : Links n) : Prop :=
  ∀ a x, IsUnitaryMat (U a x) ∧ U a x * K.val * (U a x)ᴴ = K.val

def Equilibrium (K : Color) (c : Couplings) : Prop :=
  c.lam = 0 ∨ trPair K.val K.val = c.v ^ 2

def freeze (K : Color) (s : Phase n) : Phase n :=
  ((s.1.1,fun _ => K,s.1.2.2),s.2.1,0)

theorem constant_parallel (K : Color) : Parallel (n := n) K (fun _ => K) :=
  fun _ => ⟨1,(one_smul ℝ _).symm⟩

theorem bracket_zero (a b : ℝ) (K : Color) : bracket (a • K) (b • K) = 0 := by
  apply Subtype.ext
  simp only [bracket,Submodule.coe_smul,Matrix.smul_mul,Matrix.mul_smul,smul_comm b a,sub_self,
    smul_zero,Submodule.coe_zero]

theorem freeze_rate {z : ℝ → Phase n} {v : Phase n} {t : ℝ} (hd : HasDerivAt z v t)
    (K : Color) : HasDerivAt (fun s => freeze K (z s)) (freeze 0 v) t := by
  obtain ⟨hw,hp⟩ := (derivative_prod_iff _ _ _).mp hd
  obtain ⟨hl,hr⟩ := (derivative_prod_iff _ _ _).mp hw
  have hs := ((derivative_prod_iff _ _ _).mp hr).2
  have he := ((derivative_prod_iff _ _ _).mp hp).1
  exact (hl.prodMk ((hasDerivAt_const t (fun _ : Sites n => K)).prodMk hs)).prodMk
    (he.prodMk (hasDerivAt_const t (0 : Scalar n)))

theorem delta_scalar (W : Links n → ℝ) (w : Fields n) : (delta W w).2 = 0 := by
  funext x
  apply color_ext
  intro L
  have hz : vel w (scalarTest x L) = 0 := by
    funext a y
    change linkSpeed (w.1 a y) 0 = 0
    simp [linkSpeed]
  rw [← scalarTest_pair,delta_pair,hz,map_zero,neg_zero]
  simp [trPair]

variable [∀ a, NeZero (n a)] {c : Couplings}

theorem response (hU : Stable K U) (hp : Parallel K Φ) (a : Fin 3) (x : Sites n) (L : Color) :
    linkResponse U Φ a x L = 0 := by
  obtain ⟨h,hh⟩ := hU a x
  have ht (b : ℝ) : adj h (b • K) = b • K := by
    apply Subtype.ext
    simp only [adj,Submodule.coe_smul,Matrix.mul_smul,Matrix.smul_mul,hh]
  obtain ⟨b,hb⟩ := hp (after a x)
  obtain ⟨d,hd⟩ := hp x
  rw [linkResponse_eq _ _ _ _ _ h,hb,ht,hd,bracket_zero]
  simp [trPair]

theorem force_links (c : Couplings) (hU : Stable K U) (hp : Parallel K Φ)
    (Ψ : DoubletField n) :
    (force c (U,Φ,Ψ)).1 = (force c (U,fun _ => K,Ψ)).1 := by
  funext a x
  apply color_ext
  intro L
  rw [← electricRHS_eq,← electricRHS_eq,electricRHS,electricRHS]
  rw [response hU hp,response hU (constant_parallel K)]

theorem force_scalar (hg : c.gY = 0) (hU : Stable K U) (he : Equilibrium K c)
    (Ψ : DoubletField n) : (force c (U,fun _ => K,Ψ)).2 = 0 := by
  have hd (a x) : covariantDiff U (fun _ => K) a x = 0 := sub_eq_zero.mpr (hU a x).2
  have hl (x) : adjointLaplacian U (fun _ => K) x = 0 := by simp [adjointLaplacian,hd]
  have hv : 4 * c.lam * (trPair K.val K.val - c.v ^ 2) = 0 := by
    rcases he with h|h <;> simp [h]
  funext x
  apply color_ext
  intro L
  rw [scalar_force_local,hl,hv]
  simp [yukawaSource,hg,trPair]

theorem dirac_change (hg : c.gY = 0) (U : Links n) (Φ : Scalar n) (K : Color)
    (Ψ : DoubletField n) :
    dirac c (U,Φ,Ψ) = dirac c (U,fun _ => K,Ψ) := by
  funext x
  simp [dirac,jrDiracH_hopping,onsite,hg]

theorem vector_freeze (W : Links n → ℝ) (hg : c.gY = 0) (he : Equilibrium K c)
    {s : Phase n} (hU : Stable K s.1.1) (hp : Parallel K s.1.2.1) :
    freeze 0 (vector c W s) = vector c W (freeze K s) := by
  have hd : delta W s.1 = delta W (freeze K s).1 := by
    apply metric_ext
    intro p
    rw [delta_pair,delta_pair]
    rfl
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (Prod.ext ?_ ?_)
  · exact congrArg ((-Complex.I) • ·) (dirac_change hg s.1.1 s.1.2.1 K s.1.2.2)
  · exact congrArg₂ (· + ·) (force_links c hU hp s.1.2.2) (congrArg Prod.fst hd)
  · change 0 = (force c (s.1.1,fun _ => K,s.1.2.2)).2 + (delta W (freeze K s).1).2
    rw [force_scalar hg hU he,delta_scalar,add_zero]

theorem solves_freeze {W : Links n → ℝ} (hg : c.gY = 0) (he : Equilibrium K c)
    {z : ℝ → Phase n} (h : Solves c W z) (hU : ∀ t, Stable K (z t).1.1)
    (hp : ∀ t, Parallel K (z t).1.2.1) : Solves c W (fun t => freeze K (z t)) := by
  intro t
  have heq := vector_freeze (s := z t) W hg he (hU t) (hp t)
  rw [← heq]
  exact freeze_rate (z := z) (v := vector c W (z t)) (t := t) (h t) K

end Radial
end SeedCore.V5.CPTest
