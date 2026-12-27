import SeedCore.V5.Charge.ChargeCGrading

/-!
# Rozszczepienie operatora po niezależnym przemnożeniu łączy przez fazy

Z fizycznych teł otrzymaliśmy lokalne równania przeplatania. Działają
one także na macierzach spoza SU(2), w szczególności na obu rodzinach
łączy z mnożnikami abelowymi. Każdy z rzutów komutuje z każdą rodziną.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)

theorem site_combination {Y : DiracSpinor → DiracSpinor} (hy : SpinLinear Y)
    (m r g : ℝ) (M : Mat2) (c d : ℂ) (X Z : IsoSpinor) :
    siteBlock Y m r g M (c • X + d • Z) =
      c • siteBlock Y m r g M X + d • siteBlock Y m r g M Z := by
  simp only [siteBlock,spin_combination hy,spin_combination betaSpin_linear,colour_combination]
  module

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m r g : ℝ}
variable {Y : DiracSpinor → DiracSpinor} {Q : Sites n → Internal}

theorem SiteBlocks.affine (h : SiteBlocks Y m r g Q) (hy : SpinLinear Y) (c d : ℂ) :
    SiteBlocks Y m r g (fun x => c • LinearMap.id + d • Q x) := by
  refine ⟨fun x M hm X => ?_,fun x a X => ?_,fun x a X => ?_,fun x Φ hΦ X => ?_⟩
  · simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      h.colour x M hm,colour_combination]
  · simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      h.forward,spin_combination (hop_linear _ _ _)]
  · simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      h.backward,spin_combination (hop_linear _ _ _)]
  · simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      h.local_eq x Φ hΦ,site_combination hy]

theorem SiteBlocks.negate (h : SiteBlocks Y m r g Q) (hy : SpinLinear Y) :
    SiteBlocks Y m r g (-Q) := by
  have he : -Q = fun x => (0 : ℂ) • (LinearMap.id : Internal) + (-1 : ℂ) • Q x := by
    funext x
    apply LinearMap.ext
    intro X
    rw [Pi.neg_apply,LinearMap.neg_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,zero_smul,zero_add,neg_one_smul]
  rw [he]
  exact h.affine hy 0 (-1)

theorem SiteBlocks.project (h : SiteBlocks Y m r g Q) (hy : SpinLinear Y) :
    SiteBlocks Y m r g (fun x => plusPart (Q x)) := by
  simp only [plusPart,smul_add]
  exact h.affine hy _ _

theorem SiteBlocks.arbitrary (h : SiteBlocks Y m r g Q) (U : Links n)
    (Φ : Sites n → Mat2) (hΦ : ∀ x, IsSu2Alg (Φ x)) (Ψ : DoubletField n) (x : Sites n) :
    Q x (fullH Y m r g U Φ Ψ x) = fullH Y m r g U Φ (fun z => Q z (Ψ z)) x := by
  rw [full_hopping,full_hopping,map_add,h.local_eq x _ (hΦ x),map_smul,map_sum]
  simp only [map_add,equivariant_matrix (h.colour x),h.forward,h.backward]

omit [∀ a, NeZero (n a)] in
def spectralField (Q : Sites n → Internal) (Ψ : DoubletField n) : DoubletField n :=
  fun x => plusPart (Q x) (Ψ x)

theorem SiteBlocks.preserve (h : SiteBlocks Y m r g Q) (hy : SpinLinear Y) (U : Links n)
    (Φ : Sites n → Mat2) (hΦ : ∀ x, IsSu2Alg (Φ x)) (Ψ : DoubletField n) (x : Sites n) :
    fullH Y m r g U Φ (spectralField Q Ψ) x = plusPart (Q x) (fullH Y m r g U Φ Ψ x) :=
  ((h.project hy).arbitrary U Φ hΦ Ψ x).symm

/-- Suma dwóch operatorów na odpowiednich sektorach spinu.
Na kracie nadal występuje tylko jeden spinor JR w każdym węźle. -/
def gradedH (Y : DiracSpinor → DiracSpinor) (m r g q : ℝ) (Q : Sites n → Internal)
    (U : Links n) (A : LinkArray n) (Φ : Sites n → Mat2) (Ψ : DoubletField n)
    (x : Sites n) : IsoSpinor :=
  fullH Y m r g (productLinks q U A) Φ (spectralField Q Ψ) x +
    fullH Y m r g (productLinks (-q) U A) Φ (spectralField (-Q) Ψ) x

theorem graded_origin (h : SiteBlocks Y m r g Q) (hy : SpinLinear Y) (q : ℝ)
    (U : Links n) (Φ : Sites n → Mat2) (hΦ : ∀ x, IsSu2Alg (Φ x))
    (Ψ : DoubletField n) (x : Sites n) :
    gradedH Y m r g q Q U 0 Φ Ψ x = fullH Y m r g U Φ Ψ x := by
  rw [gradedH,product_zero_field,product_zero_field,h.preserve hy U Φ hΦ,
    (h.negate hy).preserve hy U Φ hΦ,Pi.neg_apply,parts_sum]

theorem graded_output (h : SiteBlocks Y m r g Q) (hy : SpinLinear Y) (hg : ∀ x, Grading (Q x))
    (q : ℝ) (U : Links n) (A : LinkArray n) (Φ : Sites n → Mat2) (hΦ : ∀ x, IsSu2Alg (Φ x))
    (Ψ : DoubletField n) (x : Sites n) :
    plusPart (Q x) (gradedH Y m r g q Q U A Φ Ψ x) =
        fullH Y m r g (productLinks q U A) Φ (spectralField Q Ψ) x ∧
    plusPart (-Q x) (gradedH Y m r g q Q U A Φ Ψ x) =
        fullH Y m r g (productLinks (-q) U A) Φ (spectralField (-Q) Ψ) x := by
  have hc : ∀ X, plusPart (-Q x) (plusPart (Q x) X) = 0 := by
    simpa only [neg_neg] using (hg x).neg.cross
  simp only [gradedH,h.preserve hy _ Φ hΦ,(h.negate hy).preserve hy _ Φ hΦ,Pi.neg_apply,
    map_add,(hg x).idempotent,(hg x).neg.idempotent,(hg x).cross,hc,add_zero,zero_add,and_self]

end SeedCore.V5.ChargeC
