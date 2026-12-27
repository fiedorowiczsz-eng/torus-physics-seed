import SeedCore.V5.Charge.ChargeCParity

/-!
# Dokładny komutant punktowy bez członu Wilsona

Jedynym swobodnym parametrem jest zespolony endomorfizm spinu F
w początku. Ma komutować z aktywnymi macierzami masy i Yukawy
oraz z α na osiach o nieparzystym okresie. W pozostałych węzłach
operator jest wyznaczony jednoznacznie przez F.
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

def AntiAlpha (Y : DiracSpinor → DiracSpinor) : Prop :=
  ∀ a p, Y (alphaSpin a p) = -alphaSpin a (Y p)

theorem beta_anti : AntiAlpha betaSpin := by
  intro a p
  simp [betaSpin,alphaSpin]

def SpinCommutes (Y : DiracSpinor → DiracSpinor) (F : SpinEnd) : Prop :=
  ∀ p, F (Y p) = Y (F p)

variable {Y : DiracSpinor → DiracSpinor} {m g : ℝ} {F : SpinEnd}

theorem SpinCommutes.flip (h : SpinCommutes Y F) (hy : AntiAlpha Y) (a : Fin 3) :
    SpinCommutes Y (spinFlip a F) := by
  intro p
  have he : alphaSpin a (Y p) = -Y (alphaSpin a p) := by rw [hy,neg_neg]
  rw [spinFlip_apply,spinFlip_apply,he,map_neg,h,alpha_negate,hy]

theorem SpinCommutes.repeat_flip (h : SpinCommutes Y F) (hy : AntiAlpha Y) (a : Fin 3)
    (k : ℕ) : SpinCommutes Y ((spinFlip a)^[k] F) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.flip hy a

theorem SpinCommutes.lattice (h : SpinCommutes Y F) (hy : AntiAlpha Y)
    {n : Fin 3 → ℕ} (x : Sites n) : SpinCommutes Y (latticeSpin x F) :=
  ((h.repeat_flip hy _ _).repeat_flip hy _ _).repeat_flip hy _ _

def spinLift (F : SpinEnd) : Internal where
  toFun := onSpin F
  map_add' X Z := funext fun i => map_add F (X i) (Z i)
  map_smul' c X := funext fun i => map_smul F c (X i)

theorem spinLift_apply (F : SpinEnd) (X : IsoSpinor) : spinLift F X = onSpin F X := rfl

theorem spinLift_colour (F : SpinEnd) : ColourEquivariant (spinLift F) :=
  fun M _ X => onSpin_comm (spin_linear F) M X

theorem spinLift_hop (a : Fin 3) (F : SpinEnd) (s : ℝ) (X : IsoSpinor) :
    spinLift F (onSpin (hop 0 s a) X) =
      onSpin (hop 0 s a) (spinLift (spinFlip a F) X) := by
  have hh (p : DiracSpinor) : hop 0 s a p = (-(s : ℂ)*Complex.I) • alphaSpin a p := by
    apply Prod.ext <;> simp [hop,alphaSpin]
  funext i
  simp only [spinLift_apply,onSpin,hh,map_smul,spinFlip_apply,alpha_involution]

theorem spinLift_site (hm : m ≠ 0 → SpinCommutes betaSpin F)
    (hg : g ≠ 0 → SpinCommutes Y F) (Φ : Mat2) (X : IsoSpinor) :
    spinLift F (siteBlock Y m 0 g Φ X) = siteBlock Y m 0 g Φ (spinLift F X) := by
  rw [siteBlock,siteBlock,map_add,map_smul,map_smul,equivariant_matrix (spinLift_colour F)]
  congr 1
  · by_cases h : m = 0
    · simp [h]
    · have he : spinLift F (onSpin betaSpin X) = onSpin betaSpin (spinLift F X) :=
        funext fun i => hm h (X i)
      rw [he]
  · by_cases h : g = 0
    · simp [h]
    · have he : spinLift F (onSpin Y X) = onSpin Y (spinLift F X) :=
        funext fun i => hg h (X i)
      rw [he]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {T : Sites n → Internal}

/-- Warunki na jednej macierzy 4×4, bez kwantyfikacji po węzłach. -/
def OriginSpin (n : Fin 3 → ℕ) (Y : DiracSpinor → DiracSpinor) (m g : ℝ) (F : SpinEnd) : Prop :=
  (∀ a, Odd (n a) → spinFlip a F = F) ∧ (m ≠ 0 → SpinCommutes betaSpin F) ∧
    (g ≠ 0 → SpinCommutes Y F)

def spinExtension (F : SpinEnd) (x : Sites n) : Internal := spinLift (latticeSpin x F)

theorem OriginSpin.extend (h : OriginSpin n Y m g F) (hy : AntiAlpha Y) :
    SiteSymmetry Y m 0 g (spinExtension F (n := n)) := by
  apply SiteBlocks.symmetry
  refine ⟨fun _ => spinLift_colour _,?_,?_,?_⟩
  · intro x a X
    rw [spinExtension,spinExtension,latticeSpin_step F h.1,spinLift_hop]
  · intro x a X
    have he : latticeSpin (before a x) F = spinFlip a (latticeSpin x F) := by
      have hh := latticeSpin_step F h.1 (before a x) a
      rw [after_before] at hh
      rw [hh,spinFlip_twice]
    rw [spinExtension,spinExtension,he,spinLift_hop]
  · intro x Φ _ X
    exact spinLift_site (fun hm => (h.2.1 hm).lattice beta_anti x)
      (fun hg => (h.2.2 hg).lattice hy x) Φ X

theorem SiteBlocks.step_no_wilson (h : SiteBlocks Y m 0 g T) (x : Sites n) (a : Fin 3) :
    firstBlock (T (after a x)) = spinFlip a (firstBlock (T x)) := by
  have hh (v : DiracSpinor) : hop 0 1 a v = -Complex.I • alphaSpin a v := by
    apply Prod.ext <;> simp [hop,alphaSpin]
  apply LinearMap.ext
  intro p
  have hs := h.spin_forward x a p
  rw [hh,hh,map_smul,smul_right_inj (neg_ne_zero.mpr Complex.I_ne_zero)] at hs
  rw [spinFlip_apply,hs,alpha_involution]

theorem SiteBlocks.origin_no_wilson (h : SiteBlocks Y m 0 g T) :
    OriginSpin n Y m g (firstBlock (T 0)) := by
  refine ⟨fun a ha => ?_,fun hm p => h.mass (by simpa using hm) _ p,
    fun hg p => h.spin_yukawa hg 0 p⟩
  rw [← h.step_no_wilson,odd_step T ha (fun y => h.double_step_no_wilson y a)]

theorem site_no_wilson_iff (hy : AntiAlpha Y) :
    PointwiseCommutant Y m 0 g T ↔ ∃! F, OriginSpin n Y m g F ∧ T = spinExtension F := by
  rw [pointwise_iff]
  constructor
  · intro h
    let L := fun x => firstBlock (T x)
    have ho := h.blocks.origin_no_wilson
    refine ⟨L 0,⟨ho,?_⟩,?_⟩
    · funext x
      apply LinearMap.ext
      intro X
      have he := latticeSpin_unique (F := L) h.blocks.step_no_wilson ho.1 x
      rw [equivariant_spin (h.1 x),spinExtension,spinLift_apply,← he]
    · intro B hb
      change B = firstBlock (T 0)
      rw [hb.2,spinExtension,latticeSpin_origin]
      apply LinearMap.ext
      intro p
      rfl
  · rintro ⟨B,⟨hb,rfl⟩,_⟩
    exact hb.extend hy

end SeedCore.V5.ChargeC
