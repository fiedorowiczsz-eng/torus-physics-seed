import SeedCore.V5.Charge.ChargeCFlavour

/-!
# Porównanie kolorów przy U = I

Macierz skalarna transportująca ładunek jednego smaku i macierz
osadzona w stabilizatorze działają jednakowo na jednej wybranej
linii. Porównanie dotyczy operatora oraz prądu względem każdego K.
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

variable {n : Fin 3 → ℕ} {u : SeedPair}

/-- Wartości transportu obu orientacji na podanym polu. -/
def SameTransport (U V : NonAbelianLinks n 2) (Ψ : DoubletField n) : Prop :=
  ∀ a x y, isoActSpinor (U a x) (Ψ y) = isoActSpinor (V a x) (Ψ y) ∧
    isoActSpinor (U a x)ᴴ (Ψ y) = isoActSpinor (V a x)ᴴ (Ψ y)

def scalarLinks (q : ℝ) (A : LinkArray n) : NonAbelianLinks n 2 :=
  productLinks q (fun _ _ => 1) A

theorem scalar_forward (q : ℝ) (A : LinkArray n) (a : Fin 3) (x : Sites n) (X : IsoSpinor) :
    isoActSpinor (scalarLinks q A a x) X = star (gridLink q A a x) • X := by
  rw [scalarLinks,productLinks,actSpinor_smul,actSpinor_one]

theorem scalar_backward (q : ℝ) (A : LinkArray n) (a : Fin 3) (x : Sites n) (X : IsoSpinor) :
    isoActSpinor (scalarLinks q A a x)ᴴ X = gridLink q A a x • X := by
  rw [scalarLinks,productLinks,conjTranspose_smul,conjTranspose_one,star_star,
    actSpinor_smul,actSpinor_one]

theorem negative_transport (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) (P : DiracField n) :
    SameTransport (scalarLinks (-q) A) (embed u q A) (join u P 0) := by
  intro a x y
  simp only [join, Pi.zero_apply, scalar_forward, scalar_backward,
    actSpinor_mix (forward_frame hu q A a x), actSpinor_mix (backward_frame hu q A a x),
    mix_smul, smul_zero, and_self]

theorem positive_transport (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) (D : DiracField n) :
    SameTransport (scalarLinks q A) (embed u q A) (join u 0 D) := by
  intro a x y
  simp only [join, Pi.zero_apply, scalar_forward, scalar_backward,
    actSpinor_mix (forward_frame hu q A a x), actSpinor_mix (backward_frame hu q A a x),
    mix_smul, smul_zero, and_self]

variable [∀ a, NeZero (n a)] {U V : NonAbelianLinks n 2} {Ψ : DoubletField n}

theorem SameTransport.operator (h : SameTransport U V Ψ) (m r g : ℝ) (Φ : Sites n → Mat2) :
    jrDiracH m r g U Φ Ψ = jrDiracH m r g V Φ Ψ := by
  funext x
  rw [jrDiracH_hopping, jrDiracH_hopping]
  have hf (a y z) := (h a y z).1
  have hb (a y z) := (h a y z).2
  simp only [← onSpin_comm (hop_linear _ _ _),hf,hb]

theorem SameTransport.current (h : SameTransport U V Ψ) (K : Mat2) (r : ℝ) :
    jrCurrent K r U Ψ = jrCurrent K r V Ψ := by
  funext a x
  rw [jrCurrent_eval, jrCurrent_eval, jrBond, jrBond, actSpinor_mul, actSpinor_mul,
    ← onSpin_comm (hop_linear r 1 a) (U a x), ← onSpin_comm (hop_linear r 1 a) (V a x),
    (h a x (after a x)).1]

theorem SameTransport.number (h : SameTransport U V Ψ) (r : ℝ) :
    jrNumberCurrent r U Ψ = jrNumberCurrent r V Ψ := h.current 1 r

/-- Rzeczywista redukcja dwóch bloków materii. Sama nie orzeka, że
zamrożone pola bosonowe spełniają równania Hamiltona. -/
theorem flavour_operator_split (hu : normSq u = 1) (m r g q : ℝ)
    (A : LinkArray n) (P D : DiracField n) :
    flavourH m r g q (fun _ _ => 1) A (fun _ => blochHiggs u) (splitFlavours u P D) =
      splitFlavours u (chiralDW m r g (-q) A P) (chiralDW m r (-g) q A D) := by
  funext x
  change (jrDiracH m r g (scalarLinks (-q) A) (fun _ => blochHiggs u) (join u P 0) x,
    jrDiracH m r g (scalarLinks q A) (fun _ => blochHiggs u) (join u 0 D) x) = _
  rw [(negative_transport hu q A P).operator, (positive_transport hu q A D).operator,
    (pure_branches hu m r g q A P).1, (pure_branches hu m r g q A D).2]
  rfl

theorem flavour_operator_DW (hu : normSq u = 1) (m r q : ℝ)
    (A : LinkArray n) (P D : DiracField n) :
    flavourH m r 0 q (fun _ _ => 1) A (fun _ => blochHiggs u) (splitFlavours u P D) =
      splitFlavours u (diracWilsonH m r (-q) A P) (diracWilsonH m r q A D) := by
  rw [flavour_operator_split hu, neg_zero, chiralDW_zero, chiralDW_zero]

end SeedCore.V5.ChargeC
