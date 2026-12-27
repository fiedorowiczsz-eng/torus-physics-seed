import SeedCore.V5.Charge.ChargeCMinimum

/-!
# Wybrane linie w dwóch smakach modelu Product

Dla U dowolnego i zerowych pędów nieabelowych otrzymujemy dokładny
warunek na oba więzy. Na torusie jednopunktowym prawo Gaussa DW
wymusza właśnie ten warunek, więc dolna granica czterech smaków
rzeczywiście wymaga dwóch różnych węzłów.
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
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1Restrict (colourDensity)

def lineModel (c : Couplings) (b : Mode) (q : ℝ) : Model Bool :=
  ⟨c,b,(fun i => if i then q else -q),(fun _ => 1),1,one_pos⟩

def minusLine (u : SeedPair) : Branch Bool where
  toFun p i := if i then 0 else mix u p 0
  map_add' p v := by funext i; cases i <;> simp [mix_add]
  map_smul' c p := by funext i; cases i <;> simp [mix_smul]

def plusLine (u : SeedPair) : Branch Bool where
  toFun p i := if i then mix u 0 p else 0
  map_add' p v := by funext i; cases i <;> simp [mix_add]
  map_smul' c p := by funext i; cases i <;> simp [mix_smul]

variable {u : SeedPair}

theorem line_charge_iff (hu : normSq u = 1) (p v : DiracSpinor) :
    (charge (mix u 0 v)).val + (charge (mix u p 0)).val = 0 ↔
      diracDensity v = diracDensity p := by
  constructor
  · intro h
    have e := congrArg (fun M => trPair M (fromSeed u).val) h
    have ha := charge_seed u 1 (mix u 0 v)
    have hb := charge_seed u 1 (mix u p 0)
    rw [one_mul,jrChargeDensity_mix hu,one_mul] at ha hb
    change trPair (_ + _) _ = trPair 0 _ at e
    rw [trPair_add_left,ha,hb,show trPair 0 (fromSeed u).val = 0 by simp [trPair]] at e
    linarith
  · intro h
    have he : charge (mix u 0 v) + charge (mix u p 0) = 0 := by
      apply color_ext
      intro K
      have hc := split_colour hu K.property p v
      rw [h,sub_self,mul_zero] at hc
      unfold colourDensity at hc
      rw [Submodule.coe_add,trPair_add_left,charge_pair,charge_pair,add_comm,← neg_add,hc,neg_zero]
      simp [trPair]
    exact congrArg Subtype.val he

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def lineFields (u : SeedPair) (P D : DiracField n) :=
  lifted (fun _ => minusLine u) (fun _ => plusLine u) P D

theorem line_law_iff (hu : normSq u = 1) (c : Couplings) (b : Mode) (q : ℝ) (U : Links n)
    (Φ : Scalar n) (A E : LinkArray n) (P D : DiracField n) :
    Law (lineModel c b q) (((U,Φ),A,lineFields u P D),0,E) ↔
      (∀ x, diracDensity (D x) = diracDensity (P x)) ∧ twoSpeciesGauss q D P E = 0 := by
  have hc (x : Sites n) : gaussSU (lineModel c b q) (((U,Φ),A,lineFields u P D),0,E) x = 0 ↔
      diracDensity (D x) = diracDensity (P x) := by
    simp [gaussSU,covDivE,bracket,lineModel,lineFields,lifted,minusLine,plusLine]
    rw [← neg_add,neg_eq_zero,add_comm,line_charge_iff hu]
  have he : gaussR (lineModel c b q) (((U,Φ),A,lineFields u P D),0,E) = twoSpeciesGauss q D P E := by
    funext x
    simp [gaussR,lineModel,lineFields,lifted,minusLine,plusLine,jrDensity_mix hu,
      (spin_zero_iff _).mpr rfl,twoSpeciesGauss]
    ring
  rw [Law,he,forall_congr' hc]
  exact and_congr_right fun _ => ⟨fun h => funext h,fun h x => congrFun h x⟩

theorem line_current (hu : normSq u = 1) (c : Couplings) (b : Mode) (q : ℝ)
    (Φ : Scalar n) (A : LinkArray n) (P D : DiracField n) :
    currentR (lineModel c b q) (((fun _ _ => 1),Φ),A,lineFields u P D) =
      q • twoSpeciesCurrent c.r q A D P := by
  rw [← split_electric_eq hu]
  funext a x
  have hp : lineFields u P D false = join u P 0 := by
    funext y
    simp [lineFields,lifted,minusLine,plusLine,join]
  have hd : lineFields u P D true = join u 0 D := by
    funext y
    simp [lineFields,lifted,minusLine,plusLine,join]
  simp only [currentR,Fintype.sum_bool,hp,hd,splitElectric,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change 1 * (q * jrNumberCurrent c.r (scalarLinks q A) (join u 0 D) a x +
    -q * jrNumberCurrent c.r (scalarLinks (-q) A) (join u P 0) a x) = _
  rw [one_mul,add_comm]

theorem singleton_lift [Subsingleton (Sites n)] (hu : normSq u = 1)
    (c : Couplings) (b : Mode) {q : ℝ} (hq : q ≠ 0)
    (U : Links n) (Φ : Scalar n) (A : LinkArray n) :
    GaussLift (lineModel c b q) q U Φ A (fun _ => minusLine u) (fun _ => plusLine u) := by
  constructor
  · intro x t p i
    cases i <;> simp [lineModel,minusLine,mix_smul]
  · intro x t p i
    cases i <;> simp [lineModel,plusLine,mix_smul]
  · intro P D E hg
    apply (line_law_iff hu c b q U Φ A E P D).mpr
    refine ⟨fun x => ?_,hg⟩
    have hd : divergence E x = 0 := by
      have he (a : Fin 3) : before a x = x := Subsingleton.elim _ _
      simp [divergence,diff,he]
    have hx : divergence E x = q * (diracDensity (D x) - diracDensity (P x)) :=
      sub_eq_zero.mp (congrFun hg x)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hx.symm.trans hd)).resolve_left hq)

end SeedCore.V5.ChargeC
