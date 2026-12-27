import SeedCore.V5.YangMills.B1RestrictCapFlow
import SeedCore.V5.YangMills.B1RestrictTraceSmooth
import SeedCore.V5.YangMills.B1RestrictPlus
import SeedCore.V5.YangMills.B1RestrictDeparture
import SeedCore.V5.YangMills.B1RestrictPrincipalLift

/-!
# Dodatni ładunek dla regularnego działania zwartego

Prawą stronę równań badamy w pełnej algebrze. Konkurencyjna droga
w stabilizatorze ma zadane jedynie początkowe łącza, pęd elektryczny
i dublet. Postacie obu pędów oraz zachowanie linii +q wynikają z równań.
Stałe tło jest potrzebne wyłącznie w prawie Gaussa.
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


open scoped Matrix.Norms.Elementwise

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {lam v m r q : ℝ} {s : ℝ → State n} {s₀ : State n} {b : Sites n → ℝ}

theorem capEnergy_C1 (q : ℝ) : ContDiff ℝ 1 (capEnergy (n := n) q) :=
  action_smooth (k := 1) capAngle_C1 q

theorem cap_charge_exists (hu : normSq u = 1) (m r gY : ℝ) (s : JRState n) :
    ∃ q : ℝ, 0 < q ∧ capSmall u m r gY q s := by
  let R := emEnergy s.2.1 s.2.2 + 2 * ((|m| + 3 + 6 * |r| + |gY|) * jrTotalNorm s)
  obtain ⟨q,hq,hc⟩ := small_charge_for_bound (4 * R)
  have he : energyCeiling u m r gY q s ≤ R := by
    have hh := (abs_le.mp (jrEnergy_abs_le hu m r gY q s.2.1 s.1)).2
    unfold energyCeiling jrCoupledEnergy R jrTotalNorm
    linarith
  refine ⟨q,hq,lt_of_le_of_lt (mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2 * (2 * q) ^ 2 by positivity)) ?_⟩
  linarith

theorem cap_oneFlow_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (h : oneFlowFields m r q b s₀ s) (lam v : ℝ) :
    capCanonical u lam v m r 0 q (fun t => join u 0 (s t).1)
        (fun t => (s t).2.1) (fun t => (s t).2.2) ↔
      (∀ t, halfBranch q (s t).2.1) ∧ (lam = 0 ∨ v ^ 2 = 1) := by
  have hd := (embedded_single_iff hu m r q (fun t => (s t).2.1) (fun t => (s t).2.2)
    (fun t => (s t).1)).mpr h.2.1
  rw [cap_lift_iff hu hq hd]
  exact ⟨fun h => ⟨h.1,(scalarBalanced_zero hu lam v _).mp (h.2.2 0)⟩,
    fun h => ⟨h.1,fun _ => currentAligned_pure hu _ _ _ _,
      fun _ => (scalarBalanced_zero hu lam v _).mpr h.2⟩⟩

theorem cap_oneFlow_small (hu : normSq u = 1) (hq : q ≠ 0)
    (hv : lam = 0 ∨ v ^ 2 = 1) (hs : capSmall u m r 0 q (liftState u s₀))
    (hf : oneFlowFields m r q b s₀ s) :
    capCanonical u lam v m r 0 q (fun t => join u 0 (s t).1)
      (fun t => (s t).2.1) (fun t => (s t).2.2) := by
  have hd := (embedded_single_iff hu m r q (fun t => (s t).2.1) (fun t => (s t).2.2)
    (fun t => (s t).1)).mpr hf.2.1
  have hs' : capSmall u m r 0 q (liftState u (s 0)) := by rwa [hf.1]
  apply (cap_oneFlow_iff hu hq hf lam v).mpr
  exact ⟨fun t => (halfBranch_iff q _).mpr (closed_of_open
    (capSmall_open hs' (jrEM_uniform_bound hu hd t))),hv⟩

def frozenIVP (W : GaugeAction n) (u : SeedPair) (lam v m r q : ℝ) (z : State n)
    (U F : ℝ → NonAbelianLinks n 2) (PiH : ℝ → Sites n → Mat2) (Ψ : ℝ → DoubletField n) : Prop :=
  U 0 = embed u q z.2.1 ∧ F 0 = axisLinks u z.2.2 ∧ Ψ 0 = join u 0 z.1 ∧
  CanonicalFor W lam v m r 0 q U F (fun _ => constantHiggs u) PiH Ψ ∧ inStabilizer u U

def plusImage (u : SeedPair) (q : ℝ) (s : ℝ → State n) (U F : ℝ → NonAbelianLinks n 2)
    (PiH : ℝ → Sites n → Mat2) (Ψ : ℝ → DoubletField n) : Prop :=
  U = (fun t => embed u q (s t).2.1) ∧ F = (fun t => axisLinks u (s t).2.2) ∧
    PiH = 0 ∧ Ψ = fun t => join u 0 (s t).1

set_option maxHeartbeats 600000 in
theorem cap_frozen_exact (hu : normSq u = 1) (hq : q ≠ 0)
    (hv : lam = 0 ∨ v ^ 2 = 1) (hs : capSmall u m r 0 q (liftState u s₀))
    (hf : oneFlowFields m r q b s₀ s) (U F : ℝ → NonAbelianLinks n 2)
    (PiH : ℝ → Sites n → Mat2) (Ψ : ℝ → DoubletField n) :
    frozenIVP (capEnergy q) u lam v m r q s₀ U F PiH Ψ ↔ plusImage u q s U F PiH Ψ := by
  constructor
  · rintro ⟨hu₀,hf₀,hψ₀,h,hU⟩
    obtain ⟨hp,hf'⟩ := frozen_momenta hu hq h hU
    obtain ⟨P,⟨hP,hc,he,ha⟩,_⟩ := frozen_lift_path hu hq h hU hu₀.symm
    let y : ℝ → JRState n := fun t => (Ψ t,P t,axisField u (F t))
    have h₀ : y 0 = liftState u s₀ := by
      simp only [y,hψ₀,hP,hf₀,axisField_axisLinks hu,liftState]
    have hs' : capSmall u m r 0 q (y 0) := by rwa [h₀]
    have hd := ((cap_small_iff hu hq hc (Ψ := Ψ) (E := fun t => axisField u (F t)) hs').mp ha).1
    have hd' := (embedded_single_iff hu m r q (fun t => (s t).2.1) (fun t => (s t).2.2)
      (fun t => (s t).1)).mpr hf.2.1
    have hy : y = fun t => liftState u (s t) :=
      (embeddedJRMaxwell_global hu m r 0 q (liftState u s₀)).unique ⟨h₀,hd⟩
        ⟨congrArg (liftState u) hf.1,hd'⟩
    have hparts (t) : Ψ t = join u 0 (s t).1 ∧ P t = (s t).2.1 ∧
        axisField u (F t) = (s t).2.2 := by
      have he : Ψ t = join u 0 (s t).1 ∧ (P t,axisField u (F t)) = (s t).2 := by
        simpa only [y,liftState,Prod.mk.injEq] using congrFun hy t
      exact ⟨he.1,congrArg Prod.fst he.2,congrArg Prod.snd he.2⟩
    refine ⟨?_,?_,hp,funext fun t => (hparts t).1⟩
    · funext t
      rw [← he t,(hparts t).2.1]
    · funext t
      exact (congrFun hf' t).trans (congrArg (axisLinks u) (hparts t).2.2)
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨?_,?_,?_,cap_oneFlow_small hu hq hv hs hf,
      fun t a x => (embed_stabilizes hu q (s t).2.1 a x).2⟩ <;> simp only [hf.1]

theorem cap_global_exact (hu : normSq u = 1) (hq : q ≠ 0)
    (hv : lam = 0 ∨ v ^ 2 = 1) (hs : capSmall u m r 0 q (liftState u s₀))
    (hg : gaussDW q b s₀.1 s₀.2.2 = 0) :
    ∃! s : ℝ → State n, oneFlowFields m r q b s₀ s ∧
      (∀ U F PiH Ψ, frozenIVP (capEnergy q) u lam v m r q s₀ U F PiH Ψ ↔
        plusImage u q s U F PiH Ψ) ∧ ∀ t, plusConstraint u q b (s t) := by
  obtain ⟨s,⟨hf,_⟩,_⟩ := plus_global hu m r q b s₀ hg
  refine ⟨s,⟨hf,cap_frozen_exact hu hq hv hs hf,oneFlow_constraints hu hq hf⟩,?_⟩
  rintro y ⟨hy,_⟩
  exact (SeedCore.L4_DiracWilsonWellPosed.diracMaxwell_global_well_posed m r q
    s₀.1 s₀.2.1 s₀.2.2).unique ⟨hy.1,hy.2.1⟩ ⟨hf.1,hf.2.1⟩

theorem cap_nonflat_example (hu : normSq u = 1) (h : 1 < n 0) (lam m r : ℝ) :
    ∃ (q : ℝ) (s : ℝ → State n), 0 < q ∧
      oneFlowFields m r q layerBackground (chargeLayer,0,0) s ∧
      capCanonical u lam 1 m r 0 q (fun t => join u 0 (s t).1)
        (fun t => (s t).2.1) (fun t => (s t).2.2) ∧
      (∀ t, plusConstraint u q layerBackground (s t)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ flux (s t).2.1 2 0 0 ≠ 0) ∧
      ¬plusCanonical u lam 1 m r q s := by
  let z : State n := (chargeLayer,0,0)
  obtain ⟨q,hq,hs⟩ := cap_charge_exists hu m r 0 (liftState u z)
  have hv : lam = 0 ∨ (1 : ℝ) ^ 2 = 1 := Or.inr (one_pow _)
  obtain ⟨s,⟨hf,_,hg⟩,_⟩ := cap_global_exact hu hq.ne' hv hs
    (b := layerBackground) (layerBackground_start q)
  refine ⟨q,s,hq,hf,cap_oneFlow_small hu hq.ne' hv hs hf,hg,
    fun _ hε => layer_immediate hq.ne' h hf hε,?_⟩
  intro hw
  obtain ⟨t,ht⟩ := charged_layer_nonflat hq.ne' h hf
  exact ht (((oneFlow_canonical_iff hu hq.ne' hf lam 1).mp hw).1 t)

end SeedCore.V5.B1Restrict
