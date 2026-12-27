import SeedCore.V5.Charge.ChargeCSignHiggs

/-!
# Ostateczny wniosek o pojedynczym tryplecie

Dopuszczamy dowolne mieszanie materii i Higgsa także na torusie
jednopunktowym. Ze stałości łączy SU(2) i pełnej niezmienniczości energii
wynika co najwyżej znak na składowej Higgsa. Ciągłość tej jednej
składowej względem czasu grupowego wystarcza do wykluczenia znaku.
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
open scoped Matrix.Norms.Frobenius

theorem continuous_sign {α : Type} [NormedAddCommGroup α] {B : ℝ → α} {A : α}
    (h0 : B 0 = A)
    (hc : Continuous B) (hs : ∀ t, B t = A ∨ B t = -A) (t : ℝ) : B t = A := by
  by_contra hn
  have he := (hs t).resolve_left hn
  let f (s : ℝ) := ‖B s - A‖
  have hf : Continuous f := (hc.sub continuous_const).norm
  have hz : f 0 = 0 := by rw [show f 0 = ‖B 0 - A‖ from rfl,h0,sub_self,norm_zero]
  have hp : 0 < f t := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hh : f t / 2 ∈ Set.Icc (f 0) (f t) := ⟨by linarith,by linarith⟩
  have hx : ∃ s, f s = f t / 2 := by
    rcases le_total 0 t with ht | ht
    · obtain ⟨s,_,heq⟩ := intermediate_value_Icc ht hf.continuousOn hh
      exact ⟨s,heq⟩
    · obtain ⟨s,_,heq⟩ := intermediate_value_Icc' ht hf.continuousOn hh
      exact ⟨s,heq⟩
  obtain ⟨s,hx⟩ := hx
  rcases hs s with ha | ha
  · have hh' : f s = 0 := by rw [show f s = ‖B s - A‖ from rfl,ha,sub_self,norm_zero]
    linarith
  · have hh' : f s = f t := by rw [show f s = ‖B s - A‖ from rfl,ha,← he]
    linarith

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ b, NeZero (n b)]
variable {R : JointAction n ι} {d : Model ι}

theorem JointGauge.link (h : JointGauge d R) (a : Fin 3) (z : Sites n) (t : ℝ)
    {G : Mat2} (hg : IsSU2Mat G) (X : Fibre ι) :
    fibreGap d a G (R z t X) (R (after a z) t X) = fibreGap d a G X X := by
  have he (U : Links n) (hu : ∀ b y, IsSU2Mat (U b y)) :
      jointEnergy d U 0 (fun y => R y t X) = jointEnergy d U 0 (fun _ => X) := by
    have hh := h.energy U hu 0 (fun _ => t) (fun _ => X)
    have hz : gaugeLinks (fun _ : Sites n => t) 0 = 0 := by
      funext b y
      simp [gaugeLinks]
    rwa [hz] at hh
  have hu (b : Fin 3) (y : Sites n) : IsSU2Mat (singleLink a z G b y) := by
    unfold singleLink replaceLink
    split_ifs <;> first | exact hg | exact identity_su2
  have hh := congrArg₂ (· - ·) (he _ hu) (he (fun _ _ => 1) (fun _ _ => identity_su2))
  rw [joint_single,joint_single] at hh
  exact add_left_cancel hh

theorem JointGauge.higgs_sign (h : JointGauge d R) (z : Sites n) (t : ℝ) (X : Fibre ι) :
    (R z t X).1 = X.1 ∨ (R z t X).1 = -X.1 := by
  by_cases hz : after 0 z = z
  · apply self_cost_sign
    intro G hg
    have he := joint_reflection d 0 G (R z t X) (R (after 0 z) t X)
    rw [h.link 0 z t hg,h.link 0 z t (negative_su2 hg),
      h.link 0 z t (negative_su2 identity_su2),joint_reflection,hz] at he
    have e := mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) he
    simpa [scalarGap,scalarCost,trPair] using e.symm
  · exact Or.inl (h.test.higgs hz z t X).1

theorem JointGauge.higgs (h : JointGauge d R) (z : Sites n) (W : Fibre ι)
    (hc : Continuous fun t => (R z t W).1) (t : ℝ) : (R z t W).1 = W.1 :=
  continuous_sign (congrArg Prod.fst (h.start z W)) hc (fun u => h.higgs_sign z u W) t

open Filter Topology

/-- Dla samej neutralności momentu wystarcza istnienie prędkości w zerze.
Ciągłość orbity w pozostałych punktach nie jest do tego potrzebna. -/
theorem sign_zero_rate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : ℝ → V} {A v : V} (h0 : B 0 = A) (hs : ∀ t, B t = A ∨ B t = -A)
    (hv : HasDerivAt B v 0) : v = 0 := by
  have he : B =ᶠ[𝓝 0] fun _ => A := by
    by_cases hn : A = -A
    · exact Eventually.of_forall fun t => (hs t).elim id (fun e => e.trans hn.symm)
    · have hh : ∀ᶠ t in 𝓝 0, B t ≠ -A :=
        hv.continuousAt.eventually (isOpen_compl_singleton.mem_nhds
          (show B 0 ∈ ({-A} : Set V)ᶜ from h0.symm ▸ hn))
      exact hh.mono fun t ht => (hs t).resolve_right ht
  exact hv.unique ((hasDerivAt_const (0 : ℝ) A).congr_of_eventuallyEq he)

theorem JointGauge.higgs_moment (h : JointGauge d R) (z : Sites n) (W : Fibre ι)
    (P : Color) {v : Color} (hv : HasDerivAt (fun t => (R z t W).1) v 0) :
    v = 0 ∧ trPair P.val v.val = 0 := by
  have hz := sign_zero_rate (B := fun t => (R z t W).1) (A := W.1)
    (congrArg Prod.fst (h.start z W)) (fun t => h.higgs_sign z t W) hv
  exact ⟨hz,by simp [hz,trPair]⟩

end SeedCore.V5.ChargeC
