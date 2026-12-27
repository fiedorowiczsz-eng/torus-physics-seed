import SeedCore.V5.Charge.ChargeCSignTwist

/-!
# Ostrość wyniku o znaku na kracie jednopunktowej

Wspólne działanie na konfiguracjach przechodzi pełny test energii
na kracie jednopunktowej, dla obu trybów i dowolnych stałych modelu.
Po dodaniu innego węzła pojawia się koszt przestrzenny względnego
znaku, a po zażądaniu ciągłości odpada sama możliwość zmiany znaku.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d : Model Unit}

theorem bosonic_neg (c : Couplings) (U : Links n) (Φ : Scalar n) :
    bosonic c (U,-Φ,0) = bosonic c (U,Φ,0) := by
  have he : spatial U (-Φ) = spatial U Φ := by
    rw [← neg_one_smul ℝ Φ,spatial_scale]
    norm_num
  simp [bosonic,he,quartic,trPair]

theorem left_matter (d : Model Unit) (U : Links n) (Φ V : Scalar n)
    (A : LinkArray n) (Ψ : Unit → DoubletField n) (h : ∀ x, LeftOnly (Ψ () x)) :
    matterTerm d ((U,Φ),A,Ψ) () = matterTerm d ((U,V),A,Ψ) () := by
  rw [matter_formula,matter_formula]
  have hy (x : Sites n) (Y : Color) := (h x).yukawa d.mode (d.y ()) Y
  simp only [hy,jrEnergy,jrDiracH_hopping,onsite,Complex.ofReal_zero,zero_smul]

theorem signChange_energy [Subsingleton (Sites n)] (d : Model Unit) (U : Links n)
    (A : LinkArray n) (W : Sites n → Fibre Unit) :
    jointEnergy d U A (fun x => signChange (W x)) = jointEnergy d U A W := by
  have he : W = fun _ => W 0 := funext fun x => congrArg W (Subsingleton.elim x 0)
  rw [he]
  by_cases hs : SignedLayer ((W 0).2 ())
  · let Φ : Scalar n := fun _ => (W 0).1
    let Ψ : Unit → DoubletField n := fun i _ => (W 0).2 i
    have hm := left_matter d U (-Φ) Φ A Ψ (fun _ => hs.2)
    have hb := bosonic_neg d.c U Φ
    change bosonic d.c (U,(fun _ => -(W 0).1),0) = _ at hb
    change matterTerm d ((U,(fun _ => -(W 0).1)),A,Ψ) () = _ at hm
    simp only [jointEnergy,vEnergy,bare,signChange,ite_eq_left hs,
      Fintype.sum_unique]
    exact congrArg₂ (· + ·) hb (congrArg (d.weight * ·) hm)
  · simp [signChange,hs]

theorem signTwist_gauge [Subsingleton (Sites n)] (d : Model Unit) :
    JointGauge d (signTwist (n := n) d) := by
  refine ⟨signTwist_start d,fun U _ A χ W => ?_⟩
  unfold signTwist
  rw [signChange_energy,joint_phase_energy,signChange_energy]

theorem exists_nonzero_higgs : ∃ A : Color, A ≠ 0 := by
  let L : Color := ⟨blochHiggs pole,blochHiggs_hermitian pole,blochHiggs_traceless pole⟩
  have he : L.val * L.val = 1 := by simp [L,blochHiggs_sq,pole_unit]
  refine ⟨L,fun hn => ?_⟩
  rw [hn] at he
  simp at he

theorem higgs_not_negative {A : Color} (ha : A ≠ 0) : A ≠ -A := by
  intro hn
  have he : (2 : ℝ) • A = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hn
  exact ha ((smul_eq_zero.mp he).resolve_left two_ne_zero)

theorem signTwist_test_iff (hq : d.Q () ≠ 0) :
    JointGaugeTest d (signTwist (n := n) d) ↔ Subsingleton (Sites n) := by
  refine ⟨fun h => ⟨fun x y => ?_⟩,fun _ => (signTwist_gauge d).test⟩
  by_contra hn
  obtain ⟨A,ha⟩ := exists_nonzero_higgs
  have he := (h.higgs hn x (Real.pi / 2 / d.Q ()) (A,fun _ => balancedWeyl 1 0)).1
  exact higgs_not_negative ha (he.symm.trans (signTwist_flip hq x A))

theorem signTwist_discontinuous [Subsingleton (Sites n)] (hq : d.Q () ≠ 0)
    (z : Sites n) {A : Color} (ha : A ≠ 0) :
    ¬ Continuous fun t => (signTwist d z t (A,fun _ => balancedWeyl 1 0)).1 := by
  intro hc
  have he := (signTwist_gauge d).higgs z (A,fun _ => balancedWeyl 1 0) hc (Real.pi / 2 / d.Q ())
  exact higgs_not_negative ha (he.symm.trans (signTwist_flip hq z A))

/-- Dla działania grupy wystarcza ciągłość składowej Higgsa w parametrze
zerowym na wszystkich stanach. Nie trzeba zakładać ciągłości materii. -/
theorem JointGauge.higgs_at_zero {ι : Type} [Fintype ι] {c : Model ι}
    {R : JointAction n ι} (h : JointGauge c R)
    (ha : ∀ z s t W, R z (s+t) W = R z s (R z t W))
    (z : Sites n) (hc : ∀ W, ContinuousAt (fun t => (R z t W).1) 0)
    (W : Fibre ι) (t : ℝ) : (R z t W).1 = W.1 := by
  apply h.higgs z W _ t
  rw [continuous_iff_continuousAt]
  intro s
  have he : ContinuousAt (fun u => (R z u (R z s W)).1) (s-s) := by
    rw [sub_self]
    exact hc _
  have hx : ContinuousAt (fun u : ℝ => u-s) s := continuousAt_id.sub continuousAt_const
  have hh := he.comp (f := fun u => u-s) hx
  simpa only [Function.comp_def,← ha,sub_add_cancel] using hh

theorem signTwist_no_velocity [Subsingleton (Sites n)] (hq : d.Q () ≠ 0) (z : Sites n) :
    ∃ W, ¬ DifferentiableAt ℝ (fun t => (signTwist d z t W).1) 0 := by
  by_contra! h
  obtain ⟨A,ha⟩ := exists_nonzero_higgs
  have he := (signTwist_gauge d).higgs_at_zero (signTwist_add d) z
    (fun W => (h W).continuousAt) (A,fun _ => balancedWeyl 1 0) (Real.pi / 2 / d.Q ())
  exact higgs_not_negative ha (he.symm.trans (signTwist_flip hq z A))

/-- Istnienie działania komutującego z SU(2), zmieniającego znak Higgsa
przy zachowaniu pełnej energii konfiguracyjnej. Nalegamy na niezerowy
Higgs i rzeczywistą zmianę, lecz nie zakładamy ciągłości. -/
theorem joint_flip_iff (hq : d.Q () ≠ 0) :
    (∃ R : JointAction n Unit, JointGauge d R ∧ JointCommutes R ∧
      (∀ z s t W, R z (s+t) W = R z s (R z t W)) ∧
      ∃ z t W, W.1 ≠ 0 ∧ (R z t W).1 = -W.1) ↔ Subsingleton (Sites n) := by
  constructor
  · rintro ⟨R,h,_,_,z,t,W,hw,he⟩
    refine ⟨fun x y => ?_⟩
    by_contra hn
    exact higgs_not_negative hw ((h.test.higgs hn z t W).1.symm.trans he)
  · intro h
    obtain ⟨A,ha⟩ := exists_nonzero_higgs
    exact ⟨signTwist d,signTwist_gauge d,signTwist_commutes d,signTwist_add d,
      0,_,(A,fun _ => balancedWeyl 1 0),ha,signTwist_flip hq 0 A⟩

end SeedCore.V5.ChargeC
