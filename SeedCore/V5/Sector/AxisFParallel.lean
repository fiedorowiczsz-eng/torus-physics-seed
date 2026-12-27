import SeedCore.V5.YangMills.B1RestrictCanonical

/-!
# Zamiana zerowego Higgsa na pole równoległe

Przy gY = 0 nałożenie na rozwiązanie równoległego, stacjonarnego
Higgsa nie zmienia siły na łączach. Pierwszą wariację sprawdzamy na
dowolnych krzywych nieabelowych. Nie wystarczyłoby porównanie wartości
energii ograniczonej do podsektora.
-/

set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open SeedCore.V5.B1Restrict

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

def background (w : Sites n → SeedPair) : Sites n → Mat2 :=
  fun x => blochHiggs (w x)

variable [∀ a, NeZero (n a)] {w : Sites n → SeedPair}

def Parallel (w : Sites n → SeedPair) (U : NonAbelianLinks n 2) : Prop :=
  ∀ a x, U a x * blochHiggs (w (after a x)) * (U a x)ᴴ = blochHiggs (w x)

theorem jr_no_higgs (m r : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Y : DoubletField n) : jrDiracH m r 0 U Φ Y = jrDiracH m r 0 U 0 Y := by
  funext x
  simp only [jrDiracH_hopping, onsite, Complex.ofReal_zero, zero_smul]

theorem jrEnergy_no_higgs (m r : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Y : DoubletField n) : jrEnergy m r 0 U Φ Y = jrEnergy m r 0 U 0 Y := by
  rw [jrEnergy, jr_no_higgs m r U Φ, jrEnergy]

theorem spatial_parallel_rate {γ : ℝ → NonAbelianLinks n 2}
    {Φ : ℝ → Sites n → Mat2} {V : NonAbelianLinks n 2} {D : Sites n → Mat2}
    (hU : Parallel w (γ 0)) (hΦ : Φ 0 = background w)
    (dU : ∀ a x, MRate (fun s => γ s a x) (V a x) 0)
    (dΦ : ∀ x, MRate (fun s => Φ s x) (D x) 0) :
    HasDerivAt (fun s => higgsSpatial (γ s) (Φ s)) 0 0 := by
  have he (a : Fin 3) (x : Sites n) :
      HasDerivAt (fun s => let R := γ s a x * Φ s (after a x) * (γ s a x)ᴴ - Φ s x
                           colourPair R R / 2) 0 0 := by
    have hr := (((dU a x).mul (dΦ (after a x))).mul (dU a x).adj).sub (dΦ x)
    have hz : γ 0 a x * Φ 0 (after a x) * (γ 0 a x)ᴴ - Φ 0 x = 0 := by
      rw [hΦ, background, background, hU a x, sub_self]
    exact ((hr.norm_square_zero hz).div_const 2).congr_deriv (zero_div 2)
  unfold higgsSpatial
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ => he a x).congr_deriv ?_
  simp

omit [∀ a, NeZero (n a)] in
theorem potential_parallel_rate (hw : ∀ x, normSq (w x) = 1) {lam v : ℝ}
    (hv : lam = 0 ∨ v ^ 2 = 1) (D : Sites n → Mat2) :
    HasDerivAt (fun s => higgsPotential lam v (changeHiggs (background w) D s)) 0 0 := by
  have he (x : Sites n) : HasDerivAt (fun s =>
      lam * (colourPair (changeHiggs (background w) D s x)
        (changeHiggs (background w) D s x) - v ^ 2) ^ 2) 0 0 := by
    refine ((((higgs_square_rate (w x) (D x)).sub_const (v ^ 2)).pow 2).const_mul lam).congr_deriv ?_
    have h1 : colourPair (blochHiggs (w x)) (blochHiggs (w x)) = 1 := axis_self (hw x)
    rcases hv with h | h
    · simp [h]
    · simp [h, h1]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun x _ => he x).congr_deriv (by simp)

variable {lam v m r q : ℝ} {W : GaugeAction n}

theorem source_parallel_rate (hw : ∀ x, normSq (w x) = 1) (hv : lam = 0 ∨ v ^ 2 = 1)
    (W : GaugeAction n) (m r : ℝ) {U : NonAbelianLinks n 2} (hU : Parallel w U)
    (F : NonAbelianLinks n 2) (Y : DoubletField n) (D : Sites n → Mat2) :
    HasDerivAt (fun s => fullEnergyWith W lam v m r 0 U F
      (changeHiggs (background w) D s) 0 Y) 0 0 := by
  have hs := spatial_parallel_rate (γ := fun _ => U) (Φ := changeHiggs (background w) D)
    (V := 0) (D := D) hU (by funext x; simp [changeHiggs])
    (fun _ _ => MRate.const _ _) (fun _ => MRate.line _ _)
  have he := ((hs.add (potential_parallel_rate hw hv D)).add
    (jr_higgs_rate m r 0 U (background w) D Y)).const_add (kinetic F 0 + W U)
  exact he.congr_deriv (by simp)

theorem force_parallel_rate {U F K : NonAbelianLinks n 2} {γ : ℝ → NonAbelianLinks n 2}
    {Y : DoubletField n} {d : ℝ} (hU : Parallel w U) (hγ : LeftPath U K γ)
    (hd : HasDerivAt (fun s => fullEnergyWith W lam v m r 0 (γ s) F 0 0 Y) d 0) :
    HasDerivAt (fun s => fullEnergyWith W lam v m r 0 (γ s) F (background w) 0 Y) d 0 := by
  have hs := spatial_parallel_rate (w := w) (γ := γ) (Φ := fun _ => background w)
    (V := fun a x => Complex.I • (K a x * U a x)) (D := 0)
    (by rwa [hγ.1]) rfl hγ.2.2 (fun _ => MRate.const _ _)
  have he (s : ℝ) : fullEnergyWith W lam v m r 0 (γ s) F (background w) 0 Y =
      fullEnergyWith W lam v m r 0 (γ s) F 0 0 Y + higgsSpatial (γ s) (background w) +
        (higgsPotential lam v (background w) - higgsPotential (n := n) lam v 0) := by
    have hz : higgsSpatial (γ s) 0 = 0 := by simp [higgsSpatial, colourPair]
    rw [fullEnergyWith, fullEnergyWith, higgsMatter, higgsMatter, hz,
      jrEnergy_no_higgs m r _ (background w)]
    ring
  simp only [he]
  exact ((hd.add hs).add_const _).congr_deriv (add_zero _)

theorem install_parallel (hw : ∀ x, normSq (w x) = 1) (hv : lam = 0 ∨ v ^ 2 = 1)
    {U F : ℝ → NonAbelianLinks n 2} {Y : ℝ → DoubletField n}
    (hU : ∀ t, Parallel w (U t))
    (h : CanonicalFor W lam v m r 0 q U F (fun _ => 0) (fun _ => 0) Y) :
    CanonicalFor W lam v m r 0 q U F (fun _ => background w) (fun _ => 0) Y := by
  refine ⟨h.group, h.electric, fun _ x => axis_alg (w x), h.momentum,
    h.linkVelocity, fun t _ => MRate.const _ t, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨v', hd, hs⟩ := h.spin t
    refine ⟨v', hd, ?_⟩
    have ha : AlgSites (background w) := fun x => axis_alg (w x)
    rw [full_spin_iff W lam v m r 0 (U t) (F t) (background w) 0 ha _ _,
      jr_no_higgs m r _ (background w)]
    exact (full_spin_iff _ _ _ _ _ _ _ _ _ _ (h.scalar t) _ _).mp hs
  · intro t K hK γ hγ
    obtain ⟨d, hd, he⟩ := h.force t K hK γ hγ
    exact ⟨d, force_parallel_rate (hU t) hγ hd, he⟩
  · intro t D _
    refine ⟨0, source_parallel_rate hw hv W m r (hU t) (F t) (Y t) D, ?_⟩
    rw [neg_zero]
    exact hasDerivAt_const _ _

end SeedCore.V5.AxisF
