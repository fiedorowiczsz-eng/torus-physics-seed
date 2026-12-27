import SeedCore.V5.YangMills.B1RestrictVector

/-!
# Jednoznaczność pełnych równań z regularną energią

Argument porównuje także ruchy poza stabilizatorem i z ruchomym Higgsem.
Nie narzuca więzu Gaussa, zachowania energii lub warunku na trajektorię.
Dowód jednoznaczności nie zakłada istnienia rozwiązania dla dowolnych danych.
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

namespace Regular

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {W : GaugeAction n}
variable {lam v m r gY q : ℝ}
variable {U F : ℝ → NonAbelianLinks n 2} {Φ PiH : ℝ → Sites n → Mat2}
variable {Ψ : ℝ → DoubletField n}

theorem left_derivative (hW : C11 W) (lam v m r gY : ℝ) {B K : NonAbelianLinks n 2}
    (Z : NonAbelianLinks n 2) (H P : Sites n → Mat2) (Y : DoubletField n)
    {γ : ℝ → NonAbelianLinks n 2} (hγ : LeftPath B K γ) :
    HasDerivAt (fun s => fullEnergyWith W lam v m r gY (γ s) Z H P Y)
      (fderiv ℝ (potential W lam v m r gY) (B,H,Y) (turnVelocity K B,0,0)) 0 := by
  have hd : HasDerivAt γ (turnVelocity K B) 0 :=
    hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => matrix_rate (hγ.2.2 a x)
  have he : HasDerivAt (fun s => (γ s,H,Y)) (turnVelocity K B,0,0) 0 :=
    hd.prodMk ((hasDerivAt_const _ H).prodMk (hasDerivAt_const _ Y))
  have hh := ((potential_regular hW lam v m r gY).derivative (B,H,Y)).comp_hasDerivAt_of_eq 0
    he (by simp only [hγ.1])
  simpa only [Function.comp_def, fullEnergyWith, add_assoc, potential, interaction] using
    hh.const_add (kinetic Z P)

theorem scalar_derivative (hW : C11 W) (lam v m r gY : ℝ) (B Z : NonAbelianLinks n 2)
    (H P D : Sites n → Mat2) (Y : DoubletField n) :
    HasDerivAt (fun s => fullEnergyWith W lam v m r gY B Z (changeHiggs H D s) P Y)
      (fderiv ℝ (potential W lam v m r gY) (B,H,Y) (0,D,0)) 0 := by
  have hd : HasDerivAt (changeHiggs H D) D 0 :=
    hasDerivAt_pi.mpr fun x => matrix_rate (MRate.line (H x) (D x))
  have he : HasDerivAt (fun s => (B,changeHiggs H D s,Y)) (0,D,0) 0 :=
    (hasDerivAt_const _ B).prodMk (hd.prodMk (hasDerivAt_const _ Y))
  have hz : changeHiggs H D 0 = H := by funext x; simp [changeHiggs]
  have hh := ((potential_regular hW lam v m r gY).derivative (B,H,Y)).comp_hasDerivAt_of_eq 0
    he (by simp only [hz])
  simpa only [Function.comp_def, fullEnergyWith, add_assoc, potential, interaction] using
    hh.const_add (kinetic Z P)

theorem electric_derivative (hW : C11 W) (h : CanonicalFor W lam v m r gY q U F Φ PiH Ψ)
    (t : ℝ) :
    HasDerivAt F (electricSpeed q (U t)
      (fderiv ℝ (potential W lam v m r gY) (U t,Φ t,Ψ t))) t := by
  refine hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
    pack_rate (fun s => h.electric s a x) fun i => ?_
  have hk := edgeTest_alg a x (basis_alg i)
  obtain ⟨γ,hγ⟩ := leftPath_exists (h.group t) hk
  obtain ⟨d,hd,hf⟩ := h.force t _ hk γ hγ
  rw [hd.unique (left_derivative hW lam v m r gY (F t) (Φ t) (PiH t) (Ψ t) hγ)] at hf
  simpa only [edge_coordinate] using hf

theorem scalar_momentum_derivative (hW : C11 W)
    (h : CanonicalFor W lam v m r gY q U F Φ PiH Ψ) (t : ℝ) :
    HasDerivAt PiH (scalarSpeed (fderiv ℝ (potential W lam v m r gY) (U t,Φ t,Ψ t))) t := by
  refine hasDerivAt_pi.mpr fun x => pack_rate (fun s => h.momentum s x) fun i => ?_
  obtain ⟨d,hd,hp⟩ := h.source t _ (siteTest_alg x (basis_alg i))
  rw [hd.unique (scalar_derivative hW lam v m r gY (U t) (F t) (Φ t) (PiH t)
    (siteTest x (basis i)) (Ψ t))] at hp
  simpa only [site_coordinate] using hp

def path (U F : ℝ → NonAbelianLinks n 2) (Φ PiH : ℝ → Sites n → Mat2)
    (Ψ : ℝ → DoubletField n) (t : ℝ) : Point n :=
  ((U t,Φ t,Ψ t),F t,PiH t)

theorem path_derivative (hW : C11 W) (h : CanonicalFor W lam v m r gY q U F Φ PiH Ψ)
    (t : ℝ) :
    HasDerivAt (path U F Φ PiH Ψ) (velocity W lam v m r gY q (path U F Φ PiH Ψ t)) t := by
  have hu : HasDerivAt U (linkSpeed q (U t) (F t)) t :=
    hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => matrix_rate (h.linkVelocity t a x)
  have hs : HasDerivAt Φ (PiH t) t := hasDerivAt_pi.mpr fun x => matrix_rate (h.higgsVelocity t x)
  obtain ⟨w,hw,hg⟩ := h.spin t
  rw [(full_spin_iff W lam v m r gY _ _ _ _ (h.scalar t) _ _).mp hg] at hw
  exact (hu.prodMk (hs.prodMk hw)).prodMk
    ((electric_derivative hW h t).prodMk (scalar_momentum_derivative hW h t))

theorem canonical_unique (hW : C11 W)
    {U' F' : ℝ → NonAbelianLinks n 2} {Φ' PiH' : ℝ → Sites n → Mat2}
    {Ψ' : ℝ → DoubletField n} (h : CanonicalFor W lam v m r gY q U F Φ PiH Ψ)
    (h' : CanonicalFor W lam v m r gY q U' F' Φ' PiH' Ψ') {t : ℝ}
    (hU : U t = U' t) (hF : F t = F' t) (hΦ : Φ t = Φ' t) (hPiH : PiH t = PiH' t)
    (hΨ : Ψ t = Ψ' t) :
    U = U' ∧ F = F' ∧ Φ = Φ' ∧ PiH = PiH' ∧ Ψ = Ψ' := by
  have he : path U F Φ PiH Ψ t = path U' F' Φ' PiH' Ψ' t := by
    rw [path,path,hU,hF,hΦ,hPiH,hΨ]
  have hh := unique (velocity_lipschitz hW lam v m r gY q)
    (path_derivative hW h) (path_derivative hW h') he
  have hc (s) := congrFun hh s
  exact ⟨funext fun s => congrArg (fun z : Point n => z.1.1) (hc s),
    funext fun s => congrArg (fun z : Point n => z.2.1) (hc s),
    funext fun s => congrArg (fun z : Point n => z.1.2.1) (hc s),
    funext fun s => congrArg (fun z : Point n => z.2.2) (hc s),
    funext fun s => congrArg (fun z : Point n => z.1.2.2) (hc s)⟩

end Regular

end SeedCore.V5.B1Restrict
