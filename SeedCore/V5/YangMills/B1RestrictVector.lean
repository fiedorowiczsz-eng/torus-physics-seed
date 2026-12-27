import SeedCore.V5.YangMills.B1RestrictC11
import SeedCore.V5.YangMills.B1RestrictCoordinates
import SeedCore.V5.YangMills.B1RestrictMatterSmooth

/-!
# Lokalne oszacowanie regularności całego pola prędkości

Potencjał łączy nie musi być wielomianem. Rozdzielamy od niego gładkie
odwzorowanie wyznaczające pole prędkości ze stanu i różniczki potencjału.
To pole pomocnicze jest określone także dla macierzy spoza SU(2).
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

abbrev Gradient (n : Fin 3 → ℕ) := Config n →L[ℝ] ℝ
abbrev Point (n : Fin 3 → ℕ) := Config n × NonAbelianLinks n 2 × (Sites n → Mat2)

variable {n : Fin 3 → ℕ}

def turnVelocity (K U : NonAbelianLinks n 2) : NonAbelianLinks n 2 :=
  fun a x => Complex.I • (K a x * U a x)

def linkSpeed (q : ℝ) (U F : NonAbelianLinks n 2) : NonAbelianLinks n 2 :=
  fun a x => ((((-q : ℝ) : ℂ) * Complex.I) • (F a x * U a x))

def electricSpeed (q : ℝ) (U : NonAbelianLinks n 2) (d : Gradient n) :
    NonAbelianLinks n 2 :=
  fun a x => pack fun i => q * d (turnVelocity (edgeTest a x (basis i)) U,0,0)

def scalarSpeed (d : Gradient n) : Sites n → Mat2 :=
  fun x => pack fun i => -d (0,siteTest x (basis i),0)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U F : X → NonAbelianLinks n 2} {d : X → Gradient n}

theorem linkSpeed_smooth (q : ℝ) (hU : ContDiff ℝ 1 U) (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun z => linkSpeed q (U z) (F z)) := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun x => ?_
  exact (product (contDiff_pi.mp (contDiff_pi.mp hF a) x)
    (contDiff_pi.mp (contDiff_pi.mp hU a) x)).const_smul (((-q : ℝ) : ℂ) * Complex.I)

theorem turn_smooth (K : NonAbelianLinks n 2) (hU : ContDiff ℝ 1 U) :
    ContDiff ℝ 1 (fun z => turnVelocity K (U z)) := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun x => ?_
  exact (product (contDiff_const (c := K a x))
    (contDiff_pi.mp (contDiff_pi.mp hU a) x)).const_smul Complex.I

theorem electric_smooth (q : ℝ) (hU : ContDiff ℝ 1 U) (hd : ContDiff ℝ 1 d) :
    ContDiff ℝ 1 (fun z => electricSpeed q (U z) (d z)) := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun x => ?_
  have hh : ContDiff ℝ 1 (fun z i =>
      q * d z (turnVelocity (edgeTest a x (basis i)) (U z),0,0)) := by
    refine contDiff_pi.mpr fun i => ?_
    have ht := (turn_smooth (edgeTest a x (basis i)) hU).prodMk
      (contDiff_const (c := ((0 : Sites n → Mat2),(0 : DoubletField n))))
    exact (contDiff_const (c := q)).mul (hd.clm_apply ht)
  exact pack.contDiff.comp hh

theorem scalar_smooth (hd : ContDiff ℝ 1 d) :
    ContDiff ℝ 1 (fun z => scalarSpeed (d z)) := by
  refine contDiff_pi.mpr fun x => ?_
  have hh : ContDiff ℝ 1 (fun z i => -d z (0,siteTest x (basis i),0)) :=
    contDiff_pi.mpr fun i =>
      (hd.clm_apply (contDiff_const (c := ((0,siteTest x (basis i),0) : Config n)))).neg
  exact pack.contDiff.comp hh

variable [∀ a, NeZero (n a)] {W : GaugeAction n}

def potential (W : GaugeAction n) (lam v m r gY : ℝ) (z : Config n) : ℝ :=
  W z.1 + interaction lam v m r gY z

theorem potential_regular (hW : C11 W) (lam v m r gY : ℝ) :
    C11 (potential W lam v m r gY) :=
  (hW.comp contDiff_fst).add (C11.of_two (interaction_smooth 2 lam v m r gY))

def assemble (m r gY q : ℝ) (y : Point n × Gradient n) : Point n :=
  let z := y.1.1
  let p := y.1.2
  ((linkSpeed q z.1 p.1,p.2,(-Complex.I) • jrDiracH m r gY z.1 z.2.1 z.2.2),
    electricSpeed q z.1 y.2,scalarSpeed y.2)

theorem assemble_smooth (m r gY q : ℝ) : ContDiff ℝ 1 (assemble (n := n) m r gY q) := by
  have hc : ContDiff ℝ 1 (fun y : Point n × Gradient n => y.1.1) :=
    contDiff_fst.fst
  have hp : ContDiff ℝ 1 (fun y : Point n × Gradient n => y.1.2) :=
    contDiff_fst.snd
  have hd : ContDiff ℝ 1 (fun y : Point n × Gradient n => y.2) := contDiff_snd
  exact ContDiff.prodMk
    ((linkSpeed_smooth q hc.fst hp.fst).prodMk
      (hp.snd.prodMk ((jr m r gY hc.fst hc.snd.fst hc.snd.snd).const_smul (-Complex.I))))
    ((electric_smooth q hc.fst hd).prodMk (scalar_smooth hd))

def velocity (W : GaugeAction n) (lam v m r gY q : ℝ) (z : Point n) : Point n :=
  assemble m r gY q (z,fderiv ℝ (potential W lam v m r gY) z.1)

theorem velocity_lipschitz (hW : C11 W) (lam v m r gY q : ℝ) :
    LocallyLipschitz (velocity W lam v m r gY q) := by
  have hf : ContDiff ℝ 1 (fun z : Point n => z.1) := contDiff_fst
  have hd := (potential_regular hW lam v m r gY).2.comp hf.locallyLipschitz
  exact smooth_pair_lip (assemble_smooth m r gY q) LocallyLipschitz.id hd

end Regular

end SeedCore.V5.B1Restrict
