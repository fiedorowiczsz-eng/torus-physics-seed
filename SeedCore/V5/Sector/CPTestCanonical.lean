import SeedCore.V5.YangMills.B1ModifiedFlow

/-!
# Przenoszenie równań całego nieabelowego układu 36A

Zachowanie energii potencjalnej wystarczy na fizycznych łączach. Do różniczkowania
wykorzystujemy krzywe w SU(2), również gdy dwa przedłużenia energii różnią się
poza grupą. Pęd może zależeć od łącza, co jest konieczne przy zmianie orientacji.
Wersja z W obejmuje poprawkę do Wilsona w klasie C¹ z lokalnie lipschitzowską
pochodną. Nie zakładamy niezmienniczości trajektorii ani warunków na prąd.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open SeedCore.V5.B1Change (delta delta_pair vel Solves vector energy)
open SeedCore.V5.B1Restrict.Regular (C11)
open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : Fin 3 → ℕ}

def GroupFields (w : Fields n) : Prop := ∀ a x, IsSU2Mat (w.1 a x)

/-- Zmiana zmiennych z transportem lewostronnego pędu elektrycznego.
Warunek pochodnej pędu sprawdzamy tylko przy kinematyce U' = −i E U. -/
structure Pull (n : Fin 3 → ℕ) where
  fields : Fields n → Fields n
  moment : (w : Fields n) → GroupFields w → Mom n → Mom n
  group : ∀ {w}, GroupFields w → GroupFields (fields w)
  onto : ∀ w hw, Function.Surjective (moment w hw)
  iso : ∀ w hw p q, metric (moment w hw p) (moment w hw q) = metric p q
  config : ∀ w hw p, tangent (fields w) (moment w hw p) = fields (tangent w p)
  deriv : ∀ {w : ℝ → Fields n} {v t}, HasDerivAt w v t →
    HasDerivAt (fun s => fields (w s)) (fields v) t
  rate : ∀ {w : ℝ → Fields n} {p : ℝ → Mom n} {v t} (hw : ∀ s, GroupFields (w s)),
    (∀ a x, HasDerivAt (fun s => (w s).1 a x) (linkSpeed ((w t).1 a x) ((p t).1 a x)) t) →
    HasDerivAt p v t →
    HasDerivAt (fun s => moment (w s) (hw s) (p s)) (moment (w t) (hw t) v) t

namespace Pull

def act (T : Pull n) (s : Phase n) (hs : Physical s) : Phase n :=
  (T.fields s.1, T.moment s.1 hs s.2)

theorem physical (T : Pull n) {s : Phase n} (hs : Physical s) : Physical (T.act s hs) :=
  T.group hs

variable [∀ a, NeZero (n a)] {c : Couplings} {W : Links n → ℝ} {T : Pull n}

/-- Dwie tożsamości statyczne w przestrzeni pól. -/
structure Preserves (T : Pull n) (c : Couplings) (W : Links n → ℝ) : Prop where
  cost : ∀ w, GroupFields w →
    potential c (T.fields w) + W (T.fields w).1 = potential c w + W w.1
  speed : ∀ w hw p, fieldsSpeed c (T.fields w) (T.moment w hw p) = T.fields (fieldsSpeed c w p)

theorem Preserves.energy_eq (h : T.Preserves c W) (s : Phase n) (hs : Physical s) :
    energy c W (T.act s hs) = energy c W s := by
  simp only [act, energy, hamiltonian, kinetic, T.iso s.1 hs s.2 s.2, add_assoc, h.cost s.1 hs]

theorem potential_rate (c : Couplings) (hW : C11 W) {w : ℝ → Fields n} {p : Mom n}
    {t : ℝ} (hd : HasDerivAt w (tangent (w t) p) t) :
    HasDerivAt (fun s => potential c (w s) + W (w s).1)
      (-metric (force c (w t) + delta W (w t)) p) t := by
  have ha := (potential_deriv c (w t)).comp_hasDerivAt t hd
  have hb := (hW.derivative (w t).1).comp_hasDerivAt t ((derivative_prod_iff _ _ _).mp hd).1
  refine (ha.add hb).congr_deriv ?_
  rw [map_add, _root_.add_apply, force_pair, delta_pair, neg_add, neg_neg, neg_neg]
  rfl

omit [∀ a, NeZero (n a)] in
theorem config_curve (w : Fields n) (hw : GroupFields w) (p : Mom n) :
    ∃ z : ℝ → Fields n, z 0 = w ∧ (∀ t, GroupFields (z t)) ∧ HasDerivAt z (tangent w p) 0 := by
  obtain ⟨z,h₀,hg,hd⟩ := velocity_curve (s := (w,0)) hw (p,0,0)
  refine ⟨fun t => (z t).1,congrArg Prod.fst h₀,hg,?_⟩
  have ht := ((derivative_prod_iff _ _ _).mp hd).1
  simpa only [velocity, show spinDir (0 : DoubletField n) = 0 from rfl, add_zero] using ht

theorem Preserves.force_eq (h : T.Preserves c W) (hW : C11 W) (w : Fields n)
    (hw : GroupFields w) :
    force c (T.fields w) + delta W (T.fields w) = T.moment w hw (force c w + delta W w) := by
  apply metric_ext
  intro v
  obtain ⟨p,rfl⟩ := T.onto w hw v
  rw [T.iso]
  obtain ⟨z,h₀,hg,hd⟩ := config_curve w hw p
  subst w
  have ht := T.deriv hd
  rw [← T.config _ hw p] at ht
  have he : (fun s => potential c (T.fields (z s)) + W (T.fields (z s)).1) =
      fun s => potential c (z s) + W (z s).1 := funext fun s => h.cost _ (hg s)
  have hl := potential_rate c hW ht
  rw [he] at hl
  exact neg_injective (hl.unique (potential_rate c hW hd))

theorem Preserves.transform (h : T.Preserves c W) (hW : C11 W) {z : ℝ → Phase n}
    (hz : Solves c W z) (hg : ∀ t, Physical (z t)) :
    Solves c W (fun t => T.act (z t) (hg t)) := by
  intro t
  have hd := (derivative_prod_iff _ _ _).mp (hz t)
  have hu := (derivative_prod_iff _ _ _).mp hd.1
  apply (derivative_prod_iff _ _ _).mpr
  simp only [vector, act, h.speed (z t).1 (hg t) (z t).2, h.force_eq hW _ (hg t)]
  exact ⟨T.deriv hd.1,T.rate (w := fun s => (z s).1) (p := fun s => (z s).2)
    hg (fun a x => hasDerivAt_pi.mp (hasDerivAt_pi.mp hu.1 a) x) hd.2⟩

theorem Preserves.fixed (h : T.Preserves c W) (hW : C11 W) {z : ℝ → Phase n}
    (hz : Solves c W z) (hg : Physical (z 0)) (h₀ : T.act (z 0) hg = z 0) :
    ∀ t, T.act (z t) (hz.physical hg t) = z t := by
  have hu := SeedCore.V5.B1Change.global_Cauchy c hW (z 0) hg
  have he : (fun t => T.act (z t) (hz.physical hg t)) = z :=
    hu.unique ⟨h₀,h.transform hW hz (hz.physical hg)⟩ ⟨rfl,hz⟩
  exact congrFun he

end Pull
end SeedCore.V5.CPTest
