import SeedCore.V5.LiePotential.BchAMaximal
import SeedCore.V5.LiePotential.BchACompactAxis

/-!
# Wybór wspólnej konfiguracji w każdej orbicie zwartych łączy

Tu i w konstrukcji transportu nie nakładamy żadnej regularności.
Najpierw wybieramy jeden reprezentant orbity bez korzystania z wartości
potencjału rzeczywistego. Stąd ten sam wybór przed i po cechowaniu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace AbstractLift

open ContinuousLift (product globalSet ContainsGlobal)
variable {n : Fin 3 → ℕ} {S : Set (Gauge n)} {g : Gauge n}

structure SubgroupLaws (S : Set (Gauge n)) : Prop where
  identity : identityGauge n ∈ S
  multiply : ∀ g ∈ S, ∀ k ∈ S, product g k ∈ S
  inverse : ∀ g ∈ S, g.dagger ∈ S

variable [∀ i, NeZero (n i)]

theorem laws_of_contains (h : ContainsGlobal S) : SubgroupLaws S :=
  ⟨h.contains (show identityGauge n ∈ globalSet n from fun _ => rfl),h.multiply,h.inverse⟩

def move (g : Gauge n) (U : Links n) := nonAbelianGaugeTransform g.val U

theorem move_identity (U : Links n) : move (identityGauge n) U = U := by
  funext i x
  simp [move,nonAbelianGaugeTransform,identityGauge]

theorem move_product (g k : Gauge n) (U : Links n) :
    move (product g k) U = move g (move k U) :=
  transform_product g k _ (fun _ => rfl) U

theorem move_inverse (g : Gauge n) (U : Links n) :
    move g.dagger (move g U) = U := by
  rw [← move_product,ContinuousLift.inverse_product,move_identity]

theorem move_injective (g : Gauge n) : Function.Injective (move g) :=
  Function.LeftInverse.injective (move_inverse g)

def orbit (S : Set (Gauge n)) (U : Links n) : Set (Links n) :=
  {V | ∃ g ∈ S, move g U = V}

theorem orbit_nonempty (hs : SubgroupLaws S) (U : Links n) : (orbit S U).Nonempty :=
  ⟨U,identityGauge n,hs.identity,move_identity U⟩

theorem orbit_eq (hs : SubgroupLaws S) (hg : g ∈ S) (U : Links n) :
    orbit S (move g U) = orbit S U := by
  ext V
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨product k g,hs.multiply k hk g hg,(move_product _ _ _).trans h⟩
  · rintro ⟨k,hk,h⟩
    refine ⟨product k g.dagger,hs.multiply k hk _ (hs.inverse g hg),?_⟩
    rw [move_product,move_inverse,h]

omit [∀ i, NeZero (n i)] in
theorem same_choice {s t : Set (Links n)} (hs : s.Nonempty) (ht : t.Nonempty) (he : s = t) :
    hs.some = ht.some := by
  subst t
  rfl

def representative (hs : SubgroupLaws S) (U : Links n) : Links n :=
  (orbit_nonempty hs U).some

theorem representative_eq (hs : SubgroupLaws S) (hg : g ∈ S) (U : Links n) :
    representative hs (move g U) = representative hs U :=
  same_choice _ _ (orbit_eq hs hg U)

theorem representative_mem (hs : SubgroupLaws S) (U : Links n) :
    ∃ k ∈ S, move k U = representative hs U :=
  (orbit_nonempty hs U).some_mem

end AbstractLift

end SeedCore.V5.BchA
