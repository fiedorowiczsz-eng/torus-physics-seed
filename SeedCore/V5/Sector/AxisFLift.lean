import SeedCore.V5.Sector.AxisFGlobal
import SeedCore.V5.YangMills.B1RestrictCapFlow

/-!
# Odtworzenie pełnego dubletu w osiowym ruchu Wilsona lub capEnergy

Podniesienie A wybieramy tylko w chwili zerowej. Jego jednoznaczność
wynika z ciągłości. Równanie Diraca i zachowanie obu norm z osobna
nie zależą od warunku małości. Warunek ten powraca dopiero w pytaniu
o dokładne równanie Maxwella.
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
open SeedCore.V5 SeedCore.V5.B1YM SeedCore.V5.B1Restrict
open SeedCore.V5.B1Bridge (unpack scalar_alg unpack_alg axisState axisPath axis_physical)
open SeedCore.V5.B1General (motion total)
open SeedCore.V5.B1Restrict.Regular (C11)
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

open SeedCore.L5_DiracMaxwellTwoSpecies (DiracMaxwellTwoSpecies)

variable {u : SeedPair} {hu : normSq u = 1} {c : Couplings} {q : ℝ} {W : Links n → ℝ}
variable {s : Phase n} {z : ℝ → Phase n} {B : LinkArray n}

def readE (u : SeedPair) (z : ℝ → Phase n) (t : ℝ) : LinkArray n :=
  axisField u (unpack (z t).2.1)

def readP (hu : normSq u = 1) (z : ℝ → Phase n) (t : ℝ) : DiracField n :=
  ((fieldEquiv hu).symm (z t).1.2.2).1

def readD (hu : normSq u = 1) (z : ℝ → Phase n) (t : ℝ) : DiracField n :=
  ((fieldEquiv hu).symm (z t).1.2.2).2

def readA (u : SeedPair) (B : LinkArray n) (z : ℝ → Phase n) :=
  liftedPotential B (readE u z)

theorem readA_start (u : SeedPair) (B : LinkArray n) (z : ℝ → Phase n) :
    readA u B z 0 = B := liftedPotential_start _ _

theorem read_spin (hu : normSq u = 1) (z : ℝ → Phase n) (t : ℝ) :
    join u (readP hu z t) (readD hu z t) = (z t).1.2.2 :=
  (fieldEquiv hu).apply_symm_apply _

variable [∀ a, NeZero (n a)]

theorem FullSector.separated (h : FullSector hu c W q s z) (t : ℝ) :
    Separated (readP hu z t) (readD hu z t) := by
  apply (reflectSpin_join_iff hu _ _).mp
  rw [read_spin]
  exact (h.sector t).fixed.data.spin

theorem FullSector.canonical (h : FullSector hu c W q s z) :
    CanonicalFor W c.lam c.v c.m c.r c.gY q
      (fun t => (z t).1.1) (fun t => axisLinks u (readE u z t))
      (fun _ => constantHiggs u) (fun _ => 0) (fun t => (z t).1.2.2) := by
  have he : (fun t => axisLinks u (readE u z t)) = fun t => unpack (z t).2.1 :=
    funext fun t => (h.sector t).electric.symm
  have hf : (fun _ : ℝ => constantHiggs (n := n) u) =
      fun t => asMatrices (z t).1.2.1 := by
    funext t
    rw [(h.sector t).higgs]
    rfl
  have hp : (fun _ : ℝ => (0 : Sites n → Mat2)) = fun t => asMatrices (z t).2.2 := by
    funext t
    rw [(h.sector t).momentum]
    rfl
  rw [he, hf, hp]
  exact h.solves

theorem FullSector.continuous_E (h : FullSector hu c W q s z) :
    Continuous (readE u z) := canonical_E_continuous hu h.canonical

theorem FullSector.continuous_A (h : FullSector hu c W q s z) (B : LinkArray n) :
    Continuous (readA u B z) := liftedPotential_continuous _ h.continuous_E

theorem FullSector.links (h : FullSector hu c W q s z) (hB : embed u q B = s.1.1)
    (t : ℝ) : embed u q (readA u B z t) = (z t).1.1 :=
  embed_follows_motion hu (U := fun t => (z t).1.1) (E := readE u z)
    (A := readA u B z) h.canonical.linkVelocity (by rw [readA_start, h.start, hB])
    (liftedPotential_rate B h.continuous_E) t

theorem FullSector.unique_lift (h : FullSector hu c W q s z) (hq : q ≠ 0)
    (hB : embed u q B = s.1.1) {A : ℝ → LinkArray n}
    (hi : A 0 = B) (ha : Continuous A) (he : ∀ t, embed u q (A t) = (z t).1.1) :
    A = readA u B z :=
  continuous_lift_unique hu hq ha (h.continuous_A B) (hi.trans (readA_start u B z).symm)
    (fun t => (he t).trans (h.links hB t).symm)

theorem FullSector.on_axis (h : FullSector hu c W q s z) (hB : embed u q B = s.1.1) :
    onAxis W u c.lam c.v c.m c.r c.gY q (fun t => (z t).1.2.2) (readA u B z) (readE u z) := by
  unfold onAxis
  rw [funext (h.links hB)]
  exact h.canonical

theorem FullSector.reconstruct (h : FullSector hu c W q s z) (hB : embed u q B = s.1.1) :
    z = axisPath u q (fun t => join u (readP hu z t) (readD hu z t))
      (readA u B z) (readE u z) := by
  funext t
  refine Prod.ext (Prod.ext (h.links hB t).symm (Prod.ext (h.sector t).higgs
    (read_spin hu z t).symm)) (Prod.ext ?_ (h.sector t).momentum)
  funext a x
  exact Subtype.ext (congrFun (congrFun (h.sector t).electric a) x)

theorem FullSector.jr (h : FullSector hu c W q s z) (hB : embed u q B = s.1.1) :
    jrEvolution c.m c.r c.gY (fun t => embed u q (readA u B z t))
      (fun _ _ => blochHiggs u) (fun t => join u (readP hu z t) (readD hu z t)) := by
  simp only [read_spin]
  exact canonical_spin (h.on_axis hB)

theorem FullSector.norms (h : FullSector hu c W q s z) (hq : q ≠ 0) (t t' : ℝ) :
    (∑ x, diracDensity (readP hu z t x)) = (∑ x, diracDensity (readP hu z t' x)) ∧
    (∑ x, diracDensity (readD hu z t x)) = (∑ x, diracDensity (readD hu z t' x)) := by
  obtain ⟨A, hA⟩ := (h.sector 0).fixed.embed (h.solves.group 0) hq
  rw [h.start] at hA
  exact jrBranch_norms hu (h.jr hA) t t'

theorem FullSector.zero_iff (h : FullSector hu c W q s z) (hq : q ≠ 0) (t t' : ℝ) :
    (readP hu z t = 0 ↔ readP hu z t' = 0) ∧
    (readD hu z t = 0 ↔ readD hu z t' = 0) := by
  obtain ⟨A, hA⟩ := (h.sector 0).fixed.embed (h.solves.group 0) hq
  rw [h.start] at hA
  exact jrBranch_zero_iff hu (h.jr hA) t t'

def MaxwellPair (hu : normSq u = 1) (c : Couplings) (q : ℝ) (B : LinkArray n)
    (z : ℝ → Phase n) : Prop :=
  DiracMaxwellTwoSpecies c.m c.r q (readD hu z) (readP hu z) (readA u B z) (readE u z)

theorem maxwell_iff (hu : normSq u = 1) (hy : c.gY = 0) :
    MaxwellPair hu c q B z ↔ embeddedJRMaxwell u c.m c.r c.gY q
      (fun t => (z t).1.2.2) (readA u B z) (readE u z) := by
  rw [hy, embeddedJRMaxwell_iff_all_fields hu]
  rfl

theorem FullSector.wilson_maxwell_iff (h : FullSector hu c (wilsonEnergy q) q s z)
    (hq : q ≠ 0) (hy : c.gY = 0) (hB : embed u q B = s.1.1) :
    MaxwellPair hu c q B z ↔ ∀ t, flux (readA u B z t) = 0 :=
  (maxwell_iff hu hy).trans (reduce_iff hu hq (h.continuous_A B) (h.on_axis hB))

theorem FullSector.cap_maxwell_iff (h : FullSector hu c (capEnergy q) q s z)
    (hq : q ≠ 0) (hy : c.gY = 0) (hB : embed u q B = s.1.1) :
    MaxwellPair hu c q B z ↔ ∀ t, halfBranch q (readA u B z t) :=
  (maxwell_iff hu hy).trans (cap_reduce_iff hu hq (h.continuous_A B) (h.on_axis hB))

theorem FullSector.cap_small (h : FullSector hu c (capEnergy q) q s z)
    (hq : q ≠ 0) (hy : c.gY = 0) (hB : embed u q B = s.1.1)
    (hs : capSmall u c.m c.r c.gY q (s.1.2.2, B, axisField u (unpack s.2.1))) :
    MaxwellPair hu c q B z := by
  have hsmall : capSmall u c.m c.r c.gY q ((z 0).1.2.2, readA u B z 0, readE u z 0) := by
    rw [readA_start, readE, h.start]
    exact hs
  apply (h.cap_maxwell_iff hq hy hB).mpr
  intro t
  exact (halfBranch_iff q _).mpr (closed_of_open
    (capSmall_branch hu hq (h.continuous_A B) (h.on_axis hB) hsmall t))

end SeedCore.V5.AxisF
