import SeedCore.Spine
import SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge
import SeedCore.Bridges.Book_LekcjaModulo_CircleBridge
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Data.ZMod.QuotientRing

/-!
Shared coordinates for legacy groups. Pair-valued fields and functions on Fin 2
are related by the existing Hilbert bridge. Reusing an address type does not
by itself prove any dynamical statement. Historical substitutions are separately
certified in VerifiedArchive and SeedLibrary.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.Bridges.Condense_CanonicalCharts_Bridge
open SeedCore L0_Seed
open SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge

def innerPair (u v : SeedPair) : ℂ := star u.1 * v.1 + star u.2 * v.2
def sphere (u : SeedPair) : Prop := normSq u = 1

def coordinates (u : SeedPair) : ℝ × ℝ × ℝ :=
  (blochX u, 2 * (star u.1 * u.2).im, ‖u.1‖ ^ 2 - ‖u.2‖ ^ 2)

def fourVector (u : SeedPair) := (normSq u, coordinates u)
def chord (u v : SeedPair) := normSq (u-v)
def dark (u v : SeedPair) := chord u v / 4
def bright (u v : SeedPair) := normSq (u+v) / 4

theorem inner_intensity (u : SeedPair) : innerPair u u = ↑(normSq u) := by
  simp only [innerPair,normSq,Complex.star_def,Complex.ofReal_add]
  rw [mul_comm _ u.1,mul_comm _ u.2,Complex.mul_conj,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]

theorem coordinates_clock (u : SeedPair) :
    (coordinates u).2 = ((blochC u).im,(blochC u).re) := by
  apply Prod.ext <;> simp only [coordinates,blochC,Complex.star_def,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply] <;> ring

theorem flux_balance (u v : SeedPair) :
    dark u v + bright u v = (normSq u + normSq v) / 2 := by
  simp only [dark,bright,chord,normSq,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im]
  ring

def state (a : ℝ) (j : ℕ) := (Q a)^[j] (1,0)
def dial (a : ℝ) (j : ℕ) := blochC (state a j)
theorem dial_read (a : ℝ) (j : ℕ) : dial a j = (L1_Clock12_60.phaseStep a)^j :=
  dial_formula a j

abbrev Circle := AddCircle (1:ℝ)
def winding (n : ℕ) (u : Circle) : Circle := n • u

theorem angle_winding (n : ℕ) (x : ℝ) :
    winding n (x : Circle) = (((n:ℝ)*x : ℝ) : Circle) := by
  rw [winding,← AddCircle.coe_nsmul,nsmul_eq_mul]

theorem dial_winding (n : ℕ) (x : ℝ) :
    dial (Real.pi*x) n = rot (2 * Real.pi * ((n:ℝ)*x)) := by
  rw [dial_read,phaseStep_pow];congr 1;ring

abbrev Factors (n : ℕ) := ↥n.primeFactors
def side {n : ℕ} (p : Factors n) := p.val ^ n.factorization p.val
def splitClock {n : ℕ} (hn : n ≠ 0) : ZMod n ≃+* ((p : Factors n) → ZMod (side p)) :=
  ZMod.equivPi n hn
def beam {n : ℕ} (hn : n ≠ 0) (p : Factors n) : ZMod n :=
  (splitClock hn).symm fun i => if i = p then 1 else 0

theorem select_beam {n : ℕ} (hn : n ≠ 0) (p i : Factors n) :
    splitClock hn (beam hn p) i = if i = p then 1 else 0 := by
  rw [beam,RingEquiv.apply_symm_apply]

theorem beam_idempotent {n : ℕ} (hn : n ≠ 0) (p : Factors n) :
    beam hn p * beam hn p = beam hn p := by
  apply (splitClock hn).injective
  rw [map_mul]
  funext i
  rw [Pi.mul_apply,select_beam]
  split <;> simp

end SeedCore.Bridges.Condense_CanonicalCharts_Bridge
