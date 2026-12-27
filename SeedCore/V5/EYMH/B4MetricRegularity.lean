import SeedCore.V5.EYMH.B4MetricCoordinates
import SeedCore.V5.EYMH.B4MetricFrame

/-!
Regularity of physical fields and coordinate tensors is equivalent on the
polar patch.  This prevents the fallback value of deriv outside its domain
from supplying spurious classical solutions.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter
open scoped Topology

abbrev Field := Point → Vec

def VecDiff (V : Field) (x : Point) : Prop :=
  Diff (fun y => (V y).r) x ∧ Diff (fun y => (V y).th) x ∧ Diff (fun y => (V y).ph) x

def lineField (V : Field) : Field := fun x => line (x 1) (sine x) (V x)
def fluxField (V : Field) : Field := fun x => flux (x 1) (sine x) (V x)
def fieldTensor (E M : Field) : Tensor := fun x => encode (x 1) (sine x) (E x) (M x)
def dualTensor (D H : Field) : Tensor := fun x => encodeDual (x 1) (sine x) (D x) (H x)
def readE (F : Tensor) : Field := fun x => electric (x 1) (sine x) (F x)
def readB (F : Tensor) : Field := fun x => magnetic (x 1) (sine x) (F x)

theorem read_back {x : Point} (hx : Polar x) {F : Tensor}
    (hf : ∀ᶠ y in 𝓝 x, Skew (F y)) : fieldTensor (readE F) (readB F) =ᶠ[𝓝 x] F := by
  filter_upwards [hx.near, hf] with y hy hfy using encode_decode hy.1 hy.2 hfy

theorem read_forward {x : Point} (hx : Polar x) (E M : Field) :
    readE (fieldTensor E M) =ᶠ[𝓝 x] E ∧ readB (fieldTensor E M) =ᶠ[𝓝 x] M := by
  constructor
  · filter_upwards [hx.near] with y hy using (decode_encode hy.1 hy.2 (E y) (M y)).1
  · filter_upwards [hx.near] with y hy using (decode_encode hy.1 hy.2 (E y) (M y)).2

theorem line_diff_iff {x : Point} (hx : Polar x) (V : Field) :
    VecDiff (lineField V) x ↔ VecDiff V x := by
  have hq := diff_coord 1 x
  exact and_congr Iff.rfl (and_congr (diff_mul_iff hq hx.1.ne')
    (diff_mul_iff (hq.mul (diff_sine x)) (mul_pos hx.1 hx.2).ne'))

theorem flux_diff_iff {x : Point} (hx : Polar x) (V : Field) :
    VecDiff (fluxField V) x ↔ VecDiff V x := by
  have hq := diff_coord 1 x
  have hs := diff_sine x
  exact and_congr (diff_mul_iff ((hq.pow 2).mul hs) (mul_pos (pow_pos hx.1 2) hx.2).ne')
    (and_congr (diff_mul_iff (hq.mul hs) (mul_pos hx.1 hx.2).ne') (diff_mul_iff hq hx.1.ne'))

set_option maxHeartbeats 450000 in
theorem faraday_diff_iff (e b : Field) (x : Point) :
    TensorDiff (fun y => faraday (e y) (b y)) x ↔ VecDiff e x ∧ VecDiff b x := by
  constructor
  · exact fun h => ⟨⟨h 1 0, h 2 0, h 3 0⟩, ⟨h 2 3, h 3 1, h 1 2⟩⟩
  · rintro ⟨⟨er, et, ep⟩, ⟨br, bt, bp⟩⟩ i j
    fin_cases i <;> fin_cases j <;>
      first | exact diff_const 0 x | exact er | exact et | exact ep | exact br | exact bt
            | exact bp | exact er.neg | exact et.neg | exact ep.neg
            | exact br.neg | exact bt.neg | exact bp.neg

set_option maxHeartbeats 450000 in
theorem excitation_diff_iff (d h : Field) (x : Point) :
    TensorDiff (fun y => excitation (d y) (h y)) x ↔ VecDiff d x ∧ VecDiff h x := by
  constructor
  · exact fun k => ⟨⟨k 0 1, k 0 2, k 0 3⟩, ⟨k 2 3, k 3 1, k 1 2⟩⟩
  · rintro ⟨⟨dr, dt, dp⟩, ⟨hr, ht, hp⟩⟩ i j
    fin_cases i <;> fin_cases j <;>
      first | exact diff_const 0 x | exact dr | exact dt | exact dp | exact hr | exact ht
            | exact hp | exact dr.neg | exact dt.neg | exact dp.neg
            | exact hr.neg | exact ht.neg | exact hp.neg

theorem tensor_diff_iff {x : Point} (hx : Polar x) (E M : Field) :
    TensorDiff (fieldTensor E M) x ↔ VecDiff E x ∧ VecDiff M x :=
  (faraday_diff_iff (lineField E) (fluxField M) x).trans
    (and_congr (line_diff_iff hx E) (flux_diff_iff hx M))

theorem dual_diff_iff {x : Point} (hx : Polar x) (D H : Field) :
    TensorDiff (dualTensor D H) x ↔ VecDiff D x ∧ VecDiff H x :=
  (excitation_diff_iff (fluxField D) (lineField H) x).trans
    (and_congr (flux_diff_iff hx D) (line_diff_iff hx H))

end SeedCore.V5.B4Metric
