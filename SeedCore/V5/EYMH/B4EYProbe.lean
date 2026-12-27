import SeedCore.V5.EYMH.B4EYBridge
import SeedCore.V5.EYMH.B4EYSplit

/-! # Zasada wariacyjna także po wyłączeniu sprzężenia grawitacyjnego -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Coord

/-- Niezależne działanie materii na ustalonej metryce. -/
def ProbeStationary (lam a b : ℝ) (f : Fields) : Prop :=
  ∀ v, Regular a b v → FixedEnds a b v → v mass = 0 → v logA = 0 →
    HasDerivAt (fun t => matterAction lam a b (vary f v t)) 0 0

variable {a b : ℝ} {f : Fields}

theorem probe_iff_unit (lam : ℝ) (ha : 0 < a) (hab : a ≤ b) (hf : Regular a b f) :
    ProbeStationary lam a b f ↔ StationaryIn matter 1 lam a b f := by
  constructor
  · intro hs v hv he hz
    have hm := hz mass (by simp [matter])
    have hd := hz logA (by simp [matter])
    exact (matter_direction_iff lam ha hab hf hv hm hd).mpr (hs v hv he hm hd)
  · intro hs v hv he hm hd
    have hz : ∀ i, i ∉ matter → v i = 0 := by
      intro i hi
      cases i with
      | mass => exact hm
      | logA => exact hd
      | yangMills => exact (hi (by simp [matter])).elim
      | higgs => exact (hi (by simp [matter])).elim
    exact (matter_direction_iff lam ha hab hf hv hm hd).mp (hs v hv he hz)

theorem probe_iff_matter (lam : ℝ) (ha : 0 < a) (hab : a < b) (hf : Regular a b f) :
    ProbeStationary lam a b f ↔ ∀ r ∈ Ioo a b, MatterAt lam f r :=
  (probe_iff_unit lam ha hab.le hf).trans (matter_stationary_iff one_ne_zero lam ha hab hf)

/-- Pełny układ przy dowolnym αG, również przy αG = 0, otrzymujemy przez
niezależną wariację metryki w S i materii w dodatnim funkcjonale energii. -/
theorem split_stationary_iff_bfm (αG lam : ℝ) (ha : 0 < a) (hab : a < b) (hf : Regular a b f) :
    (StationaryIn geometry αG lam a b f ∧ ProbeStationary lam a b f) ↔
      ∀ r ∈ Ioo a b, BFMAt αG lam f r := by
  rw [geometry_stationary_iff_v4 αG lam ha hab hf, probe_iff_matter lam ha hab hf]
  exact ⟨fun h r hr => ⟨h.1 r hr, h.2 r hr⟩,
    fun h => ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩⟩

/-- Poprawka w granicy zerowego sprzężenia. -/
theorem decoupled_iff_bfm (lam : ℝ) (ha : 0 < a) (hab : a < b) (hf : Regular a b f) :
    (Stationary 0 lam a b f ∧ ProbeStationary lam a b f) ↔
      ∀ r ∈ Ioo a b, BFMAt 0 lam f r := by
  rw [stationary_zero_iff_v4 lam ha hab hf, probe_iff_matter lam ha hab hf]
  exact ⟨fun h r hr => ⟨h.1 r hr, h.2 r hr⟩,
    fun h => ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩⟩

end SeedCore.V5.B4EY
