import SeedCore.Bridges.Matter_GeometricGap_Bridge

/-!
Direct derivative of the same P6 sector. The momentum and mass terms anticommute.
The squared generator and the band give the same dispersion independently.
Calibrated lattice curvature converges without interchanging a derivative and a limit.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace SeedCore.Bridges.Matter_WalkGenerator_Bridge
open SeedCore L0_Seed
open SeedCore.Bridges.Matter_SpatialMode_Bridge SeedCore.Bridges.Matter_BandMass_Bridge
open SeedCore.Bridges.Matter_GeometricGap_Bridge
open Filter Topology

def exchange (u : SeedPair) : SeedPair := (u.2,u.1)
def motion (α : ℝ) (u : SeedPair) : SeedPair :=
  (Complex.I * (Q α u).2, -Complex.I * (Q α u).1)

def H (α ν k : ℝ) (u : SeedPair) : SeedPair :=
  (ν : ℂ) • exchange u + ((Real.sin α * k : ℝ) : ℂ) • motion α u

theorem exchange_sq (u : SeedPair) : exchange (exchange u) = u := rfl

theorem anticommute (α : ℝ) (u : SeedPair) :
    exchange (motion α u) + motion α (exchange u) = 0 := by
  apply Prod.ext <;> simp [exchange,motion,Q] <;> ring

theorem motion_sq (α : ℝ) (u : SeedPair) : motion α (motion α u) = u := by
  have hc : (Real.cos α : ℂ)^2 + (Real.sin α : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq α
  apply Prod.ext <;> simp only [motion,Q] <;> ring_nf <;>
    simp only [show Complex.I^4 = 1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num,
      Complex.I_sq]
  · linear_combination u.1 * hc
  · linear_combination u.2 * hc

theorem motion_distributes (α : ℝ) (z w : ℂ) (u v : SeedPair) :
    motion α (z • u + w • v) = z • motion α u + w • motion α v := by
  apply Prod.ext <;> simp [motion,Q] <;> ring

theorem exchange_distributes (z w : ℂ) (u v : SeedPair) :
    exchange (z • u + w • v) = z • exchange u + w • exchange v := rfl

theorem square_generator (α ν k : ℝ) (u : SeedPair) :
    H α ν k (H α ν k u) = ((ν^2 + Real.sin α^2 * k^2 : ℝ) : ℂ) • u := by
  have hm := eq_neg_of_add_eq_zero_left (anticommute α u)
  unfold H
  rw [exchange_distributes,motion_distributes,exchange_sq,motion_sq,hm]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_neg,Prod.snd_neg,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_pow] <;> ring

theorem symbol_split (a b p : ℝ) (u : SeedPair) :
    symbol a b p u = Q (a-b) u +
      (-(Complex.I * (Real.sin b : ℂ) * (Q a u).2) * (rot (-p) - 1),
       -(Complex.I * (Real.sin b : ℂ) * (Q a u).1) * (rot p - 1)) := by
  rw [← at_centre a b u]
  apply Prod.ext <;> simp only [symbol,shifted,Prod.fst_add,Prod.snd_add,
    neg_zero,show rot 0 = 1 by simp [rot]] <;> ring

variable {a b : ℝ → ℝ} {α da db : ℝ}

theorem rot_jet {g : ℝ → ℝ} {d : ℝ} (h : HasDerivAt g d 0) (hz : g 0 = 0) :
    HasDerivAt (fun t => rot (g t)-1) (Complex.I * (d : ℂ)) 0 := by
  simpa [rot,hz] using (h.cos.ofReal_comp.fun_add (h.sin.ofReal_comp.const_mul Complex.I)).sub_const 1

theorem spin_jet {g : ℝ → ℝ} {d : ℝ} (h : HasDerivAt g d 0) (hz : g 0 = 0)
    (u : SeedPair) :
    HasDerivAt (fun t => Q (g t) u) ((Complex.I * (d : ℂ)) • exchange u) 0 := by
  have hc := h.cos.ofReal_comp
  have hs := h.sin.ofReal_comp.const_mul Complex.I
  simpa [Q,hz,exchange,Prod.smul_mk] using
    ((hc.mul_const u.1).fun_add (hs.mul_const u.2)).prodMk
      ((hs.mul_const u.1).fun_add (hc.mul_const u.2))

theorem symbol_derivative (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0)
    (ea : a 0 = α) (eb : b 0 = α) (k : ℝ) (u : SeedPair) :
    HasDerivAt (fun t => symbol (a t) (b t) (t*k) u) (Complex.I • H α (da-db) k u) 0 := by
  have hk : HasDerivAt (fun t => t*k) k 0 := by simpa using (hasDerivAt_id' (0:ℝ)).mul_const k
  have hr := rot_jet hk (by simp)
  have hl := rot_jet hk.neg (by simp)
  have hq := spin_jet (ha.sub hb) (by simp [ea,eb]) u
  have hc := ha.cos.ofReal_comp
  have hs := ha.sin.ofReal_comp.const_mul Complex.I
  have hu := (hc.mul_const u.1).fun_add (hs.mul_const u.2)
  have hv := (hs.mul_const u.1).fun_add (hc.mul_const u.2)
  have hi := hb.sin.ofReal_comp.const_mul Complex.I
  have hj := (((hi.fun_mul hv).neg).fun_mul hl).prodMk (((hi.fun_mul hu).neg).fun_mul hr)
  simp_rw [symbol_split]
  convert hq.fun_add hj using 1
  · rfl
  apply Prod.ext <;> simp [ea,eb,rot,H,exchange,motion,Q] <;> ring

theorem curvature_limit (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0)
    (ea : a 0 = α) (eb : b 0 = α) (hs : 0 < Real.sin α)
    (A v : ℝ) :
    Tendsto (fun h => A * |bandInertia (a h) (b h)| / (h * v^2))
      (𝓝[>] (0:ℝ)) (𝓝 (gapMass A v α (da-db))) := by
  have ta : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 α) := ea ▸ ha.continuousAt.continuousWithinAt
  have tb : Tendsto b (𝓝[>] (0:ℝ)) (𝓝 α) := eb ▸ hb.continuousAt.continuousWithinAt
  have hin : Tendsto (fun h => Real.sin (a h - b h) / h) (𝓝[>] (0:ℝ)) (𝓝 (da-db)) := by
    simpa [ea,eb,smul_eq_mul,div_eq_mul_inv,mul_comm] using (ha.sub hb).sin.tendsto_slope_zero_right
  have hden := ((Real.continuous_sin.tendsto _).comp ta).mul
    ((Real.continuous_sin.tendsto _).comp tb)
  have ht := ((hin.abs.div hden.abs (by positivity)).const_mul A).div_const (v^2)
  have he : A * (|da-db| / |Real.sin α * Real.sin α|) / v^2 = gapMass A v α (da-db) := by
    rw [abs_of_pos (mul_pos hs hs),gapMass]
    ring
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  simp only [bandInertia,Function.comp_apply,Pi.div_apply,abs_div,abs_of_pos hh]
  ring



def energyStep (A v h x y p : ℝ) := A * (angle x y (h * (v*p/A)) / h)

theorem measured_step {A v h x y : ℝ} (hA : 0 < A) (hv : 0 < v) (hh : 0 < h)
    (hy : 0 < y) (hyx : y < x) (hxy : x + y < Real.pi) :
    (deriv (deriv (energyStep A v h x y)) 0)⁻¹ = A * |bandInertia x y| / (h * v^2) := by
  let k := fun p => h * (v*p/A)
  have hk (p : ℝ) : HasDerivAt k (h * (v/A)) p := by
    simpa [k] using (((hasDerivAt_id' p).const_mul v).div_const A).const_mul h
  have hd : deriv (energyStep A v h x y) = fun p => v * speed x y (k p) := by
    funext p
    have d := ((((velocity_law hy hyx hxy (k p)).comp p (hk p)).div_const h).const_mul A).deriv
    change deriv (energyStep A v h x y) p = _ at d
    rw [d]
    field_simp
  have hz : k 0 = 0 := by simp [k]
  have hs : HasDerivAt (speed x y) (bandInertia x y)⁻¹ (k 0) := by
    rw [hz]; exact slope_at_zero hy hyx hxy
  have dt := ((hs.comp 0 (hk 0)).const_mul v).deriv
  have hm : 0 < bandInertia x y := by
    apply div_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hyx) (by linarith))
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (hy.trans hyx) (by linarith))
      (Real.sin_pos_of_pos_of_lt_pi hy (by linarith))
  rw [hd,abs_of_pos hm]
  change deriv (fun p => v * speed x y (k p)) 0 = _ at dt
  rw [dt]
  field_simp

theorem measured_step_limit (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0)
    (ea : a 0 = α) (eb : b 0 = α) (hs : 0 < Real.sin α)
    {A v : ℝ} (hA : 0 < A) (hv : 0 < v)
    (reg : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < b h ∧ b h < a h ∧ a h + b h < Real.pi) :
    Tendsto (fun h => (deriv (deriv (energyStep A v h (a h) (b h))) 0)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 (gapMass A v α (da-db))) := by
  refine (curvature_limit ha hb ea eb hs A v).congr' ?_
  filter_upwards [reg,self_mem_nhdsWithin] with h hr hh
  exact (measured_step hA hv hh hr.1 hr.2.1 hr.2.2).symm


theorem inertia_from_geometry (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0)
    (ea : a 0 = α) (eb : b 0 = α) (hl : 0 < α) (hu : 2*α < Real.pi) (hν : db < da)
    {A v : ℝ} (hA : 0 < A) (hv : 0 < v) :
    Tendsto (fun h => (deriv (deriv (energyStep A v h (a h) (b h))) 0)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 (gapMass A v α (da-db))) := by
  have ta : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 α) := ea ▸ ha.continuousAt.continuousWithinAt
  have tb : Tendsto b (𝓝[>] (0:ℝ)) (𝓝 α) := eb ▸ hb.continuousAt.continuousWithinAt
  have td : Tendsto (fun h => (a h - b h) / h) (𝓝[>] (0:ℝ)) (𝓝 (da-db)) := by
    simpa [ea,eb,smul_eq_mul,div_eq_mul_inv,mul_comm] using (ha.sub hb).tendsto_slope_zero_right
  apply measured_step_limit ha hb ea eb (Real.sin_pos_of_pos_of_lt_pi hl (by linarith)) hA hv
  filter_upwards [tb.eventually (lt_mem_nhds hl),
    (ta.add tb).eventually (gt_mem_nhds (by linarith : α+α < Real.pi)),
    td.eventually (lt_mem_nhds (sub_pos.mpr hν)), self_mem_nhdsWithin] with h hp hs hd hh
  exact ⟨hp,sub_pos.mp ((div_pos_iff_of_pos_right (show 0 < h from hh)).mp hd),hs⟩

end SeedCore.Bridges.Matter_WalkGenerator_Bridge
