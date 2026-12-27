import SeedCore.V5.Optics.B5ShapiroFixed

/-!
Powiązanie czasów z obu konwencji fazy. Regularność lokalnej transmisji
wynika z macierzy każdej komórki. Sprawdzamy także dokładne znikanie
opóźnienia w przypadku Nordströma przed przejściem do granicy.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real ComplexConjugate

variable {w dt : ℝ} {N j : ℕ}

theorem isotropic_column (hw : OpenBand w) (hb : |w| ≤ 1) (ns : List ℝ) :
    ∃ X : Jet, X.Represents w (isotropic ns) := by
  induction ns with
  | nil => exact ⟨_, Jet.represents_nil hw⟩
  | cons n ns ih =>
    obtain ⟨X, hx⟩ := ih
    exact ⟨_, (cellJet_represents hw.active hb n).append hx hw⟩

theorem measuredRatio_regular (hw : OpenBand w) (hb : |w| ≤ 1) (ht : |dt * w / 2| < 1)
    {ns : List ℝ} (he : ns.length = N) (hn : ∀ n ∈ ns, 0 < n) (j : ℕ) :
    let f := measuredRatio (N + j + j + 2) dt j j (isotropic ns)
    f w ≠ 0 ∧ DifferentiableAt ℝ f w := by
  have h (xs : List ℝ) (hl : xs.length = N) (hp : ∀ x ∈ xs, 0 < x) :
      let g := observedT (N + j + j + 2) dt j j (isotropic xs)
      g w ≠ 0 ∧ DifferentiableAt ℝ g w := by
    obtain ⟨X, hx⟩ := isotropic_column hw hb xs
    have hu : ∀ z ∈ isotropic xs, 0 < z.1 ∧ 0 < z.2 := by
      intro z hz
      obtain ⟨x, h', rfl⟩ := List.mem_map.mp hz
      exact ⟨hp x h', hp x h'⟩
    obtain ⟨hv, hd⟩ := hx.measured (N := N + j + j + 2) (j := j) (r := j) hw ht hu
      (by omega) (by rw [isotropic_length, hl]; omega)
    have hX : X.a ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hx.bounds hw).1)
    have hne : conj (measuredScatter (N + j + j + 2) dt w (isotropic xs) j j).1 ≠ 0 := by
      simpa [hv] using hX
    exact ⟨inv_ne_zero hne, (conj_derivative hd).differentiableAt.inv hne⟩
  have h₀ := h (List.replicate N 1) (List.length_replicate ..) (by
    intro x hx
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
    exact zero_lt_one)
  have h₁ := h ns he hn
  rw [isotropic_vacuum] at h₀
  intro f
  unfold f measuredRatio
  rw [isotropic_length, he]
  exact ⟨div_ne_zero h₁.1 h₀.1, h₁.2.div h₀.2 h₀.1⟩

theorem measuredRatio_arg (N : ℕ) [NeZero N] (dt : ℝ) (r j : ℕ)
    (L : List Layer) (w t : ℝ) :
    Complex.arg (measuredRatio N dt r j (weights L t) w) = observedPhase N dt r j L w t := by
  rw [observedPhase, measuredRatio, weights_zero, show (weights L t).length = L.length by simp [weights]]

variable {γ GM b L Ω : ℝ}

private theorem centered_comp {f : ℝ → ℂ} {g : ℝ → ℝ} {a : ℝ}
    (hf : DifferentiableAt ℝ f (g a)) (hg : DifferentiableAt ℝ g a)
    (hcut : f (g a) ∈ Complex.slitPlane) :
    deriv (centeredPhase (fun u => f (g u)) a) a = deriv (fun u => Complex.arg (f (g u))) a :=
  centered_eq (f := fun u => f (g u)) (hf.comp a hg) hcut

private theorem scale_differentiable (hd : dt ≠ 0) (h Ω : ℝ) :
    DifferentiableAt ℝ (fun u => calibrated dt (h * u)) Ω := by
  exact (calibrated_derivative dt (h * Ω) hd).differentiableAt.comp Ω
    (show DifferentiableAt ℝ (fun u => h * u) Ω by fun_prop)

private theorem fullDelay_unwrap (γ GM b L dt Ω : ℝ) (j N : ℕ) :
    fullDelay γ GM b L dt j N Ω =
      deriv (fun u => Complex.arg (measuredRatio (N + j + j + 2) dt j j
        (fullStack γ GM b L N) (calibrated dt (2 * L / N * u)))) Ω := by
  rw [fullDelay_as_derivative]
  simp only [fullStack, measuredRatio_arg]

private theorem full_ratio_regular (hγ : -1 ≤ γ) (hm : 0 ≤ GM) (hb : 2 * GM < b)
    (hN : 0 < N) (hw : OpenBand w) (hs : |w| ≤ 1) (ht : |dt * w / 2| < 1)
    (L : ℝ) (j : ℕ) :
    DifferentiableAt ℝ (measuredRatio (N + j + j + 2) dt j j (fullStack γ GM b L N)) w := by
  have he : (radialIndices γ GM b L N).length = N := by
    simp [radialIndices, radialNodes_length L hN]
  have hn : ∀ n ∈ radialIndices γ GM b L N, 0 < n := by
    intro n h
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    exact (radial_regular hγ hm hb x).2.2
  rw [fullStack_eq]
  exact (measuredRatio_regular hw hs ht he hn j).2

/-- Kryterium dotyczy tylko możliwości skorzystania z argumentu głównego.
W oszacowaniu i zbieżności lokalnego opóźnienia nie ma tego warunku. -/
theorem centeredFullDelay_eq (hγ : -1 ≤ γ) (hm : 0 ≤ GM) (hb : 2 * GM < b)
    (hN : 0 < N) (hd : dt ≠ 0)
    (hw : OpenBand (calibrated dt (2 * L / N * Ω)))
    (hs : |calibrated dt (2 * L / N * Ω)| ≤ 1)
    (ht : |dt * calibrated dt (2 * L / N * Ω) / 2| < 1)
    (hcut : measuredRatio (N + j + j + 2) dt j j (fullStack γ GM b L N)
      (calibrated dt (2 * L / N * Ω)) ∈ Complex.slitPlane) :
    centeredFullDelay γ GM b L dt Ω j N = fullDelay γ GM b L dt j N Ω := by
  rw [centeredFullDelay, measuredSlope, fullDelay_unwrap]
  exact centered_comp (f := measuredRatio (N + j + j + 2) dt j j (fullStack γ GM b L N))
    (g := fun u => calibrated dt (2 * L / N * u))
    (full_ratio_regular hγ hm hb hN hw hs ht L j) (scale_differentiable hd _ Ω) hcut

/-- Łańcuch z obiema wagami identycznymi z próżniowymi ma zerową
lokalną fazę nadmiarową dla każdego u. -/
theorem nordstrom_centered_zero (hm : 0 ≤ GM) (hb : 2 * GM < b)
    (L dt Ω : ℝ) (j N : ℕ) : centeredFullDelay (-1) GM b L dt Ω j N = 0 := by
  let W := fullStack (-1) GM b L N
  let f := fun u => measuredRatio (N + j + j + 2) dt j j W (calibrated dt (2 * L / N * u))
  have he : W = List.replicate W.length (1, 1) := by
    unfold W fullStack
    rw [nordstrom_weights hm hb, weights_zero, List.length_replicate]
  have hh (u : ℝ) : f u = 0 ∨ f u = 1 := by
    unfold f measuredRatio
    rw [← he]
    generalize observedT (N + j + j + 2) dt j j W (calibrated dt (2 * L / N * u)) = z
    by_cases hz : z = 0
    · simp [hz]
    · exact Or.inr (div_self hz)
  have hz : centeredPhase f Ω = fun _ => 0 := by
    funext u
    unfold centeredPhase
    rcases hh u with hu | hu <;> rcases hh Ω with hv | hv <;> rw [hu, hv] <;> simp
  change deriv (centeredPhase f Ω) Ω = 0
  rw [hz]
  simp

end SeedCore.V5.B5Shapiro
