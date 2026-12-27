import SeedCore.V5.FaceFlux.FaceBGauss

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.FaceB

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Dwa ograniczenia niezależne od konkretnej postaci nawiasu.

* Nawet na jednym rozwiązaniu niemożliwe są jednocześnie antysymetria
  parowania, ewolucja Gaussa przez energię i generowanie przez Gaussa
  ruchu po orbicie cechowania, jeśli źródło nie znika.
* Przy E = 0 nie pomoże żaden różniczkowalny dodatek do Gaussa
  zależny wyłącznie od (U,B). Wniosek mówi o zachowaniu jako całki
  pierwszej. Zmieniony poziom zerowy mógłby wykluczyć takie dane.

Nie zakładamy ani nie wykluczamy innych zmiennych sprzężonych, innych
równań ewolucji czy więzów spójności ograniczających przestrzeń danych.
-/

open Filter
open scoped Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {s : Side} {c : Couplings} {z : ℝ → Extended n}

theorem source_detected {U : Links n} {B : Faces n} {x : Sites n}
    (hn : source s U B x ≠ 0) :
    ∃ K : Scalar n, 0 < ∑ y, trPair (source s U B y).val (K y).val := by
  refine ⟨fun y => if y = x then source s U B x else 0,?_⟩
  rw [local_test (fun y => (source s U B y).val)]
  exact trPair_pos hn

def moment (K : Scalar n) (Z : Extended n) : ℝ := testGauss Z.1 K

/-- Bierzemy jedynie wartości nawiasu w jednej chwili na dwóch
obserwablach. Dla każdej rzeczywistej orbity energia jest stała,
więc wystarcza istnienie jakiejkolwiek krzywej cechowań w ostatniej
przesłance. Nie potrzeba tożsamości Jacobiego ani niezdegenerowania. -/
theorem no_gauss_generator (hd : Solves s c z) (hu : Physical (z 0).1) (t : ℝ)
    (x : Sites n) (hn : source s (z t).1.1.1 (z t).2 x ≠ 0) :
    ¬ ∃ op : (Extended n → ℝ) → (Extended n → ℝ) → ℝ,
      (∀ K : Scalar n, op (moment K) (total c) = -op (total c) (moment K)) ∧
      (∀ K : Scalar n, HasDerivAt (fun v => moment K (z v)) (op (moment K) (total c)) t) ∧
      (∀ K : Scalar n, ∃ g : ℝ → Gauge n, HasDerivAt
        (fun v => total c (transform (g v) (z t))) (op (total c) (moment K)) 0) := by
  rintro ⟨op,hskew,hm,hg⟩
  obtain ⟨K,hK⟩ := source_detected hn
  obtain ⟨g,he⟩ := hg K
  have hc : (fun v => total c (transform (g v) (z t))) = fun _ => total c (z t) :=
    funext fun _ => total_gauge c _ _
  rw [hc] at he
  have hz := he.unique (hasDerivAt_const _ _)
  have heq := (hd.test_rate hu t K).unique (hm K)
  rw [hskew,hz,neg_zero] at heq
  exact hK.ne' heq

theorem curl_zero (s : Side) (U : Links n) : curl s U 0 = 0 := by
  funext a x
  simp [curl,faceCurl,rotation,arm]

theorem Solves.stationary_configuration (hd : Solves s c z) {t : ℝ}
    (hE : (z t).1.2.1 = 0) :
    HasDerivAt (fun v => ((z v).1.1.1,(z v).2)) 0 t := by
  obtain ⟨hp,hb⟩ := (derivative_prod_iff _ _ _).mp (hd t)
  have hw := ((derivative_prod_iff _ _ _).mp hp).1
  have hl := ((derivative_prod_iff _ _ _).mp hw).1
  have he : (drive s c (z t)).1.1.1 = 0 := by
    funext a x
    simp [drive,fieldsSpeed,hE,linkSpeed]
  have hf : (drive s c (z t)).2 = 0 := by rw [drive,hE,curl_zero,neg_zero]
  exact (derivative_prod_iff _ _ _).mpr ⟨hl.congr_deriv he,hb.congr_deriv hf⟩

theorem Solves.corrected_rate (hd : Solves s c z) (hu : Physical (z 0).1) {t : ℝ}
    (hE : (z t).1.2.1 = 0) (x : Sites n) {R : Links n × Faces n → Mat2}
    (hR : DifferentiableAt ℝ R ((z t).1.1.1,(z t).2)) :
    HasDerivAt (fun v => gauss (z v).1 x + R ((z v).1.1.1,(z v).2))
      (source s (z t).1.1.1 (z t).2 x).val t := by
  have hc := hR.hasFDerivAt.comp_hasDerivAt t (hd.stationary_configuration hE)
  have h0 : HasDerivAt (fun v => R ((z v).1.1.1,(z v).2)) 0 t :=
    hc.congr_deriv (map_zero (fderiv ℝ R ((z t).1.1.1,(z t).2)))
  exact ((hd.gauss_rate hu t x).add h0).congr_deriv (add_zero _)

theorem no_configuration_repair (hd : Solves s c z) (hu : Physical (z 0).1) {t : ℝ}
    (hE : (z t).1.2.1 = 0) (x : Sites n) (hn : source s (z t).1.1.1 (z t).2 x ≠ 0)
    {R : Links n × Faces n → Mat2} (hR : DifferentiableAt ℝ R ((z t).1.1.1,(z t).2)) :
    ¬ ∀ v, gauss (z v).1 x + R ((z v).1.1.1,(z v).2) =
      gauss (z t).1 x + R ((z t).1.1.1,(z t).2) := by
  intro hc
  have hr := hd.corrected_rate hu hE x hR
  rw [funext hc] at hr
  exact hn (Subtype.ext (hr.unique (hasDerivAt_const _ _)))

/-- Wersja dwustronna. Niezerowy pierwszy wyraz wystarcza w całym
przekłutym otoczeniu zera, a nie tylko wzdłuż wybranej sekwencji. -/
theorem leave_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {D : X} (hd : HasDerivAt f D 0) (hn : D ≠ 0) (h0 : f 0 = 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ≠ 0 := by
  filter_upwards [hd.tendsto_slope_zero.eventually_ne hn] with t ht
  intro he
  apply ht
  simp [h0,he]

theorem Solves.immediate_violation (hd : Solves s c z) (hu : Physical (z 0).1)
    (h0 : GaussLaw (z 0).1) (x : Sites n) (hn : source s (z 0).1.1.1 (z 0).2 x ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), gauss (z t).1 x ≠ 0 :=
  leave_zero (hd.gauss_rate hu 0 x) (fun he => hn (Subtype.ext he)) (h0 x)

end SeedCore.V5.FaceB
