import SeedCore.L5_JRCurrent

/-!
# Bezpośredni iloczyn i dublet fundamentalny

Dwa testy w SU(2) wystarczają do wyznaczenia komutantu. Nie zakładamy
diagonalności macierzy ani wyboru osi Higgsa. W konwencji SEED hermitowski
ładunek Q daje prędkość iQ. Czynnik i nie wchodzi do definicji Q.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix

/-- Ćwierćobrót na dwóch liniach izospinu, z przeciwnymi znakami. -/
def quarter : Mat2 := diag₂ Complex.I (-Complex.I)

/-- Obrót mieszający dwie linie. -/
def exchange : Mat2 := !![0,-1;1,0]

theorem quarter_su2 : IsSU2Mat quarter := by
  have h := frame_su2 (u := (Complex.I,0)) (by simp [normSq])
  simpa [quarter, diag₂, frame, SeedCore.L0_SU2Characterization.U] using h

theorem exchange_su2 : IsSU2Mat exchange := by
  have h := frame_su2 (u := (0,1)) (by simp [normSq])
  simpa [exchange, frame, SeedCore.L0_SU2Characterization.U] using h

theorem identity_su2 : IsSU2Mat 1 := by
  simp [IsSU2Mat]

/-- Komutowanie z całą reprezentacją fundamentalną w jednym węźle. -/
def Central (M : Mat2) : Prop := ∀ G, IsSU2Mat G → M * G = G * M

theorem two_tests_scalar {M : Mat2} (hz : M * quarter = quarter * M)
    (hx : M * exchange = exchange * M) : M = M 0 0 • (1 : Mat2) := by
  have off (z : ℂ) (h : z * Complex.I = -(z * Complex.I)) : z = 0 := by
    have e : (2 : ℂ) * (z * Complex.I) = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero, ← h]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left two_ne_zero)).resolve_right
      Complex.I_ne_zero
  have e01 := congrFun (congrFun hz 0) 1
  have e10 := congrFun (congrFun hz 1) 0
  have e00 := congrFun (congrFun hx 0) 1
  simp [quarter, exchange, diag₂, Matrix.mul_apply, Fin.sum_univ_two] at e01 e10 e00
  have h01 : M 0 1 = 0 := off _ (by linear_combination -e01)
  have h10 : M 1 0 = 0 := off _ (by linear_combination e10)
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [h01, h10, e00]

theorem central_iff (M : Mat2) : Central M ↔ ∃ z : ℂ, M = z • (1 : Mat2) := by
  constructor
  · intro h
    exact ⟨_, two_tests_scalar (h _ quarter_su2) (h _ exchange_su2)⟩
  · rintro ⟨z,rfl⟩ G _
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

theorem star_fixed_real {z : ℂ} (h : star z = z) : (z.re : ℂ) = z := by
  have hi := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at hi
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

/-- Rzeczywista i jednoznaczna wartość ładunku na dublecie bez spinu. -/
theorem central_generator {Q : Mat2} (hQ : Qᴴ = Q) (hc : Central Q) :
    ∃! q : ℝ, Q = (q : ℂ) • (1 : Mat2) := by
  have hstar : star (Q 0 0) = Q 0 0 := congrFun (congrFun hQ 0) 0
  refine ⟨(Q 0 0).re, ?_, ?_⟩
  · change Q = ((Q 0 0).re : ℂ) • (1 : Mat2)
    rw [star_fixed_real hstar]
    exact two_tests_scalar (hc _ quarter_su2) (hc _ exchange_su2)
  · intro t ht
    simpa using congrArg (fun M : Mat2 => (M 0 0).re) ht.symm

/-- Ten sam skalar w dowolnej ortonormalnej ramie, również poza SU(2). -/
theorem central_in_unitary_frame {M W : Mat2} (hc : Central M) (hW : Wᴴ * W = 1) :
    Wᴴ * M * W = M := by
  obtain ⟨z,rfl⟩ := (central_iff _).mp hc
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hW]

theorem central_diagonal_eq {M W : Mat2} (hc : Central M) (hW : Wᴴ * W = 1)
    {z w : ℂ} (h : Wᴴ * M * W = diag₂ z w) : z = w := by
  rw [central_in_unitary_frame hc hW] at h
  obtain ⟨a,rfl⟩ := (central_iff _).mp hc
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 1
  simp [diag₂] at h0 h1
  exact h0.symm.trans h1

theorem no_opposite_in_frame {M : Mat2} (hc : Central M) {u : SeedPair}
    (hu : normSq u = 1) {q : ℝ}
    (h : inFrame u M = diag₂ (-(q : ℂ)) (q : ℂ)) : q = 0 := by
  have e := congrArg Complex.re (central_diagonal_eq hc (frame_su2 hu).1 h)
  simp only [Complex.neg_re, Complex.ofReal_re] at e
  linarith

end SeedCore.V5.ChargeC
