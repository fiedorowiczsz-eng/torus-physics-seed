import SeedCore.V5.LiePotential.BchAExp

/-!
# Dokładny test nieprzemienności, niezależny od gałęzi logarytmu

Dla U = exp(iqA), V = exp(iqB) warunek [A+B,UV]=0 wymusza UV=VU.
Dowód korzysta z izometrii Ad i dodatniości metryki. Nie obcinamy szeregu
BCH i nie zakładamy małości A, B ani lokalnej odwracalności eksponenty.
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

theorem adj_fixed_iff {G : Mat2} (hg : IsUnitaryMat G) (A : Color) :
    adj hg A = A ↔ Commute A.val G := by
  constructor
  · intro h
    have e : G * A.val * Gᴴ = A.val := congrArg Subtype.val h
    change A.val * G = G * A.val
    rw [← Matrix.mul_one (G * A.val), ← hg.1, ← Matrix.mul_assoc, e]
  · intro h
    apply Subtype.ext
    change G * A.val * Gᴴ = A.val
    rw [← h.eq, Matrix.mul_assoc, hg.2, Matrix.mul_one]

theorem adj_rigid {G : Mat2} (hg : IsUnitaryMat G) (A : Color)
    (h : trPair (adj hg A).val A.val = trPair A.val A.val) : adj hg A = A := by
  by_contra hn
  have hp := trPair_pos (sub_ne_zero.mpr hn)
  have he : trPair (adj hg A).val (adj hg A).val = trPair A.val A.val :=
    trPair_conjugate hg _ _
  rw [Submodule.coe_sub, trPair_sub_left, trPair_sub, trPair_sub, he,
    trPair_comm A.val (adj hg A).val, h] at hp
  linarith

/-- Po sparowaniu z A prawa strona B − Ad(U)B jest prostopadła do A.
Wymusza to zerowanie lewej strony Ad(UV)A − A. -/
theorem sum_centralizer {A B : Color} {U V : Mat2}
    (hu : IsUnitaryMat U) (hv : IsUnitaryMat V)
    (ha : Commute A.val U) (hb : Commute B.val V)
    (hs : Commute (A + B).val (U * V)) : Commute A.val (U * V) := by
  let hw := isUnitaryMat_mul hu hv
  have huA := (adj_fixed_iff hu A).mpr ha
  have hvB : V * B.val * Vᴴ = B.val :=
    congrArg Subtype.val ((adj_fixed_iff hv B).mpr hb)
  have hB : (adj hw B).val = (adj hu B).val := by
    change U * V * B.val * (U * V)ᴴ = U * B.val * Uᴴ
    rw [conjTranspose_mul, Matrix.mul_assoc U V, ← Matrix.mul_assoc _ _ Uᴴ,
      Matrix.mul_assoc U, hvB]
  have hAB : (adj hw A).val + (adj hw B).val = A.val + B.val := by
    have h := congrArg Subtype.val ((adj_fixed_iff hw (A + B)).mpr hs)
    simpa only [adj, Submodule.coe_add, Matrix.mul_add, Matrix.add_mul] using h
  have hpair : trPair (adj hu B).val A.val = trPair B.val A.val := by
    have he : trPair (adj hu B).val (adj hu A).val = trPair B.val A.val :=
      trPair_conjugate hu _ _
    rwa [huA] at he
  apply (adj_fixed_iff hw A).mp
  apply adj_rigid
  have h := congrArg (fun M => trPair M A.val) hAB
  simp only [trPair_add_left, hB, hpair] at h
  exact add_right_cancel h

/-- Każdy logarytm UV komutuje z UV. Jeżeli już A+B ma tę własność,
to obie eksponenty komutują. -/
theorem commute_of_sum {q : ℝ} {A B : Color} {U V : Mat2}
    (ha : link q A = U) (hb : link q B = V)
    (hs : Commute (A + B).val (U * V)) : Commute U V := by
  subst U V
  have hu := adjoint_unitary (link_su2 q A)
  have hv := adjoint_unitary (link_su2 q B)
  have h := (link_commutes q (sum_centralizer hu hv (self_commutes_link q A)
    (self_commutes_link q B) hs)).eq
  have he := congrArg (fun M => (link q A)ᴴ * M) h
  change link q A * link q B = link q B * link q A
  simpa only [← Matrix.mul_assoc, hu.1, Matrix.one_mul] using he

/-- Błąd zastąpienia iloczynu eksponent przez eksponentę sumy.
Hipoteza dotyczy samych łączy, zatem wniosek obejmuje wszystkie ich logarytmy. -/
theorem bch_failure {q : ℝ} {A B : Color}
    (hn : ¬ Commute (link q A) (link q B)) :
    link q (A + B) ≠ link q A * link q B := by
  intro he
  apply hn
  apply commute_of_sum (q := q) (A := A) (B := B) rfl rfl
  rw [← he]
  exact self_commutes_link q _

/-- Na dwóch drogach długości dwa iloczyny są identyczne. Jeżeli druga
droga powtarza to samo łącze W, to przy UV ≠ VU sumy na drogach muszą być
różne. C oraz D mogą być dowolnymi, wybranymi osobno logarytmami W. -/
theorem split_obstruction {q : ℝ} {A B C D : Color} {U V W : Mat2}
    (ha : link q A = U) (hb : link q B = V)
    (hc : link q C = W) (hd : link q D = W)
    (hpath : U * V = W * W) (hn : ¬ Commute U V) : A + B ≠ C + D := by
  intro he
  apply hn
  apply commute_of_sum ha hb
  rw [he, hpath, Submodule.coe_add]
  have hw : Commute (C.val + D.val) W :=
    (show Commute C.val W by rw [← hc]; exact self_commutes_link q C).add_left
      (show Commute D.val W by rw [← hd]; exact self_commutes_link q D)
  exact hw.mul_right hw

end SeedCore.V5.BchA
