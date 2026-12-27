import SeedCore.V5.YangMills.B1YMKinematics

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Parametryzacja całej przestrzeni stycznej przez algebrę przy początku
każdego łącza. Dowód w obu kierunkach używa rzeczywistych krzywych w grupie.
Nie potrzeba wyboru współrzędnych kątowych ani lokalnej gałęzi logarytmu. -/

theorem identity_velocity {G : ℝ → Mat2} {V : Mat2} {t : ℝ}
    (hu : ∀ u, IsSU2Mat (G u)) (he : G t = 1) (hd : HasDerivAt G V t) :
    IsSu2Alg (Complex.I • V) := by
  have ha : HasDerivAt (fun u => (G u)ᴴ) Vᴴ t := hd.star
  have hg : HasDerivAt (fun u => (G u)ᴴ * G u) (Vᴴ * G t + (G t)ᴴ * V) t := ha.mul hd
  have hc : (fun u => (G u)ᴴ * G u) = (fun _ => (1 : Mat2)) := funext fun u => (hu u).1
  rw [hc,he,conjTranspose_one,Matrix.mul_one,Matrix.one_mul] at hg
  have hz := hg.unique (hasDerivAt_const t (1 : Mat2))
  have hm := (((entry_rate hd 0 0).mul (entry_rate hd 1 1)).sub
    ((entry_rate hd 0 1).mul (entry_rate hd 1 0)))
  have ht : HasDerivAt (fun u => (G u).det) (trace V) t := by
    simp only [Matrix.det_fin_two]
    refine hm.congr_deriv ?_
    simp [he,Matrix.trace_fin_two]
  have hdet : (fun u => (G u).det) = (fun _ => (1 : ℂ)) := funext fun u => (hu u).2.2
  rw [hdet] at ht
  have hv := ht.unique (hasDerivAt_const t (1 : ℂ))
  constructor
  · rw [conjTranspose_smul,eq_neg_iff_add_eq_zero.mpr hz,Complex.star_def,Complex.conj_I,
      neg_smul,smul_neg,neg_neg]
  · rw [trace_smul,hv,smul_zero]

theorem linkSpeed_injective {U : Mat2} (h : IsUnitaryMat U) :
    Function.Injective (linkSpeed U) := by
  have hi (K : Color) : Complex.I • (linkSpeed U K * Uᴴ) = K.val := by
    rw [linkSpeed,Matrix.smul_mul,Matrix.mul_assoc,h.2,Matrix.mul_one,smul_smul,
      mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  intro A B he
  apply Subtype.ext
  rw [← hi A,← hi B,he]

theorem link_velocity {U : ℝ → Mat2} {V : Mat2} {t : ℝ}
    (hu : ∀ u, IsSU2Mat (U u)) (hd : HasDerivAt U V t) :
    ∃! K : Color, linkSpeed (U t) K = V := by
  let W := V * (U t)ᴴ
  have hw : IsSu2Alg (Complex.I • W) :=
    identity_velocity (fun u => su2_mul (hu u) (su2_dagger (hu t))) (hu t).2.1
      (hd.mul_const (U t)ᴴ)
  let K : Color := ⟨Complex.I • W,hw⟩
  have he : linkSpeed (U t) K = V := by
    change (-Complex.I) • ((Complex.I • (V * (U t)ᴴ)) * U t) = V
    rw [Matrix.smul_mul,Matrix.mul_assoc,(hu t).1,Matrix.mul_one,smul_smul,
      neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  exact ⟨K,he,fun _ h => linkSpeed_injective (adjoint_unitary (hu t)) (h.trans he.symm)⟩

theorem link_curve {U : Mat2} (hu : IsSU2Mat U) (K : Color) :
    ∃ γ : ℝ → Mat2, γ 0 = U ∧ (∀ t, IsSU2Mat (γ t)) ∧
      HasDerivAt γ (linkSpeed U K) 0 := by
  obtain ⟨Γ,hg,hΓ,hd⟩ := generator_curve (-K)
  refine ⟨fun t => Γ t * U,by simp [hg],fun t => su2_mul (hΓ t) hu,?_⟩
  refine (hd.mul_const U).congr_deriv ?_
  rw [linkSpeed,Submodule.coe_neg,Matrix.smul_mul,neg_mul,smul_neg,neg_smul]

/-- Nawias dwóch pól U ↦ −i A U oraz U ↦ −i B U w tej trywializacji. -/
theorem link_frame_bracket (U : Mat2) (A B : Color) :
    linkSpeed (linkSpeed U A) B - linkSpeed (linkSpeed U B) A =
      linkSpeed U (bracket A B) := by
  have h : -Complex.I * -Complex.I = -1 := by rw [neg_mul_neg,Complex.I_mul_I]
  have h' : -Complex.I * Complex.I = 1 := by rw [neg_mul,Complex.I_mul_I,neg_neg]
  simp only [linkSpeed,bracket,Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_mul,
    Matrix.mul_assoc,smul_smul,h,h',one_smul,neg_one_smul]
  abel

variable {n : Fin 3 → ℕ}

/-- W kolejności położenia łączy i Higgsa, spinor, oba pędy. -/
abbrev Variation (n : Fin 3 → ℕ) := Mom n × DoubletField n × Mom n

def velocity (s : Phase n) (X : Variation n) : Phase n :=
  (tangent s.1 X.1 + spinDir X.2.1, X.2.2)

theorem velocity_apply (s : Phase n) (X : Variation n) :
    velocity s X =
      (((fun a x => linkSpeed (s.1.1 a x) (X.1.1 a x)), X.1.2, X.2.1), X.2.2) := by
  simp [velocity,tangent_apply,spinDir]

theorem velocity_injective {s : Phase n} (h : Physical s) : Function.Injective (velocity s) := by
  intro X Y he
  rw [velocity_apply,velocity_apply] at he
  obtain ⟨hw,hp⟩ := Prod.mk.inj he
  obtain ⟨hU,hrest⟩ := Prod.mk.inj hw
  obtain ⟨hφ,hψ⟩ := Prod.mk.inj hrest
  refine Prod.ext (Prod.ext ?_ hφ) (Prod.ext hψ hp)
  funext a x
  exact linkSpeed_injective (h.unitary a x) (congrFun (congrFun hU a) x)

theorem physical_velocity {z : ℝ → Phase n} {V : Phase n} {t : ℝ}
    (h : ∀ u, Physical (z u)) (hd : HasDerivAt z V t) :
    ∃! X : Variation n, velocity (z t) X = V := by
  have hw := ((derivative_prod_iff _ _ _).mp hd).1
  have hu := ((derivative_prod_iff _ _ _).mp hw).1
  choose K hk using fun a x =>
    (link_velocity (fun s => h s a x) (hasDerivAt_pi.mp (hasDerivAt_pi.mp hu a) x)).exists
  let X : Variation n := ((K,V.1.2.1),V.1.2.2,V.2)
  have he : velocity (z t) X = V := by
    rw [velocity_apply]
    exact Prod.ext (Prod.ext (funext fun a => funext (hk a)) rfl) rfl
  exact ⟨X,he,fun _ hY => velocity_injective (h t) (hY.trans he.symm)⟩

theorem affine_path_rate {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x v : X) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  refine (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x).congr_deriv ?_
  exact one_smul ℝ _

theorem velocity_curve {s : Phase n} (h : Physical s) (X : Variation n) :
    ∃ z : ℝ → Phase n, z 0 = s ∧ (∀ t, Physical (z t)) ∧ HasDerivAt z (velocity s X) 0 := by
  choose Γ he hu hd using fun a x => link_curve (h a x) (X.1.1 a x)
  let z : ℝ → Phase n := fun t =>
    (((fun a x => Γ a x t),s.1.2.1 + t • X.1.2,s.1.2.2 + t • X.2.1),s.2 + t • X.2.2)
  refine ⟨z,by simp [z,he],fun t a x => hu a x t,?_⟩
  rw [velocity_apply]
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,affine_path_rate _ _⟩
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,(derivative_prod_iff _ _ _).mpr
    ⟨affine_path_rate _ _,affine_path_rate _ _⟩⟩
  exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr (hd a)

end SeedCore.V5.B1YM
