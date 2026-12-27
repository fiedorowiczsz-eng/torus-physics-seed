import SeedCore.V5.FaceFlux.FaceBTransport

set_option autoImplicit false
set_option maxHeartbeats 600000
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
Dwie trywializacje tej samej wariacji. W konwencji SEED U' = −i E U.
Ramię (a,b) biegnie najpierw po a, następnie po b. Plakietka jest
iloczynem pierwszego ramienia i odwrotności drugiego na grupie.
Nie zakładamy różnych krawędzi ani dolnego ograniczenia długości okresu.
-/

inductive Side where
  | right
  | left
  deriving DecidableEq

/-- Dla trywializacji prawej C = i P' Pᴴ, dla lewej C = i Pᴴ P'. -/
def firstFrame (s : Side) (P : Mat2) : Mat2 :=
  match s with
  | .right => 1
  | .left => Pᴴ

def secondFrame (s : Side) (P : Mat2) : Mat2 :=
  match s with
  | .right => P
  | .left => 1

def rotation (s : Side) (P : Mat2) (X Y : Color) : Color :=
  carry (firstFrame s P) X - carry (secondFrame s P) Y

theorem rotation_right (P : Mat2) (X Y : Color) :
    rotation .right P X Y = X - carry P Y := by
  simp only [rotation,firstFrame,secondFrame,carry_one]

theorem rotation_left (P : Mat2) (X Y : Color) :
    rotation .left P X Y = carry Pᴴ X - Y := by
  simp only [rotation,firstFrame,secondFrame,carry_one]

theorem rotation_change {P : Mat2} (hp : IsUnitaryMat P) (X Y : Color) :
    rotation .left P X Y = carry Pᴴ (rotation .right P X Y) := by
  rw [rotation_right,rotation_left,map_sub,carry_mul hp,hp.1,carry_one]

theorem product_rate {A B : ℝ → Mat2} {t : ℝ} {K L : Color}
    (hu : IsUnitaryMat (A t))
    (ha : HasDerivAt A (linkSpeed (A t) K) t)
    (hb : HasDerivAt B (linkSpeed (B t) L) t) :
    HasDerivAt (fun v => A v * B v)
      (linkSpeed (A t * B t) (K + carry (A t) L)) t := by
  refine (ha.mul hb).congr_deriv ?_
  simp only [linkSpeed,Submodule.coe_add,carry_val hu,Matrix.add_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_assoc,smul_add,cancel_dagger hu]

theorem loop_rate {S T : ℝ → Mat2} {t : ℝ} {X Y : Color}
    (hs : HasDerivAt S (linkSpeed (S t) X) t)
    (ht : HasDerivAt T (linkSpeed (T t) Y) t) :
    HasDerivAt (fun v => S v * (T v)ᴴ)
      ((-Complex.I) • (X.val * (S t * (T t)ᴴ) - (S t * (T t)ᴴ) * Y.val)) t := by
  have hd : HasDerivAt (fun v => (T v)ᴴ) (linkSpeed (T t) Y)ᴴ t := ht.star
  refine (hs.mul hd).congr_deriv ?_
  rw [linkSpeed,linkSpeed,conjTranspose_smul,conjTranspose_mul,herm,star_neg,Complex.star_def,
    Complex.conj_I,neg_neg,Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc,smul_sub,neg_smul,sub_neg_eq_add]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def arm (U : Links n) (E : Electric n) (a b : Fin 3) (x : Sites n) : Color :=
  E a x + carry (U a x) (E b (after a x))

def faceCurl (s : Side) (U : Links n) (E : Electric n) (a b : Fin 3) (x : Sites n) : Color :=
  rotation s (plaquette U a b x) (arm U E a b x) (arm U E b a x)

/-- Każda niezależna ściana występuje raz, w porządku cyklicznym 01, 12, 20. -/
abbrev Faces (n : Fin 3 → ℕ) := Fin 3 → Sites n → Color

def curl (s : Side) (U : Links n) (E : Electric n) : Faces n :=
  fun a x => faceCurl s U E a (a+1) x

theorem plaquette_arms (U : Links n) (a b : Fin 3) (x : Sites n) :
    plaquette U a b x = (U a x * U b (after a x)) * (U b x * U a (after b x))ᴴ := by
  rw [plaquette,conjTranspose_mul,Matrix.mul_assoc (U a x * _)]

variable {U : ℝ → Links n} {t : ℝ} {E : Electric n}

theorem plaquette_rate
    (hu : ∀ a x, IsUnitaryMat (U t a x))
    (hd : ∀ a x, HasDerivAt (fun v => U v a x) (linkSpeed (U t a x) (E a x)) t)
    (a b : Fin 3) (x : Sites n) :
    HasDerivAt (fun v => plaquette (U v) a b x)
      ((-Complex.I) • ((arm (U t) E a b x).val * plaquette (U t) a b x -
        plaquette (U t) a b x * (arm (U t) E b a x).val)) t := by
  simp only [plaquette_arms]
  exact loop_rate (product_rate (hu a x) (hd a x) (hd b (after a x)))
    (product_rate (hu b x) (hd b x) (hd a (after b x)))

theorem plaquette_right_rate
    (hu : ∀ a x, IsUnitaryMat (U t a x))
    (hd : ∀ a x, HasDerivAt (fun v => U v a x) (linkSpeed (U t a x) (E a x)) t)
    (a b : Fin 3) (x : Sites n) :
    HasDerivAt (fun v => plaquette (U v) a b x)
      (linkSpeed (plaquette (U t) a b x) (faceCurl .right (U t) E a b x)) t := by
  refine (plaquette_rate hu hd a b x).congr_deriv ?_
  have hp := plaquette_unitary hu a b x
  rw [linkSpeed,faceCurl,rotation_right,Submodule.coe_sub,carry_val hp,Matrix.sub_mul,
    Matrix.mul_assoc _ (plaquette (U t) a b x)ᴴ,hp.1,Matrix.mul_one]

theorem plaquette_left_rate
    (hu : ∀ a x, IsUnitaryMat (U t a x))
    (hd : ∀ a x, HasDerivAt (fun v => U v a x) (linkSpeed (U t a x) (E a x)) t)
    (a b : Fin 3) (x : Sites n) :
    HasDerivAt (fun v => plaquette (U v) a b x)
      ((-Complex.I) • (plaquette (U t) a b x * (faceCurl .left (U t) E a b x).val)) t := by
  refine (plaquette_rate hu hd a b x).congr_deriv ?_
  have hp := plaquette_unitary hu a b x
  rw [faceCurl,rotation_left,Submodule.coe_sub,carry_val (isUnitaryMat_conjTranspose hp),
    conjTranspose_conjTranspose,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
    hp.2,Matrix.one_mul]

end SeedCore.V5.FaceB
