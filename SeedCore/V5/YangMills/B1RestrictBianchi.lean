import SeedCore.V5.YangMills.B1RestrictFlux
import SeedCore.L3_LatticeHodge

/-!
# Dokładność rzeczywistych strumieni na kracie okresowej

Kryterium składa się z lokalnej tożsamości Bianchiego oraz zerowych
średnich. Dowód działa także dla wymiarów o okresie jeden. Rozwiązujemy
po jednym oryginalnym równaniu Poissona L3 na każdy kierunek łącza.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation


open SeedCore.L3_LatticeHodge

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Cykl różnic w przód na każdej trójce kierunków. Dopuszczamy
również kierunki powtórzone. -/
def closedFaces (F : Faces n) : Prop :=
  ∀ a b c x, F a c x + F b c (after a x) - F a c (after b x) - F b c x =
    -(F a b (after c x) - F a b x)

def zeroMeans (F : Faces n) : Prop := ∀ a b, ∑ x, F a b x = 0

theorem flux_closed (A : LinkArray n) : closedFaces (flux A) := by
  intro a b c x
  unfold flux
  rw [after_comm a b x, after_comm a c x, after_comm b c x]
  ring

theorem flux_zeroMeans (A : LinkArray n) : zeroMeans (flux A) := by
  intro a b
  have hs (i j : Fin 3) : (∑ x, A i (after j x)) = ∑ x, A i x :=
    Equiv.sum_comp (translation j) (A i)
  simp only [flux, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs]
  ring

theorem closedFaces_lap {F : Faces n} (h : closedFaces F) (a b : Fin 3) (x : Sites n) :
    flux (coDiv F) a b x = lap (F a b) x := by
  simp only [flux, coDiv, lap, divergence, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold diff electro
  rw [← after_before_comm a c, ← after_before_comm b c]
  linear_combination h a b c x - h a b c (before c x)

theorem lap_flux (A : LinkArray n) (a b : Fin 3) (x : Sites n) :
    lap (flux A a b) x = flux (fun c => lap (A c)) a b x := by
  rw [← closedFaces_lap (flux_closed A), ← magnetic]
  simp only [flux, curl_lap_identity, electro, after_comm a b x]
  ring

/-- Sformułowanie bez niewiadomego potencjału po prawej stronie. -/
theorem flux_range_iff (F : Faces n) :
    (∃ A : LinkArray n, flux A = F) ↔ closedFaces F ∧ zeroMeans F := by
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨flux_closed A,flux_zeroMeans A⟩
  · rintro ⟨hc,hm⟩
    have hs (a : Fin 3) : ∃ p : ScalarField n, lap p = coDiv F a := by
      obtain ⟨p,⟨_,hp⟩,_⟩ := (poisson_iff (coDiv F a)).mpr (divergence_sum (F a))
      exact ⟨p,hp⟩
    choose A hA using hs
    refine ⟨A,?_⟩
    funext a b
    apply pinnedLap_injective n
    funext x
    change lap (flux A a b) x + (∑ y, flux A a b y) =
      lap (F a b) x + (∑ y, F a b y)
    rw [flux_zeroMeans A a b, hm a b, lap_flux, ← closedFaces_lap hc]
    simp only [hA]

end SeedCore.V5.B1Restrict
