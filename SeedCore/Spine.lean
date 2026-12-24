import SeedCore.L0_Seed
import SeedCore.L1_Clock12_60
import SeedCore.L2_Memory240
import SeedCore.L3_LinkTransport
import SeedCore.Gates

/-!
# SeedCore.Spine — Kanoniczne SDK dla wszystkich liści i rejestr Trialności (Kod = Matematyka = Fizyka)

Każdy nowy liść w `Leaves/` powinien importować `SeedCore.Spine` (lub wybrany moduł `SeedCore.*`).
Rejestr `canonicalRegistry` opisuje dokładnie, dlaczego każde twierdzenie rdzenia jest równocześnie
konstrukcją programistyczną (Kod), twierdzeniem strukturalnym (Matematyka) i prawem ruchu (Fizyka).
-/

set_option autoImplicit false

namespace SeedCore

abbrev Pair : Type := L0_Seed.SeedPair
abbrev Place : Type := L2_Memory240.Place240
abbrev Box : Type := L2_Memory240.Box240

/-- Wpis rejestru Trialności: jedno twierdzenie rdzenia oglądane w 3 aspektach. -/
structure TrialityEntry where
  declName : String
  layer : String
  codeFacet : String
  mathFacet : String
  physicsFacet : String
  deriving Repr

/-- Kanoniczny wykaz głównych przejść rdzenia `L0..L3` i otwartych bramek. -/
def canonicalRegistry : List TrialityEntry :=
  [ { declName := "SeedCore.L0_Seed.Q_preserves_wedge"
      layer := "L0_Seed"
      codeFacet := "Bezstratny stan 2-komponentowy (ℂ × ℂ) i odwracalna transformacja bez alokacji."
      mathFacet := "Zachowanie symplektyczno-spinorowego klina u₁v₂ - u₂v₁ przez SU(2)."
      physicsFacet := "Zachowanie normy prawdopodobieństwa i fazy spinorowej w pojedynczym ziarnie." }
  , { declName := "SeedCore.L0_Seed.cayleyQ_eq_Q_of_param"
      layer := "L0_Seed"
      codeFacet := "Równoważność 4-działaniowego kroku wymiernego z krokiem trygonometrycznym."
      mathFacet := "Parametryzacja Weierstrassa koła jednostkowego w SU(2) (spaw PCU ↔ SID.Act0)."
      physicsFacet := "Jednolity dyskretno-ciągły krok ewolucji ziarna bez utraty informacji." }
  , { declName := "SeedCore.L0_Seed.bloch_radius_identity"
      layer := "L0_Seed"
      codeFacet := "Kompresja stanu (ℂ × ℂ) do współrzędnych (X, C) z dokładnym niezmiennikiem."
      mathFacet := "Tożsamość Hopfa-Blocha X(u)² + |C(u)|² = N(u)² na sferze S²."
      physicsFacet := "Pojawienie się sfery kierunków przestrzeni i zegara fazowego z jednego ziarna." }
  , { declName := "SeedCore.L1_Clock12_60.order_twelve_forced"
      layer := "L1_Clock12_60"
      codeFacet := "Minimalny cykl podziału zegara 12·d z dwóch niezależnych detekcji fazy."
      mathFacet := "Ekstrema rzędów 3 i 4 w cyklicznej grupie pierwiastków jedności wymuszają 12 ∣ n."
      physicsFacet := "Kwantyzacja okresu zegara atomowego/fazowego do wielokrotności 12." }
  , { declName := "SeedCore.L1_Clock12_60.crt60RingEquiv"
      layer := "L1_Clock12_60"
      codeFacet := "Bezprzeniesieniowy rejestr równoległy (mod 3, mod 4, mod 5) równoważny mod 60."
      mathFacet := "Chińskie Twierdzenie o Resztach: ZMod 60 ≃+* ZMod 3 × ZMod 4 × ZMod 5."
      physicsFacet := "Trzy ortogonalne mody rezonansowe bez interferencji przeniesień." }
  , { declName := "SeedCore.L2_Memory240.r72_no_two_bits_on_single_dial"
      layer := "L2_Memory240"
      codeFacet := "Limit pojemności 1 bit przy ustalonym zegarze i normie (twierdzenie przekątniowe)."
      mathFacet := "Równanie kwadratowe X² = N² - |C|² ma co najwyżej 2 pierwiastki (±X)."
      physicsFacet := "Pojedyncze ziarno nie utrzyma 4 stanów bitowych na jednym promieniu zegara." }
  , { declName := "SeedCore.L2_Memory240.chart240"
      layer := "L2_Memory240"
      codeFacet := "Adresowanie 240 komórek tablicy 6×4×10 z krokami (20, 15, 12) mod 60."
      mathFacet := "Bijekcja Box240 ≃ Place240 i ekwiwariancja 3 generatorów kroków."
      physicsFacet := "Wyłonienie 3D klatki adresowej 6×4×10 (4 historie × zegar 60) z jednego zegara." }
  , { declName := "SeedCore.L3_LinkTransport.linkCost_gauge_invariant"
      layer := "L3_LinkTransport"
      codeFacet := "Funkcja błędu dopasowania ogniwa niezmiennicza pod wspólnym obrotem fazy."
      mathFacet := "Izometria kwadratowej odległości transportowej a·‖y - U·x‖² pod działaniem U(1)."
      physicsFacet := "Lokalne sprzężenie cechowania między sąsiednimi węzłami sieci." }
  , { declName := "SeedCore.Gates.CoexistingSitesGate"
      layer := "Gates"
      codeFacet := "Interfejs wielowątkowego pola stanów (Box240 → SeedPair) z lokalnym wzbudzeniem."
      mathFacet := "Przejście od karty możliwości pojedynczej pary do przestrzeni produktowej pól."
      physicsFacet := "Otwarta bramka B4: współistnienie 240 niezależnych stopni swobody w jednej chwili." }
  ]

end SeedCore
