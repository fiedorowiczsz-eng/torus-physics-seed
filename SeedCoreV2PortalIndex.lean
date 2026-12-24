import SeedCoreV2
import SeedCoreV2Registry

/-!
# Indeks deklaracji portalu po Fali 33B

Warstwa redakcyjna zależy od rejestru. Żadna warstwa fizyczna nie importuje tego
indeksu. Każda nazwa w `topics` jest rozwiązywana przez Lean. Podział na tematy
nie tworzy nowych twierdzeń ani zależności między ich dowodami.

`axes` opisuje dodatkowe wybory modelu. Pełne hipotezy matematyczne pozostają
w typie, również przy `UnconditionalCore`. `ExternalParameter` obejmuje też
parametry ustalone przez wybór przykładu. `SeparateGaugeSector` oznacza zadaną
grupę lub osobny model łączy. Etykiety można łączyć.

`relatedGoals` wskazuje, czego nie rozstrzyga wynik. Tylko etykieta `OpenGate`
przy dowodzie sygnalizuje bezpośredni udział otwartego typu w jego sygnaturze.
`relatedRuns` wskazuje protokoły do porównania. Dane liczbowe nie są przesłanką
ani wynikiem dowodu. `notices` zachowuje dwa historyczne pytania i sześć
protokołów. Aktualny spis podaje `frontierV4`. Dawne karty zachowują dawny status.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCoreV2PortalIndex
open Lean SeedCoreV2Registry

inductive Assumption where
  | UnconditionalCore
  | ConditionalSelection
  | SeparateGaugeSector
  | ExternalParameter
  | OpenGate
  | NumericalEvidence
  deriving DecidableEq

def Assumption.label : Assumption → String
  | .UnconditionalCore => "UnconditionalCore"
  | .ConditionalSelection => "ConditionalSelection"
  | .SeparateGaugeSector => "SeparateGaugeSector"
  | .ExternalParameter => "ExternalParameter"
  | .OpenGate => "OpenGate"
  | .NumericalEvidence => "NumericalEvidence"

structure Topic where
  model : String
  axes : List Assumption
  boundary : String
  relatedGoals : List OpenClaims
  relatedRuns : List NumericalEvidence
  declarations : List Name

def registryProofs : List Name :=
  Wave33B.entries.flatMap fun e => e.roles.filterMap Role.proofName?

def notices : List (Role × Assumption) :=
  Wave33B.entries.flatMap fun e => e.roles.filterMap fun r =>
    match r with
    | .openClaims _ => some (r, .OpenGate)
    | .numericalEvidence _ => some (r, .NumericalEvidence)
    | .sector _ | .bridge _ => none

/-- Zmieniono tylko lokalizację twierdzenia. Stary identyfikator nie jest aliasem Lean. -/
def movedFromV24 : Name × Name :=
  (`SeedCore.L3_LatticeHodge.dirac_neutral_gauss_solvable,
   ``SeedCore.L4_DiracWilsonWellPosed.dirac_neutral_gauss_solvable)

set_option maxRecDepth 24576 in
def topics : List Topic := [
  ⟨"M12 i pole na współistniejących miejscach", [.ConditionalSelection],
    "Wymagana jest struktura CoexistingSitesGate. Dwa wybrane odczyty nie dowodzą trwałości zlokalizowanego rozwiązania.",
    [], [], [
      ``Leaves.M12_ConditionalFieldProbe.m12_total_field_norm_conserved,
      ``Leaves.M12_ConditionalFieldProbe.m12_localized_site_contrast_exists]⟩,
  ⟨"Obrót zespolony i zegar cykliczny", [.UnconditionalCore],
    "Rząd dotyczy wskazanego pierwiastka dla ustalonego n. Nie wybiera liczby miejsc.",
    [], [], [
      ``SeedAlternatives.rot_comp,
      ``SeedAlternatives.primitive_clock,
      ``SeedAlternatives.clock_character]⟩,
  ⟨"Polaryzacja i dwa kanały Ziarna", [.UnconditionalCore],
    "Zachować kolejność współrzędnych oraz zespolony znak fazy. To rachunek dla par i ich odczytów.",
    [], [], [
      ``SeedAlternatives.two_channel_polarization,
      ``SeedAlternatives.spin_coordinates,
      ``SeedAlternatives.measure_plus,
      ``SeedAlternatives.measure_minus,
      ``SeedAlternatives.reflection_commutes,
      ``SeedAlternatives.phase_commutes]⟩,
  ⟨"Tożsamości harmoniczne", [.UnconditionalCore],
    "Równości trygonometryczne nie przypisują częstotliwości energii układu.",
    [], [], [
      ``SeedAlternatives.harmonic_product,
      ``SeedAlternatives.chord_difference]⟩,
  ⟨"Powrót na okręgu", [.UnconditionalCore],
    "Warunek dotyczy dokładnej fazy. Tolerancja numeryczna nie wystarcza do ustalenia okresu.",
    [], [], [
      ``SeedCore.Bridges.Book_LekcjaModulo_CircleBridge.phaseStep_pow,
      ``SeedCore.Bridges.Book_LekcjaModulo_CircleBridge.lekcja_modulo_circle_return]⟩,
  ⟨"Wybór składowych i podział jedności", [.UnconditionalCore],
    "Interpretacja operacji wyboru jako pomiaru wymaga dodatkowego modelu.",
    [], [], [
      ``SeedCore.Bridges.Condense_CanonicalCharts_Bridge.select_beam,
      ``SeedCore.Bridges.Condense_CanonicalCharts_Bridge.beam_idempotent,
      ``SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge.beams_partition_unity]⟩,
  ⟨"Gęstość, prąd i flux na skończonym torusie", [.UnconditionalCore],
    "Orientację ustalają definicje łączy i dywergencji. Twierdzenia nie identyfikują odrębnych dynamik.",
    [], [], [
      ``SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.seedLinkCurrent_reverse,
      ``SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.density_eq,
      ``SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.divergence_sum,
      ``SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux_skew,
      ``SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.divergence_magnetic]⟩,
  ⟨"Prąd pola i pary Ziarna", [.ExternalParameter],
    "Współczynnik κ i fazy łączy są danymi.",
    [], [], [
      ``SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.current_eq_seed]⟩,
  ⟨"Zegar z zadanym przesunięciem ku czerwieni", [.ExternalParameter],
    "M i r należą do definicji kroku. Addytywność nie rozwiązuje równań Einsteina.",
    [], [], [
      ``SeedCore.Bridges.Gravity_ClockRedshift_Bridge.redshifted_ticks_additive]⟩,
  ⟨"Pochodna kontrastu zegara", [.UnconditionalCore],
    "Obowiązuje dla zadanej różniczkowalnej parametryzacji. Nie wyznacza jej z dynamiki.",
    [], [], [
      ``SeedCore.Bridges.Matter_ClockInertia_Bridge.clock_rate]⟩,
  ⟨"Jednostki, masa spoczynkowa i pęd", [.ExternalParameter],
    "Wybór jednostek i skala masy pozostają zewnętrzne. Rozróżnić iloraz i wartość bezwzględną.",
    [], [], [
      ``SeedCore.Bridges.Matter_Inertia_Bridge.ratio,
      ``SeedCore.Bridges.Matter_Inertia_Bridge.scale_not_fixed,
      ``SeedCore.Bridges.Matter_Inertia_Bridge.boosted_momentum,
      ``SeedCore.Bridges.Matter_Inertia_Bridge.boosted_shell]⟩,
  ⟨"Ramka TDM240", [.UnconditionalCore],
    "Konstrukcja dotyczy odczytu ramki i wskazanych własności M12. Nie identyfikuje jej z przepływem DWM.",
    [], [], [
      ``SeedCore.Bridges.TDM240_CoexistingSites_Discharge.tdm240_discharges_m12_frame_norm,
      ``SeedCore.Bridges.TDM240_CoexistingSites_Discharge.tdm240_discharges_m12_site_contrast]⟩,
  ⟨"Transport na iloczynie skończonym", [.UnconditionalCore],
    "Permutacja adresów nie implikuje lokalnej dynamiki pola.",
    [], [], [
      ``SeedCore.Bridges.TDM240_GlobalTransport_Bridge.tensor_cycle,
      ``SeedCore.Bridges.TDM240_GlobalTransport_Bridge.swap_permutation]⟩,
  ⟨"Porządek ilorazów mas", [.ConditionalSelection],
    "MassHierarchyGate jest argumentem. Porządek danych nie wyznacza ich wartości liczbowych.",
    [], [], [
      ``SeedCore.Gates.MassHierarchyGate.ratio_order]⟩,
  ⟨"Forma z inwolucją i działanie SU(2)", [.UnconditionalCore],
    "Wyniki są algebraiczne. Degeneracja konkretnego hamiltonianu wymaga osobnego sprawdzenia symetrii.",
    [], [], [
      ``SeedCore.L0_Abstract.kramers_twice,
      ``SeedCore.L0_Abstract.wedge_kramers_eq_hermNormSq,
      ``SeedCore.L0_Abstract.su2_intertwines_kramers,
      ``SeedCore.L0_Abstract.su2_preserves_hermNormSq]⟩,
  ⟨"Odtworzenie działania SU(2)", [.UnconditionalCore],
    "W charakteryzacji liczy się pełna zespolona Ω oraz test norm kolumn. Sam moduł Ω dopuszcza inne działania.",
    [], [], [
      ``SeedCore.L0_SU2Characterization.reconstruction,
      ``SeedCore.L0_SU2Characterization.matrix_ok,
      ``SeedCore.L0_SU2Characterization.stronger_E140,
      ``SeedCore.L0_SU2Characterization.su2_iff,
      ``SeedCore.L0_SU2Characterization.from_seed_to_matrix]⟩,
  ⟨"Zamiana kolumn, sztywność Ω i kąt Cayleya", [.UnconditionalCore],
    "Warunek zamiany wyróżnia rodzinę Q. Wybór pojedynczego kąta pozostaje odrębny.",
    [], [], [
      ``SeedCore.L0_SU2Characterization.exchange,
      ``SeedCore.L0_SU2Characterization.exchange_iff,
      ``SeedCore.L0_SU2Characterization.canonicalWedge_rigidity,
      ``SeedCore.L0_SU2Characterization.cayley_angle]⟩,
  ⟨"Zespolona forma naprzemienna Ω", [.UnconditionalCore],
    "Parametry linearStep są ustawione wierszami. Nie zastępować Ω iloczynem hermitowskim.",
    [], [], [
      ``SeedCore.L0_Seed.wedge_self_zero,
      ``SeedCore.L0_Seed.wedge_antisymm,
      ``SeedCore.L0_Seed.linearStep_wedge]⟩,
  ⟨"Krok Q i parametryzacja Cayleya", [.UnconditionalCore],
    "Kąt jest zmienną rachunku. Tożsamość dla Q nie wyznacza okresu.",
    [], [], [
      ``SeedCore.L0_Seed.Q_eq_linearStep,
      ``SeedCore.L0_Seed.Q_preserves_wedge,
      ``SeedCore.L0_Seed.Q_preserves_normSq,
      ``SeedCore.L0_Seed.Q_add,
      ``SeedCore.L0_Seed.Q_reversible,
      ``SeedCore.L0_Seed.cayleyQ_preserves_wedge,
      ``SeedCore.L0_Seed.cayleyQ_preserves_normSq,
      ``SeedCore.L0_Seed.cayleyQ_eq_Q_of_param]⟩,
  ⟨"Kontrprzykład dla osłabionej charakteryzacji", [.UnconditionalCore],
    "Rozróżnia zachowanie pełnej formy i słabszy warunek fazowy.",
    [], [], [
      ``SeedCore.L0_Seed.e140_phase_counterexample]⟩,
  ⟨"Wektor Blocha, Q, J i F", [.UnconditionalCore],
    "Promień to kwadrat normy. Współrzędne przestrzenne mają kolejność X, Im C, Re C. Nie utożsamiać Q i F.",
    [], [], [
      ``SeedCore.L0_Seed.bloch_radius_identity,
      ``SeedCore.L0_Seed.Q_fixes_blochX,
      ``SeedCore.L0_Seed.J_twice,
      ``SeedCore.L0_Seed.J_fixes_blochC,
      ``SeedCore.L0_Seed.J_preserves_normSq,
      ``SeedCore.L0_Seed.F_negates_blochX,
      ``SeedCore.L0_Seed.F_preserves_normSq,
      ``SeedCore.L0_Seed.Q_advances_blochC,
      ``SeedCore.L0_Seed.F_advances_blochC]⟩,
  ⟨"Spinor, wektor zerowy i działanie Lorentza", [.UnconditionalCore],
    "Sygnatura (+,−,−,−). Kowariancja kinematyczna nie ustanawia równań grawitacji.",
    [], [], [
      ``SeedCore.L0_SpinorLorentz.lorentz_mul,
      ``SeedCore.L0_SpinorLorentz.minkowski_lorentz,
      ``SeedCore.L0_SpinorLorentz.lorentz_preserves_eta,
      ``SeedCore.L0_SpinorLorentz.det_lorentz,
      ``SeedCore.L0_SpinorLorentz.lorentz_SL2C_mem_SOplus13,
      ``SeedCore.L0_SpinorLorentz.seedVec_two,
      ``SeedCore.L0_SpinorLorentz.seedVec_three,
      ``SeedCore.L0_SpinorLorentz.hermOf_seedVec,
      ``SeedCore.L0_SpinorLorentz.seedVec_spinorAct,
      ``SeedCore.L0_SpinorLorentz.seedVec_null,
      ``SeedCore.L0_SpinorLorentz.minkowski_sum_seedVec]⟩,
  ⟨"Iteracja wskazówki i pierwiastki jedności", [.UnconditionalCore],
    "Rzędy i powroty są dokładne. Zerowy odczyt wymaga osobnego potraktowania.",
    [], [], [
      ``SeedCore.L1_Clock12_60.iterate_F_blochC,
      ``SeedCore.L1_Clock12_60.fourth_root,
      ``SeedCore.L1_Clock12_60.third_root,
      ``SeedCore.L1_Clock12_60.dial_return_iff]⟩,
  ⟨"Wymuszony czynnik 12", [.ConditionalSelection],
    "Potrzeba rzędów 3 i 4 oraz nieparzystego q. Wyprowadzenie przesłanek z ekstremów geometrycznych pozostaje osobne.",
    [], [], [
      ``SeedCore.L1_Clock12_60.order_twelve_forced]⟩,
  ⟨"Minimum 60 przy podzielności", [.ConditionalSelection],
    "Wymagane są dodatniość n oraz podzielność przez 12 i przez 5. Trzy różne dzielniki pierwsze same nie wymuszają 60 ∣ n.",
    [], [], [
      ``SeedCore.L1_Clock12_60.min_three_prime_clock_60]⟩,
  ⟨"Chwilowy odczyt jednej wskazówki", [.UnconditionalCore],
    "Przy ustalonych N i C ograniczenie dotyczy dekodera chwili. Pełna historia wymaga dalszego argumentu.",
    [], [], [
      ``SeedCore.L2_Memory240.r72_single_ray_at_most_two,
      ``SeedCore.L2_Memory240.r72_no_two_bits_on_single_dial]⟩,
  ⟨"Adresowanie pudełka 240", [.UnconditionalCore],
    "Bijekcja i zgodność przesunięć nie dostarczają niezależnego pola w każdym miejscu.",
    [], [], [
      ``SeedCore.L2_Memory240.card_place240,
      ``SeedCore.L2_Memory240.card_box240,
      ``SeedCore.L2_Memory240.locate240_bijective,
      ``SeedCore.L2_Memory240.locate240_equivariant]⟩,
  ⟨"Hodge i Poisson na torusie", [.UnconditionalCore],
    "Minimalizację energii pola dla neutralnego źródła odróżnić od minimalizacji korekty względem próbki.",
    [], [], [
      ``SeedCore.L3_LatticeHodge.linkPower_nonneg,
      ``SeedCore.L3_LatticeHodge.integration_by_parts,
      ``SeedCore.L3_LatticeHodge.lap_reciprocity,
      ``SeedCore.L3_LatticeHodge.lap_kernel,
      ``SeedCore.L3_LatticeHodge.poisson_iff,
      ``SeedCore.L3_LatticeHodge.unique_minimum_energy_field,
      ``SeedCore.L3_LatticeHodge.curl_lap_identity,
      ``SeedCore.L3_LatticeHodge.magnetic_electro_zero,
      ``SeedCore.L3_LatticeHodge.hodge_decompose]⟩,
  ⟨"Neutralny start Diraca z prawem Gaussa", [.ExternalParameter],
    "Źródło q(ρ−bg) wymaga neutralności względem tła. Minimalność dotyczy E przy ustalonej dywergencji.",
    [], [], [
      ``SeedCore.L4_DiracWilsonWellPosed.dirac_neutral_gauss_solvable]⟩,
  ⟨"Plakietka macierzowa U(N)", [.SeparateGaugeSector],
    "Grupa i unitarne przekształcenie są wybrane. Przypadek ogólny nie wynika z samej grupy SU(2).",
    [], [], [
      ``SeedCore.L3_LatticeNonAbelian.plaquette_gauge_covariant,
      ``SeedCore.L3_LatticeNonAbelian.wilsonPlaquetteAction_gauge_invariant]⟩,
  ⟨"Sektor abelowy dla N = 1", [.ExternalParameter],
    "Wymagane jest wskazane osadzenie z parametrem q i orientacją flux.",
    [], [], [
      ``SeedCore.L3_LatticeNonAbelian.abelian_plaquette_eq_flux,
      ``SeedCore.L3_LatticeNonAbelian.abelian_wilsonAction_eq_one_sub_cos]⟩,
  ⟨"Koszt łącza i zgodność faz", [.UnconditionalCore],
    "Twierdzenie o wybranym koszcie nie dowodzi jego jednoznacznego wyboru spośród wszystkich kosztów.",
    [], [], [
      ``SeedCore.L3_LinkTransport.linkCost_gauge_invariant,
      ``SeedCore.L3_LinkTransport.linkCost_zero_iff_aligned,
      ``SeedCore.L3_LinkTransport.pairLink_recovers_Q]⟩,
  ⟨"Plakietka SL(2,ℂ)", [.SeparateGaugeSector],
    "To lokalne działanie zadanych łączy. Pozostaje osobna dynamika metryki.",
    [], [], [
      ``SeedCore.L3_SL2CGravity.lorentz_sl2cPlaquette_mem_SOplus13]⟩,
  ⟨"Zegar a operator Diraca", [.ExternalParameter],
    "Most przy r = 0 dotyczy wskazanego generatora. Nie wyprowadza poprawki Wilsona z kroku zegara.",
    [], [], [
      ``SeedCore.L4_ClockDiracWilson.clock_cycle_eq_diracWilsonH_r_zero,
      ``SeedCore.L4_ClockDiracWilson.clock_cycle_ne_diracWilsonH_of_r_ne_zero,
      ``SeedCore.L4_ClockDiracWilson.clock_walk_doublers]⟩,
  ⟨"Granica symbolu Wilsona", [.ExternalParameter],
    "Granica symbolu dla zadanych parametrów nie rozstrzyga zbieżności przepływu.",
    [], [], [
      ``SeedCore.L4_ClockDiracWilson.wilsonSymbol_continuum_limit]⟩,
  ⟨"Koszt łączy, cechowanie i człon Wilsona", [.ExternalParameter],
    "Fazy zależą od danych pola. Tożsamość energii nie wybiera znaku r.",
    [], [], [
      ``SeedCore.L4_ClockDiracWilson.wilsonLap_energy_eq_linkCost,
      ``SeedCore.L4_ClockDiracWilson.diracWilsonH_scalar_wilson_part_eq_linkCost,
      ``SeedCore.L4_ClockDiracWilson.linkCost_local_gauge]⟩,
  ⟨"Algebra operatora Kramersa", [.UnconditionalCore],
    "Własności algebraiczne są oddzielne od istnienia pary stanów własnych w danym tle.",
    [], [], [
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Kramers.twice,
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Kramers.orthogonal,
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Kramers.kSum]⟩,
  ⟨"Kramers w tle łączy DWM", [.ExternalParameter],
    "Sprzężenie może zmienić tło. Degeneracja wymaga niezerowego stanu własnego i niezmienności łączy względem sprzężenia.",
    [], [], [
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Kramers.TR,
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Kramers.degenerate,
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Kramers.free]⟩,
  ⟨"Symbol Wilsona na osi", [.UnconditionalCore],
    "Wartość na osi nie daje klasyfikacji dowolnego symbolu.",
    [], [], [
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wilson.axisFormula,
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wilson.axisW]⟩,
  ⟨"Selekcja postaci symbolu Wilsona", [.ConditionalSelection],
    "Wymagane są ograniczenia sąsiedztwa, parzystości, zera i zgodności osi.",
    [], [], [
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wilson.classify]⟩,
  ⟨"Warunkowa selekcja znaku Wilsona", [.ConditionalSelection, .ExternalParameter],
    "Kryterium braku dodatkowych zer dotyczy każdego m ≥ 0. Nie ustala wartości r ani nie wynika z samego Q.",
    [], [], [
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wilson.sign,
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wilson.measured_cost]⟩,
  ⟨"Nierozróżnialność znaków przy m = 0", [.ExternalParameter],
    "Sama bezmasowa dyspersja nie rozstrzyga znaku r.",
    [], [], [
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wilson.massless_sign_blind]⟩,
  ⟨"Rzeczywiste parowanie na polach", [.UnconditionalCore],
    "Własności parowania nie wybierają funkcjonału energii.",
    [], [], [
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wariacja.symmetry,
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wariacja.shift_right,
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wariacja.sub_right,
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wariacja.separate]⟩,
  ⟨"Wariacja połowy kosztu łączy", [.ExternalParameter],
    "Gradient jest określony względem zadanego parowania i kosztu z danymi q i A. Waga Wilsona pozostaje wolna.",
    [], [], [
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wariacja.lin,
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wariacja.symmetric,
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wariacja.identity,
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wariacja.gradient,
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wariacja.unique_gradient]⟩,
  ⟨"Operator skorygowany przez gradient", [.ExternalParameter],
    "Zamiana składowych i współczynnik r/2 są częścią określonej konstrukcji.",
    [], [], [
      ``SeedCore.L4_DiracKramersAndWilsonSelection.Wariacja.corrected_operator]⟩,
  ⟨"Gęstość i sprzężenie ładunkowe", [.UnconditionalCore],
    "To zachowanie gęstości w jednym węźle.",
    [], [], [
      ``SeedCore.L4_DiracMaxwellBridge.chargeConj_density]⟩,
  ⟨"Norma, energia i cechowanie DWM", [.ExternalParameter],
    "Obowiązuje w zadanym modelu z parametrami m, r i q zgodnie z typem. Nie identyfikuje różnych gatunków i sektorów.",
    [], [], [
      ``SeedCore.L4_DiracWilsonConservation.totalNorm_conserved,
      ``SeedCore.L4_DiracWilsonConservation.matterEnergy_work,
      ``SeedCore.L4_DiracWilsonConservation.emEnergy_rate,
      ``SeedCore.L4_DiracWilsonConservation.totalEnergy_conserved_rate,
      ``SeedCore.L4_DiracWilsonConservation.totalEnergy_conserved,
      ``SeedCore.L4_DiracWilsonConservation.diracWilsonCurrent_gauge_invariant,
      ``SeedCore.L4_DiracWilsonConservation.matterEnergy_gauge_invariant,
      ``SeedCore.L4_DiracWilsonConservation.dynamics_gauge_covariant]⟩,
  ⟨"Wariacja energii magnetycznej", [.UnconditionalCore],
    "To tożsamość sum na torusie z ustaloną orientacją łączy.",
    [], [], [
      ``SeedCore.L4_DiracWilsonConservation.magnetic_variation_identity]⟩,
  ⟨"Hamiltonian i więzy Diraca–Wilsona–Maxwella", [.ExternalParameter],
    "Ciągłość i zachowanie Gaussa odnoszą się do określonych równań. Samo zachowanie nie daje poprawnego startu.",
    [], [], [
      ``SeedCore.L4_DiracWilsonMaxwell.diracWilsonH_gauge_covariant,
      ``SeedCore.L4_DiracWilsonMaxwell.diracWilsonH_chargeConj,
      ``SeedCore.L4_DiracWilsonMaxwell.diracWilsonH_hermitian,
      ``SeedCore.L4_DiracWilsonMaxwell.diracWilson_local_continuity,
      ``SeedCore.L4_DiracWilsonMaxwell.diracWilsonH_free_dispersion,
      ``SeedCore.L4_DiracWilsonMaxwell.gaussDW_conserved]⟩,
  ⟨"Szczelina modów nadmiarowych", [.ConditionalSelection, .ExternalParameter],
    "Obowiązują warunki na masę i r z typu. Osiem narożników obejmuje początek. Dostępność π na osi zależy od parzystości boku.",
    [], [], [
      ``SeedCore.L4_DiracWilsonMaxwell.wilson_eliminates_all_doublers,
      ``SeedCore.L4_DiracWilsonMaxwell.wilson_doubler_mass_gap]⟩,
  ⟨"Globalny problem początkowy DWM", [.ExternalParameter],
    "Trajektoria istnieje na każdej ustalonej siatce. Świadkowie fal lub wymiany energii mają własne dane początkowe.",
    [], [], [
      ``SeedCore.L4_DiracWilsonWellPosed.maxwell_wave_witness,
      ``SeedCore.L4_DiracWilsonWellPosed.diracMaxwell_global_well_posed,
      ``SeedCore.L4_DiracWilsonWellPosed.coupled_energy_exchange_witness]⟩,
  ⟨"Potencjał w zmiennych BFM", [.ExternalParameter],
    "Wartości λ i v są zadane. Podstawienie blochHiggs zmienia stopień względem amplitudy.",
    [], [evidence80], [
      ``SeedCore.L5_BPSIntegralAndRNAsymptotics.blochHiggs_higgsPotential_eq_bfm]⟩,
  ⟨"Energia radialnego profilu BPS", [.ConditionalSelection],
    "Znormalizowana energia danego profilu nie dowodzi stabilności dynamicznej.",
    [.localization], [evidence80], [
      ``SeedCore.L5_BPSIntegralAndRNAsymptotics.bps_total_energy_eq_one]⟩,
  ⟨"Masa BFM", [.ConditionalSelection, .ExternalParameter],
    "Znak masy wynika z hipotez o profilu i równaniach. Parametry grawitacyjne są wejściem.",
    [], [evidence80], [
      ``SeedCore.L5_BPSIntegralAndRNAsymptotics.bfmMass_pos_of_pos_point]⟩,
  ⟨"Próżnia w rodzinie harmonicznej", [.ConditionalSelection],
    "Zakres to rodzina radialna przy r ≠ 0, A+r ≠ 0 i r−B ≠ 0. Pełny warunek próżni w tej rodzinie wymaga A=B.",
    [], [], [
      ``SeedCore.L5_BPSIntegralAndRNAsymptotics.harmonicFamily_trace_zero,
      ``SeedCore.L5_BPSIntegralAndRNAsymptotics.harmonicFamily_Grr_and_Gthth,
      ``SeedCore.L5_BPSIntegralAndRNAsymptotics.harmonicFamily_full_vacuum_iff]⟩,
  ⟨"Odtworzenie ładunku RN", [.ExternalParameter],
    "Rekonstrukcja dla zadanych danych metryki. Zbieżność solvera EYMH wymaga osobnego sprawdzenia.",
    [], [evidence80], [
      ``SeedCore.L5_BPSIntegralAndRNAsymptotics.rn_charge_recovery_exact]⟩,
  ⟨"Ładunek Bargmanna i projekcja t’Hoofta", [.ConditionalSelection],
    "Ważna jest regularność łączy. Wartość lokalnego strumienia nie przesądza o ruchu rdzenia.",
    [], [evidence38, evidence43], [
      ``SeedCore.L5_BargmannChargeAndTwistedJR.bargmannMonopoleCharge_eq_tHooft,
      ``SeedCore.L5_BargmannPhaseAndBlochFiber.tHooftMonopoleCharge_eq_bargmann_div]⟩,
  ⟨"Symetria skręconego operatora JR", [.ExternalParameter],
    "Wynik widmowy obowiązuje dla konkretnego skręcenia i współczynników.",
    [], [evidence88], [
      ``SeedCore.L5_BargmannChargeAndTwistedJR.jrDiracH_twisted_eigen_symm]⟩,
  ⟨"Osobliwość ładunku Bargmanna", [.UnconditionalCore],
    "Kontrprzykład dla zdegenerowanego łącza nie obala całkowitości w przypadku regularnym.",
    [], [evidence38, evidence43], [
      ``SeedCore.L5_BargmannCounterexampleAndOpticsLink.bargmannMonopoleCharge_nonIntWitness,
      ``SeedCore.L5_BargmannCounterexampleAndOpticsLink.exists_bargmannMonopoleCharge_nonInt]⟩,
  ⟨"Styczna indeksu optycznego i przybliżenie Borna", [.ExternalParameter],
    "Użyto wybranej metryki i orientacji. Odróżnić liniową aproksymację, granicę całki i pełny tor promienia.",
    [], [evidence66], [
      ``SeedCore.L5_BargmannCounterexampleAndOpticsLink.weakOpticalIndex_eq_tangent,
      ``SeedCore.L5_BargmannCounterexampleAndOpticsLink.nordstrom_zero_deflection_and_shapiro,
      ``SeedCore.L5_BargmannCounterexampleAndOpticsLink.deflection_integral_univ,
      ``SeedCore.L5_BargmannCounterexampleAndOpticsLink.paraxial_born_ray_deflection]⟩,
  ⟨"Macierz Blocha i włókno Hopfa", [.UnconditionalCore],
    "Wspólna faza zachowuje macierz. Własności algebraiczne nie wyznaczają potencjału Higgsa.",
    [], [], [
      ``SeedCore.L5_BargmannPhaseAndBlochFiber.blochHiggs_eq_iff_hopf_phase,
      ``SeedCore.L5_BlochHiggsJackiwRebbi.blochHiggs_explicit,
      ``SeedCore.L5_BlochHiggsJackiwRebbi.blochHiggs_hermitian,
      ``SeedCore.L5_BlochHiggsJackiwRebbi.blochHiggs_traceless,
      ``SeedCore.L5_BlochHiggsJackiwRebbi.blochHiggs_sq,
      ``SeedCore.L5_BlochHiggsJackiwRebbi.blochHiggs_hopf_phase_invariant,
      ``SeedCore.L5_BlochHiggsJackiwRebbi.blochHiggs_su2_adjoint_covariant]⟩,
  ⟨"Niestabilność schematu Yee", [.ConditionalSelection, .ExternalParameter],
    "Świadek niestabilności wymaga dopuszczalnego modu i warunków na krok. Nie dotyczy ciągłej dynamiki OneFlow.",
    [], [evidence66], [
      ``SeedCore.L5_CFLInstabilityAndNonlinearFermat.opticalYeeStep_eigenmode_unstable_iter,
      ``SeedCore.L5_CFLInstabilityAndNonlinearFermat.opticalYeeStep_cfl_unstable_even]⟩,
  ⟨"Dywergencja i funkcja Greena na torusie", [.UnconditionalCore],
    "Odwracanie laplasjanu wymaga uwzględnienia składowej stałej. Potencjał ustala się przez normalizację.",
    [], [], [
      ``SeedCore.L5_CoulombAndGreen.discrete_gauss_ostrogradsky,
      ``SeedCore.L5_CoulombAndGreen.gauss_box_flux_eq_enclosed_charge,
      ``SeedCore.L5_CoulombAndGreen.lap_eq_zero_iff_const,
      ``SeedCore.L5_CoulombAndGreen.lap_lapGreen,
      ``SeedCore.L5_CoulombAndGreen.lapGreen_unique,
      ``SeedCore.L5_CoulombAndGreen.lapGreen_self_adj,
      ``SeedCore.L5_CoulombAndGreen.electro_green_energy_identity]⟩,
  ⟨"Energia dipola", [.ExternalParameter],
    "Wartość zależy od q i położenia ładunków. Nie wyznacza widma stanów związanych.",
    [], [], [
      ``SeedCore.L5_CoulombAndGreen.dipole_energy_green_formula]⟩,
  ⟨"Widmo macierzy Diraca–Wilsona", [.ExternalParameter],
    "Hermitowskość i rzeczywistość wartości własnych nie wyznaczają konkretnego widma.",
    [], [], [
      ``SeedCore.L5_CoulombAndGreen.diracWilsonH_eigenvalue_real,
      ``SeedCore.L5_CoulombAndGreen.diracWilsonMat_isHermitian]⟩,
  ⟨"Zakrzywiony operator Jackiwa–Rebbiego", [.ExternalParameter],
    "Metryka, łącza i współczynniki operatora są danymi. Nie utożsamiać tego operatora z globalnym DWM.",
    [], [evidence88], [
      ``SeedCore.L5_CurvedJRAndLandauG2.curvedJrDiracH_uniform_lapse,
      ``SeedCore.L5_CurvedJRAndLandauG2.curvedJrDiracH_hermitian]⟩,
  ⟨"Selekcja g na poziomach Landaua", [.ConditionalSelection, .ExternalParameter],
    "Warunki na poziomy wykorzystują zadany wzór widma. Ustalenie g w jednym modelu nie dowodzi rozszczepienia na kracie JR.",
    [], [evidence88], [
      ``SeedCore.L5_CurvedJRAndLandauG2.landau_lll_independent_of_B_iff_g_eq_two,
      ``SeedCore.L5_CurvedJRAndLandauG2.landau_excited_degeneracy_iff_g_eq_two]⟩,
  ⟨"Przesunięcie Wilsona w modelu Landaua", [.ExternalParameter],
    "Krok i parametr Wilsona są zewnętrzne. Nie zastępuje testu granicy h → 0.",
    [], [evidence88], [
      ``SeedCore.L5_CurvedJRAndLandauG2.landau_g_eff_wilson_shift]⟩,
  ⟨"Globalna granica Bogomolnego", [.ConditionalSelection, .ExternalParameter],
    "Dla radialnych profili obowiązują λ ≥ 0, regularność, zadane granice brzegowe i zbieżność energii. Dolna granica nie zapewnia lokalizacji w czasie.",
    [.localization], [evidence80], [
      ``SeedCore.L5_CurvedJRAndLandauG2.bogomolny_global_ge_one]⟩,
  ⟨"Asymptotyka optyczna RN", [.ConditionalSelection, .ExternalParameter],
    "Granica dalekiego pola korzysta z hipotez asymptotycznych. Nie daje globalnej klasyfikacji metryk.",
    [], [evidence80], [
      ``SeedCore.L5_CurvedJRAndLandauG2.rn_gamma_eff_asymptotic_general,
      ``SeedCore.L5_CurvedJRAndLandauG2.rn_nopt_asymptotic_general]⟩,
  ⟨"Energia i prąd w DWM", [.ExternalParameter],
    "Należy zachować dane tła, ładunku i stanu wskazane w każdej sygnaturze.",
    [], [], [
      ``SeedCore.L5_DiracMaxwellPhysics.emEnergy_uniform_bound,
      ``SeedCore.L5_DiracMaxwellPhysics.singleSpecies_bgZero_forces_zero,
      ``SeedCore.L5_DiracMaxwellPhysics.wilson_diamagnetic_derivative_restFrame,
      ``SeedCore.L5_DiracMaxwellPhysics.wilson_diamagnetic_derivative_vacuum]⟩,
  ⟨"Tożsamość Bianchiego dla strumienia", [.UnconditionalCore],
    "Wynik dotyczy sum z ustaloną orientacją na skończonym torusie.",
    [], [], [
      ``SeedCore.L5_DiracMaxwellPhysics.flux_bianchi_zero]⟩,
  ⟨"Profile i polaryzacje poprzeczne", [.UnconditionalCore],
    "Własności konstrukcji profilu nie wyczerpują widma operatora.",
    [], [], [
      ``SeedCore.L5_DiracMaxwellPhysics.exists_two_indep_transverse_pols,
      ``SeedCore.L5_DiracMaxwellPhysics.profile3D_div_zero,
      ``SeedCore.L5_DiracMaxwellPhysics.profile3D_lap]⟩,
  ⟨"Fale, dyspersja i parzystość w DWM", [.ExternalParameter],
    "Rozwiązanie szczególne, pochodna symbolu i kowariancja są odrębnymi własnościami.",
    [], [], [
      ``SeedCore.L5_DiracMaxwellPhysics.maxwellWave3D_witness,
      ``SeedCore.L5_DiracMaxwellPhysics.fermion_dispersion_deriv2_at_zero,
      ``SeedCore.L5_DiracMaxwellPhysics.photon_dispersion_deriv2_at_zero,
      ``SeedCore.L5_DiracMaxwellPhysics.diracWilsonCurrent_parity_covariant,
      ``SeedCore.L5_DiracMaxwellPhysics.dynamics_parity_covariant]⟩,
  ⟨"Dwa gatunki Diraca", [.ExternalParameter],
    "Obowiązują zadane masy, parametr Wilsona i ładunki dwóch gatunków. Nie utożsamiać z trajektorią jednego gatunku.",
    [], [], [
      ``SeedCore.L5_DiracMaxwellTwoSpecies.twoSpecies_norms_conserved,
      ``SeedCore.L5_DiracMaxwellTwoSpecies.twoSpecies_chargeSwap_symmetry,
      ``SeedCore.L5_DiracMaxwellTwoSpecies.twoSpecies_neutral_gauss_solvable,
      ``SeedCore.L5_DiracMaxwellTwoSpecies.twoSpecies_global_well_posed]⟩,
  ⟨"Tożsamości fazy i wielomianu anomalii", [.UnconditionalCore],
    "Wzory dotyczą zadanych wag i wybranej parametryzacji. Nie ustalają zawartości materii.",
    [], [], [
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Ladunek.quantize,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Ladunek.dependence]⟩,
  ⟨"Siatka ładunków w tle monopola", [.ConditionalSelection, .ExternalParameter],
    "Wymagana jest dodatkowa zgodność fazy i warunki na skale g, ℏ z typu. Samo prawo Gaussa nie kwantuje q.",
    [], [], [
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Ladunek.charge_lattice,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Ladunek.down_quark,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Ladunek.mismatch,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Ladunek.with_monopole]⟩,
  ⟨"Anulowanie anomalii", [.ConditionalSelection],
    "Rozwiązanie dotyczy zadanej parametryzacji i warunków zerowania. Liczba kolorów jest wejściem.",
    [], [], [
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Ladunek.anomaly]⟩,
  ⟨"Osadzenie diagonalne i świadek ładunku", [.UnconditionalCore],
    "Konstrukcja dla zadanej kostki nie dowodzi istnienia trwałej cząstki.",
    [], [evidence38, evidence43], [
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Monopol.su2,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Monopol.inner,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Monopol.regular,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Monopol.lift_charge,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Monopol.unit_charge]⟩,
  ⟨"Sondy regularnych konfiguracji", [.ConditionalSelection],
    "Warunek całkowitości wynika z warunku Probe na wszystkich wskazanych konfiguracjach. Nie jest konsekwencją samej ciągłości.",
    [], [evidence38, evidence43], [
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Monopol.all_probes]⟩,
  ⟨"Warunkowe kwantowanie Diraca", [.ConditionalSelection, .ExternalParameter],
    "Jednoznaczność fazy sondy i niezerowe g₀, ℏ są jawnymi warunkami. Zachować rozróżnienie między sondą a ciągłym ładunkiem klasycznym.",
    [], [evidence38, evidence43], [
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Monopol.probe_lattice]⟩,
  ⟨"Faza zespolona i pierwiastek jedności", [.UnconditionalCore],
    "To rachunek faz. Nie wprowadza samodzielnie grupy koloru do modelu pola.",
    [], [], [
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.freq,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.ang,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.zeroAngle,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.zeroFreq,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.conjPhase,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.endpoint,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.order]⟩,
  ⟨"Droga do centrum SU(3)", [.SeparateGaugeSector],
    "Czynnik SU(3) jest osobny. SU(3) ⊄ SU(2).",
    [], [], [
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.isColor,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.hom,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.unit,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.central_end,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.path_cont]⟩,
  ⟨"Ładunki trypletu i singletu", [.ConditionalSelection, .SeparateGaugeSector],
    "Użyto dodatkowego czynnika SU(3) i wskazanej drogi do centrum. Anomalie mają określoną parametryzację.",
    [], [], [
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.criterion,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.anomaly_and_colour,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.all_colours,
      ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.multiplet]⟩,
  ⟨"Całkowanie numeryczne DWM", [.ExternalParameter],
    "Kontrolowany jest konkretny krok i wymienione niezmienniki. Lokalna zgodność nie dowodzi globalnej zbieżności.",
    [], [], [
      ``SeedCore.L5_DiscreteConsistency.cnStep_hasDerivAt_zero,
      ``SeedCore.L5_DiscreteIntegrator.cnStep_unique,
      ``SeedCore.L5_DiscreteIntegrator.cnStep_local_continuity,
      ``SeedCore.L5_DiscreteIntegrator.cnStep_norm_conserved,
      ``SeedCore.L5_DiscreteIntegrator.strangStep1_gauss_exact,
      ``SeedCore.L5_DiscreteIntegrator.strangStep1_norm_exact,
      ``SeedCore.L5_DiscreteIntegrator.strangStep1_time_reversible,
      ``SeedCore.L5_DiscreteIntegrator.strangStep2_gauss_exact]⟩,
  ⟨"Krok Stranga SU(3)", [.SeparateGaugeSector],
    "Odrębne łącza SU(3) i macierzowe prawo Gaussa. Wynik nie scala układów ewolucji.",
    [], [], [
      ``SeedCore.L5_DiscreteConsistency.strangSU3Step_preserves_su3,
      ``SeedCore.L5_DiscreteConsistency.strangSU3Step_gauss_exact]⟩,
  ⟨"Aproksymacja optyczna i schemat Yee", [.ExternalParameter],
    "Wagi ośrodka i krok należą do modelu. Energia zmodyfikowana i energia fizyczna to różne funkcjonały.",
    [], [evidence66], [
      ``SeedCore.L5_DiscreteOpticalInvariants.opticalIndex_sub_linear_abs_le,
      ``SeedCore.L5_DiscreteOpticalInvariants.opticalYeeStep_shadowEnergy_exact,
      ``SeedCore.L5_DiscreteOpticalInvariants.opticalYeeStep_eigenmode_iter]⟩,
  ⟨"Obserwable cechowania w czterech wymiarach", [.SeparateGaugeSector],
    "Skończona krata euklidesowa z wybraną grupą. Nie dotyczy dynamiki czasu rzeczywistego.",
    [], [evidence55], [
      ``SeedCore.L5_Euclidean4DWilsonMC.wilsonLoopObs4_gauge_invariant,
      ``SeedCore.L5_Euclidean4DWilsonMC.wilsonAction4_gauge_invariant]⟩,
  ⟨"Średnia Boltzmanna", [.SeparateGaugeSector, .ExternalParameter],
    "Miara, sprzężenie i grupa są wejściowe. Własności średniej nie certyfikują algorytmu Monte Carlo.",
    [], [evidence55], [
      ``SeedCore.L5_Euclidean4DWilsonMC.boltzmannAvg_wilsonLoop_gauge_invariant,
      ``SeedCore.L5_Euclidean4DWilsonMC.boltzmannAvg_wilsonLoop_abs_le]⟩,
  ⟨"Iloraz Creutza", [.ConditionalSelection],
    "Wniosek dotyczy założonej postaci obszarowo-obwodowej. Nie dowodzi konfinementu w granicy kontinuum.",
    [], [evidence55], [
      ``SeedCore.L5_Euclidean4DWilsonMC.creutzRatio_area_perimeter_pos]⟩,
  ⟨"Widmo Georgiego–Glashowa i hermitowskość JR", [.ExternalParameter],
    "Sprzężenia i tło Higgsowskie są zadane. Widmo nie wyznacza wartości sprzężeń.",
    [], [], [
      ``SeedCore.L5_GeorgiGlashowSpectrum.ggMassSq_blochHiggs_exact,
      ``SeedCore.L5_GeorgiGlashowSpectrum.ggMassSq_W_bosons_pos,
      ``SeedCore.L5_GeorgiGlashowSpectrum.jrDiracH_blochHiggs_hermitian]⟩,
  ⟨"Niezmienniczość dubletu SU(2)", [.UnconditionalCore],
    "Redukcję do promienia należy oddzielić od wyboru stopnia i położenia minimum.",
    [], [], [
      ``SeedCore.L5_HiggsSelectionAndDerrickScale.Higgs.rotate,
      ``SeedCore.L5_HiggsSelectionAndDerrickScale.Higgs.radial]⟩,
  ⟨"Selekcja wielomianu Higgsa", [.ConditionalSelection],
    "Potrzeba niezmienniczości SU(2) oraz stopnia co najwyżej 4 na osi. To ograniczenie modelowe.",
    [], [], [
      ``SeedCore.L5_HiggsSelectionAndDerrickScale.Higgs.polynomial]⟩,
  ⟨"Selekcja minimum Higgsa", [.ConditionalSelection, .ExternalParameter],
    "Zakłada się ścisłe minimum wewnętrzne N₀ > 0 dla wielomianu w N. Skala minimum i współczynnik pozostają danymi.",
    [], [], [
      ``SeedCore.L5_HiggsSelectionAndDerrickScale.Higgs.classify]⟩,
  ⟨"Potencjał w reprezentacji dołączonej", [.ExternalParameter],
    "Podstawienie blochHiggs daje stopień 8 w amplitudzie przy λ ≠ 0. Stopień 4 w dublecie jest odrębnym założeniem.",
    [], [evidence80], [
      ``SeedCore.L5_HiggsSelectionAndDerrickScale.Higgs.adjoint]⟩,
  ⟨"Skala Derricka–Skyrme’a", [.ExternalParameter],
    "Wybrana rodzina energii zależy od współczynników wejściowych. Jedyne minimum przy zmianie skali nie zamyka trwałej lokalizacji.",
    [.localization], [], [
      ``SeedCore.L5_HiggsSelectionAndDerrickScale.Derrick.derivative,
      ``SeedCore.L5_HiggsSelectionAndDerrickScale.Derrick.balance,
      ``SeedCore.L5_HiggsSelectionAndDerrickScale.Derrick.gap,
      ``SeedCore.L5_HiggsSelectionAndDerrickScale.Derrick.sharp_radius,
      ``SeedCore.L5_HiggsSelectionAndDerrickScale.Derrick.e54]⟩,
  ⟨"Symetrie i brzeg operatora JR", [.ExternalParameter],
    "Zachować konkretne dane i warunek brzegowy. Otwarty brzeg przestrzenny nie oznacza otwartej bramki Lean.",
    [], [evidence88], [
      ``SeedCore.L5_JR3DSymmetriesAnd4DBeta.jrDiracH_chiralParity_anticomm,
      ``SeedCore.L5_JR3DSymmetriesAnd4DBeta.jrDiracH_eigen_symm,
      ``SeedCore.L5_LandauAbsAndHellmannFeynman.openBoxCurvedJrDiracH_hermitian]⟩,
  ⟨"Symetria plakietki euklidesowej", [.SeparateGaugeSector],
    "Osobna krata czterowymiarowa i jej działanie nie dostarczają prawa ewolucji w czasie fizycznym.",
    [], [evidence55], [
      ``SeedCore.L5_JR3DSymmetriesAnd4DBeta.plaquetteAction4_symm]⟩,
  ⟨"Poziomy Landaua z modułem B", [.ExternalParameter],
    "Zachować znak B i właściwą orientację spinu. Warunek g = 2 dotyczy wybranego modelu.",
    [], [evidence88], [
      ``SeedCore.L5_LandauAbsAndHellmannFeynman.landauEnergySqAbs_flip_symm,
      ``SeedCore.L5_LandauAbsAndHellmannFeynman.landauEnergySqAbs_lll_iff_g_eq_two]⟩,
  ⟨"Ładunek kostki i bilans na torusie", [.UnconditionalCore],
    "Lokalny ładunek i całkowity strumień mają różne zakresy. Topologia nie wyznacza ruchu rdzenia.",
    [], [evidence38, evidence43], [
      ``SeedCore.L5_MonopoleBianchiBridge.latticeMonopoleCharge_seedLinkPhase_eq_cubeCharge,
      ``SeedCore.L5_MonopoleBianchiBridge.torusHedgehog_charge_zero_eq_one,
      ``SeedCore.L5_MonopoleBianchiBridge.exists_torus_monopole_forces_antimonopole,
      ``SeedCore.L5_MonopoleChargeBianchi.latticeMonopoleCharge_isInt,
      ``SeedCore.L5_MonopoleChargeBianchi.latticeMonopoleCharge_no_half,
      ``SeedCore.L5_MonopoleChargeBianchi.sum_latticeMonopoleCharge_eq_zero,
      ``SeedCore.L5_MonopoleChargeBianchi.charge_integer,
      ``SeedCore.L5_MonopoleChargeBianchi.cubeCharge_isInt]⟩,
  ⟨"Zero operatora JR w jednym wymiarze", [.ConditionalSelection],
    "Wnioski o jądrze i indeksie wykorzystują hipotezy o profilu. Nie przenosić ich automatycznie do trzech wymiarów.",
    [], [], [
      ``SeedCore.L5_MonopoleBianchiBridge.jr1d_zero_mode_unique,
      ``SeedCore.L5_MonopoleBianchiBridge.jr1d_index_one_summary,
      ``SeedCore.L5_THooftProjectionAndDirac1D.jr1d_dirac_kernel_iff]⟩,
  ⟨"Maxwell w ośrodku i stabilność Yee", [.ExternalParameter],
    "Wagi, widmo przestrzenne i krok są zadane. Kontynuacja do granicy ciągłej wymaga kontroli błędu.",
    [], [evidence66], [
      ``SeedCore.L5_OpticalMaxwellLattice.opticalCurlB_vacuum,
      ``SeedCore.L5_OpticalMaxwellLattice.divergence_opticalCurlB_zero,
      ``SeedCore.L5_OpticalMaxwellLattice.opticalYeeStep_gauss_exact,
      ``SeedCore.L5_OpticalStabilityAndRemainder.shadowEnergy_iter_exact,
      ``SeedCore.L5_OpticalStabilityAndRemainder.opticalYeeStep_cfl_energy_stable,
      ``SeedCore.L5_SharpCFLAndFermatRay.opticalYeeStep_cfl_energy_stable_general,
      ``SeedCore.L5_SharpCFLAndFermatRay.optical_spectral_bound_sharp_even]⟩,
  ⟨"Odrębna dynamika Yang–Millsa SU(3)", [.SeparateGaugeSector],
    "Obiektami są macierze SU(3). Własne prawa Gaussa i energii nie identyfikują tej trajektorii z DWM.",
    [], [], [
      ``SeedCore.L5_SU3YangMillsDynamics.su3YM_energy_conserved,
      ``SeedCore.L5_SU3YangMillsDynamics.su3YM_gauss_conserved,
      ``SeedCore.L5_SU3YangMillsDynamics.su3YM_gauge_covariant,
      ``SeedCore.L5_SU3YangMillsDynamics.su3YM_global_well_posed]⟩,
  ⟨"Pętle Wilsona i normalizacja SU(N)", [.SeparateGaugeSector],
    "Zachować liczbę kolorów, wymiar kraty i normalizację. Rachunek nie rozstrzyga istnienia luki masowej.",
    [], [evidence55], [
      ``SeedCore.L5_SUNConfinementAndOpticalMetric.wilsonLoopNorm4_abs_le_one,
      ``SeedCore.L5_SUNConfinementAndOpticalMetric.wilsonAction4_eq_twoN_mul_std,
      ``SeedCore.L5_WilsonLoopsAndConfinementBase.wilsonLoopObs_gauge_invariant]⟩,
  ⟨"Zmiana skali ilorazu Creutza", [.UnconditionalCore],
    "Niezmienniczość ilorazu nie stanowi dowodu prawa powierzchniowego.",
    [], [evidence55], [
      ``SeedCore.L5_SUNConfinementAndOpticalMetric.creutzRatio_scale_invariant]⟩,
  ⟨"Indeks optyczny i tor Fermata", [.ExternalParameter],
    "Zależność od potencjału i γ należy podawać dla konkretnego modelu. Nie utożsamiać z dowolnym rozwiązaniem EYMH.",
    [], [evidence66], [
      ``SeedCore.L5_SUNConfinementAndOpticalMetric.opticalIndex_hasDerivAt_zero,
      ``SeedCore.L5_SUNConfinementAndOpticalMetric.opticalIndex_gr_double_scalar,
      ``SeedCore.L5_SharpCFLAndFermatRay.fermat_ray_exact_curvature]⟩,
  ⟨"Suma wektorów Ziarna i SL(2,ℂ)", [.UnconditionalCore],
    "Niezmiennik sumy jest wynikiem kinematycznym. Jednostki i skala masy pozostają odrębne.",
    [], [], [
      ``SeedCore.L5_SeedLorentzLinks.seedSum_spatial_sq,
      ``SeedCore.L5_SeedLorentzLinks.minkowski_seedSum_dispersion,
      ``SeedCore.L5_SeedLorentzLinks.two_channels_minkowski,
      ``SeedCore.L5_SeedLorentzLinks.seedSum_spinorAct,
      ``SeedCore.L5_SeedLorentzLinks.invariantSq_SL2C]⟩,
  ⟨"Ograniczenia klasycznych modeli solitonu", [.ExternalParameter],
    "Zachować rozróżnienie gatunków, stacjonarności i wybranego modelu. Te ograniczenia nie rozwiązują otwartej bramki lokalizacji.",
    [.localization], [], [
      ``SeedCore.L5_SolitonNoGo.twoSpecies_continuous_charge_family,
      ``SeedCore.L5_SolitonNoGo.twoSpecies_no_complete_annihilation,
      ``SeedCore.L5_SolitonNoGo.stationary_nonlinear_legendre_virial_defect,
      ``SeedCore.L5_SolitonNoGo.soler_clock_defect_strict_pos]⟩,
  ⟨"Algebra spinu i obrotów", [.UnconditionalCore],
    "Homomorfizm oraz tożsamość Pauliego nie przesądzają o widmie sprzężonego solitonu.",
    [], [], [
      ``SeedCore.L5_SpinMagneticAndNoether.su2ToSO3_mul,
      ``SeedCore.L5_SpinMagneticAndNoether.su2ToSO3_orthogonal,
      ``SeedCore.L5_SpinMagneticAndNoether.su2ToSO3_ker_eq_pm_one,
      ``SeedCore.L5_SpinMagneticAndNoether.pauli_square_g2_identity]⟩,
  ⟨"Sprzężenie Pauliego", [.ExternalParameter],
    "Tożsamość dla zadanych parametrów nie stanowi pomiaru współczynnika g w układzie JR.",
    [], [evidence88], [
      ``SeedCore.L5_SpinMagneticAndNoether.pauli_g2_magnetic_coupling]⟩,
  ⟨"Ciągły spinor najniższego poziomu Landaua", [.ExternalParameter],
    "Zachować B ≠ 0 i bazę Weyla. Stan ciągłego operatora nie certyfikuje kratowej części II etapu 6B.",
    [], [evidence88], [
      ``SeedCore.L5_SpinorLLLAndChiralHF.lllDiracSpinor_spin_eigen,
      ``SeedCore.L5_SpinorLLLAndChiralHF.lllDiracSpinor_diracWilson_eigen]⟩,
  ⟨"Zaburzenie masy i Hellmann–Feynman", [.ExternalParameter],
    "Wzory zależą od danych operatora i rozważanej gałęzi stanów własnych. Wniosek chiralny ma dodatkową hipotezę.",
    [], [evidence88], [
      ``SeedCore.L5_SpinorLLLAndChiralHF.curvedJrDiracH_mass_shift,
      ``SeedCore.L5_SpinorLLLAndChiralHF.hellmann_feynman_curvedJr_mass,
      ``SeedCore.L5_SpinorLLLAndChiralHF.hellmann_feynman_curvedJr_mass_chiral]⟩,
  ⟨"Chiralność a zaburzenie Zeemana", [.ConditionalSelection],
    "Zanik elementu macierzowego wymaga wskazanej jednorodności, antykomutacji i tej samej chiralności. Nie przesądza o wszystkich poprawkach ani o wyniku 6B II.",
    [], [evidence88], [
      ``SeedCore.L5_SpinorLLLAndChiralHF.chiral_zeeman_no_go,
      ``SeedCore.L5_SpinorLLLAndChiralHF.kinetic_perturbation_anticomm_betaAct]⟩,
  ⟨"Projekcja t’Hoofta i resztkowa symetria", [.ConditionalSelection],
    "Uwzględnić warunki regularności i wybrany dublet. Samo przypisanie do protokołu nie identyfikuje reprezentacji.",
    [], [evidence38, evidence43], [
      ``SeedCore.L5_THooftProjectionAndDirac1D.tHooftMonopoleCharge_isInt,
      ``SeedCore.L5_THooftProjectionAndDirac1D.tHooftMonopoleCharge_no_half,
      ``SeedCore.L5_THooftProjectorAndResidualU1.tHooftMonopoleCharge_residual_U1,
      ``SeedCore.L5_THooftProjectorAndResidualU1.tHooft_torusHedgehog_charge_one]⟩,
  ⟨"Relacja konstytutywna Plebańskiego", [.ConditionalSelection],
    "Wymagany jest określony ansatz metryki. Relacja nie konstruuje rozwiązania równań pola.",
    [], [evidence80], [
      ``SeedCore.L5_UnifiedEYMHPlebanski.plebanski_constitutive_exact]⟩,
  ⟨"Radialny Schwarzschild i parametr PPN", [.ExternalParameter],
    "Wartość graniczna wymaga wskazanego zakresu promienia i masy. Nie utożsamiać jej z dowolnym promieniem.",
    [], [evidence80], [
      ``SeedCore.L5_UnifiedEYMHPlebanski.schw_radial_harmonic,
      ``SeedCore.L5_UnifiedEYMHPlebanski.schw_ppn_gamma_exact,
      ``SeedCore.L5_UnifiedEYMHPlebanski.schw_ppn_gamma_tendsto]⟩,
  ⟨"Masa i przesunięcie ku czerwieni EYMH", [.ConditionalSelection, .ExternalParameter],
    "Wymagane są równania profilu i wybrane parametry grawitacyjne. Optyka zależy od tego rozwiązania.",
    [], [evidence80], [
      ``SeedCore.L5_UnifiedEYMHPlebanski.bfmMass_monotone,
      ``SeedCore.L5_UnifiedEYMHPlebanski.bfm_core_redshift]⟩,
  ⟨"Rozkład energii i nasycenie BPS", [.ConditionalSelection],
    "Tożsamość radialna i profil nasycający pozostawiają otwartą stabilność w czasie.",
    [.localization], [evidence80], [
      ``SeedCore.L5_UnifiedEYMHPlebanski.bogomolny_radial_identity,
      ``SeedCore.L5_UnifiedEYMHPlebanski.bps_saturates_bogomolny]⟩,
  ⟨"Ugięcie w słabym polu", [.ExternalParameter],
    "Ustalić znak pochodnej −n, parametr zderzenia i γ. R1 jest testem ugięcia.",
    [], [evidence66], [
      ``SeedCore.L5_WeakFieldOpticsIntegrals.neg_deriv_weakOpticalIndex,
      ``SeedCore.L5_WeakFieldOpticsIntegrals.deflectionIntegral_exact,
      ``SeedCore.L5_WeakFieldOpticsIntegrals.deflectionIntegral_gr_and_scalar]⟩,
  ⟨"Opóźnienie Shapiro", [.ExternalParameter],
    "Stosować pomiar R2. Współczynnik 16/15 z porównania ugięć drugiego rzędu nie opisuje opóźnienia.",
    [], [evidence66], [
      ``SeedCore.L5_WeakFieldOpticsIntegrals.shapiroIntegral_exact,
      ``SeedCore.L5_WeakFieldOpticsIntegrals.shapiroIntegral_asymptotic]⟩,
  ⟨"Warunek zerowania działania plakietki", [.SeparateGaugeSector],
    "Warunek lokalny dla określonych macierzy. Nie określa rozkładu stanów w symulacji.",
    [], [evidence55], [
      ``SeedCore.L6_UnifiedGates.wilsonPlaquetteAction_eq_zero_iff]⟩,
  ⟨"Świadkowie zamkniętej części L6", [.ConditionalSelection],
    "ClosedCoreGates nie zawiera świadka GateV2 ani świadka trwałej lokalizacji.",
    [.continuum, .localization], [], [
      ``SeedCore.L6_UnifiedGates.closedCoreGates_witness]⟩,
  ⟨"Gauss dla ciągłych danych początkowych", [.ExternalParameter],
    "Rozróżnić pierwotne pole i skorygowane contInitEB przy tle 2. Kontrola dotyczy chwili początkowej.",
    [.continuum], [], [
      ``SeedCore.L6_UnifiedGatesV2.no_constant,
      ``SeedCore.L6_UnifiedGatesV2.corrected_gauss]⟩,
  ⟨"Poisson i start B na torusie", [.ExternalParameter],
    "Tło 2h³ i wybrane dane startowe są ustalone. Zachować warunek rozmiaru siatki tam, gdzie występuje w sygnaturze.",
    [.continuum], [], [
      ``SeedCore.L6_UnifiedGatesV2.poissonB_unique,
      ``SeedCore.L6_UnifiedGatesV2.transverse_preserved,
      ``SeedCore.L6_UnifiedGatesV2.harmonic_gauss,
      ``SeedCore.L6_UnifiedGatesV2.mean_exact,
      ``SeedCore.L6_UnifiedGatesV2.explicitPoisson,
      ``SeedCore.L6_UnifiedGatesV2.potentialB_formula,
      ``SeedCore.L6_UnifiedGatesV2.sampledInitEB_eq,
      ``SeedCore.L6_UnifiedGatesV2.exact_start]⟩,
  ⟨"Najbliższy zgodny start B", [.ExternalParameter],
    "Minimum dotyczy linkEnergy(E − sampledInitE), a nie bezwzględnej energii E. Nie daje zbieżności dla t ≠ 0.",
    [.continuum], [], [
      ``SeedCore.L6_UnifiedGatesV2.closest]⟩,
  ⟨"Zbieżność początkowa B", [.ExternalParameter],
    "Zbieżność w t = 0 nie wymaga GateV2. Dodatnie przedziały czasu pozostają otwarte.",
    [.continuum], [], [
      ``SeedCore.L6_UnifiedGatesV2.initial_uniform,
      ``SeedCore.L6_UnifiedGatesV2.initial_uniform_fields]⟩,
  ⟨"Zgodność sekwencji Base i DWM", [.ConditionalSelection, .ExternalParameter],
    "Obiekt Base jest argumentem. Ten wniosek nie tworzy świadka GateV2.",
    [.continuum], [], [
      ``SeedCore.L6_UnifiedGatesV2.lattice_gauss,
      ``SeedCore.L7_OneFlowTrajectory.latticeSeq_iff_one_flow]⟩,
  ⟨"Konsekwencje bramki kontinuum B", [.OpenGate],
    "Konieczny jest argument g typu GateV2. Ograniczenie do podsiatki i rekonstrukcja nie dostarczają świadka.",
    [.continuum], [], [
      ``SeedCore.L6_UnifiedGatesV2.GateV2.toRefinedSubgrid,
      ``SeedCore.L6_UnifiedGatesV2.uniform_cells,
      ``SeedCore.L6_UnifiedGatesV2.GateV2.uniform_reconstruction]⟩,
  ⟨"Komórki i stała rekonstrukcja", [.UnconditionalCore],
    "To własności geometrii lub odczytu. Nie dają zbieżności trajektorii dla dodatnich czasów.",
    [], [], [
      ``SeedCore.L6_UnifiedGatesV2.cellNode_dist,
      ``SeedCore.L6_UnifiedGatesV2.cover,
      ``SeedCore.L6_UnifiedGatesV2.reconstruct_constant]⟩,
  ⟨"Jedna trajektoria DWM", [.ExternalParameter],
    "Wymagany jest zgodny z Gaussem start dla tych samych m, r, q i b. Istnienie na siatce nie zapewnia lokalizacji ani granicy ciągłej.",
    [.continuum, .localization], [], [
      ``SeedCore.L7_OneFlowTrajectory.one_flow]⟩,
  ⟨"Jedna trajektoria DWM ze startem B", [.ExternalParameter],
    "Dla N + 1 ≥ 3 przy m = h, r = q = 1 i b = 2h³. Są to dane modelu. Pełna granica kontinuum i trwała lokalizacja pozostają otwarte.",
    [.continuum, .localization], [], [
      ``SeedCore.L7_OneFlowTrajectory.one_flow_variantB]⟩,
  ⟨"Problem Cauchy’ego dla neutralnego źródła", [.ExternalParameter],
    "Wniosek łączy minimalny start i dynamikę dla ustalonych danych. Nie jest tezą o korekcie próbki wariantu B.",
    [], [], [
      ``SeedCore.L7_SeedUniverse.diracMaxwell_neutral_cauchy_problem]⟩,
  ⟨"Zbiór świadectw na siatce", [.ExternalParameter],
    "Wspólne zestawienie nie utożsamia sektorów z jedną trajektorią. Oba otwarte świadectwa pozostają poza wynikiem.",
    [.continuum, .localization], [], [
      ``SeedCore.L7_SeedUniverse.canonicalSeedUniverse,
      ``SeedCore.L7_SeedUniverse.box240SeedUniverse_complete]⟩,
  ⟨"Zmiana reprezentacji", [.UnconditionalCore],
    "Izometrie i równoważności indeksowania nie identyfikują odmiennych równań ewolucji.",
    [], [], [
      ``SeedCore.L8_LegacyCompat.box240EquivSites_stepX,
      ``SeedCore.L8_LegacyCompat.box240EquivSites_stepY,
      ``SeedCore.L8_LegacyCompat.box240EquivSites_stepZ,
      ``SeedCore.L8_LegacyCompat.seedPairEquivFin2_isometry,
      ``SeedCore.L8_LegacyCompat.diracSpinorEquivFin4_isometry]⟩,
  ⟨"Baza Weyla i symbol Diraca", [.ExternalParameter],
    "Równość po zmianie bazy zachowuje zadane m i p.",
    [], [], [
      ``SeedCore.L8_LegacyCompat.weylToDiracBasis_diracSymbol]⟩,
  ⟨"Prefiks rejestru Fali 30A i granica ról", [.UnconditionalCore],
    "Liczba 51 dotyczy zachowanego prefiksu 30A. Liczba 55 dotyczy prefiksu 30B. Każda wersja ma oddzielną kartę liczności i zachowuje rozdział ról.",
    [], [], [
      ``SeedCoreV2Registry.proof_boundary,
      ``SeedCoreV2Registry.module_count]⟩,
  ⟨"Równoważność dwóch zapisów otwartych problemów", [.OpenGate],
    "Równoważność zdań o Nonempty nie dostarcza żadnego z obu świadków.",
    [.continuum, .localization], [], [
      ``SeedCoreV2Registry.open_goals]⟩,
  ⟨"R06 · Cięciwa i wspólna faza", [.UnconditionalCore],
    "Promień zachowuje skalę N. Odczyty równoważne oznaczają wspólną fazę modułu jeden, z osobną klasą zera. Współrzędne są uporządkowane jako X, Im C, Re C.",
    [], [], [
      ``SeedCore.L0_RayActionAndPhaseSymmetry.chord_interval,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.chord_hermitian,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.unit_chord,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.chord_isometry,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.chord_zero_iff,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.ray_iff_phase,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.coordinate_conventions]⟩,
  ⟨"R06 · Dwie gałęzie działania na promieniach", [.ConditionalSelection],
    "Zachowanie N oraz interwału wszystkich par łączymy z jednym zadanym obrotem C. Gałąź jest globalna. Faza podniesienia do amplitud może zależeć od stanu.",
    [], [], [
      ``SeedCore.L0_RayActionAndPhaseSymmetry.two_branches,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.admissible_Q,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.full_wedge_excludes_F,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.full_wedge_forces_Q]⟩,
  ⟨"R07 · Odbicie i obrót na amplitudach", [.UnconditionalCore],
    "F sprzęga zespolony klin Ω i zachowuje interwał 4‖Ω‖². Zachowanie całej Ω byłoby mocniejszym warunkiem. Identyczność dwóch kroków dotyczy konkretnego F.",
    [], [], [
      ``SeedCore.L0_RayActionAndPhaseSymmetry.J_commutes,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.F_twice,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.F_wedge,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.F_interval,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.admissible_F,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.wedge_i,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.iterate_Q]⟩,
  ⟨"R83 · Orientacja i zerowa oś", [.UnconditionalCore],
    "Stosujemy potrójny iloczyn hermitowski z ustaloną kolejnością. Wyznacznik trzech różnic i orientacja trzech wektorów od zera są różnymi odczytami.",
    [], [], [
      ``SeedCore.L0_RayActionAndPhaseSymmetry.triple_volume,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.locked_state,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.zero_axis,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.locked_stays_flat]⟩,
  ⟨"R84 · Ścisła symetria zamiany amplitud", [.ConditionalSelection],
    "Wystarcza zachowanie punktu stałego zamiany w podanej klasie. Po projekcji promieni znika znak minus w F, więc przemienność po projekcji nie daje tej selekcji.",
    [], [], [
      ``SeedCore.L0_RayActionAndPhaseSymmetry.swap_forces_Q,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.fixed_axis_flat,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.exact_swap_excludes,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.F_swap]⟩,
  ⟨"R41 · Warunkowy wybór kosztu różnicy", [.ConditionalSelection, .ExternalParameter],
    "Jedna zespolona składowa w jednej ramce. Ćwierćobrót różnicy wymusza izotropię w klasie kwadratowej. Niezerowy koszt 0 → 1 zapewnia dodatnią skalę przy nieujemności. Jej wartość pozostaje dowolna.",
    [], [], [
      ``SeedCore.L0_RayActionAndPhaseSymmetry.quad_shape,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.quad_positive,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.common_phase_quarter,
      ``SeedCore.L0_RayActionAndPhaseSymmetry.quad_counterexample]⟩,
  ⟨"R14 · Autonomiczne etykiety i idempotenty", [.ConditionalSelection],
    "Na cyklu dodatniej długości wymagamy przewidywalności, niezależności osiągalnych wartości oraz jednoznacznego odtwarzania chwili. Nierozkładalność dotyczy etykiety cyklu.",
    [], [], [
      ``SeedCore.L1_GeometricExtremaToClock.Channels.split_idempotent,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.autonomy_iff,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.indivisible_iff_primary,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.primary_iff,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.forced_axis]⟩,
  ⟨"R14 · Pełne rodziny i długości kanałów", [.ConditionalSelection],
    "Warunek Complete klasyfikuje pełną rodzinę przez czynniki pierwsze i ich pełne potęgi. Liczność kanałów nie wyznacza liczby wymiarów przestrzeni fizycznej.",
    [], [], [
      ``SeedCore.L1_GeometricExtremaToClock.Channels.complete_iff,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.encoding,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.isolated_step,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.length_forced,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.period_iff,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.axes_forced,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.no_equal_lengths,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.exists_complete,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.range_card,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.observed_lengths,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.product_lengths]⟩,
  ⟨"R22 · Rozróżnialność przeciwnych kroków", [.ConditionalSelection],
    "Trzy niepodzielne etykiety przy pełnym rozkładzie. Rozróżnianie zwrotów wymaga długości większej od dwóch. Minimum wynosi 60 z tym warunkiem oraz 30 bez niego. Nie trzeba zakładać ekstremów geometrycznych.",
    [], [], [
      ``SeedCore.L1_GeometricExtremaToClock.Channels.oriented_iff,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.oriented_product_minimum,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.shortest_oriented,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.shortest,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.all_oriented_iff,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.three_oriented_iff,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.oriented_sixty,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.oriented_minimum,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.unoriented_minimum]⟩,
  ⟨"R30 i R81 · Dolna granica przy trzech kanałach", [.ConditionalSelection],
    "Po uzyskaniu czynnika 12 trzeci dzielnik pierwszy ma co najmniej 5. Granica 60 nie implikuje 60 ∣ n. Przypadek 84 wyklucza ten wniosek, a 105 oddziela orientację od warunku geometrycznego.",
    [], [], [
      ``SeedCore.L1_GeometricExtremaToClock.Channels.third_prime,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.first_three,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.first_three_labels,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.sixty_witness,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.first_three_minimum,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.eighty_four,
      ``SeedCore.L1_GeometricExtremaToClock.Channels.one_hundred_five]⟩,
  ⟨"R24 · Ekstremum orientacji trójki", [.ConditionalSelection, .ExternalParameter],
    "Dla jednostkowego stanu i 0 < t < π/2 maksimum pętli wybiera ramę trzech wektorów od środka, t = π/3 oraz 3X² = 1. Kryterium maksimum jest zadane.",
    [], [], [
      ``SeedCore.L1_GeometricExtremaToClock.frame_iff,
      ``SeedCore.L1_GeometricExtremaToClock.maximal_frame,
      ``SeedCore.L1_GeometricExtremaToClock.attainment]⟩,
  ⟨"R26 · Wyznacznik i sześć cięciw czworościanu", [.ConditionalSelection, .ExternalParameter],
    "Stosujemy jednostkowe stany. Ostre ograniczenie dotyczy wyznacznika trzech różnic. Geometryczna objętość czworościanu jest jego modułem podzielonym przez sześć.",
    [], [], [
      ``SeedCore.L1_GeometricExtremaToClock.volume_bound,
      ``SeedCore.L1_GeometricExtremaToClock.tetrahedron,
      ``SeedCore.L1_GeometricExtremaToClock.volume_attained]⟩,
  ⟨"R27 i R28 · Dwa maksima lub cztery interwały", [.ConditionalSelection, .ExternalParameter],
    "Wspólny start o N = 1 i dwa odstępy na trajektorii F. W klasyfikacji przyjmujemy kąt π/n, n > 0, 2p ≤ n i 2q ≤ n. Chodzi o dokładne równości.",
    [], [], [
      ``SeedCore.L1_GeometricExtremaToClock.classification,
      ``SeedCore.L1_GeometricExtremaToClock.one_archive,
      ``SeedCore.L1_GeometricExtremaToClock.common_extremum_iff]⟩,
  ⟨"R29 i R30 · Minima w rodzinie próbkowanej", [.ConditionalSelection, .ExternalParameter],
    "Kąt π/n i krótkie odstępy. Okres mierzymy na wskazówce C. Dla dolnej granicy 60 potrzebny jest warunek trzech kanałów. Amplitudy mogą mieć inny okres.",
    [], [], [
      ``SeedCore.L1_GeometricExtremaToClock.sampled_order,
      ``SeedCore.L1_GeometricExtremaToClock.clock_12_and_60,
      ``SeedCore.L1_GeometricExtremaToClock.first_sampled_clock,
      ``SeedCore.L1_GeometricExtremaToClock.first_three]⟩,
  ⟨"R70 · Wybór gałęzi na promieniach", [.ConditionalSelection, .ExternalParameter],
    "Klasa zachowuje N i interwały wszystkich par przy ustalonym obrocie C. Dla klasyfikacji odstępów wymagane są π/n i krótkie próbkowanie. Dowód nie ustala fazy amplitud.",
    [], [], [
      ``SeedCore.L1_GeometricExtremaToClock.best_iff,
      ``SeedCore.L1_GeometricExtremaToClock.all_records,
      ``SeedCore.L1_GeometricExtremaToClock.admissible_bounds,
      ``SeedCore.L1_GeometricExtremaToClock.volume_selects]⟩,
  ⟨"R79 · Od dwóch ekstremów do rzędów 4 i 3", [.ConditionalSelection, .ExternalParameter],
    "Dopuszczalny stały krok, jednostkowy stan, dwa dokładne maksima. Nie zakładamy okresowości ani wymierności kąta. Niezerowa objętość wyklucza Q. Wniosek o okresie dotyczy C.",
    [], [], [
      ``SeedCore.L1_GeometricExtremaToClock.score_bound,
      ``SeedCore.L1_GeometricExtremaToClock.forces_quarter,
      ``SeedCore.L1_GeometricExtremaToClock.forces_third,
      ``SeedCore.L1_GeometricExtremaToClock.return_forced,
      ``SeedCore.L1_GeometricExtremaToClock.least_dial_period,
      ``SeedCore.L1_GeometricExtremaToClock.live_dial_hypotheses]⟩,
  ⟨"R81 · Minimalny okres przy trzech etykietach", [.ConditionalSelection, .ExternalParameter],
    "Oprócz dwóch ekstremów wymagamy trzech niezależnych nierozkładalnych kanałów. Daje to minimum 60. Podzielność przez 60 wymaga dodatkowego 5 ∣ ord ζ. Orbita 84 spełnia oba ekstrema bez tego czynnika.",
    [], [], [
      ``SeedCore.L1_GeometricExtremaToClock.three_labels,
      ``SeedCore.L1_GeometricExtremaToClock.multiple_of_sixty,
      ``SeedCore.L1_GeometricExtremaToClock.minimum_sixty,
      ``SeedCore.L1_GeometricExtremaToClock.orbit_eighty_four]⟩,
  ⟨"R82 · Osiągalność minimum i tolerancja", [.ConditionalSelection, .ExternalParameter],
    "Minimum 12 jest osiągalne w klasie dopuszczalnej, 60 po dodaniu trzech kanałów. Kąt π/60 + π√2/10¹⁵ daje odczyty bliższe od 10⁻¹⁰ do ekstremów bez dokładnego powrotu C.",
    [], [], [
      ``SeedCore.L1_GeometricExtremaToClock.minimum_twelve,
      ``SeedCore.L1_GeometricExtremaToClock.free_minimum,
      ``SeedCore.L1_GeometricExtremaToClock.precise_witness,
      ``SeedCore.L1_GeometricExtremaToClock.no_return_irrational,
      ``SeedCore.L1_GeometricExtremaToClock.irrational_tolerance]⟩,
  ⟨"R34 · Znak na jednej orbicie", [.ConditionalSelection, .ExternalParameter],
    "Jeden stan, krok Q i niezerowe C przy porównaniu powrotów. Odczyt niewrażliwy na znak scala oba przypadki. Zmiana znaku po n krokach dotyczy próbkowania π/n.",
    [], [], [
      ``SeedCore.L2_DirectionHistoryMemory.two_at_dial,
      ``SeedCore.L2_DirectionHistoryMemory.flip_at_lap,
      ``SeedCore.L2_DirectionHistoryMemory.no_invariant_bit,
      ``SeedCore.L2_DirectionHistoryMemory.no_four_writes]⟩,
  ⟨"R72 · Dekoder całej historii kierunków", [.ConditionalSelection],
    "Dowolne przygotowania ze wspólnymi N i C, ten sam ciąg kroków zachowujących N i interwały wszystkich par. Dekoder ogląda wyłącznie kierunki. Każdy krok może być inny. Dla stanu zerowego normalizacja zwraca zero.",
    [], [], [
      ``SeedCore.L2_DirectionHistoryMemory.record_rigid,
      ``SeedCore.L2_DirectionHistoryMemory.at_most_two_records,
      ``SeedCore.L2_DirectionHistoryMemory.history_factors,
      ``SeedCore.L2_DirectionHistoryMemory.no_two_bits_on_history,
      ``SeedCore.L2_DirectionHistoryMemory.unit_direction,
      ``SeedCore.L2_DirectionHistoryMemory.normalized_no_two_bits]⟩,
  ⟨"R72 · Cztery słowa po pominięciu interwału", [.ConditionalSelection],
    "Jedna reguła czyta fazę reprezentanta. Zachowuje N i C, lecz zmienia interwał pary z 0 do 64. Dla N = 5, C = −3 znaki osi X w chwilach 0 i 1 kodują cztery słowa, również po normalizacji.",
    [], [], [
      ``SeedCore.L2_DirectionHistoryMemory.switch_preserves,
      ``SeedCore.L2_DirectionHistoryMemory.fixed_preparation,
      ``SeedCore.L2_DirectionHistoryMemory.four_words,
      ``SeedCore.L2_DirectionHistoryMemory.interval_failure,
      ``SeedCore.L2_DirectionHistoryMemory.switch_separates,
      ``SeedCore.L2_DirectionHistoryMemory.four_words_counterexample,
      ``SeedCore.L2_DirectionHistoryMemory.normalized_four_words]⟩,
  ⟨"29.a · Symbol magnetyczny na całym włóknie", [.UnconditionalCore],
    "Torus o dodatnich okresach, jednostkowe wagi i krok przestrzenny. Dla przedniej różnicy d dywergencja ma symbol −d†. Operator magnetyczny ma blok sI − dd†, z dodatnim laplasjanem.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.modeOf_index,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.block_apply,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.forward_modeOf,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.forward_eq_zero_iff,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.forward_normSq,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.symbolSq_modeOf,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.omega_sq,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.symbolSq_pos,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.divTest_forward,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.block_trace,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.magnetic_variation,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.diagonal_block,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.trace_law,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.profile_divergence,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.full_symbol,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.variation_symbol]⟩,
  ⟨"29.a · Wariacja całkowitej energii DWM", [.ExternalParameter],
    "Dla zerowego spinora człony z materią znikają. Wybrana energia obiegów i jej waga są składnikami modelu. Dowód działa przy zadanych parametrach materii.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.vacuum_total_variation]⟩,
  ⟨"29.a · Analiza i synteza na kracie", [.UnconditionalCore],
    "Współczynniki analizy sumują ze sprzężonym charakterem, bez dzielenia przez liczbę modów. Synteza odtwarza pole z jawnym czynnikiem liczności.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.coefficient_diff,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.coefficient_electro,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.coefficient_divergence,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.coefficient_lap,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.coefficients_magnetic,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.fourier_synthesis]⟩,
  ⟨"29.b · Dwie polaryzacje zespolone", [.UnconditionalCore],
    "Dwie polaryzacje to wymiar jądra d† nad ℂ przy niezerowej klasie reszt. Po wzięciu części rzeczywistej trzeba uwzględnić obie kwadratury i mody samosprzężone.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.transverse_iff,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.both_quadratures,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.block_transverse,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.block_on_transverse,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.block_kernel_iff,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.nonzero_eigenpair_iff,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.transverse_finrank,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.two_seed_polarizations,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.normalized_exists,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.profile_eigen]⟩,
  ⟨"29.b · Dyspersja próżniowa i granica długofalowa", [.UnconditionalCore],
    "Kąty poszczególnych osi są określone z dokładnością do 2πℤ. Granica stosunku ω/|ξ| dotyczy niezerowych modów z |ξ|² → 0. Nie rozstrzyga o prędkości grupowej ani pełnej granicy kontinuum.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.waveNum_represents,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.symbol_representative,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.directional_error,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.dispersion_bound,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.long_wave_limit]⟩,
  ⟨"29.b · Fala i ewolucja ciągła w czasie", [.ExternalParameter],
    "W zadanym sektorze próżniowym DWM materia i tło są zerowe. Polaryzacja należy do jądra d†. To fala na kracie z ciągłym czasem.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.with_flow]⟩,
  ⟨"29.b · Krok ewolucji próżniowej", [.ExternalParameter],
    "Przy wagach jednostkowych dwie amplitudy poprzeczne tego samego modu spełniają rekurencję o współczynniku 2 − h²s. Tożsamość dla kroku h sama nie gwarantuje stabilności.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.amplitude_recurrence,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.vacuum_step_eq,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.transverse_iterate,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.transverse_recurrence]⟩,
  ⟨"29.b · Faza kroku i przypadek graniczny", [.ConditionalSelection, .ExternalParameter],
    "Dla h > 0 i s ≥ 0 rzeczywista faza istnieje przy h√s ≤ 2. Wybrana gałąź częstotliwości używa arcsin. Na brzegu h√s = 2 możliwy jest liniowy wzrost pola.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.step_frequency,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.real_frequency_iff,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.critical_step_growth]⟩,
  ⟨"29.c · Najmniejsza dodatnia częstość", [.UnconditionalCore],
    "Zerowy mod oddzielamy od widma dodatniego. Na sześcianie okresowym N³ dla N ≥ 2 minimum wynosi 2 sin(π/N) i zanika dla N → ∞. Wynik dotyczy próżni i ciągłego czasu.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.constant_sector,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.omega_pos_iff,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.cube_first,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.cube_lower_bound,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.cube_minimum,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.cube_two,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.cube_no_gap,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.positive_spectrum_iff,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.cube_spectral_minimum]⟩,
  ⟨"29.d · Jeden impuls poprzeczny", [.ConditionalSelection],
    "Ustalony impuls z różnic delty w początku. Dla zerowej składowej m_z czytamy z, w przeciwnym razie x. Mod stały pozostaje niewidoczny. Nie ma gwarancji odporności na szum.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.pulse_transverse,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.coefficient_pin,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.pulse_read_z,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.pulse_read_x,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.pulse_detects_iff,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.pulse_constant_zero,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.pulse_flux_ne]⟩,
  ⟨"29.d · Odpowiedź i wyłączenie obu półkroków", [.ConditionalSelection, .ExternalParameter],
    "Stan próżniowy z E = 0. Odpowiedź impulsu jest niezerowa dokładnie przy m ≠ 0 i h ≠ 0. Wyłączenie lub zmiana znaku obu półkroków to oddzielne testy operatora.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.pulse_admissible,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.split_step_unit,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.magnetic_off_frozen,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.zero_step,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.vacuum_response,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.pulse_signal,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.pulse_signal_ne_iff,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.pulse_controls]⟩,
  ⟨"29.e · Liniowa odpowiedź przy ustalonym tle", [.ConditionalSelection, .ExternalParameter],
    "Zadany model kontaktowy i jednorodne tło dwuskładnikowe. T² to odczyt pochodnej siły, potencjalnie ze znakiem. O jest osobną kalibracją. Nie jest to pełna ewolucja materii DWM.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.uniform_current,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.fixed_force_derivative,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.orientation_eq,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.orientation_ne_iff,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.transverseSq_eq]⟩,
  ⟨"29.e · Identyfikacja kwadratu ładunku", [.ConditionalSelection, .ExternalParameter],
    "Wspólny mod i normalizacja F(a,0) = 1, dwie różne gęstości oraz osobne O = κs ≠ 0 dają q² = Ks/(2O). Znak q pozostaje nieoznaczony. Przy κ = 0 nawet różne kwadraty mogą dać identyczne dane.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.two_density_fit,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.recover_charge_sq,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.sign_blind,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.charge_ambiguity_iff,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.zero_orientation_counterexample,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.sign_counterexample]⟩,
  ⟨"26.a · Zewnętrzny profil sferyczny", [.ConditionalSelection, .ExternalParameter],
    "Na r > R ≥ 0 przyjmujemy zerową pochodną strumienia r²Φ′, zanik Φ w nieskończoności i dodatnie Φ′ w jednym punkcie. Stąd Φ = −a/r dla jednego a > 0 na profil. Wartość a i pochodzenie masy pozostają zewnętrzne.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.exterior,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.two_laws,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.exterior_index]⟩,
  ⟨"27.c · Nadwyżka drogi optycznej i pochodna po b", [.ConditionalSelection, .ExternalParameter],
    "Pierwszy rząd na prostych przy b > 0, stałych γ, GM oraz L. Pochodna cΔt całkuje +∂ᵦn, zaś ugięcie SEED całkuje −∂ᵦn. Granicę L → ∞ bierzemy dla pochodnej przy γ = 1.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.delay,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.delay_slope,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.signed_gradient,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.unit_gamma,
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.slope_limit]⟩,
  ⟨"27.c · Pochodna ugięcia po b", [.ConditionalSelection, .ExternalParameter],
    "Osobna pochodna całki ugięcia L5 przy b > 0 i stałych γ, GM, L. Droga odniesienia jest prostą. Nie wyprowadzamy trajektorii zakrzywionej ani poprawek wyższego rzędu.",
    [], [], [
      ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.deflection_slope]⟩,
  ⟨"Rejestr Fali 30B · 55 modułów rdzenia", [.UnconditionalCore],
    "Lista 30B rozszerza 51 wpisów bazowych o cztery moduły. Liczność modułów nie jest liczbą twierdzeń ani certyfikatem połączenia sektorów.",
    [], [], [
      ``SeedCoreV2Registry.Wave30B.module_count]⟩,
  ⟨"Ziarno i rzeczywiste współrzędne sfery", [.UnconditionalCore],
    "Dwie amplitudy zapisujemy w kolejności Re u₁, Im u₁, Re u₂, Im u₂. Kwadrat normy jest sumą kwadratów czterech współrzędnych. Identyfikacja z S³ wymaga normSq u = 1.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.r4ToSeed_seedToR4,
      ``SeedCore.L5_FockSphereAndMadelungBounds.seedToR4_r4ToSeed,
      ``SeedCore.L5_FockSphereAndMadelungBounds.seedToR4_normSq,
      ``SeedCore.L5_FockSphereAndMadelungBounds.onS3_iff]⟩,
  ⟨"K31 · Jeden biegun południowy", [.UnconditionalCore],
    "Na sferze warunek u₄ = −1 wymusza trzy zera. W zapisie amplitud wykluczony punkt to (0,−i). Warunek na czwartą współrzędną wymaga równania sfery.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.southPole_onS3,
      ``SeedCore.L5_FockSphereAndMadelungBounds.southPole_iff,
      ``SeedCore.L5_FockSphereAndMadelungBounds.seed_off_pole_iff,
      ``SeedCore.L5_FockSphereAndMadelungBounds.southPole_seed]⟩,
  ⟨"E142 · Rzut Focka i czynnik konforemny", [.ExternalParameter],
    "Skala p₀ > 0 jest zewnętrzna. Rzut daje punkt jednostkowy z 1 + u₄ > 0 przy każdym skończonym pędzie. Nie określa poziomów energii.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.fockDenom_pos,
      ``SeedCore.L5_FockSphereAndMadelungBounds.fockForward_onS3,
      ``SeedCore.L5_FockSphereAndMadelungBounds.fock_conformal_factor,
      ``SeedCore.L5_FockSphereAndMadelungBounds.fock_fourth_gt_neg_one]⟩,
  ⟨"K31 · Dziedzina odwrotności", [.ExternalParameter],
    "Odwrotność p₀u₁₋₃/(1+u₄) wymaga u₄ ≠ −1. Tożsamość mianownika zachodzi dla dowolnej skali na tej dziedzinie. Oba złożenia sprawdzamy przy p₀ > 0.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.fockInverse_fockForward,
      ``SeedCore.L5_FockSphereAndMadelungBounds.fockInverse_denom,
      ``SeedCore.L5_FockSphereAndMadelungBounds.fockForward_fockInverse]⟩,
  ⟨"E142 · Jednoznaczność i pełny obraz Focka", [.ExternalParameter],
    "Dla p₀ > 0 obraz to S³ bez (0,0,0,−1). Każdy punkt obrazu ma dokładnie jeden przeciwobraz. Geometria nie wyprowadza operatora Schrödingera ani Diraca, widma wodoru czy dynamiki orbitali.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.fock_omits_southPole,
      ``SeedCore.L5_FockSphereAndMadelungBounds.fock_range,
      ``SeedCore.L5_FockSphereAndMadelungBounds.fock_unique_preimage,
      ``SeedCore.L5_FockSphereAndMadelungBounds.fock_seed_iff]⟩,
  ⟨"E142 · Degeneracja przy zerowej skali", [.ExternalParameter],
    "Przy p₀ = 0 różne niezerowe pędy trafiają w biegun. Przykład wyklucza rozszerzenie bijekcji na zerową skalę.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.fock_zero_scale]⟩,
  ⟨"E142 · Orientacja osi Y w SEED", [.ExternalParameter],
    "Wejściem rzutu jest kierunek (X, Im C, Re C). Skala dodatnia zachowuje znak Y. Dla pary (1,i) mamy Y = +2 i przy p₀ = 2 druga współrzędna obrazu wynosi +1.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.fock_orientation,
      ``SeedCore.L5_FockSphereAndMadelungBounds.fock_positive_axis]⟩,
  ⟨"Cięciwa amplitud w czterech wymiarach", [.UnconditionalCore],
    "Używamy euklidesowej sumy kwadratów w ℝ⁴. Przejście do wzoru 2 − 2u·v wymaga dwóch punktów sfery. Odczyt Hopfa w ℝ³ pomija wspólną fazę.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.chordSq4_onS3,
      ``SeedCore.L5_FockSphereAndMadelungBounds.chordSq4_seed]⟩,
  ⟨"E142 · Cięciwa i dwa czynniki skali", [.ExternalParameter],
    "Oba pędy korzystają z tej samej dodatniej skali p₀. Równość obejmuje p = q. Jest podstawą geometryczną analizy jądra Coulomba, bez rozstrzygania widma wodoru i kryterium 31.b.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.fock_chord_sq,
      ``SeedCore.L5_FockSphereAndMadelungBounds.fock_chord_factors]⟩,
  ⟨"E144 · Klucz Madelunga", [.UnconditionalCore],
    "Najpierw porównujemy n + ℓ, następnie n. Własności samego klucza zachodzą dla wszystkich par liczb naturalnych.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.keyLE_antisymm,
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.keyLT_iff_not_keyLE]⟩,
  ⟨"E144 · Rozdzielenie kolejnych powłok", [.ExternalParameter],
    "Dla k = n + ℓ od 2 wzwyż wystarcza oszacowanie przy ε < 1. Pierwszą powłokę porównujemy osobno. Globalne rozdzielenie wymaga odpowiedniego przedziału dla ε.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.correction_bound,
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.shell_separation]⟩,
  ⟨"E144 · Porządek i jednoznaczność wag", [.ExternalParameter],
    "Waga wynosi −1/k² + εn/k⁴ dla k = n + ℓ. Przejście między relacjami ≤ i < jest logiczne. Zgodność z kluczem i wykluczenie remisów wynikają z ostrych ograniczeń ε.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.strict_iff,
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.weight_le_iff,
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.weight_lt_iff,
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.weight_eq_iff]⟩,
  ⟨"E144 · Ostre zakresy bez limitu powłok", [.ExternalParameter],
    "Dla n ≥ 1 i ℓ ≥ 0 zakres wynosi 0 < ε < 4/5. Po ograniczeniu do ℓ < n wynosi 0 < ε < 6/7. To arytmetyka zadanej wagi. Widmo wodoru i 31.b pozostają otwarte.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.sharp,
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.full,
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.strict_sharp]⟩,
  ⟨"E144 · Ograniczenie do indeksów ℓ < n", [.ConditionalSelection, .ExternalParameter],
    "Wybór dziedziny ℓ < n jest dodatkowym warunkiem modelu. Różnicę daje dokładnie 4/5 ≤ ε < 6/7. Nie wyprowadzamy ekranowania wieloelektronowego ani energii jonizacji. Kryterium 31.b pozostaje otwarte.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.physical_indices,
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.physical_only]⟩,
  ⟨"E144 · Wystarczające zakresy parametru", [.ExternalParameter],
    "Dla ε > 0 wystarczy ε ≤ 3/4 albo ε ≤ 1/(2N³) przy N ≥ 1. Wartości końcowe są tu dopuszczalne. N ogranicza parametr, liczba powłok pozostaje dowolna.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.three_quarters,
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.inverse_cube]⟩,
  ⟨"E144 · Dokładne remisy i zmiana znaku", [.ExternalParameter],
    "Przy ε = 0 remisują (2,1) i (3,0). Na górnym krańcu z (1,0) remisuje (1,1) przy 4/5 albo (2,0) przy 6/7. Po przekroczeniu właściwego progu kolejność tej pary się odwraca.",
    [], [], [
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.zero_tie,
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.four_fifths_tie,
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.six_sevenths_tie,
      ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.reversed_outside]⟩,
  ⟨"Rejestr Fali 30C · 56 modułów rdzenia", [.UnconditionalCore],
    "Lista 30C rozszerza zachowane prefiksy 51 i 55 o jeden moduł warstwy L5. Równość dotyczy liczby wpisów w rejestrze. Pytanie 31.b nie otrzymuje przez to dowodu.",
    [], [], [
      ``SeedCoreV2Registry.Wave30C.module_count]⟩,
  ⟨"07.b · K07 · Zamiana równych stanów i znak klina", [.UnconditionalCore],
    "Zamiana równych wartości pozostawia całe pole bez zmian. Niezerowa wartość wyklucza zmianę globalnego znaku. Antysymetria Ω dotyczy formy klinowej. Sama transpozycja nie daje statystyki fermionowej.",
    [], [], [
      ``SeedCore.L0_HilbertExchangeAndFlavorBounds.equal_swap,
      ``SeedCore.L0_HilbertExchangeAndFlavorBounds.swap_wedge]⟩,
  ⟨"10.a · K10 · Nakładanie się dwóch promieni", [.UnconditionalCore],
    "Używamy iloczynu hermitowskiego w ℂ² i kwadratu jego modułu. Przy odczycie geometrycznym obowiązuje kolejność (X, Im C, Re C).",
    [], [], [
      ``SeedCore.L0_HilbertExchangeAndFlavorBounds.Channels.lagrange,
      ``SeedCore.L0_HilbertExchangeAndFlavorBounds.Channels.overlap_bloch]⟩,
  ⟨"10.a · K10 · Ostre ograniczenie dla trzech promieni", [.UnconditionalCore],
    "Dla trzech jednostkowych par z ℂ² co najmniej jeden kwadrat modułu iloczynu wynosi co najmniej 1/4. Trzy współpłaszczyznowe kierunki osiągają równość. Wykluczone są trzy lokalne wzajemnie ortogonalne smaki w tej przestrzeni.",
    [], [], [
      ``SeedCore.L0_HilbertExchangeAndFlavorBounds.Channels.three_identity,
      ``SeedCore.L0_HilbertExchangeAndFlavorBounds.Channels.three,
      ``SeedCore.L0_HilbertExchangeAndFlavorBounds.Channels.no_three_orthogonal,
      ``SeedCore.L0_HilbertExchangeAndFlavorBounds.Channels.three_sharp]⟩,
  ⟨"10.c · K10 · Odchylenie od symetrii μ–τ", [.UnconditionalCore],
    "W zespolonej przestrzeni z iloczynem skalarnym e jest jednostkowy. Dla P zachowującego funkcjonał ⟨e,·⟩ otrzymujemy 2|⟨e,u⟩| ≤ ‖Pu+u‖. Zanikanie wynika z Pu = −u. To ograniczenie nie wyznacza kąta mieszania.",
    [], [], [
      ``SeedCore.L0_HilbertExchangeAndFlavorBounds.mixing_gap,
      ``SeedCore.L0_HilbertExchangeAndFlavorBounds.broken_symmetry,
      ``SeedCore.L0_HilbertExchangeAndFlavorBounds.symmetry_zero]⟩,
  ⟨"R11 · Pełne obiegi i reszta", [.UnconditionalCore],
    "Dla T > 0 wzór x = kT + r z 0 ≤ r < T wyznacza całkowite k również dla x < 0. Można liczyć ujemne obiegi.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.turns_floor_iff,
      ``SeedCore.L1_AxisSamplingAndDimension.full_turns_remainder]⟩,
  ⟨"R11 · Najmniejszy dodatni czas powrotu", [.UnconditionalCore],
    "Addytywna podgrupa powrotów jest równa Tℤ przy najmniejszym dodatnim okresie T. Sam fakt powrotu po T nie wystarcza do wyznaczenia całej podgrupy.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.return_time_iff,
      ``SeedCore.L1_AxisSamplingAndDimension.least_return_iff_zmultiples]⟩,
  ⟨"R13 · Powrót odczytu i powrót pary", [.UnconditionalCore],
    "Dla kroku Q(π/n) i startu (1,0) wskazówka C wraca po n krokach. Wtedy para ma przeciwny znak, a wraca po 2n. Tu n ≥ 1.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.sample_dial_formula,
      ``SeedCore.L1_AxisSamplingAndDimension.sample_dial_return_iff,
      ``SeedCore.L1_AxisSamplingAndDimension.sample_half_turn,
      ``SeedCore.L1_AxisSamplingAndDimension.sample_period_shift,
      ``SeedCore.L1_AxisSamplingAndDimension.sample_pair_return_iff]⟩,
  ⟨"R13 · Czynniki pierwsze ukryte przez próbkowanie", [.UnconditionalCore],
    "Co k-ty stan trajektorii z podziałem kn jest zgodny z próbką trajektorii podzielonej na n części. Nowe różne czynniki pierwsze zwiększają liczbę kanałów, zachowując wszystkie obserwowane pary.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.resampled_Q,
      ``SeedCore.L1_AxisSamplingAndDimension.primary_count,
      ``SeedCore.L1_AxisSamplingAndDimension.hidden_prime,
      ``SeedCore.L1_AxisSamplingAndDimension.hidden_prime_factors,
      ``SeedCore.L1_AxisSamplingAndDimension.arbitrary_hidden_directions]⟩,
  ⟨"R13 · Niemożność uniwersalnego odtworzenia kanałów", [.UnconditionalCore],
    "Przy nieznanym dodatnim kroku próbkowania nawet pełny ciąg obserwowanych par nie rozstrzyga liczby kanałów. Wynik nie wyklucza dodatkowej kalibracji czasu.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.no_unclocked_decoder,
      ``SeedCore.L1_AxisSamplingAndDimension.no_unclocked_factor_decoder]⟩,
  ⟨"R16 · Skoki CRT i skoki geometryczne", [.UnconditionalCore],
    "W ℤ₆₀ mnożenie przez 47 przenosi 40, 45, 36 na 20, 15, 12. Odwrotnością jest mnożenie przez 23. Ta zmiana współrzędnych przesuwa także jednostkowy krok.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.chart_60,
      ``SeedCore.L1_AxisSamplingAndDimension.crtJump60_coordinates,
      ``SeedCore.L1_AxisSamplingAndDimension.axes60,
      ``SeedCore.L1_AxisSamplingAndDimension.chart60_jump]⟩,
  ⟨"R16 · Izomorfizm dwóch grafów z etykietami", [.UnconditionalCore],
    "W obu kierunkach zachowane są krawędzie o odpowiadających sobie etykietach i relacja sąsiedztwa. Izomorfizm grafów nie zrównuje obu parametrów czasu.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.chart60_edge_iff,
      ``SeedCore.L1_AxisSamplingAndDimension.chart60_inverse_edge_iff,
      ``SeedCore.L1_AxisSamplingAndDimension.chart60_neighbors_iff]⟩,
  ⟨"R20 · Oddzielenie i dostępność w zerze", [.UnconditionalCore],
    "Oddzielenie wymaga lokalnej dolnej kontroli odległości. Dostępność zapewnia małe przeciwobrazy z kontrolą normy. Wnioski o pochodnej wymagają różniczkowalności w zerze i odpowiednich założeń o wymiarze.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.separated_origin_bound,
      ``SeedCore.L1_AxisSamplingAndDimension.accessible_iff_image_nhds,
      ``SeedCore.L1_AxisSamplingAndDimension.event_linear_vanishes,
      ``SeedCore.L1_AxisSamplingAndDimension.event_injective_of_bound,
      ``SeedCore.L1_AxisSamplingAndDimension.separated_deriv_injective,
      ``SeedCore.L1_AxisSamplingAndDimension.accessible_deriv_surjective,
      ``SeedCore.L1_AxisSamplingAndDimension.regular_deriv_bijective]⟩,
  ⟨"R20 · Odwracalność pochodnej i regularność", [.UnconditionalCore],
    "Równoważność wykorzystuje ścisłą różniczkowalność. Zwykła różniczkowalność w jednym punkcie wystarcza w kierunku od oddzielenia i dostępności do bijekcji pochodnej.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.regular_iff]⟩,
  ⟨"R20 · Wymiar dwóch amplitud", [.UnconditionalCore],
    "Dwie amplitudy zespolone mają wymiar rzeczywisty 4. Dziedzina czasu i rodziny skończenie wielu współrzędnych rzeczywistych ma wymiar 1 plus ich liczba.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.spaceTime_finrank,
      ``SeedCore.L1_AxisSamplingAndDimension.seedPair_finrank]⟩,
  ⟨"R20 · Trzy współrzędne regularnego zdarzenia", [.ConditionalSelection],
    "W modelu z jedną osią czasu, oddzieleniem i dostępnością otrzymujemy 1 + 3. Związek z dolną granicą okresu 60 wymaga ponadto pełnego rozkładu cyklu i orientowalnych osi. Rachunek nie wybiera fizycznej czasoprzestrzeni.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.two_amplitudes,
      ``SeedCore.L1_AxisSamplingAndDimension.oriented_period]⟩,
  ⟨"R17 · Faza na skończonym cyklu", [.UnconditionalCore],
    "Krok Q(π/n) obraca C o 2π/n. Własności dodawania argumentów modulo n oraz kryteria powrotu stosujemy na cyklu n > 0.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.axisRot_exp,
      ``SeedCore.L1_AxisSamplingAndDimension.phaseStep_pow_rot,
      ``SeedCore.L1_AxisSamplingAndDimension.cyclePhase_zero,
      ``SeedCore.L1_AxisSamplingAndDimension.cyclePhase_natCast,
      ``SeedCore.L1_AxisSamplingAndDimension.cyclePhase_add,
      ``SeedCore.L1_AxisSamplingAndDimension.cyclePhase_norm,
      ``SeedCore.L1_AxisSamplingAndDimension.cyclePhase_neg,
      ``SeedCore.L1_AxisSamplingAndDimension.cyclePhase_eq_one,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleDistance_neg,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleDistance_pos_iff]⟩,
  ⟨"R17 · Cięciwy i luka na okręgu jednostkowym", [.UnconditionalCore],
    "Dla m ≥ 2 najmniejszy dodatni kwadrat cięciwy wynosi 4 sin²(π/m). Osiągają go wyłącznie kroki ±1. W przypadku m = 2 te klasy są identyczne.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.axis_unit_chord,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleDistance_re,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleDistance_cos,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleDistance_one,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleGap_pos,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleGap_cos,
      ``SeedCore.L1_AxisSamplingAndDimension.cycle_half_angle_le,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleGap_strict,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleDistance_strict_half,
      ``SeedCore.L1_AxisSamplingAndDimension.cycle_minimum]⟩,
  ⟨"R17 · Interwał Q i promień wskazówki", [.UnconditionalCore],
    "Na orbicie Q różnica odczytów C wyznacza interwał. Dla dowolnego startu kwadrat cięciwy skaluje się przez ‖C‖². Po zaniku C wszystkie takie odczyty odległości są zerowe. Dla F porównujemy wyłącznie wskazówki.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.clock_chord_interval,
      ``SeedCore.L1_AxisSamplingAndDimension.Q_interval_phase,
      ``SeedCore.L1_AxisSamplingAndDimension.equal_dials,
      ``SeedCore.L1_AxisSamplingAndDimension.axis_Q_dial,
      ``SeedCore.L1_AxisSamplingAndDimension.axis_Q_norm,
      ``SeedCore.L1_AxisSamplingAndDimension.observed_dial_F,
      ``SeedCore.L1_AxisSamplingAndDimension.measured_any,
      ``SeedCore.L1_AxisSamplingAndDimension.observed_natCast,
      ``SeedCore.L1_AxisSamplingAndDimension.observed_pos_iff,
      ``SeedCore.L1_AxisSamplingAndDimension.observed_dead]⟩,
  ⟨"R17 · Rozmiary współrzędnych CRT", [.UnconditionalCore],
    "Na cyklu długości n > 0 oś p ma długość m równą pełnej potędze p dzielącej n. Krok n/m zachowuje wszystkie pozostałe reszty.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.axisSide_dvd,
      ``SeedCore.L1_AxisSamplingAndDimension.axisSide_ge_two,
      ``SeedCore.L1_AxisSamplingAndDimension.axisSide_pos,
      ``SeedCore.L1_AxisSamplingAndDimension.axisStride_mul_side,
      ``SeedCore.L1_AxisSamplingAndDimension.axisStride_pos,
      ``SeedCore.L1_AxisSamplingAndDimension.axisGap_pos,
      ``SeedCore.L1_AxisSamplingAndDimension.axisSide_coprime,
      ``SeedCore.L1_AxisSamplingAndDimension.other_side_dvd_stride]⟩,
  ⟨"R17 · Osadzenie pojedynczej osi", [.UnconditionalCore],
    "Mnożenie przez n/m osadza ℤₘ w ℤₙ i zachowuje fazy oraz długości cięciw. Oś jest wyznaczona przez czynnik pierwszy n.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.axisPoint_val,
      ``SeedCore.L1_AxisSamplingAndDimension.axisPoint_injective,
      ``SeedCore.L1_AxisSamplingAndDimension.axisPoint_zero,
      ``SeedCore.L1_AxisSamplingAndDimension.axisPoint_one,
      ``SeedCore.L1_AxisSamplingAndDimension.axisPoint_natCast,
      ``SeedCore.L1_AxisSamplingAndDimension.axisPoint_add,
      ``SeedCore.L1_AxisSamplingAndDimension.axisPoint_neg,
      ``SeedCore.L1_AxisSamplingAndDimension.cyclePhase_axisPoint,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleDistance_axisPoint]⟩,
  ⟨"R17 · Zamrożenie pozostałych etykiet", [.UnconditionalCore],
    "Stałe etykiety pozostałych kanałów wyznaczają dokładnie wielokrotności n/m. Przejście od współrzędnych CRT do obserwacji wymaga danego rozkładu lub kompletnego systemu etykiet.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.frozen_at,
      ``SeedCore.L1_AxisSamplingAndDimension.axis_beam_coord,
      ``SeedCore.L1_AxisSamplingAndDimension.frozen_iff_beam,
      ``SeedCore.L1_AxisSamplingAndDimension.frozen_iff_dvd,
      ``SeedCore.L1_AxisSamplingAndDimension.frozen_iff_axisPoint,
      ``SeedCore.L1_AxisSamplingAndDimension.frozen_stride,
      ``SeedCore.L1_AxisSamplingAndDimension.other_beam_kills,
      ``SeedCore.L1_AxisSamplingAndDimension.split_frozen_iff,
      ``SeedCore.L1_AxisSamplingAndDimension.complete_frozen_iff]⟩,
  ⟨"R17 · Najbliższy sąsiad przy stałych pozostałych etykietach", [.UnconditionalCore],
    "Na jednej osi minimum wśród przesunięć niezerowych osiągają dokładnie ±n/m. Do wyznaczenia tych klas z interwału potrzeba C ≠ 0. Wynik nie zakłada wybranej chwili początkowej.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.gap_distance,
      ``SeedCore.L1_AxisSamplingAndDimension.axisStride_ne_zero,
      ``SeedCore.L1_AxisSamplingAndDimension.axis_distance_minimum,
      ``SeedCore.L1_AxisSamplingAndDimension.nearest,
      ``SeedCore.L1_AxisSamplingAndDimension.nearest_any,
      ``SeedCore.L1_AxisSamplingAndDimension.nearest_complete]⟩,
  ⟨"R17 · Wybór dodatniego zwrotu", [.UnconditionalCore],
    "Znak części urojonej obrotu rozróżnia najbliższe kroki dla m > 2. Dla m = 2 oba zwroty trafiają do tego samego sąsiada. W pomiarze wymagamy C ≠ 0.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.axis_signs_coincide,
      ``SeedCore.L1_AxisSamplingAndDimension.axisStride_phase,
      ``SeedCore.L1_AxisSamplingAndDimension.directed]⟩,
  ⟨"R18 · Druga różnica na cyklu", [.UnconditionalCore],
    "Stosujemy dodatnią drugą różnicę 2f(j) − f(j+s) − f(j−s) z okresem n > 0. Dwa składniki przesunięte liczymy także wtedy, gdy ich argumenty się pokrywają.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.cycleSecondDiff_apply,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleMode_zero,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleMode_ne_zero,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleDistance_complex,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleMode_response,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleMode_eigenvector]⟩,
  ⟨"R18 · Pełne widmo z ortogonalności modów", [.UnconditionalCore],
    "Na skończonym cyklu mody zespolone odtwarzają funkcję. Dla kroku s wartości własne są dokładnie kwadratami jednostkowych cięciw o indeksach ks modulo n. Widmo może mieć powtórzenia.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.cycle_orthogonality,
      ``SeedCore.L1_AxisSamplingAndDimension.cycle_reconstruction,
      ``SeedCore.L1_AxisSamplingAndDimension.cycleMode_separates,
      ``SeedCore.L1_AxisSamplingAndDimension.cycle_sum_shift,
      ``SeedCore.L1_AxisSamplingAndDimension.cycle_diff_swap,
      ``SeedCore.L1_AxisSamplingAndDimension.cycle_spectrum_iff]⟩,
  ⟨"R18 · Pierwsza dodatnia wartość własna i interwał", [.UnconditionalCore],
    "Na osi długości m ≥ 2 pierwsza dodatnia wartość własna wynosi 4 sin²(π/m). Interwał Q przy kroku n/m jest jej iloczynem z ‖C‖². Jest to własność operatora różnicowego, bez identyfikacji z masą.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.cycle_first_gap,
      ``SeedCore.L1_AxisSamplingAndDimension.axis_first_gap,
      ``SeedCore.L1_AxisSamplingAndDimension.metric_spectrum,
      ``SeedCore.L1_AxisSamplingAndDimension.metric_first_eigenvalue]⟩,
  ⟨"R18 · Pierwsza harmoniczna na wybranym kanale", [.UnconditionalCore],
    "Kanał pochodzi z rozkładu CRT dla n > 0. Pierwsza harmoniczna na osi p wraca po m krokach tej osi. Składowe różnicowe pozostałych osi działają na nią zerowo.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.channel_axisPoint,
      ``SeedCore.L1_AxisSamplingAndDimension.channel_zero,
      ``SeedCore.L1_AxisSamplingAndDimension.axis_channel,
      ``SeedCore.L1_AxisSamplingAndDimension.axis_first_harmonic,
      ``SeedCore.L1_AxisSamplingAndDimension.channel_return_iff]⟩,
  ⟨"R19 · Kalibracja wspólnej odpowiedzi", [.ExternalParameter],
    "Dla zadanej odpowiedzi c na pierwszych harmonicznych konieczne i wystarczające są wagi aₚ = c/gapₚ. Dodatniość wynika z wyboru c > 0. Wspólna skala pozostaje zewnętrzna.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.clockL_channel,
      ``SeedCore.L1_AxisSamplingAndDimension.calibrated_channels,
      ``SeedCore.L1_AxisSamplingAndDimension.unique_positive_weights]⟩,
  ⟨"R19 · Rozróżnienie luk", [.UnconditionalCore],
    "Długości różnych osi pierwotnych są różne. Ścisłe malenie luki z długością pozwala odróżnić ich odpowiedzi.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.axisGap_injective]⟩,
  ⟨"R19 · Odtworzenie wag z interwałów", [.ExternalParameter],
    "Przy zadanej odpowiedzi c i C ≠ 0 przenosimy kalibrację na mierzone interwały. Jednakowe wagi różnych osi nie dają wspólnej dodatniej odpowiedzi.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.no_equal_weights,
      ``SeedCore.L1_AxisSamplingAndDimension.measured_weights,
      ``SeedCore.L1_AxisSamplingAndDimension.weights_from_intervals]⟩,
  ⟨"R73 · Odczyt sąsiedztwa na czterech fazach", [.UnconditionalCore],
    "Na czterech fazach dla C ≠ 0 kwadraty cięciw do sąsiadów i do punktu przeciwległego wynoszą 2‖C‖² i 4‖C‖². Sama długość nie rozróżnia dwóch sąsiadów.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.cycle_four_chords,
      ``SeedCore.L1_AxisSamplingAndDimension.cycle_four_classes,
      ``SeedCore.L1_AxisSamplingAndDimension.axis_four_classification,
      ``SeedCore.L1_AxisSamplingAndDimension.fourDialChord_eq,
      ``SeedCore.L1_AxisSamplingAndDimension.four_phase_chords]⟩,
  ⟨"R73 · Kontrprzykład dla pełnego interwału F", [.UnconditionalCore],
    "Pojedynczy krok F odwraca X, dodając 4X² do kwadratu cięciwy C. Przy 2X² = ‖C‖² pełne interwały mogą remisować. Świadek jednostkowy ma interwały 8/3 i 8/3 oraz cięciwy o kwadratach 4/3 i 8/3.",
    [], [], [
      ``SeedCore.L1_AxisSamplingAndDimension.full_F_correction,
      ``SeedCore.L1_AxisSamplingAndDimension.four_phase_F_second,
      ``SeedCore.L1_AxisSamplingAndDimension.four_phase_F_contrast,
      ``SeedCore.L1_AxisSamplingAndDimension.four_phase_tie_witness]⟩,
  ⟨"R52 · Co najwyżej jedna oś parzysta", [.UnconditionalCore],
    "W pełnym rozkładzie cyklu jedynie kanał przypisany liczbie pierwszej 2 może mieć parzystą długość. Jedna oś sama nie daje ogólnej przeszkody.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.even_side_prime,
      ``SeedCore.L2_OddAxisObstructionAndSheets.one_even]⟩,
  ⟨"R52 · Przeszkoda dla szachownicy", [.UnconditionalCore],
    "Kolor zmieniający się po każdym kroku wymaga parzystego okresu każdego kroku. Przy co najmniej dwóch kanałach i zadanych powrotach jest to niemożliwe. Dotyczy stałej reguły zmiany koloru na wszystkich osiach.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.checker_steps,
      ``SeedCore.L2_OddAxisObstructionAndSheets.checker_even,
      ``SeedCore.L2_OddAxisObstructionAndSheets.no_checker,
      ``SeedCore.L2_OddAxisObstructionAndSheets.mixed_steps]⟩,
  ⟨"R52 · Odrębna przeszkoda dla próbek Q", [.UnconditionalCore],
    "Dla n > 0, m > 2, dodatniej normy kwadratowej i X = 0 próbka po n/m krokach Q nie jest skalarną wielokrotnością pary z zamienionymi współrzędnymi. Warunki dotyczą konkretnego stanu.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.stride_mul_side,
      ``SeedCore.L2_OddAxisObstructionAndSheets.stride_return,
      ``SeedCore.L2_OddAxisObstructionAndSheets.sample_C,
      ``SeedCore.L2_OddAxisObstructionAndSheets.swapped_C,
      ``SeedCore.L2_OddAxisObstructionAndSheets.no_local_board]⟩,
  ⟨"R76 · Środek ciężkości czterech kierunków", [.UnconditionalCore],
    "Dla czterech jednostkowych kierunków suma sześciu kwadratów odległości wynosi najwyżej 16. Równość charakteryzuje zerową sumę wektorów. Sama równość nie wymusza sześciu równych krawędzi.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.norm3_direction,
      ``SeedCore.L2_OddAxisObstructionAndSheets.norm3_eq_zero,
      ``SeedCore.L2_OddAxisObstructionAndSheets.edgeSum_identity,
      ``SeedCore.L2_OddAxisObstructionAndSheets.edgeSum_le,
      ``SeedCore.L2_OddAxisObstructionAndSheets.sixEdges.edgeSum_eq,
      ``SeedCore.L2_OddAxisObstructionAndSheets.d2_ne,
      ``SeedCore.L2_OddAxisObstructionAndSheets.edgeSum_eq_iff,
      ``SeedCore.L2_OddAxisObstructionAndSheets.separated_of_sixEdges]⟩,
  ⟨"R76 · Przesunięcia na skończonej grupie", [.UnconditionalCore],
    "Na skończonej grupie abelowej można przenosić przesunięcia na drugą stronę sumowania. Nieparzyste okresy pozwalają wyeliminować składowe antyokresowe.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.shift_adjoint,
      ``SeedCore.L2_OddAxisObstructionAndSheets.star_adjoint,
      ``SeedCore.L2_OddAxisObstructionAndSheets.reverse_star,
      ``SeedCore.L2_OddAxisObstructionAndSheets.cube_zero,
      ``SeedCore.L2_OddAxisObstructionAndSheets.odd_cancel,
      ``SeedCore.L2_OddAxisObstructionAndSheets.odd_axes_zero,
      ``SeedCore.L2_OddAxisObstructionAndSheets.star_components,
      ``SeedCore.L2_OddAxisObstructionAndSheets.odd_axes_field_zero]⟩,
  ⟨"R76 · Zakaz pola gwiazd przy dwóch nieparzystych osiach", [.UnconditionalCore],
    "Dwa nieparzyste okresy wykluczają maksymalną sumę 16 w każdym węźle przy stałych krokach. W szczególności dotyczy to skoków 20, 15, 12 na ℤ₆₀. Wynik globalny dopuszcza pojedyncze gwiazdy.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.impossible_tetra_field,
      ``SeedCore.L2_OddAxisObstructionAndSheets.no_60_star,
      ``SeedCore.L2_OddAxisObstructionAndSheets.no_channel_star]⟩,
  ⟨"R77 · Przenoszenie okresów", [.UnconditionalCore],
    "Pracujemy na skończonej grupie abelowej. Zerowa suma na każdej gwieździe oraz brak okresowości pola wzdłuż każdej osi to warunki konieczne dla regularnego układu.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.coprime_period,
      ``SeedCore.L2_OddAxisObstructionAndSheets.pair_period,
      ``SeedCore.L2_OddAxisObstructionAndSheets.twice_constant,
      ``SeedCore.L2_OddAxisObstructionAndSheets.odd_difference_constant,
      ``SeedCore.L2_OddAxisObstructionAndSheets.field_period,
      ``SeedCore.L2_OddAxisObstructionAndSheets.double_return,
      ``SeedCore.L2_OddAxisObstructionAndSheets.sum_return,
      ``SeedCore.L2_OddAxisObstructionAndSheets.odd_step_constant]⟩,
  ⟨"R77 · Wykluczenie dwóch i trzech arkuszy", [.UnconditionalCore],
    "Przy dwóch arkuszach powroty po 3, 4 i 5 krokach należą do jednego jądra o najwyżej dwóch elementach. Przy trzech wystarczają nieparzyste okresy 9 i 15. Sprzeczność korzysta z warunków na całym polu.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.two_sheet_obstruction,
      ``SeedCore.L2_OddAxisObstructionAndSheets.three_sheet_obstruction,
      ``SeedCore.L2_OddAxisObstructionAndSheets.two_returns,
      ``SeedCore.L2_OddAxisObstructionAndSheets.return_group_minimum,
      ``SeedCore.L2_OddAxisObstructionAndSheets.projected_return]⟩,
  ⟨"R77 · Od permutacji do orbity", [.UnconditionalCore],
    "Rozpatrujemy orbitę pod działaniem trzech parami komutujących permutacji. Iloraz przez stabilizator daje model grupowy. Nie zakładamy z góry grupy na całym pokryciu.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.abelian_orbit,
      ``SeedCore.L2_OddAxisObstructionAndSheets.commuting_orbit]⟩,
  ⟨"R77 · Dolne ograniczenie włókna", [.UnconditionalCore],
    "Na skończonym pokryciu z komutującymi przesunięciami i foremną gwiazdą w każdym węźle każde osiągane włókno ma co najmniej cztery punkty. Ograniczenie nie obejmuje dowolnych niekomutujących operatorów.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.commuting_fiber_minimum,
      ``SeedCore.L2_OddAxisObstructionAndSheets.lifts60_fiber_minimum,
      ``SeedCore.L2_OddAxisObstructionAndSheets.commuting_sheet_obstruction]⟩,
  ⟨"R77 · Przypisanie kierunków czterem warstwom", [.UnconditionalCore],
    "Jednostkowa para spełniająca 3X² = 1 daje cztery kierunki o sześciu kwadratach cięciw równych 8/3. Mowa o geometrii pola, bez prawa ewolucji.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.d2_symm,
      ``SeedCore.L2_OddAxisObstructionAndSheets.sixEdges.rotate,
      ``SeedCore.L2_OddAxisObstructionAndSheets.sixEdges.reverse,
      ``SeedCore.L2_OddAxisObstructionAndSheets.four_cases,
      ``SeedCore.L2_OddAxisObstructionAndSheets.layer_unit,
      ``SeedCore.L2_OddAxisObstructionAndSheets.layer_edges,
      ``SeedCore.L2_OddAxisObstructionAndSheets.cyclic_regular]⟩,
  ⟨"R77 · Świadek na ℤ₆₀ × ℤ₄", [.UnconditionalCore],
    "Kroki (20,1), (15,2), (12,3) dają spójne pokrycie z gwiazdami foremnymi. Istnienie potrzebnego Ziarna pochodzi z L1. Konstrukcja cykliczna nie wymaga niezależnego zapisu bitów.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.four_sheet_construction,
      ``SeedCore.L2_OddAxisObstructionAndSheets.cyclic_reachable,
      ``SeedCore.L2_OddAxisObstructionAndSheets.cyclic_periods,
      ``SeedCore.L2_OddAxisObstructionAndSheets.four_sheet_witness]⟩,
  ⟨"R77 · Dokładne minimum nad 3 × 4 × 5", [.UnconditionalCore],
    "W tej samej klasie skończonych pokryć z komutującymi przesunięciami wykazujemy konieczność i wystarczalność czterech arkuszy. Nie wynika stąd jedyność struktury włókna.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.commute_translations,
      ``SeedCore.L2_OddAxisObstructionAndSheets.cyclic_fiber_card,
      ``SeedCore.L2_OddAxisObstructionAndSheets.four_sheets_suffice,
      ``SeedCore.L2_OddAxisObstructionAndSheets.minimum_sheets_of_periods,
      ``SeedCore.L2_OddAxisObstructionAndSheets.minimum_sheets,
      ``SeedCore.L2_OddAxisObstructionAndSheets.minimum_sheets_60]⟩,
  ⟨"R52 · Szachownica na 6 × 4 × 10", [.UnconditionalCore],
    "Po zmianie okresów na parzyste 6, 4, 10 zmiana koloru na każdym kroku staje się możliwa. To inny układ przesunięć niż na pojedynczym cyklu 60.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.step_mod,
      ``SeedCore.L2_OddAxisObstructionAndSheets.box240_checker]⟩,
  ⟨"R76 · Okresy skrzynki z L2", [.UnconditionalCore],
    "Minimalne okresy współrzędnych skrzynki wynoszą 6, 4 i 10. Żaden nie jest nieparzysty. Przeszkoda dla dwóch osi o nieparzystych okresach nie ma tu zastosowania.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.period_from_projection,
      ``SeedCore.L2_OddAxisObstructionAndSheets.box240_iterates,
      ``SeedCore.L2_OddAxisObstructionAndSheets.box240_periods]⟩,
  ⟨"R77 · Cztery etykiety skrzynki i cztery fazy", [.UnconditionalCore],
    "Istnieją osobne przypisania regularnych gwiazd na skrzynce i na pokryciu cyklicznym. Inwolucja flipA nie jest krokiem +1 modulo 4. To porównanie geometrii istniejącego L2 bez założeń o kodowaniu.",
    [], [], [
      ``SeedCore.L2_OddAxisObstructionAndSheets.no_bit_shift_conjugacy,
      ``SeedCore.L2_OddAxisObstructionAndSheets.place240_regular,
      ``SeedCore.L2_OddAxisObstructionAndSheets.box240_regular]⟩,
  ⟨"R42 · Rozwiązanie na parze końców", [.ExternalParameter],
    "Na izolowanym łączu w ramce U = 1 i przy stałym sprzężeniu κ przebieg ma postać exp(−iκt) Q(κt). Para opisuje wartości jednej składowej na dwóch końcach. Znak w wykładniku należy do przyjętego równania.",
    [], [], [
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.pairFlow_exp,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.initial,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.pairFlow_normSq,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.edge_rate,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.edge_rate_second]⟩,
  ⟨"R42 · Zachowanie normy i jednoznaczność", [.ExternalParameter],
    "Oba równania różniczkowe obowiązują dla każdego czasu przy tej samej stałej κ. Zachowanie sumy kwadratów modułów dla różnicy rozwiązań zapewnia jednoznaczność przy ustalonych danych początkowych.",
    [], [], [
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.bond_power,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.pairFlow_unique]⟩,
  ⟨"R42 · Pełny transfer", [.ExternalParameter],
    "Warunek κt = π/2 daje zamianę wartości końcowych bez resztkowej fazy. Twierdzenie dotyczy jednego izolowanego łącza. Sprzężenie i czas pozostają zadane.",
    [], [], [
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.one_bond_transfer,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.transfer_unit]⟩,
  ⟨"R44 · Znak sondy i dwie odpowiedzi", [.ExternalParameter],
    "W konwencji SEED transporter U mnoży drugi stan. Sondy ±i odtwarzają zespolony iloczyn κU⟨u,v⟩. Ewentualna skala mierzonego prądu musi zostać uwzględniona osobno.",
    [], [], [
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.signal_reverse,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.reconstruction,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.overlap]⟩,
  ⟨"R44 · Prąd i iloczyn Grama", [.UnconditionalCore],
    "Prąd łącza jest częścią urojoną U⟨u,v⟩. Zerowy prąd w stanie początkowym może współistnieć z dodatnią odpowiedzią po przyłożeniu sond.",
    [], [], [
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.current_gram,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.zero_current_visible]⟩,
  ⟨"R44 · Kiedy można odtworzyć transporter", [.ExternalParameter],
    "Przy ‖U‖ = 1 obie odpowiedzi znikają dokładnie dla κ = 0 lub ⟨u,v⟩ = 0. Wyznaczenie U przez dzielenie wymaga znanego niezerowego κ i znanego niezerowego iloczynu Grama.",
    [], [], [
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.invisible_iff,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.recover_transporter]⟩,
  ⟨"R44 · Siedem dodatnich wag naśladuje sześć", [.UnconditionalCore],
    "Sześć wag 5/7 i jedna 12/7 dają sumę 6 i sumę kwadratów 6, tak samo jak sześć jedynek. Te dwa momenty nie wyznaczają stopnia bez dalszych założeń. Nie jest to zakaz rekonstrukcji z pełnych sond.",
    [], [], [
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.equal_six,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.seven_mimic_six,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.moment_collision,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.no_degree_decoder]⟩,
  ⟨"R63 · Energia ważonego laplasjanu", [.ExternalParameter],
    "Dla symetrycznych rzeczywistych wag cᵤᵥ na skończonym zbiorze wzór Greena liczy obie orientacje. Dlatego 2⟨x,L_c x⟩ = ∑ cᵤᵥ(xᵤ−xᵥ)². Wagi są danymi operatora.",
    [], [], [
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.weighted_green,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.weighted_reciprocity,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.energia_LcW]⟩,
  ⟨"R63 · Dodatnia półokreśloność", [.ExternalParameter],
    "Nieujemność symetrycznych wag wystarcza do nieujemności energii. Wagi ujemne mogą ją naruszyć, jak w przykładzie dwuwęzłowym. Nie zakładamy konieczności znaku każdej wagi.",
    [], [], [
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.weighted_psd]⟩,
  ⟨"R63 · Świadek ujemnej energii", [.UnconditionalCore],
    "Symetryczne wagi o wartości −1 na dwóch punktach i różne wartości skalarne dają energię ujemną. Sama symetria nie wystarcza.",
    [], [], [
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.negative_edge]⟩,
  ⟨"R63 · Operator i moc na torusie L3", [.UnconditionalCore],
    "Zliczenie wszystkich skierowanych przesunięć daje te same wartości operatora i energii co w L3_LatticeHodge. Zachowujemy krotności przy osiach długości 1 i 2. To wynik dla siatki, bez prawa optycznego.",
    [], [], [
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.torusWeights_symmetric,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.torusWeights_nonneg,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.weighted_torus_lap,
      ``SeedCore.L3_BondTransferAndWeightedLaplacian.weighted_torus_power]⟩,
  ⟨"R56 · Dyskretność ℤ bez bariery energetycznej K01", [.UnconditionalCore],
    "Różnica dwóch liczb całkowitych o module mniejszym od 1 jest zerowa. W zastosowaniu potrzebna jest całkowitość ładunków na siatce. Lemat nie daje bariery energetycznej ani rozwiązania K01.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.int_eq_of_abs_sub_lt_one,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.lattice_charge_eq_of_gap_lt_one]⟩,
  ⟨"R65 · Prąd wychodzący i orientacja", [.ExternalParameter],
    "Dla ustalonego k przyjmujemy prąd 2k Im(U*⟨u,v⟩). Odwrócenie łącza zamienia końce i sprzęga U, co odwraca znak odczytu.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.out_eq_im,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.out_reverse]⟩,
  ⟨"R65 · Wspólna ramka i niezależne fazy", [.UnconditionalCore],
    "Reguła dwóch stanów jest niezmiennicza przy wspólnym działaniu SU(2), kowariantna przy niezależnych fazach i hermitowska przy odwróceniu. Zapis macierzowy działa wierszami według SEED.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.basis_step,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.basis_unit,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.rule_iff_frame,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.pairInner_su2Step,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.rule_of_isometry,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.rule_of_gram,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.rule_frame,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.exchange_phase]⟩,
  ⟨"R65 · Rzeczywista faza względna dla dwóch stanów", [.UnconditionalCore],
    "Dla dwóch jednostkowych stanów i reguły spełniającej trzy symetrie składowa urojona iloczynu względnego jest zerowa. Nie narzucamy tym ograniczenia łączom wybieranym niezależnie od stanów.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.rule_relative_real]⟩,
  ⟨"R65 · Przeszkoda dwuwęzłowa", [.ExternalParameter],
    "Jednostkowe końce, symetria SU(2), kowariancja faz i odwracalność hermitowska wymuszają zerowy prąd dla każdej skali k. Trzeci stan może wnieść dodatkowe odniesienie.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.two_site_obstruction]⟩,
  ⟨"R65 · Normalizacja łącza", [.UnconditionalCore],
    "Kierunek zespolonego współczynnika ma normę 1 dokładnie przy niezerowym mianowniku. Zerowej wartości w konwencji dzielenia Lean nie wolno interpretować jako jednostkowego transportera.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.dir_unit_iff,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.dir_star,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.direct_rule,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.via_norm_ne_zero_iff]⟩,
  ⟨"R65 · Iloczyn Grama na trójkącie", [.UnconditionalCore],
    "Droga przez w wraz z łączem bezpośrednim daje iloczyn Bargmanna. Niezależne fazy trzech stanów się skracają. Wartość iloczynu wyznaczają odczyty blochHiggs.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.via_product,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.via_phase,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.triangle_phase_invariant,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.triangle_determined_by_blochHiggs]⟩,
  ⟨"R65 · Faza i ślad rzutników", [.UnconditionalCore],
    "Normalizacja drogi wymaga ‖via‖ ≠ 0, odczyt fazy trójkąta także ⟨u,v⟩ ≠ 0. Ślad iloczynu trzech rzutników daje iloczyn Bargmanna podzielony przez iloczyn kwadratów norm niezerowych stanów.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.normalized_via_product,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.triangle_argument,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.blochProj_triangle_trace]⟩,
  ⟨"R65 · Trzeci stan jako odniesienie", [.ExternalParameter],
    "Dla ‖via‖ ≠ 0 prąd to k det(u,v,w)/(2‖via‖) w kierunkach (X, Im C, Re C). Przy tych samych końcach można uzyskać −k, 0 i k. Ten przykład nie ustala prawa doboru trzeciego stanu.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.three_site_current_phase_invariant,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.three_site_current,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.three_site_reverse,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.triangle_experiment]⟩,
  ⟨"11.a · K11 no-go · Momenty rodziny kosinusowej", [.UnconditionalCore],
    "W rodzinie z dodatnią skalą a dla N > 2 iloraz wynosi 2/N. Dla N = 2 zależy od fazy jak 1/2 + cos²δ. Zgodność z dodatnimi pierwiastkami rozpatrujemy osobno. Sam iloraz nie wyprowadza mas.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.cos_grid_sum,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.koide_moments,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.ratio_many,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.koide_pair,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.ratio_two]⟩,
  ⟨"11.a · K11 no-go · Warunki na fazę i liczność", [.ConditionalSelection],
    "Przy N > 0 oraz a > 0 wymagamy dodatniości wszystkich pierwiastków i Q = 2/3 w wybranej rodzinie kosinusowej. Faza 0 daje N = 3. Swobodna faza dopuszcza N = 2 lub 3. Niezależność ilorazu od fazy ma osobny warunek dodatniości dla co najmniej jednej fazy.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.two_phase_witness,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.three_zero_positive,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.fits_cardinality,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.zero_phase,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.free_phase,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.robust_ratio]⟩,
  ⟨"11.c · K11 no-go · Zewnętrzny parametr K", [.ExternalParameter],
    "Po uzupełnieniu kwadratu otrzymujemy jawną gałąź dla zadanego 1/2 < K < 1, S > 0 i V ≤ S². Ten sam mechanizm działa dla wielu ilorazów. Nie wyróżnia fizycznej wartości K.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.completion_square_iff,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.append_scalar_K]⟩,
  ⟨"11.c · K11 no-go · Przypadek graniczny K = 1/2", [.UnconditionalCore],
    "Dla S > 0 i V ≤ S² poprawna większa gałąź ma postać S + √(2(S²−V)). Przy V = S² zlewa się z drugą w x = S. Dla V < S² wzór bez czynnika 2 jest fałszywy.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.half_square_iff,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.append_half,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.half_singleton,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.half_missing_factor]⟩,
  ⟨"11.c · K11 no-go · Górna gałąź dla Q = 2/3", [.UnconditionalCore],
    "Dla S > 0 i 3V ≤ 6S² dopisanie x = 2S + √(6S²−3V) wystarcza do domknięcia ilorazu. Przy V ≤ S² to jedyne rozwiązanie z x > S. Algebra nie wyznacza fizycznego widma.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.append_square_iff,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.append_scalar,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.append_scalar_maximal,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.append_scalar_upper_iff,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.append_scalar_exists]⟩,
  ⟨"11.a · K11 no-go · Dopełnienie dla zadanej wartości K", [.ExternalParameter],
    "Każdą skończoną niepustą listę dodatnich pierwiastków można rozszerzyć o element większy od ich sumy, uzyskując zadane 1/2 < K < 1. Różnowartościowość zostaje zachowana.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.extend_any_K]⟩,
  ⟨"11.a · K11 no-go · Dowolne rozszerzenie poza rodziną", [.UnconditionalCore],
    "Poza rodziną kosinusową każdą skończoną niepustą listę dodatnich pierwiastków można rozszerzyć do Q = 2/3. Nie jest to procedura przewidywania mas ani liczby pokoleń.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.extend_any]⟩,
  ⟨"11.b · K11 no-go · Dowolny stosunek μ/e", [.ExternalParameter],
    "Dla każdego zadanego r > 1 istnieje dodatnia uporządkowana trójka o μ/e = r i Q = 2/3. Konstrukcja działa także dla zadanego 1/2 < K < 1. Sam iloraz nie przewiduje stosunku mas.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.any_ratio_K,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.any_ratio]⟩,
  ⟨"11.c · K11 no-go · Nieograniczoność τ/e", [.UnconditionalCore],
    "Po wyborze dwóch dodatnich pierwiastków i górnej gałęzi można obliczyć kwadrat stosunku do pierwszego. Bez wyboru tych danych τ/e nie ma skończonego ograniczenia z góry przy Q = 2/3. Brak wyprowadzenia widma mas.",
    [], [], [
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.upper_mass_ratio,
      ``SeedCore.L5_BargmannTriangleAndKoideNoGo.upper_mass_ratio_unbounded]⟩,
  ⟨"Rejestr Fali 31A · 61 modułów rdzenia", [.UnconditionalCore],
    "Pięć modułów rozszerza prefiksy 51, 55 i 56. Liczność dotyczy listy modułów. GateV2 i PhysicalSolitonLocalizationGate pozostają otwarte, podobnie jak widmo wodoru i kryterium 31.b.",
    [], [], [
      ``SeedCoreV2Registry.Wave31A.module_count]⟩,
  ⟨"R100 · Pół obrotu i iteracja na kierunkach", [.UnconditionalCore],
    "Krok o dokładnym rzędzie 2n podniesiony do potęgi n daje −1. Wzory na X i C dotyczą gałęzi F i nie wybierają wspólnej fazy amplitud.",
    [], [], [
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.halfway_neg,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.iter_read]⟩,
  ⟨"R123 · Dwa rozkłady kroku tarczy", [.UnconditionalCore],
    "Przy rzędzie 60 warunki p² = −1 i ps = ζ dopuszczają pary wykładników (45,16) oraz (15,46). Rzędy drugich czynników to odpowiednio 15 i 30.",
    [], [], [
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.quarter_factors,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.fourth_factors,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.sixty_factors,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.phase_split_iff,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.phase_congruences]⟩,
  ⟨"R123 · Wybór niezależnych liczników", [.ConditionalSelection],
    "Względna pierwszość rzędów wybiera (ζ⁴⁵, ζ¹⁶). Kryterium niezależności jest dodatkowym wyborem. Same równania dopuszczają także (ζ¹⁵, ζ⁴⁶).",
    [], [], [
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.phase_split]⟩,
  ⟨"R123 · Dwa rzuty na reszty", [.UnconditionalCore],
    "Współczynniki 45 i 16 odtwarzają reszty odpowiednio modulo 4 i 15. Ich suma przywraca chwilę modulo 60. Ta własność nie ustala jednostki czasu.",
    [], [], [
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.independent_residues]⟩,
  ⟨"R123 · Skan zgodny z fazą miejsca i czasu", [.ConditionalSelection],
    "Wymagamy X ≠ 0, C ≠ 0 i zgodności skanu z odczytem. Pierwsza próbka ogranicza wartości w odwiedzonym miejscu. Stałe czynniki dają osobną równoważność dla całego śladu.",
    [], [], [
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.scan_first,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.coprime_scan,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.scan_pairs]⟩,
  ⟨"R100 · Odczyt promienia i sygnatura", [.UnconditionalCore],
    "Używamy kolejności (X, Im C, Re C). Równe kierunki mają równe sygnatury. Odwrotny wniosek o jednej orbicie wymaga dodatkowych warunków.",
    [], [], [
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.direction_eq_iff,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.signature_ray,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.signature_zero_iff]⟩,
  ⟨"R100 · Najmniejszy okres i klasyfikacja orbit", [.ConditionalSelection],
    "Na gałęzi F dla n > 0 wymagamy dokładnego rzędu 2n. Przy C ≠ 0 oznacza on najmniejszy dodatni okres tarczy. Klasyfikacja przez XCⁿ wymaga ponadto X ≠ 0 i ustalonego X². Stałość sygnatury sama w sobie nie wymaga tych niezerowości.",
    [], [], [
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.order_iff_least_period,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.signature_tick,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.signature_class]⟩,
  ⟨"R100 · Od dwóch ekstremów do klas kierunków", [.ConditionalSelection],
    "Dwa globalne maksima dla jednostkowego stanu dostarczają gałąź F, żywą tarczę i odpowiedni dokładny okres. Liczba trzech czynników pierwszych nie jest tutaj założona.",
    [], [], [
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.signature_from_best]⟩,
  ⟨"R100 · Co zmienia zanik wskazówki lub osi", [.UnconditionalCore],
    "Dla C = 0 i X ≠ 0 tarcza jest stała, a kierunek wraca po dwóch krokach F. Na równiku X = 0 ta sama zerowa sygnatura może łączyć różne orbity.",
    [], [], [
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.zero_clock_periods,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.zero_clock_class,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.zero_axis_counterexample]⟩,
  ⟨"R100 · Kontrprzykład dla samego powrotu", [.UnconditionalCore],
    "Krok rzędu 12 wraca także po 24 taktach. Dla n = 12 mamy ζⁿ = 1, więc niezerowe XC¹² zmienia znak. Użyty stan (3/5, 4/5) ma normę jednostkową.",
    [], [], [
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.order_twelve_sign_change,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.return_counterexample]⟩,
  ⟨"R100 · Średnia krótkich harmonicznych", [.UnconditionalCore],
    "Średnia po parzystych taktach pełnego obiegu o rzędzie 2n usuwa mody 1,…,n−1. Współczynniki zależą od X. Niezmienność rozpatrujemy w określonej klasie wielomianów trygonometrycznych.",
    [], [], [
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.no_short_mode,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.short_mean,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.even_sum,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.invariant_mean]⟩,
  ⟨"R100 · Pierwszy niestały odczyt niezmienniczy", [.ConditionalSelection],
    "Przy dokładnym rzędzie 2n i ustalonym niezerowym |X| na sferze jednostkowej niezmienniki stopnia < n są stałe. Przy stopniu n pozostaje część rzeczywista funkcji afinicznej XCⁿ. Osiągalność niestałego odczytu wymaga C ≠ 0.",
    [], [], [
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.first_invariant,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.lower_constant,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.invariant_iff_affine,
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.first_degree_attained]⟩,
  ⟨"R100 · Granica pierwszej harmonicznej na równiku", [.UnconditionalCore],
    "Dla X = 0 przy niezmienności na orbicie również wyraz stopnia n nie wnosi zmiany. To osobny przypadek degeneracji.",
    [], [], [
      ``SeedCore.L1_PhaseSplitAndPeriodSignature.zero_axis_constant]⟩,
  ⟨"R35 · Powroty pary i pojemność rejestru", [.UnconditionalCore],
    "Dla qω = π przy q > 0 po dwóch obiegach wraca para. Liczenie K pozycji powrotu nawet z dostępem do amplitud wymaga co najmniej ⌈K/2⌉ dodatkowych stanów. Nie zakładamy nieograniczonej pamięci w samych amplitudach.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Storage.cycle_order,
      ``SeedCore.L2_HistoryCoding240.Storage.two_returns,
      ``SeedCore.L2_HistoryCoding240.Storage.memory_bound,
      ``SeedCore.L2_HistoryCoding240.Storage.iterate_X]⟩,
  ⟨"R35 · Osiągalna granica pamięci", [.ConditionalSelection],
    "Dla q nieparzystego i dodatniego początkowego X znak podaje parzystość. Iloraz całkowity przez dwa jest jawnie przechowywany. Dla K = 0 test nie wymaga ani jednej etykiety.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Storage.return_readings,
      ``SeedCore.L2_HistoryCoding240.Storage.read_return,
      ``SeedCore.L2_HistoryCoding240.Storage.sharp_storage,
      ``SeedCore.L2_HistoryCoding240.Storage.storage_iff]⟩,
  ⟨"R35 · Licznik z autonomicznym krokiem", [.ConditionalSelection],
    "Detektor wymaga skalibrowanego początkowego kierunku. Impuls zmienia dodatkowy rejestr raz na dwa obiegi. Licznik o alfabecie skończonym rozróżnia zadaną liczbę próbek przed zawinięciem.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Storage.pulse_iff,
      ``SeedCore.L2_HistoryCoding240.Storage.advance_iterate,
      ``SeedCore.L2_HistoryCoding240.Storage.advance_returns,
      ``SeedCore.L2_HistoryCoding240.Storage.autonomous_counter,
      ``SeedCore.L2_HistoryCoding240.Storage.autonomous_sharp]⟩,
  ⟨"R36 · Rekurencja sygnału drugiego stopnia", [.UnconditionalCore],
    "Sygnał zawiera stałą i dwie harmoniczne. Przy cosinusie kroku co najmniej 1/2 obie wagi są dodatnie. Warunek na krok ma znaczenie także przy dokładnym okresie 60.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Capacity.mode_identity,
      ``SeedCore.L2_HistoryCoding240.Capacity.recurrence,
      ``SeedCore.L2_HistoryCoding240.Capacity.positive_weights,
      ``SeedCore.L2_HistoryCoding240.Capacity.rot_quadratic,
      ``SeedCore.L2_HistoryCoding240.Capacity.clock_cosine]⟩,
  ⟨"R36 · Zakaz sześciu naprzemiennych znaków", [.ConditionalSelection],
    "Dla standardowego próbkowania z n ≥ 6 ścisła alternacja sześciu kolejnych znaków jest niemożliwa przy stałym progu. Nie jest to zakaz wszystkich sześcioliterowych słów ani wniosek dla dowolnej permutacji czasu.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Capacity.no_six,
      ``SeedCore.L2_HistoryCoding240.Capacity.long_period,
      ``SeedCore.L2_HistoryCoding240.Capacity.any_window]⟩,
  ⟨"R36 · Interpolacja pięciu wartości", [.UnconditionalCore],
    "Pięć różnych faz wystarcza do zadania pięciu wartości rzeczywistych za pomocą stałej oraz pierwszej i drugiej harmonicznej. Wartości w pozostałych chwilach są związane tym samym sygnałem.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.FiveWords.trace_readout,
      ``SeedCore.L2_HistoryCoding240.FiveWords.recenter,
      ``SeedCore.L2_HistoryCoding240.FiveWords.interpolate_five,
      ``SeedCore.L2_HistoryCoding240.FiveWords.five_samples,
      ``SeedCore.L2_HistoryCoding240.FiveWords.clock_step,
      ``SeedCore.L2_HistoryCoding240.FiveWords.sampled_five]⟩,
  ⟨"R36 · 32 możliwe początki słowne", [.ConditionalSelection],
    "Na zegarze 60 wartości ±1 odtwarzają każde słowo długości pięć. Można zachować niezerowość obu harmonicznych z marginesem co najmniej 1/2. Parametry początkowe zależą od słowa.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.FiveWords.complete,
      ``SeedCore.L2_HistoryCoding240.FiveWords.both_harmonics,
      ``SeedCore.L2_HistoryCoding240.FiveWords.count_valid]⟩,
  ⟨"R36 · Przygotowanie przy wspólnym odczycie", [.ConditionalSelection],
    "Jedna ustalona dynamika odczytuje całe słowo ze stałej i dwóch par amplitud. Odczyt nie wykonuje kolejnych niezależnych zapisów do jednej pary.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.FiveWords.observe_motion,
      ``SeedCore.L2_HistoryCoding240.FiveWords.prepared_start]⟩,
  ⟨"R36 · Kiedy sześć wartości można odtworzyć", [.UnconditionalCore],
    "Dla n ≥ 5 szósta zadana wartość musi dopełniać rekurencję. Warunek jest również wystarczający. Zależność dotyczy wartości rzeczywistych.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Capacity.six_samples_iff]⟩,
  ⟨"R86 · Wymiana słów i odległość na półokręgu", [.UnconditionalCore],
    "Po wspólnej zmianie kąta C ma dodatnią część rzeczywistą i zerową urojoną. Na tym otwartym półokręgu nie pomijamy długości C. Zachowanie odległości dotyczy wszystkich par przygotowanych słów.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Switch.signs,
      ``SeedCore.L2_HistoryCoding240.Switch.sign_exchange,
      ``SeedCore.L2_HistoryCoding240.Switch.chord,
      ``SeedCore.L2_HistoryCoding240.Switch.upper_unique]⟩,
  ⟨"R86 · Rozróżnienie czterech słów i możliwość zapisu", [.ConditionalSelection],
    "Dwie długości C i dwa znaki X dają cztery rozróżnialne odczyty. Dwa niezależne przełączniki izometryczne wymusiłyby powtórzenie punktu. Przykład drugiego przełączenia zmienia kwadrat cięciwy.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Switch.one_angle,
      ``SeedCore.L2_HistoryCoding240.Switch.four_loose,
      ``SeedCore.L2_HistoryCoding240.Switch.changed_interval,
      ``SeedCore.L2_HistoryCoding240.Switch.one_angle_ray]⟩,
  ⟨"R87 · Kontrola pary po ćwierćobrocie", [.UnconditionalCore],
    "Porównanie kwadratów odległości dla obu porządków tej samej pary wydziela wyznacznik i różnicę kwadratów osi. Ćwierćobrót tarczy dopuszcza oba znaki mnożnika osi.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Switch.turn_twice,
      ``SeedCore.L2_HistoryCoding240.Switch.lag_self,
      ``SeedCore.L2_HistoryCoding240.Switch.lag_cross,
      ``SeedCore.L2_HistoryCoding240.Switch.square_lower,
      ``SeedCore.L2_HistoryCoding240.Switch.same_side,
      ``SeedCore.L2_HistoryCoding240.Switch.stability,
      ``SeedCore.L2_HistoryCoding240.Switch.gate_comp,
      ``SeedCore.L2_HistoryCoding240.Switch.swapped,
      ``SeedCore.L2_HistoryCoding240.Switch.chord_zero]⟩,
  ⟨"R87 · Granica 3η i przypadek bezbłędny", [.ConditionalSelection, .ExternalParameter],
    "Dla każdego z dwóch przełączników dopuszczamy błąd η między chwilą początkową a ćwierćobrotem. Dla pewnej pary różnych słów mniejszy z kwadratów cięciw do drugiego punktu i jego półobrotu wynosi najwyżej 3η. Przy η = 0 odpada wspólny bezbłędny odczyt.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Switch.two_switch_bound,
      ``SeedCore.L2_HistoryCoding240.Switch.no_two_switches]⟩,
  ⟨"R96 · Porównanie pomiędzy chwilami", [.UnconditionalCore],
    "Wszystkie punkty jednostkowe mają porządek (X, Im C, Re C). Przy niezerowej części urojonej obrotu zachowanie porównań wymusza zbieżność odpowiedniej pary wprost lub po półobrocie.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Switch.lag_formula,
      ``SeedCore.L2_HistoryCoding240.Switch.swap_rigid,
      ``SeedCore.L2_HistoryCoding240.Switch.paired,
      ``SeedCore.L2_HistoryCoding240.Switch.unit_ray,
      ``SeedCore.L2_HistoryCoding240.Switch.d2_chord,
      ``SeedCore.L2_HistoryCoding240.Switch.same_interval]⟩,
  ⟨"R90 · Warunek metryczny zapisu", [.ConditionalSelection],
    "W próbie obejmującej chwile 0 i k wymagamy zachowania norm i interwału równonormowych par oraz właściwej zmiany etykiet. Globalna izometria spełnia część metryczną. Sama poprawność etykiet nie wystarcza.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Switch.writes_of_preservesPair,
      ``SeedCore.L2_HistoryCoding240.Switch.writes_of_d2,
      ``SeedCore.L2_HistoryCoding240.Switch.writes_of_direction_isometry,
      ``SeedCore.L2_HistoryCoding240.Switch.mapLag]⟩,
  ⟨"R96 · Działanie na historii kierunków", [.UnconditionalCore],
    "Dopuszczalny krok ma wspólny znak osi i ustalony obrót C. Równość kierunków początkowych propaguje się na cały zapis kierunków. Nie ustalamy przy tym wspólnej fazy amplitud.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Switch.axis_sign,
      ``SeedCore.L2_HistoryCoding240.Switch.iter_read,
      ``SeedCore.L2_HistoryCoding240.Switch.iter_direction,
      ``SeedCore.L2_HistoryCoding240.Switch.record_eq,
      ``SeedCore.L2_HistoryCoding240.Switch.phase_unit,
      ``SeedCore.L2_HistoryCoding240.Switch.half_of_even,
      ``SeedCore.L2_HistoryCoding240.Switch.halfway,
      ``SeedCore.L2_HistoryCoding240.Switch.off_axis]⟩,
  ⟨"R90 · Wykluczenie ćwierćobrotu jako drugiej chwili", [.ConditionalSelection],
    "Wymagany jest wspólny czytnik historii rozpoczynanych w 0 i po półobrocie. Dwa polecenia sprawne w 0 i ćwierć obiegu później wykluczają taki czytnik. Na zegarze bazowym próba dotyczy k = 15.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Switch.memory_limit,
      ``SeedCore.L2_HistoryCoding240.Switch.memory60]⟩,
  ⟨"R96 · Przeszkoda dla obrotu z częścią urojoną", [.ConditionalSelection],
    "Poza osią rzeczywistą dwa polecenia w 0 i k wykluczają poprawność wspólnego czytnika historii w 0 i w chwili realizującej półobrót na kierunkach. Nie wybieramy kolejności kroków rzędu 60.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Switch.nonreal_limit]⟩,
  ⟨"R96 · Drugi zapis przy każdej dozwolonej kolejności", [.ConditionalSelection],
    "Dla dokładnego rzędu 60, jednostkowych przygotowań i wspólnego czytnika w 0 i 30 dwie stałe operacje zapisu w 0 i k wymagają k = 30 w zakresie 0 < k < 60. Konieczność nie wymaga wyboru gałęzi F.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Switch.opposite_every_order,
      ``SeedCore.L2_HistoryCoding240.Switch.opposite_of_direction]⟩,
  ⟨"R90 · Jedyna dodatkowa chwila w cyklu bazowym", [.ConditionalSelection],
    "Dla kąta π/60 i 0 < k < 60 wspólny odczyt historii w 0 i 30 oraz obie izometryczne operacje wymuszają k = 30. Osiągalność korzysta z osobnej konstrukcji R92.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Switch.only_opposite]⟩,
  ⟨"R91 · Siatki 60 i 120 faz", [.UnconditionalCore],
    "Kąt obrotu C jest dwukrotnością kąta Q. Podstawowy mnożnik tarczy ma rząd 60. Jego wybrany półkrok ma rząd 120 i odpowiada kątowi π/60 na tarczy.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.rot_as_exp,
      ``SeedCore.L2_HistoryCoding240.Code.dial_angle,
      ``SeedCore.L2_HistoryCoding240.Code.half_step,
      ``SeedCore.L2_HistoryCoding240.Code.fine_order,
      ``SeedCore.L2_HistoryCoding240.Code.target_order,
      ``SeedCore.L2_HistoryCoding240.Code.unit_rot]⟩,
  ⟨"R95 · Jedno ustalenie kierunku odniesienia", [.ConditionalSelection],
    "Dwa maksima przy jednostkowym starcie zapewniają żywą tarczę i odpowiednie nachylenie. Obrót Q o minus połowę argumentu ustawia C na dodatniej półosi. Wybór rzędu 60 wymaga dalszej przesłanki.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.reference_angle,
      ``SeedCore.L2_HistoryCoding240.Code.from_maxima]⟩,
  ⟨"R91 · Żywa referencja i cztery przygotowania", [.ConditionalSelection],
    "Dla wybranego początku wymagamy normy jednostkowej, 3X² = 1 i dodatniego rzeczywistego C. Oba znaki osi są możliwe. Cztery słowa oznaczają alternatywne przygotowania tej samej pary.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.reference_exists,
      ``SeedCore.L2_HistoryCoding240.Code.live,
      ``SeedCore.L2_HistoryCoding240.Code.real_dial,
      ``SeedCore.L2_HistoryCoding240.Code.start_spec,
      ``SeedCore.L2_HistoryCoding240.Code.starts,
      ``SeedCore.L2_HistoryCoding240.Code.start_tilt,
      ``SeedCore.L2_HistoryCoding240.Code.preserve_shapes]⟩,
  ⟨"R92 · Dwa impulsy o stałym działaniu", [.UnconditionalCore],
    "Pierwszy impuls zmienia znak X. Drugi sprzęga C i obraca je o wybrany półkrok. Oba zachowują normy oraz interwały i są inwolucjami w zakresie określonym w typach.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.first_isometry,
      ``SeedCore.L2_HistoryCoding240.Code.second_isometry,
      ``SeedCore.L2_HistoryCoding240.Code.second_action,
      ``SeedCore.L2_HistoryCoding240.Code.pulse_involutions]⟩,
  ⟨"R92 · Przełączanie przygotowań przed startem", [.ConditionalSelection],
    "Impulsy zmieniają odpowiednie bity w chwili początkowej. Obie kolejności dają te same odczyty bitów po ewolucji. Wniosek o odczycie nie ustala globalnej fazy pary.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.first_write,
      ``SeedCore.L2_HistoryCoding240.Code.second_write,
      ``SeedCore.L2_HistoryCoding240.Code.both_orders]⟩,
  ⟨"R91 · Kierunek po dowolnej liczbie taktów", [.UnconditionalCore],
    "Składowa X gałęzi F zmienia znak co krok. C obraca się o mnożnik fazowy. Utożsamiamy wyniki na poziomie kierunków i redukujemy chwilę modulo 60.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.point_eq_iff,
      ``SeedCore.L2_HistoryCoding240.Code.ray_components,
      ``SeedCore.L2_HistoryCoding240.Code.iterate_axis,
      ``SeedCore.L2_HistoryCoding240.Code.iterate_axis_F,
      ``SeedCore.L2_HistoryCoding240.Code.iterate_dial,
      ``SeedCore.L2_HistoryCoding240.Code.position_formula,
      ``SeedCore.L2_HistoryCoding240.Code.at_tick,
      ``SeedCore.L2_HistoryCoding240.Code.after_lap,
      ``SeedCore.L2_HistoryCoding240.Code.reduce_tick]⟩,
  ⟨"R91 · Dekoder 240 kierunków", [.ConditionalSelection],
    "Na skalibrowanym kodzie cztery słowa i 60 chwil dają 240 różnych kierunków. Odczyt zwraca słowo i chwilę modulo 60. Poza obrazem kodu zachowanie dekodera nie jest specyfikowane.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.labels_distinct,
      ``SeedCore.L2_HistoryCoding240.Code.code_size,
      ``SeedCore.L2_HistoryCoding240.Code.read_encode,
      ``SeedCore.L2_HistoryCoding240.Code.read_position,
      ``SeedCore.L2_HistoryCoding240.Code.decode,
      ``SeedCore.L2_HistoryCoding240.Code.ready]⟩,
  ⟨"R92 · Odwrócenie czasu przez drugi impuls", [.ConditionalSelection],
    "Pierwszy bit można zmienić w dowolnej chwili. Drugi stały impuls odwraca numerację taktu. W cyklu bazowym zachowuje chwilę dokładnie w 0 i 30 modulo 60, a chwilę 15 przenosi w 45.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.axis_factor,
      ``SeedCore.L2_HistoryCoding240.Code.first_transport,
      ``SeedCore.L2_HistoryCoding240.Code.reverse_factors,
      ``SeedCore.L2_HistoryCoding240.Code.second_transport,
      ``SeedCore.L2_HistoryCoding240.Code.calibrated_actions,
      ``SeedCore.L2_HistoryCoding240.Code.flip_first_any,
      ``SeedCore.L2_HistoryCoding240.Code.reversed_tick,
      ``SeedCore.L2_HistoryCoding240.Code.second_at_quarter,
      ``SeedCore.L2_HistoryCoding240.Code.second_keeps_time_iff]⟩,
  ⟨"R95 · Odwracalność zmiany numeracji", [.UnconditionalCore],
    "Dla każdego generatora rzędu 60 istnieje wykładnik d względnie pierwszy z 60. Mnożenie przez d jest permutacją reszt i ma odwrotność. Sam rząd nie wybiera jednej kolejności.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.cycle_generator,
      ``SeedCore.L2_HistoryCoding240.Code.generator_odd,
      ``SeedCore.L2_HistoryCoding240.Code.unmap_mul,
      ``SeedCore.L2_HistoryCoding240.Code.undo_tick,
      ``SeedCore.L2_HistoryCoding240.Code.remap,
      ``SeedCore.L2_HistoryCoding240.Code.tick_permutation]⟩,
  ⟨"R95 · Odczyt po zmianie generatora", [.ConditionalSelection, .ExternalParameter],
    "Ustalamy zgodność kroku z potęgą d wzorcowego generatora i używamy odwrotnej numeracji przy dekodowaniu. Zapis pierwszego bitu nadal zachowuje czas. Dla drugiego stałego impulsu zachodzi 15 ↦ 45.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.arbitrary_tick,
      ``SeedCore.L2_HistoryCoding240.Code.calibrated_position,
      ``SeedCore.L2_HistoryCoding240.Code.calibrated_read,
      ``SeedCore.L2_HistoryCoding240.Code.calibrated_first,
      ``SeedCore.L2_HistoryCoding240.Code.calibrated_quarter]⟩,
  ⟨"R95 · Zależność geometrii od startu", [.UnconditionalCore],
    "Rozkład wyznacznika i miary figury oddziela wagę stanu od położenia kolejnych odczytów. Przy jednostkowości i 3X² = 1 kwadrat wagi wynosi 4/27.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.tick_in_frame,
      ``SeedCore.L2_HistoryCoding240.Code.frame_det,
      ``SeedCore.L2_HistoryCoding240.Code.frame_sub,
      ``SeedCore.L2_HistoryCoding240.Code.frame_volume,
      ``SeedCore.L2_HistoryCoding240.Code.shape_factors,
      ``SeedCore.L2_HistoryCoding240.Code.frame_weight_sq]⟩,
  ⟨"R95 · Zachowanie obu ekstremów", [.ConditionalSelection],
    "Przenosimy oba maksima przy tych samych odstępach p i q na inne jednostkowe przygotowanie o 3X² = 1. Nie przyjmujemy, że dowolny krok czy dowolne odstępy realizują maksima.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.transfer_shapes]⟩,
  ⟨"R95 · Sterowanie zależne od próbki", [.ConditionalSelection],
    "Znak Re(C⁶⁰) rozróżnia drugi bit na skalibrowanej siatce. Wybór przeciwnego kąta Q zależy od stanu. Zachowanie normy pojedynczej pary nie zapewnia zachowania interwałów między parami.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.norm_feedback,
      ``SeedCore.L2_HistoryCoding240.Code.half_power,
      ``SeedCore.L2_HistoryCoding240.Code.opposite_tick,
      ``SeedCore.L2_HistoryCoding240.Code.power_at,
      ``SeedCore.L2_HistoryCoding240.Code.real_power,
      ``SeedCore.L2_HistoryCoding240.Code.power_decision,
      ``SeedCore.L2_HistoryCoding240.Code.harmonic_bit,
      ``SeedCore.L2_HistoryCoding240.Code.switch_step]⟩,
  ⟨"R95 · Zapis ze sprzężeniem zwrotnym i odczyt słowa", [.ConditionalSelection],
    "Po kalibracji regulator zmienia drugi bit bez zmiany chwili dla całego kodu. Wynik dotyczy kierunków. Jedna stała izometria spełnia silniejszy wymóg tylko w chwilach wybranych przez R92 i R96.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.feedback_position,
      ``SeedCore.L2_HistoryCoding240.Code.feedback_any,
      ``SeedCore.L2_HistoryCoding240.Code.feedback_decoded,
      ``SeedCore.L2_HistoryCoding240.Code.calibrated_switch,
      ``SeedCore.L2_HistoryCoding240.Code.reordered_read,
      ``SeedCore.L2_HistoryCoding240.Code.history_read,
      ``SeedCore.L2_HistoryCoding240.Code.pulse_descends]⟩,
  ⟨"R94 · Wielomiany na 120 równych fazach", [.UnconditionalCore],
    "Rozpatrujemy pełne rzeczywiste wielomiany trygonometryczne z wyrazem stałym. Początkowa faza może zostać włączona do współczynników.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Harmonic.rot_as_exp,
      ``SeedCore.L2_HistoryCoding240.Harmonic.rot_pow,
      ``SeedCore.L2_HistoryCoding240.Harmonic.grid_phase,
      ``SeedCore.L2_HistoryCoding240.Harmonic.zeta_primitive,
      ``SeedCore.L2_HistoryCoding240.Harmonic.zeta_thirty,
      ``SeedCore.L2_HistoryCoding240.Harmonic.zeta_sixty,
      ``SeedCore.L2_HistoryCoding240.Harmonic.fourier_re,
      ``SeedCore.L2_HistoryCoding240.Harmonic.fourier_shift,
      ``SeedCore.L2_HistoryCoding240.Harmonic.onGrid_iff_trig]⟩,
  ⟨"R94 · Przeszkoda poniżej stopnia 60", [.UnconditionalCore],
    "Na 120 równomiernych fazach suma naprzemienna znika dla każdego stopnia poniżej 60. Wymagamy ścisłego rozdzielenia próbek. Jedna stała progowa i zmiana początku siatki nie usuwają przeszkody.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Harmonic.cancelled,
      ``SeedCore.L2_HistoryCoding240.Harmonic.alternating_zero,
      ``SeedCore.L2_HistoryCoding240.Harmonic.signed_re,
      ``SeedCore.L2_HistoryCoding240.Harmonic.threshold_zero,
      ``SeedCore.L2_HistoryCoding240.Harmonic.threshold_impossible,
      ``SeedCore.L2_HistoryCoding240.Harmonic.trig_threshold_impossible,
      ``SeedCore.L2_HistoryCoding240.Harmonic.low_impossible]⟩,
  ⟨"R94 · Osiągalność minimalnego stopnia", [.UnconditionalCore],
    "Na tej samej siatce pojedyncza składowa stopnia 60 realizuje naprzemienność. Można skorygować stały próg i przesunięcie fazy. Wynik dotyczy klasy wielomianów trygonometrycznych.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Harmonic.degree_sixty,
      ``SeedCore.L2_HistoryCoding240.Harmonic.fourier_tone,
      ``SeedCore.L2_HistoryCoding240.Harmonic.fourier_add,
      ``SeedCore.L2_HistoryCoding240.Harmonic.fourier_scale,
      ``SeedCore.L2_HistoryCoding240.Harmonic.sharp_threshold]⟩,
  ⟨"R92 · Konieczność i osiągalność dwóch chwil", [.ConditionalSelection],
    "Dla skonstruowanego kodu spełniającego oba maksima zapis w 0 i k przez dwie stałe izometrie jest możliwy dla 0 < k < 60 dokładnie przy k = 30. Chwile podania impulsów są częścią sterowania.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.calibrated_writes,
      ``SeedCore.L2_HistoryCoding240.Code.both_opposite,
      ``SeedCore.L2_HistoryCoding240.Code.write_iff,
      ``SeedCore.L2_HistoryCoding240.Code.sharp60]⟩,
  ⟨"R95 · Od dwóch figur do kodu", [.ConditionalSelection],
    "Dwa maksima oraz dokładny rząd 60 umożliwiają wspólną kalibrację, odczyt 240 pozycji i oba rodzaje zapisu. Nie wyprowadzamy rzędu 60 z samych ekstremów.",
    [], [], [
      ``SeedCore.L2_HistoryCoding240.Code.code_from_maxima]⟩,
  ⟨"R101 · Dwa równoleżniki i faza względna", [.UnconditionalCore],
    "Jednostkowość i 3X² = 1 dają |C|² = 2/3. Sygnatury są niezerowe, a ich ilorazy jednostkowe. Zmiana odniesienia zachowuje względne fazy.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.lat_radius,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.lat_x_ne,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.lat_c_ne,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.sig_ne,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.lat_axis,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.clock_ratio_unit,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.ratio_split,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.ratio_unit,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.ratio_rebase,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.ratio_self]⟩,
  ⟨"R101 · Przesuwanie początków orbit", [.ConditionalSelection],
    "Pracujemy na gałęzi F o dokładnym rzędzie tarczy 60. Przesunięcie wewnątrz historii zachowuje XC³⁰ i dowolny iloraz względem ustalonej referencji. Zgodność potęg pozwala dobrać takt.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.half_period,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.iter_x,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.iter_c,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.lat_iter,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.signature_iter,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.ratio_iter,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.match_phase]⟩,
  ⟨"R101 · Cięciwa i argument zespolony", [.UnconditionalCore],
    "Stosujemy argument główny liczby jednostkowej. Potęgowanie do 30. potęgi może zawijać kąt, więc odtwarzanie najmniejszej odległości wymaga wyboru reprezentanta.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.direction_chord,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.rot_as_exp,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.rot_power,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.rot_arg_unit,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.principal_rot,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.power_thirty,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.root_angle_le,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.phase_distance]⟩,
  ⟨"R101 · Minimum między dwiema historiami", [.ConditionalSelection],
    "Wartości X o przeciwnych znakach dają osobne ograniczenie dolne. Na jednym równoleżniku minimum kwadratu cięciwy zależy od argumentu ilorazu sygnatur i jest osiągane przy odpowiednim przesunięciu czasu.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_axis_ratio,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_axis_distance,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.opposite_axis_lower,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.center_lower,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.match_center_phase,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.match_center,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.orbit_minimum]⟩,
  ⟨"R101 · Od progu kątowego do długości", [.ConditionalSelection],
    "Kąt π/2 między sygnaturami odpowiada odstępowi π/60 na równoleżniku. Próg 4(1−cos(π/60))/3 jest kwadratem odległości. Długość cięciwy wynosi 2√(2/3) sin(π/120).",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.clearance_iff_angle,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.gap_iff,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.length_pos,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.clearance_sq,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.clearance_pos,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.clearance_sqrt]⟩,
  ⟨"R101 · Cztery rozdzielone punkty na okręgu", [.UnconditionalCore],
    "Po umieszczeniu pierwszego punktu w 1 cztery etykiety o parach z niedodatnim iloczynem skalarnym muszą tworzyć kwadrat. Wniosek nie określa numeracji pozostałych etykiet.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.label_unit,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.label_separated,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.label_spaced,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.spaced_injective,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.spaced_left,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.spaced_dot,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.spaced_im,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.three_signs,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.spaced_coords,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.spaced_antipode,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.spaced_is_label,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.force_square]⟩,
  ⟨"R101 · Dokładny warunek upakowania", [.ConditionalSelection],
    "Przy czterech wybranych historiach i ustalonych równoleżnikach warunek odstępu jest równoważny układowi ilorazów 1, i, −1, −i z dokładnością do permutacji słów.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.best_label,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.packed_of_square,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.packed_iff_square,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.label_successor,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.square_neighbor_at,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.square_neighbor]⟩,
  ⟨"R101 · Osiągnięcie i maksymalność odstępu", [.ConditionalSelection],
    "W każdym układzie czterech historii znajdzie się para chwil o odległości najwyżej 2√(2/3) sin(π/120). Kwadrat względnych sygnatur osiąga ten kres. Pozwalamy porównywać różne chwile.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.square_attains,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.optimum_iff_square,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.packed_length,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.upper_limit_first,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.upper_limit,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.upper_length]⟩,
  ⟨"R101 · Odstępy w obrębie jednej historii", [.ConditionalSelection],
    "Dwa takty tej samej historii rozróżniamy modulo 60. Najbliższe różne kierunki na jednym równoleżniku tej historii dzieli 12° na tarczy. Ich cięciwa przekracza minimum pomiędzy historiami.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.rot_compose,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_history_formula,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_clock_iff,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_direction_iff,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.nonzero_turn,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.clearance_lt_internal,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_history_lower,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_history_strict,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_history_minimum]⟩,
  ⟨"R101 · Wszystkie 240 pozycji przy optimum", [.ConditionalSelection],
    "Minimum dotyczy całego zbioru różniących się adresów. W każdym optimum jest 120 różnych kierunków na każdym równoleżniku. Liczba pozycji nie oznacza tylu niezależnych rejestrów.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.observed_separation,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.observed_injective,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.observed_minimum,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.reverse_time_axis,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.latitude_counts]⟩,
  ⟨"R102 · Obrót odniesienia i tożsamość historii", [.ConditionalSelection],
    "Wspólny obrót Q pozostawia ilorazy sygnatur bez zmian. Iloraz równy jeden oznacza zgodność kierunków z dokładnością do przesunięcia o mniej niż 60 taktów przy ustalonej gałęzi F.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.ratio_rotation,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.ratio_one_iff]⟩,
  ⟨"R106 · Oddzielenie dwóch par wierzchołków", [.UnconditionalCore],
    "Dla sześciu kwadratów odległości równych 8/3 istnieje funkcjonał afiniczny rozdzielający wskazany podział na pary. Wersja z zerowym progiem korzysta z jednostkowości. Dopuszczamy przesunięty czworościan.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.label_wordAt,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.phase_label,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.pair_contrast,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.pair_values,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.separate_pairs_affine,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.separate_pairs]⟩,
  ⟨"R106 · Dolna granica stopnia dla czworościanu", [.ConditionalSelection],
    "Na 120 równych fazach odczyt stałych wierzchołków według etykiety słowa wymusiłby ścisłą alternację rozdzielonej współrzędnej. Żaden wspólny stopień poniżej 60 nie wystarcza w tej klasie trygonometrycznej.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.scalar_onGrid,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.pair_signal,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.tetra_degree]⟩,
  ⟨"R106 · Dokładny stopień odczytu harmonicznego", [.ConditionalSelection],
    "Odczyt używa dwóch harmonicznych stopni 30 i 60. Przy wagach kwadratowych 1/3 i 2/3 otrzymujemy jednostkowe wierzchołki. Kres jest osiągnięty bez twierdzenia o minimalności w innych klasach odczytu.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.at_one_sign,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex_coordinates,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex_unit,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex_regular,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex_degree,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex_attained,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex_minimum]⟩,
  ⟨"R104 · Dwa rodzaje krawędzi o kwadracie 8/3", [.UnconditionalCore],
    "Dla 3X² = 1 i jednostkowej normy ta sama wartość X wymaga przeciwnych C. Przeciwny X wymaga prostopadłych C, czyli przeciwnych kwadratów C. Obie możliwości zachowują XC².",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.transverse,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.perpendicular_square,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.edge_split,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.edge_signature]⟩,
  ⟨"R104 · Warunek nieparzystości w XC⁶ᵈ", [.UnconditionalCore],
    "Przy tej samej krawędzi XC⁶ᵈ jest zachowane dla d nieparzystego, w tym d = 5. Dla parzystego d krok F(π/4) odwraca znak tej niezerowej wielkości. Sam kwadrat cięciwy 8/3 nie wystarcza wówczas do równości.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.edge_invariants,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.quarter_dial,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.edge_even_counterexample]⟩,
  ⟨"R102 · Rozróżnienie czterech etykiet", [.UnconditionalCore],
    "Cztery wartości względnej sygnatury rozdzielają obydwa bity. Rozpoznawanie etykiety zakłada ustalenie konwencji słów i odniesienia.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.label_inj,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.label_range]⟩,
  ⟨"R105 · Jednoznaczność wag rzutu", [.ConditionalSelection],
    "W klasie rzutu na składowe Y i Y² jednostkowość oraz równość cięciw wyznaczają kwadraty wag odpowiednio 2/3 i 1/3. Nie wyznaczają znaków współczynników ani dowolnego modelu odczytu.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.unique_weights,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.projected_unit,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.projected_distance,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.stars,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.vertex_layer]⟩,
  ⟨"R104 · Krawędź pozostaje w jednej historii", [.ConditionalSelection],
    "Dla rzędu 60 na gałęzi F równość XC³⁰ charakteryzuje jedną orbitę kierunków. Zmiana dopuszczalnego generatora nie zmienia tej orbity. Równość orbit nie oznacza, że każda para wewnątrz ma kwadrat odległości 8/3.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.edge_same_history,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.orbit_iff,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.same_orbits]⟩,
  ⟨"R105 · Surowy iloczyn i jego kalibracja", [.UnconditionalCore],
    "Dla jednostkowego startu z 3X² = 1 kwadrat modułu XC³⁰ wynosi (2/3)³⁰/3. Wartości 1, i, −1, −i dotyczą Y po podzieleniu przez sygnaturę odniesienia. Bez tego kroku iloczyn nie jest jednostkowy.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.raw_amplitude,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.signature_live,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.harmonics]⟩,
  ⟨"R102 · Wszystkie 16 generatorów", [.UnconditionalCore],
    "Każdy krok tarczy o rzędzie 60 odpowiada dokładnie jednemu wykładnikowi d w zakresie 0,…,59 względnie pierwszemu z 60. Dla każdego z nich istnieje realizacja F. Lista nie ustala orientacji ani skali czasu.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Selection.generator_list,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Selection.sixteen,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Selection.primitive_step,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Selection.generator_iff,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Selection.generator_angle]⟩,
  ⟨"R109 · Najkrótszy dopuszczalny okres", [.ConditionalSelection],
    "Wśród okresów osiągalnych przy dwóch maksimach wymagamy trzech różnych czynników pierwszych i wybieramy najmniejszy okres. Wtedy otrzymujemy 60. Same dwa maksima dopuszczają także przykład o okresie 12.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Selection.least_attainable,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Selection.selected,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Selection.shorter_example]⟩,
  ⟨"R107 · Trzy ruchy na przestrzeni adresów", [.ConditionalSelection],
    "Przesunięcia 20, 15, 12 wraz z odpowiednimi zmianami bitów mają odwracalne, komutujące działania na adresach. Trójka reszt z 6 × 4 × 10 prowadzi z każdego adresu do każdego innego jednoznacznie.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Moves.chart_moves,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Moves.chart_period,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Moves.periods,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Moves.reverse_by_steps,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Moves.reversible,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Moves.directions_commute,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Moves.route_difference,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Moves.all_places]⟩,
  ⟨"R107 · Jedyny możliwy rozmiar regularnej gwiazdy", [.UnconditionalCore],
    "Dla czterech jednostkowych punktów w trzech wymiarach sześć jednakowych kwadratów odległości wymusza 0 albo 8/3. Pierwszy przypadek oznacza zbieżność wszystkich punktów.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Regular.gram_entry,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Regular.regular_chord,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Regular.excludes_all_sizes]⟩,
  ⟨"R108 · Odległości dla wszystkich par chwil", [.UnconditionalCore],
    "Koszt mierzymy supremum bezwzględnej zmiany kwadratu cięciwy na parach pozycji. Można ograniczyć się do obu czasów z zakresu 0,…,59. Zmiana słów zachowuje numer każdej chwili.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.position_mod_sixty,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.tolerance_iff_places,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.d2_clock,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.dial_power,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.transverse_chord,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.ray_metric,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.quarter_formula,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.sin_small,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.switchingCost_pos]⟩,
  ⟨"R108 · Dwie zmiany bitu o znanym koszcie", [.ConditionalSelection],
    "Na obu równoleżnikach pierwszy bit można zmienić izometrycznie. Przełączenie drugiego lub obu bitów osiąga dokładnie koszt 8 sin(π/60)/3. Porównujemy wszystkie pary, także z różnych chwil.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.easy_switch,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.first_iff,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.toggle_delta,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.toggle_cost,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.combined_iff,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.attained,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.toggle_iff]⟩,
  ⟨"R108 · Ostry koszt stałej permutacji", [.ConditionalSelection],
    "Dla 3x² = 1 oraz |c|² = 2/3 każda stała permutacja zmieniająca drugi bit co najmniej jednego słowa osiąga na pewnej parze błąd co najmniej 8 sin(π/60)/3. Ograniczenie jest osiągalne.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.smaller_pair,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.price_witness,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.price,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.sharp_cost,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.best_switch]⟩,
  ⟨"R108 · Co zmienia zależność od chwili", [.UnconditionalCore],
    "Przełączenie wyłącznie w chwili 30 ma błąd najwyżej π/45, ściśle poniżej granicy stałych permutacji. Zmienna w czasie rodzina operacji nie spełnia założeń dolnego ograniczenia.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.one_end_cost,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.timed_counterexample]⟩,
  ⟨"R102 · Cztery historie po ustaleniu odniesienia", [.ConditionalSelection],
    "Dla skalibrowanych początków iloraz XC³⁰ względem referencji jest stałą etykietą całej historii. Obowiązuje dokładny rząd 60 i gałąź F, łącznie z odwrotną numeracją zegara.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.reference_lat,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.start_lat,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.reference_weights,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.history_start,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.history_code]⟩,
  ⟨"R104 · Krawędź nie zmienia słowa", [.ConditionalSelection],
    "W zbiorze 240 pozycji każda chwilowa krawędź o kwadracie 8/3 łączy jednakowe słowa. To ograniczenie dla kierunków chwilowych przy odczycie F.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.edge_same_word]⟩,
  ⟨"R105 · Stały wierzchołek historii", [.ConditionalSelection],
    "Po podzieleniu przez sygnaturę odniesienia Y i Y² tworzą kierunek niezależny od taktu. Każde dwa różne słowa mają kwadrat cięciwy 8/3. Punkt historii jest wynikiem zadanego rzutu.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.image_eq,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.image_edge,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.project_turn]⟩,
  ⟨"R106 · Stopień dla skalibrowanej referencji", [.ConditionalSelection],
    "Dla wybranego początku z 3X² = 1 rzut na cztery wierzchołki uzyskuje dokładny stopień 60 w klasie wielomianów na siatce faz.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.degree_of_readout]⟩,
  ⟨"R101 · Istnienie układu optymalnego", [.ConditionalSelection],
    "Cztery stany z jednej referencji realizują wymaganą odległość. Każdy punkt porównujemy ze wszystkimi chwilami pozostałych historii. Wybrany sposób przygotowania jest konstrukcją wystarczającą.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.start_square,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.code_packed,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.pack_exists]⟩,
  ⟨"R107 · Dwie geometrie na tych samych stanach", [.ConditionalSelection],
    "Obraz historii realizuje regularne gwiazdy na karcie 240 pozycji z R77. Odczyt chwilowy jest różnowartościowy, lecz przy tych samych ruchach nie tworzy ani jednej takiej gwiazdy, nawet po dopuszczeniu innego rozmiaru.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.state_read,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.state_stars,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.compare_readouts,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.no_instant_star]⟩,
  ⟨"R107 · Realizacja przesunięć na kierunkach", [.ConditionalSelection],
    "Po 20, 15 lub 12 taktach stosujemy odpowiednią operację na bitach. Dla drugiego bitu stosujemy sterowanie zwrotne. Wynik nie wymaga ani nie dowodzi globalnej izometrii tego sterowania.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.advance,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.write_first,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.write_feedback,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.actual_moves]⟩,
  ⟨"R101 · Klasyfikacja wszystkich układów optymalnych", [.ConditionalSelection],
    "W każdym optimum można ustalić jedną wspólną orientację Q, permutację czterech słów i osobny początek każdej historii. Przesunięcia czasu mają wartości od 0 do 59. Nie zakładamy równości wspólnych faz amplitud.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.rotated_lat,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.align_reference,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.all_optima]⟩,
  ⟨"R102 · Jeden zbiór pozycji z dokładnością do obrotu", [.ConditionalSelection],
    "Dla dowolnego dopuszczalnego generatora i każdej referencji po wspólnym obrocie zbiory 240 kierunków są równe. Zgodność obrazu dopuszcza inne etykiety i inną numerację chwil.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.code_range,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.reference_range,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.rotated_observation,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.optimal_range]⟩,
  ⟨"R107 · Dotarcie do każdego kierunku", [.ConditionalSelection],
    "Na kodzie trzy ruchy komutują na poziomie kierunków. Z każdego reprezentanta adresu do wskazanego celu prowadzi dokładnie jedna trójka reszt z 6 × 4 × 10. Nie zakładamy zgodności faz globalnych.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.carries_iterate,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.commute_at,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.reachable_states]⟩,
  ⟨"R108 · Zmiana numeracji zachowuje ostry koszt", [.ConditionalSelection],
    "Ta sama kalibracja permutuje wszystkie pary rzeczywistych adresów. Dla każdej dopuszczalnej numeracji pierwszy bit ma koszt zero, a najlepsza stała zmiana drugiego bitu koszt 8 sin(π/60)/3.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.calibrated_metric,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.metric_iff,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.calibrated_cost]⟩,
  ⟨"R109 · Od dwóch figur do odczytu 240 pozycji", [.ConditionalSelection],
    "Dwa globalne ekstrema i wybór najkrótszego okresu o trzech różnych czynnikach pierwszych dają kod, optimum odległości, wierzchołki, osiągalność, dwie chwile zapisu i koszt operacji. To alternatywne stany. Nie wynika stąd jednoczesne istnienie 240 niezależnych pól.",
    [], [], [
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.realize_code,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.seed_to_histories,
      ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.seed_witness]⟩,
  ⟨"R113 · Przenoszenie faz po grafie", [.UnconditionalCore],
    "Na odwróconej krawędzi występuje odwrotność transportu w U(1). Przy zmianie ramy wkłady wierzchołków wewnętrznych redukują się parami. Iloczyn na zamkniętym spacerze jest niezmienny.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.connection_ext,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.gauge_comp,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.walkProduct_cons,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.walkProduct_append,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.walkProduct_gauge,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.loop_invariant]⟩,
  ⟨"R113 · Cechowanie względem drzewa", [.ConditionalSelection],
    "Wybieramy drzewo rozpinające i korzeń. Na drzewie istnieje jedna droga prosta między wierzchołkami. Po ustaleniu wartości w korzeniu trywializacja transportu drzewa jest jednoznaczna.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.treePath_isPath,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.treePath_self,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.treePath_step,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.walkProduct_tree_step,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.treeGauge_root,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.treeGauge_trivial,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.tree_walk_trivial,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.treeGauge_unique]⟩,
  ⟨"R113 · Redukcja do pętli fundamentalnych", [.ConditionalSelection],
    "Cechowanie sprowadza wszystkie łącza drzewa do jedności. Pozostałe wartości są iloczynami dla cykli fundamentalnych. Spójność pozwala wybrać drzewo i nie nakłada warunku zerowego prądu.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.fundamentalLoop_isCycle,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.holonomy_gauge,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.reduced_link,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.graph_phase_reduction,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.connected_phase_reduction,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.loop_factorization]⟩,
  ⟨"R113 · Pełność opisu transportu pętlami", [.UnconditionalCore],
    "W grafie spójnym zgodność holonomii charakteryzuje równoważność transportów przez zmianę ramy. Wartości poza drzewem mogą być zadane z odwracaniem orientacji. Na grafie skończonym liczba niezależnych krawędzi wynosi |E|−|V|+1.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.gauge_iff_holonomies,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.gauge_iff_loops,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.holonomy_reverse,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.holonomies_realizable,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.fundamental_count]⟩,
  ⟨"R113 · B33 · Cięciwa i nakładanie", [.UnconditionalCore],
    "Dla jednostkowych par czterokrotność kwadratu modułu nakładania wynosi 4 minus kwadrat cięciwy. Nieznikanie jest równoważne ścisłemu ograniczeniu poniżej 4. Dla prądu obowiązuje orientacja transportu SEED.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.chord_gram,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.overlap_current,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.gram_distance,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.edge_live_iff,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.hermitian_self,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.hermitian_scale,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.read_phase,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.same_ray_phase,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.overlap_scale,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.overlap_gauge]⟩,
  ⟨"R113 · B34 · Fazy względne na łączu", [.ConditionalSelection],
    "Przy rzeczywistym i niezerowym nakładaniu odniesienia warunek rzeczywistej wartości po zmianie faz wymusza iloraz ±1. Zanik nakładania wyłącza tę redukcję.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.real_unit_iff_sign,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.phase_ratio_iff,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.edge_sign_ratio,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.sign_ratio_trans]⟩,
  ⟨"R113 · B35 · Znaki na całym grafie", [.ConditionalSelection, .ExternalParameter],
    "Przy ustalonym transporcie, spójności, rzeczywistych niezerowych nakładaniach i κ,q ≠ 0 zerowy prąd wymusza względne znaki. Przypięcie początku usuwa jedną wspólną fazę. To warunek na przygotowanie.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.frame_iff_zeroCurrent,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.frame_live_iff,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.relative_signs_iff,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.factorAt_phase,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.factorAt_root,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.all_signs]⟩,
  ⟨"R113 · Działanie masek na ramie", [.UnconditionalCore],
    "Każda przypięta maska nad jednostkową ramą o rzeczywistych nakładaniach zachowuje zerowy prąd. Ustalenie niezerowych spinorów zapewnia rozróżnienie masek. Odwrotna redukcja wymaga dodatkowych warunków.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.bitSign_injective,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.bitSign_norm,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.signedField_injective,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.free_start]⟩,
  ⟨"R113 · B36 · Bijekcja i liczność przygotowań", [.ConditionalSelection, .ExternalParameter],
    "Na spójnym grafie dla zadanych promieni i początku oraz niezerowych κ,q i rzeczywistych, niezerowych nakładań mamy dokładnie 2 do potęgi |V|−1 pól początkowych. Nie liczymy rozwiązań ewolucji.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.free_signs,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.prepared_iff_signed,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.initial_bijection,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.pinned_count,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.prepared_count,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.prepared_count_240]⟩,
  ⟨"R113 · B36 · Dodatkowe utożsamienie miejsc", [.ConditionalSelection, .ExternalParameter],
    "Przy etykietach pokrywających wszystkie klasy i ramie stałej na każdej klasie liczymy przygotowania stałe na tych klasach. To osobne wymaganie. Wykładnik zależy od liczby klas pomniejszonej o jeden.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.class_bijection,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.class_count]⟩,
  ⟨"R113 · Graf 6 × 4 × 10 i transport", [.ConditionalSelection],
    "Na okresowej skrzynce z trzema dodatnimi krokami wybieramy łącza (1,i,i). Cofnięcie kroku odwraca odpowiednie łącze. Spójność uwzględnia wszystkie 240 miejsc.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.box_forward_adj,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.box_connected,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.boxLink_steps,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.boxLink_reverse]⟩,
  ⟨"R113 · Podniesienie słów do spinorów", [.ConditionalSelection],
    "Przy 3X² = 1, normie jednostkowej i rzeczywistej tarczy używamy zamiany amplitud oraz operacji poprzecznej. Ostatnia współrzędna miejsca ustala dodatkową fazę co drugiej płaszczyzny.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.transverse_profile,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.swap_profile,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.transverse_gram,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.vertex_profile,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.hermitian_reverse,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.hermitian_swap,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.vertex_gram,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.lastPhase_norm,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.lastPhase_step,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.lifted_profile,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.lifted_overlap,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.reference_amplitudes,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.overlap_reverse]⟩,
  ⟨"R113 · Prąd w skrzynce i niezerowość na krawędziach", [.ConditionalSelection, .ExternalParameter],
    "Fazy łączy wynikają z zadanych kątów przy niezerowym q. Rzeczywiste, niezerowe nakładania ramy sprawdzamy w obu orientacjach. Nie wyprowadzamy tego połączenia z dynamiki.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.box_angles,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.box_current_iff,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.edge_live,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.lifted_frame]⟩,
  ⟨"R113 · Dokładnie 2²³⁹ przygotowań", [.ConditionalSelection, .ExternalParameter],
    "Na 240 miejscach przy przypiętym początku, ustalonej ramie i κ,q ≠ 0 każda maska daje inne przygotowanie o zerowych prądach i tych samych kierunkach. Nie przyjmujemy ograniczenia do okresu dwa ani trwałości w czasie.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.box_prepared_count,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.full_box_count,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.positive_example,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.lifted_origin,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.full_box_classification]⟩,
  ⟨"R114 · Osiem klas parzystości", [.UnconditionalCore],
    "Trzy kroki są przemiennymi permutacjami. Stałość na ośmiu klasach parzystości jest równoważna niezmienności po dwóch krokach w każdej osi. Dopuszczamy też okres właściwy równy jeden.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.perm_step,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.step_comm,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.sign_xor,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.parity_representative,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.parity_step,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.two_step_reduce,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.period_two_iff]⟩,
  ⟨"R114 · 128 masek jako 16 × 8", [.ConditionalSelection],
    "Po przypięciu pierwszej wartości i ograniczeniu okresu do dzielnika dwóch cztery zwroty i trzy swobodne znaki wierszy dają 16 × 8 przypisań. Odtworzenie wszystkich znaków jest jednoznaczne.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.stitch_at,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.drift_stitch,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.thread_read,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.stitch_read,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.orientation_read,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.orientation_count,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.drift_count,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.sign_counts]⟩,
  ⟨"R115 · Sześć wzorów i rozkład 48 = 16 + 32", [.ConditionalSelection],
    "Wśród 16 orientacji dokładnie sześć ma sumę zero. Dwie szachownice obejmują 16 masek, cztery układy pasów obejmują 32. Klasy są rozłączne. Nie rozstrzygamy ich trwałości.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.checkerboard_iff,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.bands_iff,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.degree_zero,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.checkerboard_not_bands,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.pattern_counts,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.zero_sum_split]⟩,
  ⟨"R115 · Kierunki słów i odległość z L0", [.UnconditionalCore],
    "Dla dowolnych dwóch par amplitud działanie na słowach daje kierunki (X, Im C, Re C). Kwadrat odległości zgadza się z chordSq. Znak rzędnej można odczytać z jej wartości tylko przy y ≠ 0.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.word_direction,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.word_distance,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.ordinate_test]⟩,
  ⟨"R115 · B32 · Sześć lokalnych cięciw", [.ConditionalSelection],
    "Przy 3v² = 1 oraz a² + z² = b² + z² = c² + z² = 1 − v² czwórka jest foremna dokładnie dla b = c i warunku z = 0 lub b = −a. Gdy a = b = c = y, odchylenia kwadratów od 8/3 wynoszą 0 lub ±4yz.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.local_chords,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.six_lengths,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.local_regular_iff,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.ordinate_normal]⟩,
  ⟨"R115 · Szachownica na 240 miejscach", [.ConditionalSelection],
    "W rodzinie o 3v² = 1, y² + z² = 1 − v² znaki zależą od parzystości wiersza. Przy yz ≠ 0 foremność na całej siatce wymaga szachownicy i z niej wynika. Dla y = 0 każda orientacja przechodzi test.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.regular_at_iff,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.regular_iff_checks,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.bands_irregular]⟩,
  ⟨"R115 · Jeden węzeł rozdziela 48 masek", [.ConditionalSelection],
    "Przy 3v² = 1, y² + z² = 1 − v², y ≠ 0 i zerowej sumie zwrotów wystarcza dowolne miejsce. Z 48 masek 16 daje same foremne czwórki, a 32 nie dają żadnej. Brak wniosku o energii lub ewolucji.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.one_site_test,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.geometric_split]⟩,
  ⟨"R117 · B37 · Krawędzie i ściany", [.UnconditionalCore],
    "Na torusie 6 × 4 × 10 każda z 720 ścian ma cztery różne boki i każda z 720 krawędzi należy do czterech ścian. Krawędź zliczamy w orientacji dodatniej tylko raz.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.next_ne,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.axis_order,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.step_ne,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.torus_counts,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.four_sides,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.faceCost_boundary,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.saturated_square,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.sum_step,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.square_sum,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.all_faces,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.four_incident_faces]⟩,
  ⟨"R117 · B37 · Suma wag i równość", [.UnconditionalCore],
    "Gdy koszt każdej ściany jest co najmniej jeden, łączna masa wynosi co najmniej 180. Przy równości każda ściana ma koszt jeden, a suma wzdłuż każdej osi to 60. Rachunek obejmuje wagi rzeczywiste.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.fewest_edges,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.floor_iff,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.saturated_mass,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.saturated_axis_mass]⟩,
  ⟨"R117 · B40 · Niezmienność iloczynu na ścianie", [.UnconditionalCore],
    "Każda zmiana znaków w wierzchołkach wnosi na brzeg kwadratu dwa czynniki od każdego wierzchołka. Dla bazowego rozkładu znaków i dowolnej maski iloczyn znaków nakładań wynosi −1. Nie jest to obieg samych łączy.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.squareProduct_eq,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.mask_parity,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.mask_product,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.change_mask,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.mask_invariance,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.step_parity,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.bare_odd,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.signed_odd,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.signed_product,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.signed_faces]⟩,
  ⟨"R117 · Dolna granica 180 z 720", [.UnconditionalCore],
    "Nieparzysta liczba ujemnych boków każdej ściany oznacza jeden albo trzy. Co najmniej 180 krawędzi jest ujemnych. Przy równości na każdej ścianie występuje dokładnie jedna.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.mass_neg,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.faceCost_neg,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.faceNeg_eq,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.one_or_three,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.odd_floor,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.negative_bound,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.negative_eq_iff,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.masked_bound,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.masked_eq_iff]⟩,
  ⟨"R117 · Jawny świadek ostrości", [.UnconditionalCore],
    "Dziesięć warstw maski opisuje po osiem bitów zależnych od parzystości x i wartości y. Maska przypina początek i osiąga 180 ujemnych krawędzi. Bez warunku okresu dwa na wszystkich osiach.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.witness_pinned,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.witness_cell,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.witness_one,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.witness_count,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.sharp_bound]⟩,
  ⟨"R117 · B38 · Bilans na obu końcach", [.UnconditionalCore],
    "Wagi zerojedynkowe liczą incydencje krawędzi. Przy nasyceniu kosztu na każdej ścianie zerowe różnice poprzeczne ograniczałyby liczbę wybranych końców w wierzchołku do jednego.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.step_back,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.back_step,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.step_back_comm,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.cyclic_imbalance,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.binary_bounds,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.negWeight_binary,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.ends_total,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.perpendicular_zero,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.balanced_incidence_le_one,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.balanced_ends_le_one]⟩,
  ⟨"R117 · B38 · Przeszkoda i przykład ciągły", [.UnconditionalCore],
    "Przy 180 wybranych krawędziach mamy 360 końców na 240 wierzchołkach, co wyklucza pełny bilans binarny. Waga stała 1/4 pozwala na bilans po zdjęciu binarności. To wniosek kombinatoryczny.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.binary_minimum_unbalanced,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.minimum_unbalanced,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.certified_minimum,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.quarter_balanced]⟩,
  ⟨"R117 · B40 · Operacje ramy referencyjnej", [.ConditionalSelection],
    "Stałe łącza w kierunkach dodatnich to (1,i,i). Ich własny obieg jest równy 1. Dla dodatnich X i rzeczywistego dodatniego C oraz 3X² = 1 konkretna rama spinorów daje znaki nakładań z tabeli bazowej.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.flat_links,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.spinDot_neg,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.skew_adjoint,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.skew_square,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.skew_isometry,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.skew_exchange,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.skew_anticommute,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.exchange_overlap,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.skew_overlap,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.positive_skew,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.exchange_reverse,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.skew_reverse,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.exchange_skew_overlap,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.cross_skew_overlap,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.frame_overlap]⟩,
  ⟨"R117 · B40 · Ostre minimum ujemnych nakładań", [.ConditionalSelection],
    "W dodatniej karcie odniesienia dowolna maska daje rzeczywiste nakładania ±X po transporcie. Ich iloczyn na kwadracie wynosi −X⁴. Minimum 180 dotyczy znaków nakładań i nie jest zasadą minimalizacji energii.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.signedFrame_data,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.signed_spinDot,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.arbitrary_overlap,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.overlap_negative_iff,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.overlap_product,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.positive_reference_exists,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.overlap_count,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.overlap_minimum]⟩,
  ⟨"R114 · Przypięte tablice spinorów", [.ConditionalSelection],
    "Jednostkowa rama nie ma zerowych wektorów. Każda tablica różniąca się od niej znakami i stała na ośmiu klasach parzystości ma jednoznaczny opis. Przy ustalonym początku jest 128 takich tablic.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.frame_origin,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.spinDot_self,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.frame_unit,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.frame_ne_neg,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.array_count]⟩,
  ⟨"R114 · Zliczenie przy okresie dzielącym dwa", [.ConditionalSelection],
    "Dla 128 masek okresowych liczba ujemnych krawędzi wynosi 360 minus 30 razy suma czterech zwrotów. Minimum wynosi 240. Świadek osiągający 180 poza tą klasą nie ma wymaganego okresu.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.transverse_alternation,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.transverse_sum,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.longitudinal_sum,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.period_two_count,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.period_two_bound,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.witness_not_period_two,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.periodic_minimum]⟩,
  ⟨"R115 · Równoważny test 360 ujemnych krawędzi", [.ConditionalSelection],
    "Wśród masek okresu dzielącego dwa dokładnie maski zerowej sumy dają 360 ujemnych nakładań. Związek dotyczy tego samego wyboru ramy i nie ma wniosku dynamicznego.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.zero_sum_iff_360]⟩,
  ⟨"R114 · Przejście między dwiema konwencjami znaków", [.UnconditionalCore],
    "Rama z czterech słów i rama z trzech kroków różnią się obliczalną maską zależną od parzystości. Jej nałożenie jest odwracalne i zachowuje przypięcie. Po zmianie maski zgadzają się całe spinory.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.transverse_steps,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.frame_parity,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.same_frame,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.translate_twice,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.translate_pinned,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.same_field]⟩,
  ⟨"R114 · Od zerowego prądu do 128 tablic", [.ConditionalSelection, .ExternalParameter],
    "Przy założeniach ramy R113 oraz niezerowych κ i q ograniczenie okresu do dzielnika dwóch w każdej osi wybiera dokładnie 128 przygotowań o zerowym prądzie. Bez tego ograniczenia obowiązuje 2²³⁹.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.prepared_iff_masks,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.array_period_iff,
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.prepared_count_128]⟩,
  ⟨"R117 · Dwa minima dla przygotowań R113", [.ConditionalSelection, .ExternalParameter],
    "Na dodatniej karcie odniesienia przy κ,q ≠ 0 i przypiętym początku minimum liczby ujemnych nakładań jest równe 180. Po dodatkowym ograniczeniu okresu do dzielnika dwóch minimum wzrasta do 240. Nie wnioskujemy o ruchu ani energii.",
    [], [], [
      ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.prepared_minima]⟩,
  ⟨"12.a · K12 · Skład uud i udd jako założenie", [.ConditionalSelection],
    "Przy zadanych sumach p i n odwracamy układ liniowy. Dla p = 1 i n = 0 otrzymujemy 2/3 i −1/3. To nie jest dynamiczne wyprowadzenie kwarków ani zamknięcie K12.",
    [], [], [
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Charge.charges,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Charge.uud_udd]⟩,
  ⟨"12.a · K12 · Porównanie z trzema kolorami", [.ConditionalSelection],
    "W rodzinie y ± 1/2 obie sumy odpowiadają warunkom anomalii przy trzech kolorach. Zgodność sond z wybraną drogą do centrum SU(3) nie uzasadnia dynamicznego wyboru tej drogi w K12.",
    [], [], [
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Charge.hypercharge_iff,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Charge.colour_probes]⟩,
  ⟨"20.c · K20 · Równanie sondy na cyklu", [.UnconditionalCore],
    "U ma wagi (1,4,1)/6, a D jest zorientowaną różnicą sąsiadów podzieloną przez 3. Jednoznaczność wymaga równań na całym skończonym cyklu. Interpretacja prądowa wymaga kalibracji.",
    [], [], [
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.equation,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.stencil_injective,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.identify]⟩,
  ⟨"20.c · K20 · Błąd równania i stałe filtrów", [.ExternalParameter],
    "Używamy maksymalnego błędu równania na pełnych cyklach. Dodatni pierwiastek 2−√3 mniejszy od jedności kontroluje tłumienie. Stałe dotyczą tej normalizacji równania sondy.",
    [], [], [
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.residual_bound,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.decay_pos,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.decay_lt_one,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.decay_root,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.gain_bounds,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.radius_step,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.gain_radius]⟩,
  ⟨"20.c · K20 · Odwracanie pełnego operatora", [.UnconditionalCore],
    "Dwa filtry biegną w przeciwnych kierunkach permutacji. Na zbiorze skończonym rekonstrukcja jest jednoznaczna także dla permutacji z wieloma orbitami. Nie wyznacza to prawa siły.",
    [], [], [
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.factor_identity,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.filter_response,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.filter_exists,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.reconstruct]⟩,
  ⟨"20.c · K20 · Tłumienie zaburzeń pomiaru", [.ExternalParameter],
    "Ograniczenie dotyczy błędu supremum przy danych dostępnych na całym cyklu. Dla dodatniej tolerancji skończony cykl daje ścisłe oszacowanie poniżej kresu po długościach.",
    [], [], [
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.filter_bound,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.contrast_zero,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.contrast_step,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.contrast_bound,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.contrast_limit,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.contrast_strict,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.signal_bound]⟩,
  ⟨"20.c · K20 · Dwa źródła błędu rekonstrukcji", [.ExternalParameter],
    "Dla błędu pomiaru U do δ i reszty równania do ε obowiązuje ε/2 + 2δ. Mocniejszy kres wynosi ε/2 + 2(√3−1)δ. Dotyczy pełnych cykli. Nie określa radialności, wykładnika siły ani stałej α w K20.",
    [], [], [
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.noisy_energy_sharp,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.noisy_energy]⟩,
  ⟨"20.c · K20 · Świadkowie na cyklach parzystych", [.ExternalParameter],
    "Naprzemienny sygnał osiąga ε/2 przy dokładnym pomiarze. Dłuższe cykle z rozdzielonym zaburzeniem pozwalają zbliżyć się do kresu drugiego składnika. To test konkretnego równania sondy.",
    [], [], [
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.geometric_prefix,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.prefix_lower,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.alternating_step,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.residual_sharp,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.splitNoise_bound,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.splitNoise_prefix,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.finite_witness]⟩,
  ⟨"20.c · K20 · Najmniejsze stałe wspólne", [.ExternalParameter],
    "Dla wszystkich skończonych cykli oszacowanie Aε + Bδ zachodzi dokładnie przy A ≥ 1/2 i B ≥ 2(√3−1). Przy δ > 0 ten drugi współczynnik wyraża kres po długościach, bez osiągnięcia na jednej skończonej orbicie.",
    [], [], [
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.near_sharp,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.optimal_coefficients]⟩,
  ⟨"22.a · K22 · Rozkład na odcinku cyklu", [.UnconditionalCore],
    "Masę przenosimy z m kolejnych węzłów na m+1 węzłów przy 0 < m < N. Orientacja odpowiada przesunięciu dodatniemu w kracie okresowej.",
    [], [], [
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.lineMass_sum,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.lineMass_bounds,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.lineFlow_bounds,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.lineFlow_diff]⟩,
  ⟨"22.a · K22 · Rozszerzenie jednej warstwy kostki", [.UnconditionalCore],
    "Trzy kolejne poszerzenia współrzędnych dają przepływ o zadanej dywergencji. Jest to konstrukcja próbna dla pola dyskretnego. Nie obejmuje materii ani wniosku o uwięzieniu.",
    [], [], [
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.layerFactor_bounds,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.layerFactor_sum_le,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.layer_bounds,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.layer_sum_le,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.divergence_layer,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.power_layer_le]⟩,
  ⟨"22.a · K22 · Kostka od punktu do jednolitego tła", [.UnconditionalCore],
    "Składanie warstw na periodycznej siatce N³ łączy rozkład punktowy z jednolitym. Dwa takie tła znoszą się w różnicy źródeł. N musi być dodatnie.",
    [], [], [
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.spread_to_cube,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.cubeMass_one,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.cubeMass_full,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.dipole_eq_localized,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.dipole_sum]⟩,
  ⟨"22.a · K22 · Pole próbne i jedyny minimizator", [.ExternalParameter],
    "Ustalona jest dywergencja s(δₐ−δᵦ). Rozkład ortogonalny wyróżnia pole Greena dla energii łączy, z czynnikiem 1/2. Nie minimalizujemy pełnego modelu z materią.",
    [], [], [
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.dipole_trial,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.greenDipole_spec,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.greenDipole_minimum]⟩,
  ⟨"22.a · K22 · Granica 648 s² niezależna od odległości", [.ExternalParameter],
    "Dla N > 0 energia minimalna pola spełnia silniejszą granicę 12 s²(1−1/N). Uwzględniamy także N = 1 i pokrywające się punkty. Wynik nie rozstrzyga uwięzienia K22, nie obejmuje materii M12 i nie wyznacza α w K20.",
    [], [], [
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.greenDipole_energy_le,
      ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.cubic]⟩,
  ⟨"Rejestr Fali 31B · 66 modułów rdzenia", [.UnconditionalCore],
    "Pięć modułów rozszerza listy 51, 55, 56 i 61. Liczność modułów nie zmienia statusu GateV2, PhysicalSolitonLocalizationGate, widma wodoru ani kryterium 31.b. Te pytania pozostają otwarte.",
    [], [], [
      ``SeedCoreV2Registry.Wave31B.module_count]⟩] ++ [
  ⟨"R63 · Polaryzacja formy na grafie", [.UnconditionalCore],
    "Forma kwadratowa wyznacza sumę wag obu orientacji poza przekątną. Nie rozdziela ich indywidualnie.",
    [], [], [
      ``SeedCore.L3_R63Hodge.graphForm_add,
      ``SeedCore.L3_R63Hodge.pair_weight_of_quadratic]⟩,
  ⟨"R63 · Energia pola na łączach", [.ExternalParameter],
    "Do nieujemności wystarczają nieujemne wagi. Rozpoznanie pola zerowego wymaga ścisłej dodatniości.",
    [], [], [
      ``SeedCore.L3_R63Hodge.weightedLinkEnergy_dot,
      ``SeedCore.L3_R63Hodge.weightedLinkEnergy_one,
      ``SeedCore.L3_R63Hodge.weightedLinkEnergy_nonneg,
      ``SeedCore.L3_R63Hodge.weightedLinkEnergy_zero_iff]⟩,
  ⟨"R63 · Wagi między węzłami torusa", [.ExternalParameter],
    "Sumujemy przewodności obu orientacji wraz z pętlami przy okresie jeden i łączami równoległymi przy okresie dwa.",
    [], [], [
      ``SeedCore.L3_R63Hodge.siteWeights_symmetric,
      ``SeedCore.L3_R63Hodge.siteWeights_nonneg,
      ``SeedCore.L3_R63Hodge.siteWeights_pos_on_link,
      ``SeedCore.L3_R63Hodge.siteWeights_one]⟩,
  ⟨"R63 i Hodge · Dywergencja ważona", [.ExternalParameter],
    "To tożsamość operatorów dla dowolnych przewodności. Dodatniość jest potrzebna w dalszych wnioskach o jądrze i minimum.",
    [], [], [
      ``SeedCore.L3_R63Hodge.LcW_siteWeights]⟩,
  ⟨"R63 i Hodge · Laplasjan jednostkowy", [.UnconditionalCore],
    "Obowiązuje dodatni znak laplasjanu i konwencja elektrostatyczna L3 na torusie periodycznym.",
    [], [], [
      ``SeedCore.L3_R63Hodge.LcW_one_eq_lap]⟩,
  ⟨"R63 i Hodge · Od mocy do energii", [.ExternalParameter],
    "Suma po parach uporządkowanych liczy każdą różnicę dwukrotnie. Dla wag jednostkowych daje cztery razy linkEnergy pola elektrostatycznego.",
    [], [], [
      ``SeedCore.L3_R63Hodge.graphForm_siteWeights,
      ``SeedCore.L3_R63Hodge.weightedLinkEnergy_electro,
      ``SeedCore.L3_R63Hodge.weightedLinkEnergy_pairs,
      ``SeedCore.L3_R63Hodge.linkEnergy_pairs]⟩,
  ⟨"R63 i Hodge · Potencjał Poissona", [.ExternalParameter],
    "Dla ściśle dodatnich przewodności jądro składa się ze stałych. Neutralność źródła jest równoważna istnieniu jedynego rozwiązania o sumie zero.",
    [], [], [
      ``SeedCore.L3_R63Hodge.LcW_siteWeights_kernel,
      ``SeedCore.L3_R63Hodge.unpinWeighted,
      ``SeedCore.L3_R63Hodge.pinnedWeighted_injective,
      ``SeedCore.L3_R63Hodge.weighted_poisson_iff]⟩,
  ⟨"R63 i Hodge · Rozkład i minimum energii", [.ExternalParameter],
    "Przy dodatnich wagach porównujemy pola o tej samej ważonej dywergencji. Jedyność potencjału wymaga ustalenia stałej.",
    [], [], [
      ``SeedCore.L3_R63Hodge.weighted_energy_split,
      ``SeedCore.L3_R63Hodge.weighted_hodge_decompose,
      ``SeedCore.L3_R63Hodge.weighted_energy_minimum]⟩,
  ⟨"R63 i optyka · Baza pojedynczych łączy", [.UnconditionalCore],
    "Wierzchołkiem grafu jest para osi i węzła. Zerowa suma wiersza wynika z zaniku strumienia dla pola stałego.",
    [], [], [
      ``SeedCore.L5_R63Optical.onLinks_surjective,
      ``SeedCore.L5_R63Optical.onLinks_dot,
      ``SeedCore.L5_R63Optical.unitLink_dot,
      ``SeedCore.L5_R63Optical.flux_unitLink_sum,
      ``SeedCore.L5_R63Optical.opticalEntry_apply,
      ``SeedCore.L5_R63Optical.opticalEntry_row_zero]⟩,
  ⟨"R63 i optyka · Operator na łączach", [.ExternalParameter],
    "Dla dowolnego np działa reprezentacja przez wagi obu znaków. Symetria operatora ma osobną hipotezę o zamianie osi.",
    [], [], [
      ``SeedCore.L5_R63Optical.LcW_opticalWeights,
      ``SeedCore.L5_R63Optical.opticalEntry_incidence,
      ``SeedCore.L5_R63Optical.opticalWeights_symmetric]⟩,
  ⟨"R63 i optyka · Forma magnetyczna", [.ExternalParameter],
    "Dla symetrycznego np forma to połowa sumy iloczynów strumieni dzielonych przez np. Dodatnia półokreśloność formy dopuszcza ujemne wagi grafu.",
    [], [], [
      ``SeedCore.L5_R63Optical.graphForm_optical,
      ``SeedCore.L5_R63Optical.graphForm_optical_ibp,
      ``SeedCore.L5_R63Optical.optical_pairs_bilinear,
      ``SeedCore.L5_R63Optical.optical_pairs_quadratic,
      ``SeedCore.L5_R63Optical.optical_graph_psd]⟩,
  ⟨"R63 i optyka · Ujemna waga narożna", [.ExternalParameter],
    "Przy dodatnim np dwie różne osie o okresach większych od jedności wykluczają każdą reprezentację całej formy wagami nieujemnymi.",
    [], [], [
      ``SeedCore.L5_R63Optical.after_coord_ne,
      ``SeedCore.L5_R63Optical.after_eq_of_short,
      ``SeedCore.L5_R63Optical.before_eq_of_short,
      ``SeedCore.L5_R63Optical.opticalWeights_corner,
      ``SeedCore.L5_R63Optical.opticalWeights_corner_reverse,
      ``SeedCore.L5_R63Optical.no_nonneg_optical_form]⟩,
  ⟨"R63 i optyka · Symetria par osi", [.ExternalParameter],
    "Bez symetrii np energię opisuje średnia odwrotności po zamianie osi. Równoważność pełnego wzoru sumowania przez części i symetrii wymaga okresów większych od jedności.",
    [], [], [
      ``SeedCore.L5_R63Optical.optical_ibp_iff_symmetric,
      ``SeedCore.L5_R63Optical.reciprocalAverage_symmetric,
      ``SeedCore.L5_R63Optical.reciprocalAverage_eq,
      ``SeedCore.L5_R63Optical.flux_form_average,
      ``SeedCore.L5_R63Optical.graphForm_flux_all]⟩,
  ⟨"R63 i optyka · Energia Maxwella i iteracja Yee", [.ExternalParameter],
    "Dla symetrycznego np rozróżniamy energię ciągłą i energię zmodyfikowaną o −dt² Q(E,E)/8. Zachowanie tej drugiej przy ne ≠ 0 nie dowodzi stabilności kroku.",
    [], [], [
      ``SeedCore.L5_R63Optical.opticalGauss_electro,
      ``SeedCore.L5_R63Optical.opticalEnergy_graph,
      ``SeedCore.L5_R63Optical.opticalEnergy_electro,
      ``SeedCore.L5_R63Optical.shadowEnergy_graph,
      ``SeedCore.L5_R63Optical.graphShadow_iter,
      ``SeedCore.L5_R63Optical.flux_sub_electro,
      ``SeedCore.L5_R63Optical.optical_hodge_split]⟩,
  ⟨"R63 i optyka · Wspólna forma stanu", [.ExternalParameter],
    "Para pól A i E określa dwa bloki formy. Energia zmodyfikowana zależy dodatkowo od kroku czasowego dt.",
    [], [], [
      ``SeedCore.L5_R63Optical.stateWeights_symmetric,
      ``SeedCore.L5_R63Optical.LcW_state_A,
      ``SeedCore.L5_R63Optical.LcW_state_E,
      ``SeedCore.L5_R63Optical.graphForm_state,
      ``SeedCore.L5_R63Optical.opticalEnergy_state,
      ``SeedCore.L5_R63Optical.shadowEnergy_state]⟩,
  ⟨"R63 i optyka · Dynamika z masą na łączach", [.ExternalParameter],
    "W ewolucji dzielimy przez ne ≠ 0. Przy symetrii np energia ciągła jest stała, a krok Yee zachowuje formę zmodyfikowaną. Stabilność wymaga osobnego warunku.",
    [], [], [
      ``SeedCore.L5_R63Optical.LcW_massWeights,
      ``SeedCore.L5_R63Optical.massWeights_balance,
      ``SeedCore.L5_R63Optical.graphForm_mass_balance,
      ``SeedCore.L5_R63Optical.opticalDynamics_graph_iff,
      ``SeedCore.L5_R63Optical.graphEnergy_conserved,
      ``SeedCore.L5_R63Optical.stateForm_yee_invariant,
      ``SeedCore.L5_R63Optical.graph_eigenmode_dynamics]⟩,
  ⟨"R63 i Hodge · Jądro operatora optycznego", [.ExternalParameter],
    "W próżni redukcja skalarna wymaga kontroli dywergencji. Przy dodatnim symetrycznym np jądro zawiera pola elektrostatyczne i stałe składowe harmoniczne.",
    [], [], [
      ``SeedCore.L5_R63Optical.vacuum_component,
      ``SeedCore.L5_R63Optical.vacuum_scalar_iff,
      ``SeedCore.L5_R63Optical.optical_form_zero_iff,
      ``SeedCore.L5_R63Optical.opticalCurlB_zero_iff,
      ``SeedCore.L5_R63Optical.optical_kernel_hodge]⟩,
  ⟨"R63 i optyka · Jedna polaryzacja", [.ExternalParameter],
    "Dla ustalonej osi d i profilu p redukcja wymaga stałości ilorazów gradientu poprzecznego przez np wzdłuż d. Dodatnie np daje dodatnie przewodności poprzeczne.",
    [], [], [
      ``SeedCore.L5_R63Optical.weightedLinkEnergy_polarized,
      ``SeedCore.L5_R63Optical.opticalCurlB_component,
      ``SeedCore.L5_R63Optical.opticalCurlB_polarized_self,
      ``SeedCore.L5_R63Optical.opticalCurlB_polarized_other,
      ``SeedCore.L5_R63Optical.polarized_reduction_iff,
      ``SeedCore.L5_R63Optical.graphForm_polarized,
      ``SeedCore.L5_R63Optical.transverseW_positive,
      ``SeedCore.L5_R63Optical.opticalEnergy_polarized,
      ``SeedCore.L5_R63Optical.shadowEnergy_polarized]⟩,
  ⟨"R63 i optyka · Granica nieujemnych wag", [.ExternalParameter],
    "Przy dodatnim np cała forma ma nieujemne wagi dokładnie wtedy, gdy najwyżej jedna oś ma okres większy od jedności. Warunek dotyczy pełnego pola.",
    [], [], [
      ``SeedCore.L5_R63Optical.axisBlocks_nonneg,
      ``SeedCore.L5_R63Optical.LcW_axisBlocks,
      ``SeedCore.L5_R63Optical.axisBlocks_exact,
      ``SeedCore.L5_R63Optical.nonneg_form_iff_no_mixed,
      ``SeedCore.L5_R63Optical.positive_medium_nonneg_iff,
      ``SeedCore.L5_R63Optical.positive_magnetic_energy_iff]⟩,
  ⟨"R63 i optyka · Pola stałe wzdłuż osi", [.ExternalParameter],
    "Dla redukcji osiowej ważne są zależności współczynników od położenia. Zachowanie jednej polaryzacji i więz Gaussa mają osobne warunki.",
    [], [], [
      ``SeedCore.L5_R63Optical.axial_after,
      ``SeedCore.L5_R63Optical.axial_polarization_iff,
      ``SeedCore.L5_R63Optical.axial_curl,
      ``SeedCore.L5_R63Optical.axial_full_LcW,
      ``SeedCore.L5_R63Optical.axial_positive_reduction,
      ``SeedCore.L5_R63Optical.axial_gauss,
      ``SeedCore.L5_R63Optical.axial_gauss_iff,
      ``SeedCore.L5_R63Optical.axial_LcW,
      ``SeedCore.L5_R63Optical.scalarForce_axial]⟩,
  ⟨"R63 i optyka · Ewolucja w podprzestrzeni osiowej", [.ExternalParameter],
    "Przy odpowiedniej stałości profilu i współczynników wzdłuż osi skalarna dynamika i iteracja Yee zachowują ustaloną polaryzację.",
    [], [], [
      ``SeedCore.L5_R63Optical.axial_dynamics_iff,
      ``SeedCore.L5_R63Optical.axial_yee_step,
      ``SeedCore.L5_R63Optical.axial_yee_iter]⟩,
  ⟨"R63 i optyka · Niejednorodny torus 2³", [.ExternalParameter],
    "Dwa ustalone indeksy ośrodka i wybrany profil dają wartość własną 9/4, energie 39 i 36 przy dt = 2/3 oraz ujemną wagę narożną. To świadek dokładny dla tego torusa.",
    [], [], [
      ``SeedCore.L5_R63Optical.demoIndex_eval,
      ``SeedCore.L5_R63Optical.demo_medium,
      ``SeedCore.L5_R63Optical.demo_axial,
      ``SeedCore.L5_R63Optical.demo_scalar_eigen,
      ``SeedCore.L5_R63Optical.demo_full_eigen,
      ``SeedCore.L5_R63Optical.demo_no_nonnegative_graph,
      ``SeedCore.L5_R63Optical.demo_weighted_norm,
      ``SeedCore.L5_R63Optical.demo_graph_value,
      ``SeedCore.L5_R63Optical.demo_energies,
      ``SeedCore.L5_R63Optical.demo_yee_iter,
      ``SeedCore.L5_R63Optical.demo_negative_corner,
      ``SeedCore.L5_R63Optical.demo_continuous,
      ``SeedCore.L5_R63Optical.optical_cube_witness]⟩,
  ⟨"Rama Hopfa · Kolumny i działanie macierzy", [.SeparateGaugeSector],
    "Rama ma kolumny u i kramersAntipode u dla normSq u = 1. Działanie jest wierszowe. Zamiana kolumn zmieniłaby kolejność gałęzi.",
    [], [], [
      ``SeedCore.L5_HopfEmbedding.frame_su2,
      ``SeedCore.L5_HopfEmbedding.frame_columns,
      ``SeedCore.L5_HopfEmbedding.higgs_in_frame,
      ``SeedCore.L5_HopfEmbedding.projector_in_frame,
      ``SeedCore.L5_HopfEmbedding.hopf_in_frame,
      ``SeedCore.L5_HopfEmbedding.hopf_conjugate,
      ``SeedCore.L5_HopfEmbedding.diag₂_mul,
      ``SeedCore.L5_HopfEmbedding.frame_conjugate_mul]⟩,
  ⟨"Rama Hopfa · Stabilizator Higgsa", [.SeparateGaugeSector],
    "Osadzony okrąg jest stabilizatorem blochHiggs u w SU(2) dla jednostkowego u. Kąt ma okres 2π. Zerowa masa dotyczy wskazanego generatora.",
    [], [], [
      ``SeedCore.L5_HopfEmbedding.embedCircle_injective,
      ``SeedCore.L5_HopfEmbedding.embedCircle_exp,
      ``SeedCore.L5_HopfEmbedding.hopf_eq_iff_mod,
      ``SeedCore.L5_HopfEmbedding.hopf_add,
      ``SeedCore.L5_HopfEmbedding.hopf_adj,
      ``SeedCore.L5_HopfEmbedding.hopf_su2,
      ``SeedCore.L5_HopfEmbedding.diagonal_stabilizer,
      ``SeedCore.L5_HopfEmbedding.adj_higgs_frame,
      ``SeedCore.L5_HopfEmbedding.stabilizer_iff,
      ``SeedCore.L5_HopfEmbedding.embedCircle_range,
      ``SeedCore.L5_HopfEmbedding.generator_massless]⟩,
  ⟨"Rama Hopfa · Zmiana współrzędnych dubletu", [.SeparateGaugeSector],
    "Mieszanie i odtwarzanie składowych korzystają z unitarności ramy. Algebra liniowa działa punktowo, sama nie ustala dynamiki.",
    [], [], [
      ``SeedCore.L5_HopfEmbedding.actPair_mul,
      ``SeedCore.L5_HopfEmbedding.actPair_one,
      ``SeedCore.L5_HopfEmbedding.actSpinor_mul,
      ``SeedCore.L5_HopfEmbedding.actSpinor_one,
      ``SeedCore.L5_HopfEmbedding.mixPair_apply,
      ``SeedCore.L5_HopfEmbedding.mix_as_iso,
      ``SeedCore.L5_HopfEmbedding.unmixPair_mixPair,
      ``SeedCore.L5_HopfEmbedding.mixPair_unmixPair,
      ``SeedCore.L5_HopfEmbedding.unmix_mix,
      ``SeedCore.L5_HopfEmbedding.mix_unmix,
      ``SeedCore.L5_HopfEmbedding.actPair_between,
      ``SeedCore.L5_HopfEmbedding.actPair_mixPair,
      ``SeedCore.L5_HopfEmbedding.actSpinor_mix,
      ``SeedCore.L5_HopfEmbedding.mixPair_add,
      ``SeedCore.L5_HopfEmbedding.mixPair_sub,
      ``SeedCore.L5_HopfEmbedding.mixPair_smul,
      ``SeedCore.L5_HopfEmbedding.mixPair_pauli,
      ``SeedCore.L5_HopfEmbedding.mixPair_sum]⟩,
  ⟨"Rama Hopfa · Rozkład ortogonalny", [.SeparateGaugeSector],
    "W ramie jednostkowego u każdy dublet ma jedyną parę składowych P i D. Rozkład gęstości korzysta z zachowania iloczynu wewnętrznego.",
    [], [], [
      ``SeedCore.L5_HopfEmbedding.jrInner_adj,
      ``SeedCore.L5_HopfEmbedding.jrInner_unitary,
      ``SeedCore.L5_HopfEmbedding.jrInner_mix,
      ``SeedCore.L5_HopfEmbedding.jrDensity_mix,
      ``SeedCore.L5_HopfEmbedding.decomposition,
      ``SeedCore.L5_HopfEmbedding.join_inj]⟩,
  ⟨"Osadzenie U(1) · Łącza i stabilizator", [.SeparateGaugeSector, .ExternalParameter],
    "Kąt osadzenia to q A. Parametryzacja całego stabilizatora potencjałem i funkcją cechowania wymaga q ≠ 0.",
    [], [], [
      ``SeedCore.L5_HopfEmbedding.embed_eq_iff_mod,
      ``SeedCore.L5_HopfEmbedding.embed_stabilizes,
      ``SeedCore.L5_HopfEmbedding.residual_stabilizes,
      ``SeedCore.L5_HopfEmbedding.residual_surjective,
      ``SeedCore.L5_HopfEmbedding.embed_surjective]⟩,
  ⟨"Osadzenie U(1) · Cechowanie resztkowe", [.SeparateGaugeSector, .ExternalParameter],
    "Dla ustalonej osi Higgsa resztkowe cechowanie jest zgodne z gaugeLinks. Przy dodatnim znaku kąta kolejność ładunków gałęzi P i D to (−q,+q).",
    [], [], [
      ``SeedCore.L5_HopfEmbedding.residual_join,
      ``SeedCore.L5_HopfEmbedding.residual_seed,
      ``SeedCore.L5_HopfEmbedding.embed_gauge,
      ``SeedCore.L5_HopfEmbedding.jr_gauge]⟩,
  ⟨"Osadzenie U(1) · Płytki i projekcja ’t Hoofta", [.SeparateGaugeSector, .ExternalParameter],
    "Faza jest określona modulo 2π. Ustalenie reprezentanta kąta wymaga uwzględnienia cięcia argumentu. Tło Higgsa jest stałe.",
    [], [], [
      ``SeedCore.L5_HopfEmbedding.plaquette_embed,
      ``SeedCore.L5_HopfEmbedding.wilsonAction_embed,
      ``SeedCore.L5_HopfEmbedding.tHooftInner_embed,
      ``SeedCore.L5_HopfEmbedding.tHooftPhase_embed,
      ``SeedCore.L5_HopfEmbedding.tHooftCharge_embed]⟩,
  ⟨"Osadzenie U(1) · Różnica kowariantna i Wilson", [.SeparateGaugeSector, .ExternalParameter],
    "Rama jednostkowego u i łącza hopfRot (q A) u dają kolejno ładunki −q dla P i +q dla D. To równość operatorów dla wszystkich pól na tej kracie.",
    [], [], [
      ``SeedCore.L5_HopfEmbedding.forward_frame,
      ``SeedCore.L5_HopfEmbedding.backward_frame,
      ``SeedCore.L5_HopfEmbedding.jrCovDiff_joinPair,
      ``SeedCore.L5_HopfEmbedding.jrWeylKin_joinPair,
      ``SeedCore.L5_HopfEmbedding.jrWilsonLap_joinPair,
      ``SeedCore.L5_HopfEmbedding.jrCovDiff_conjugacy,
      ``SeedCore.L5_HopfEmbedding.jrWilsonLap_conjugacy]⟩,
  ⟨"Rama Hopfa · Liniowość i domknięcie obrazu", [.SeparateGaugeSector],
    "Rachunek dotyczy map liniowych dubletu oraz obrazu okręgu w grupie SU(2). Nie daje parametryzacji całej grupy jedną fazą.",
    [], [], [
      ``SeedCore.L5_HopfEmbedding.mix_smul,
      ``SeedCore.L5_HopfEmbedding.mix_add,
      ``SeedCore.L5_HopfEmbedding.embedCircle_closed]⟩,
  ⟨"Lokalne ramy · Transport osi Higgsa", [.SeparateGaugeSector, .ExternalParameter],
    "Na końcach łącza używamy osobnych jednostkowych spinorów. Przy zmianie ram trzeba przekształcić oba końce.",
    [], [], [
      ``SeedCore.L5_HopfEmbedding.edge_entry,
      ``SeedCore.L5_HopfEmbedding.parallel_edge_iff,
      ``SeedCore.L5_HopfEmbedding.pole_unit,
      ``SeedCore.L5_HopfEmbedding.frame_pole,
      ``SeedCore.L5_HopfEmbedding.frame_pole_act,
      ``SeedCore.L5_HopfEmbedding.localJoin_gauge,
      ``SeedCore.L5_HopfEmbedding.localEmbed_const,
      ``SeedCore.L5_HopfEmbedding.localEmbed_gauge]⟩,
  ⟨"Lokalne ramy · Dokładność projekcji ’t Hoofta", [.SeparateGaugeSector, .ExternalParameter],
    "Dla łączy SU(2) rekonstrukcja wymaga modułu nakładania równego 1 na każdym łączu. Niezerowość jest za słaba. Odzyskanie potencjału dla ustalonego q wymaga q ≠ 0.",
    [], [], [
      ``SeedCore.L5_HopfEmbedding.parallel_iff_reconstruction,
      ``SeedCore.L5_HopfEmbedding.tHooftInner_local,
      ``SeedCore.L5_HopfEmbedding.unit_entry_diagonal,
      ``SeedCore.L5_HopfEmbedding.parallel_edge_iff_norm,
      ``SeedCore.L5_HopfEmbedding.projection_exact_iff,
      ``SeedCore.L5_HopfEmbedding.localEmbed_su2,
      ``SeedCore.L5_HopfEmbedding.localEmbed_exists_iff]⟩,
  ⟨"Lokalne ramy · Rozkład transportu", [.SeparateGaugeSector, .ExternalParameter],
    "Lokalne osadzenie przenosi oś Higgsa między sąsiadami. Nie każde pole łączy SU(2) ma tę postać.",
    [], [], [
      ``SeedCore.L5_HopfEmbedding.local_transport,
      ``SeedCore.L5_HopfEmbedding.jrCovDiff_local,
      ``SeedCore.L5_HopfEmbedding.jrWilsonLap_local]⟩,
  ⟨"JR · Dokładna redukcja chiralna", [.SeparateGaugeSector, .ExternalParameter],
    "Oryginalny jrDiracH z 31B ma stałą masę m i człon g(−i R,i L). W ramie u pary (g,ładunek) to (+gY,−q) i (−gY,+q).",
    [], [], [
      ``SeedCore.L5_JRChiralReduction.chiralDW_explicit,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_join,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_conjugacy]⟩,
  ⟨"JR · Zerowa Yukawa i odwrócenie potencjału", [.SeparateGaugeSector, .ExternalParameter],
    "Przy gY = 0 odzyskujemy operatory Diraca–Wilsona. Odwrócenie potencjału zmienia znak efektywnego ładunku i wymaga zachowania orientacji.",
    [], [], [
      ``SeedCore.L5_JRChiralReduction.chiralDW_zero,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_zero,
      ``SeedCore.L5_JRChiralReduction.diracWilsonH_neg_potential,
      ``SeedCore.L5_JRChiralReduction.diracWilsonCurrent_neg_potential,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_zero_negA]⟩,
  ⟨"JR · Test dwóch rzeczywistych mas w ramie Higgsa", [.SeparateGaugeSector, .ExternalParameter],
    "Równość operatorów z parą mas m ± gY w tej ramie zachodzi dokładnie dla gY = 0. Dla pojedynczego wejścia trzeba uwzględnić pole zerowe.",
    [], [], [
      ``SeedCore.L5_JRChiralReduction.chiralDW_eq_real_iff,
      ``SeedCore.L5_JRChiralReduction.real_split_iff,
      ``SeedCore.L5_JRChiralReduction.real_operator_split_iff]⟩,
  ⟨"JR · Antykomutacja i kwadrat", [.SeparateGaugeSector, .ExternalParameter],
    "Człon osiowy antykomutuje z operatorem Diraca–Wilsona. Po podniesieniu do kwadratu wkład Yukawy wynosi gY² I. Rozkład JR wymaga osadzonych łączy i stałego Higgsa.",
    [], [], [
      ``SeedCore.L5_JRChiralReduction.axialField_sq,
      ``SeedCore.L5_JRChiralReduction.axialField_linear,
      ``SeedCore.L5_JRChiralReduction.diracWilsonH_anticomm_axial,
      ``SeedCore.L5_JRChiralReduction.chiralDW_sq,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_sq_join,
      ``SeedCore.L5_JRChiralReduction.chiralDW_local_continuity]⟩,
  ⟨"JR · Porównanie ze skalarną Yukawą", [.ConditionalSelection, .SeparateGaugeSector, .ExternalParameter],
    "scalarYukawaH z członem gY β Φ jest odrębnym wyborem modelu. Na niezerowym polu w osadzeniu zgodność z oryginalnym jrDiracH wymaga gY = 0.",
    [], [], [
      ``SeedCore.L5_JRChiralReduction.scalarYukawaH_join,
      ``SeedCore.L5_JRChiralReduction.chiral_scalar_iff]⟩,
  ⟨"JR · Algebra spinora i dodatniość normy", [.SeparateGaugeSector],
    "Obliczenia dotyczą iloczynu wewnętrznego dubletu i hermitowskich działań na składowych. Dodatniość normy całkowitej odnosi się do pola niezerowego.",
    [], [], [
      ``SeedCore.L5_JRChiralReduction.actSpinor_apply,
      ``SeedCore.L5_JRChiralReduction.actSpinor_add,
      ``SeedCore.L5_JRChiralReduction.actSpinor_smul,
      ``SeedCore.L5_JRChiralReduction.jrInner_add,
      ``SeedCore.L5_JRChiralReduction.jrInner_smul,
      ``SeedCore.L5_JRChiralReduction.jrInner_sum,
      ``SeedCore.L5_JRChiralReduction.onSpin_comm,
      ``SeedCore.L5_JRChiralReduction.jrInner_tensor_adj,
      ``SeedCore.L5_JRChiralReduction.betaSpin_linear,
      ``SeedCore.L5_JRChiralReduction.axial_linear,
      ``SeedCore.L5_JRChiralReduction.betaSpin_hermitian,
      ``SeedCore.L5_JRChiralReduction.axial_hermitian,
      ``SeedCore.L5_JRChiralReduction.jrInner_self,
      ``SeedCore.L5_JRChiralReduction.jrDensity_scale,
      ``SeedCore.L5_JRChiralReduction.jrDensity_nonneg,
      ``SeedCore.L5_JRChiralReduction.jrTotalNorm_pos]⟩,
  ⟨"JR · Luka i brak modu zerowego", [.SeparateGaugeSector, .ExternalParameter],
    "Dla stałego blochHiggs u i łączy embed u q A zachodzi H(gY)² = H(0)² + gY² I. Przy gY ≠ 0 jądro jest trywialne. Wniosek nie obejmuje dowolnego tła monopola.",
    [], [], [
      ``SeedCore.L5_JRChiralReduction.jrDiracH_sq,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_norm_identity,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_gap,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_no_zero_mode]⟩,
  ⟨"JR · Obrót chiralny bez poprawki Wilsona", [.SeparateGaugeSector, .ExternalParameter],
    "Przy r = 0 obrót prawej składowej daje wspólną masę √(m² + gY²). Przy m = r = 0 istnieje też szczególna realizacja mas ±gY.",
    [], [], [
      ``SeedCore.L5_JRChiralReduction.rightPhase_inverse,
      ``SeedCore.L5_JRChiralReduction.rightPhase_inner,
      ``SeedCore.L5_JRChiralReduction.polar_mass,
      ``SeedCore.L5_JRChiralReduction.chiralDW_phase_defect,
      ``SeedCore.L5_JRChiralReduction.chiralDW_no_Wilson,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_massless_rotated]⟩,
  ⟨"JR · Czyste gałęzie i lokalna oś", [.SeparateGaugeSector, .ExternalParameter],
    "Redukcja lokalna wymaga zgodności transportu z polem osi Higgsa. Zerowe wejście jednej gałęzi pozostaje zerowe po działaniu operatora.",
    [], [], [
      ``SeedCore.L5_JRChiralReduction.dw_zero_input,
      ``SeedCore.L5_JRChiralReduction.chiralDW_zero_input,
      ``SeedCore.L5_JRChiralReduction.pure_branches,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_local,
      ``SeedCore.L5_JRChiralReduction.parallel_operator]⟩,
  ⟨"JR · Przeszkoda na jednym węźle", [.SeparateGaugeSector, .ExternalParameter],
    "Badamy dowolną zespolono-liniową zmianę bazy. Test wszystkich potencjałów na jednym węźle daje pełne kryterium przy q ≠ 0. Sam zerowy potencjał eliminuje m gY ≠ 0.",
    [], [], [
      ``SeedCore.L5_JRChiralReduction.realSplitAt_of_degenerate,
      ``SeedCore.L5_JRChiralReduction.oneSite_hamiltonian,
      ``SeedCore.L5_JRChiralReduction.oneSite_square,
      ``SeedCore.L5_JRChiralReduction.oneSite_JR_square,
      ``SeedCore.L5_JRChiralReduction.realSplitAt_forces,
      ``SeedCore.L5_JRChiralReduction.real_split_one_site_iff]⟩,
  ⟨"JR · Test naprzemienny na dwóch węzłach", [.SeparateGaugeSector, .ExternalParameter],
    "Przy m = 0 i zerowym potencjale mod naprzemienny wymusza r = 0 lub gY = 0 dla postulowanego rozszczepienia rzeczywistego.",
    [], [], [
      ``SeedCore.L5_JRChiralReduction.twoSites_before,
      ``SeedCore.L5_JRChiralReduction.twoSites_twice,
      ``SeedCore.L5_JRChiralReduction.twoSites_hamiltonian,
      ``SeedCore.L5_JRChiralReduction.twoSites_square,
      ``SeedCore.L5_JRChiralReduction.twoSites_JR_square,
      ``SeedCore.L5_JRChiralReduction.alternatingSpin_ne,
      ``SeedCore.L5_JRChiralReduction.alternatingSpin_eigen,
      ``SeedCore.L5_JRChiralReduction.twoSites_spectral,
      ``SeedCore.L5_JRChiralReduction.twoSites_forces]⟩,
  ⟨"JR · Wszystkie kraty i dowolna zmiana bazy", [.SeparateGaugeSector, .ExternalParameter],
    "Rozszczepienie na m ± gY na wszystkich kratach i dla wszystkich potencjałów jest równoważne gY = 0 lub m = r = 0. Baza może zależeć od kraty i łączy.",
    [], [], [
      ``SeedCore.L5_JRChiralReduction.real_split_all_grids_iff]⟩,
  ⟨"Prąd JR · Pełna energia na pojedynczym łączu", [.SeparateGaugeSector, .ExternalParameter],
    "Różniczkujemy energię fermionową po zmianie jednego łącza przy ustalonym polu. W przejściu między sąsiadami pozostaje człon Wilsona.",
    [], [], [
      ``SeedCore.L5_JRCurrent.hop_linear,
      ``SeedCore.L5_JRCurrent.hop_adj,
      ``SeedCore.L5_JRCurrent.jrBond_adj,
      ``SeedCore.L5_JRCurrent.jrBond_linear,
      ``SeedCore.L5_JRCurrent.jrBond_gauge,
      ``SeedCore.L5_JRCurrent.onsite_im_zero,
      ``SeedCore.L5_JRCurrent.jrDiracH_hopping,
      ``SeedCore.L5_JRCurrent.jrInner_hopping,
      ``SeedCore.L5_JRCurrent.jrEnergy_decomp,
      ``SeedCore.L5_JRCurrent.jrEnergy_replace,
      ``SeedCore.L5_JRCurrent.jrEnergy_link_deriv]⟩,
  ⟨"Prąd JR · Wariacja w kierunku generatora", [.SeparateGaugeSector, .ExternalParameter],
    "Pochodna jest liczona w zerze wzdłuż podanej krzywej. Realizacja krzywej wewnątrz SU(2) wymaga odpowiedniego generatora.",
    [], [], [
      ``SeedCore.L5_JRCurrent.turn_zero,
      ``SeedCore.L5_JRCurrent.turn_one,
      ``SeedCore.L5_JRCurrent.turn_hopf,
      ``SeedCore.L5_JRCurrent.jrBond_turn_deriv,
      ``SeedCore.L5_JRCurrent.jrCurrent_eval,
      ``SeedCore.L5_JRCurrent.jrNumber_eval,
      ``SeedCore.L5_JRCurrent.jrCurrent_linear,
      ``SeedCore.L5_JRCurrent.jrEnergy_current,
      ``SeedCore.L5_JRCurrent.jrEnergy_number,
      ``SeedCore.L5_JRCurrent.jrBond_hopf_deriv]⟩,
  ⟨"Prąd JR · Źródło Maxwella", [.SeparateGaugeSector, .ExternalParameter],
    "Wariacja abelowego potencjału mnoży prąd osi Higgsa przez −q. Przy q = 0 ładunkowe źródło znika.",
    [], [], [
      ``SeedCore.L5_JRCurrent.jrCharge_eq_axis,
      ``SeedCore.L5_JRCurrent.jrEnergy_charge,
      ``SeedCore.L5_JRCurrent.embed_bump,
      ``SeedCore.L5_JRCurrent.jrEnergy_bump]⟩,
  ⟨"Prąd JR · Prawo cechowania", [.SeparateGaugeSector, .ExternalParameter],
    "Przy unitarnym cechowaniu generator sprzęgamy w węźle początkowym łącza. Dla źródła abelowego używamy cechowania resztkowego.",
    [], [], [
      ``SeedCore.L5_JRCurrent.jrCurrent_gauge,
      ``SeedCore.L5_JRCurrent.jrNumber_gauge,
      ``SeedCore.L5_JRCurrent.jrCharge_residual]⟩,
  ⟨"Prąd JR · Ciągłość i tożsamość Warda", [.SeparateGaugeSector, .ExternalParameter],
    "Prąd liczby i prąd zachowanego generatora trzeba rozróżniać. Dla ogólnego generatora pojawia się wkład od komutatora z polem Higgsa.",
    [], [], [
      ``SeedCore.L5_JRCurrent.jrNumber_continuity,
      ``SeedCore.L5_JRCurrent.onsite_torque,
      ``SeedCore.L5_JRCurrent.jrCurrent_ward,
      ``SeedCore.L5_JRCurrent.jrCurrent_stabilizer_continuity,
      ``SeedCore.L5_JRCurrent.jrCharge_continuity]⟩,
  ⟨"Prąd JR · Rozkład na dwa kanały", [.SeparateGaugeSector, .ExternalParameter],
    "W ramie Higgsa rozkładamy amplitudę łącza i gęstość. Przyjęta orientacja przypisuje P ładunek −q, a D ładunek +q.",
    [], [], [
      ``SeedCore.L5_JRCurrent.onSpin_mix,
      ``SeedCore.L5_JRCurrent.jrChargeDensity_mix,
      ``SeedCore.L5_JRCurrent.jrBond_diag,
      ``SeedCore.L5_JRCurrent.bondAt_join,
      ``SeedCore.L5_JRCurrent.weighted_link_current]⟩,
  ⟨"Prąd JR · Suma, różnica i ładunek", [.SeparateGaugeSector, .ExternalParameter],
    "Dla embed u q A prąd liczby to JP + JD, prąd osi to JP − JD, a źródło Maxwella to −q JP + q JD. Każdy prąd gałęzi zawiera człon Wilsona.",
    [], [], [
      ``SeedCore.L5_JRCurrent.jrCurrent_diag,
      ``SeedCore.L5_JRCurrent.jrNumber_join,
      ``SeedCore.L5_JRCurrent.jrAxis_join,
      ``SeedCore.L5_JRCurrent.jrCharge_join,
      ``SeedCore.L5_JRCurrent.jrCharge_twoSpecies,
      ``SeedCore.L5_JRCurrent.jrEnergy_variation_twoSpecies,
      ``SeedCore.L5_JRCurrent.currents_all_fields]⟩,
  ⟨"Prąd JR · Energia, Gauss i dwa rodzaje fermionów", [.SeparateGaugeSector, .ExternalParameter],
    "W notacji dwóch gatunków kolejność argumentów to D, P. Redukcja do niechiralnej energii obu gatunków dotyczy zerowej Yukawy.",
    [], [], [
      ``SeedCore.L5_JRCurrent.jrEnergy_join,
      ``SeedCore.L5_JRCurrent.jrEnergy_twoSpecies,
      ``SeedCore.L5_JRCurrent.jrGauss_twoSpecies,
      ``SeedCore.L5_JRCurrent.currents_gauge_join]⟩,
  ⟨"Prąd JR · Kierunki poprzeczne", [.SeparateGaugeSector, .ExternalParameter],
    "Pozadiagonalne współczynniki generatora w ramie Higgsa dają wyrazy mieszane między P i D. Prosta suma prądów gałęzi odnosi się do kierunków diagonalnych.",
    [], [], [
      ``SeedCore.L5_JRCurrent.jrBond_all,
      ``SeedCore.L5_JRCurrent.mixedCoeff_same,
      ``SeedCore.L5_JRCurrent.jrCurrent_all_generators,
      ``SeedCore.L5_JRCurrent.massless_current]⟩,
  ⟨"Prąd JR · Wariacja wewnątrz SU(2)", [.SeparateGaugeSector, .ExternalParameter],
    "Dla hermitowskiego bezśladowego generatora istnieje droga w SU(2) realizująca ustaloną pochodną energii w zerze.",
    [], [], [
      ``SeedCore.L5_JRCurrent.generator_unit_axis,
      ``SeedCore.L5_JRCurrent.turn_su2,
      ``SeedCore.L5_JRCurrent.turn_tangent,
      ``SeedCore.L5_JRCurrent.jrCurrent_SU2_path]⟩,
  ⟨"Prąd JR · Czyste stany i zmienne ramy", [.SeparateGaugeSector, .ExternalParameter],
    "Rozkład lokalny używa zgodnych łączy. W czystej gałęzi jedna amplituda jest zerowa i znika wkład mieszany.",
    [], [], [
      ``SeedCore.L5_JRCurrent.current_zero_input,
      ``SeedCore.L5_JRCurrent.pure_currents,
      ``SeedCore.L5_JRCurrent.currents_local]⟩,
  ⟨"Prąd JR · Projekcje na dwa promienie", [.SeparateGaugeSector, .ExternalParameter],
    "Niezależne fazy projektorów wydzielają JP i JD także przy zerowym q. Ogólna wariacja dwóch faz może wychodzić poza SU(2).",
    [], [], [
      ``SeedCore.L5_JRCurrent.projectedPhase_zero,
      ``SeedCore.L5_JRCurrent.projectedPhase_unitary,
      ``SeedCore.L5_JRCurrent.projectedPhase_both,
      ``SeedCore.L5_JRCurrent.jrBond_projected_deriv,
      ``SeedCore.L5_JRCurrent.jrEnergy_projected,
      ``SeedCore.L5_JRCurrent.jrCurrent_projectors,
      ``SeedCore.L5_JRCurrent.jrEnergy_two_phases,
      ``SeedCore.L5_JRCurrent.projectedPhase_hopf]⟩,
  ⟨"JR–Maxwell · Pochodne w ramie Higgsa", [.SeparateGaugeSector, .ExternalParameter],
    "Przejście między równaniami używa stałej unitarnej ramy. Gałęzie mają przeciwne ładunki i przeciwne składniki chiralne.",
    [], [], [
      ``SeedCore.L5_EmbeddedJRMaxwell.SpinDeriv.linear,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.act,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.unitary_iff,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.mix_iff,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrEvolution_iff]⟩,
  ⟨"JR–Maxwell · Dwa gatunki i pojedyncza gałąź", [.SeparateGaugeSector, .ExternalParameter],
    "Przy gY = 0 dynamika ograniczona przechodzi w układ dwóch gatunków D, P. Gałąź D sama realizuje dynamikę z ładunkiem +q.",
    [], [], [
      ``SeedCore.L5_EmbeddedJRMaxwell.embeddedJRMaxwell_iff_twoSpecies,
      ``SeedCore.L5_EmbeddedJRMaxwell.embeddedJRMaxwell_iff_all_fields,
      ``SeedCore.L5_EmbeddedJRMaxwell.embedded_single_iff,
      ``SeedCore.L5_EmbeddedJRMaxwell.liftState_injective,
      ``SeedCore.L5_EmbeddedJRMaxwell.restricted_global]⟩,
  ⟨"JR–Maxwell · Osadzenie trajektorii Diraca–Wilsona", [.SeparateGaugeSector, .ExternalParameter],
    "liftState zachowuje pole elektromagnetyczne, tło, więz, normę i energię. Obsadzamy tylko drugą gałąź przy gY = 0.",
    [], [], [
      ``SeedCore.L5_EmbeddedJRMaxwell.jrGauss_lift,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrTotalNorm_lift,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrTotalEnergy_lift,
      ``SeedCore.L5_EmbeddedJRMaxwell.lift_oneFlow_iff,
      ``SeedCore.L5_EmbeddedJRMaxwell.lifted_flow_unique]⟩,
  ⟨"JR–Maxwell · Ewolucja obserwabli i prawo Gaussa", [.SeparateGaugeSector, .ExternalParameter],
    "Zachowanie wartości więzu daje prawo Gaussa dla całej trajektorii po narzuceniu go na starcie. Tło jest niezależne od czasu.",
    [], [], [
      ``SeedCore.L5_EmbeddedJRMaxwell.SpinDeriv.inner,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.inner,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrInner_conj,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.observable,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrNumber_rate,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrCurrent_ward_rate,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrCharge_rate,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrCharge_conserved,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrGauss_conserved]⟩,
  ⟨"JR–Maxwell · Bilans pracy i energii", [.SeparateGaugeSector, .ExternalParameter],
    "Wymiana energii dubletu z polem Maxwella znosi się przy stałej osi Higgsa. W bilansie nie ma energii dynamicznego Higgsa ani pełnego pola Yang–Millsa.",
    [], [], [
      ``SeedCore.L5_EmbeddedJRMaxwell.SpinDeriv.iff_vector,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.onSpin,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.add,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.smul,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrDeriv_frozen,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrEnergy_frozen_rate,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrBond_work,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrEnergy_links_rate,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrEnergy_work,
      ``SeedCore.L5_EmbeddedJRMaxwell.emEnergy_differential,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrEM_work,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrCoupledEnergy_conserved]⟩,
  ⟨"JR–Maxwell · Pole wektorowe i oszacowanie źródła", [.SeparateGaugeSector, .ExternalParameter],
    "Gładkość i ograniczenia dotyczą rzeczywistej przestrzeni stanu na ustalonej skończonej kracie. Stałe mogą zależeć od jej wymiarów i parametrów.",
    [], [], [
      ``SeedCore.L5_EmbeddedJRMaxwell.derivative_prod_iff,
      ``SeedCore.L5_EmbeddedJRMaxwell.chiralSpeed_contDiff,
      ``SeedCore.L5_EmbeddedJRMaxwell.chiralSpeed_iff_embedded,
      ``SeedCore.L5_EmbeddedJRMaxwell.field_bound,
      ``SeedCore.L5_EmbeddedJRMaxwell.chiral_scaled_rate,
      ``SeedCore.L5_EmbeddedJRMaxwell.current_bound,
      ``SeedCore.L5_EmbeddedJRMaxwell.sourceBound_nonneg,
      ``SeedCore.L5_EmbeddedJRMaxwell.scaled_EM_bound]⟩,
  ⟨"JR–Maxwell · Przedłużenie w obu kierunkach czasu", [.SeparateGaugeSector, .ExternalParameter],
    "Oszacowania na każdym ograniczonym przedziale pozwalają połączyć rozwiązania w jedną trajektorię dla wszystkich czasów rzeczywistych.",
    [], [], [
      ``SeedCore.L5_EmbeddedJRMaxwell.scaled_norm_on,
      ``SeedCore.L5_EmbeddedJRMaxwell.scaled_bound_forward,
      ``SeedCore.L5_EmbeddedJRMaxwell.scaled_bound_interval,
      ``SeedCore.L5_EmbeddedJRMaxwell.chiralSpeed_exists_Icc,
      ``SeedCore.L5_EmbeddedJRMaxwell.chiralSpeed_unique_Icc,
      ``SeedCore.L5_EmbeddedJRMaxwell.chiralSpeed_global]⟩,
  ⟨"JR–Maxwell · Globalne zagadnienie początkowe", [.SeparateGaugeSector, .ExternalParameter],
    "Dla dowolnego gY i stałego blochHiggs u ewoluują dublet i pole Maxwella na skończonym torusie. Pełna dynamika Yang–Millsa i dynamiczne pole Higgsa pozostają poza zakresem. Zerowy więz wymaga zgodnego startu.",
    [], [], [
      ``SeedCore.L5_EmbeddedJRMaxwell.embeddedJRMaxwell_global,
      ``SeedCore.L5_EmbeddedJRMaxwell.embeddedJRMaxwell_Cauchy]⟩,
  ⟨"JR–Maxwell · Normy gałęzi i cechowanie", [.SeparateGaugeSector, .ExternalParameter],
    "Każda gałąź zachowuje normę przy osadzonych łączach. Cechowanie resztkowe jest niezależne od czasu.",
    [], [], [
      ``SeedCore.L5_EmbeddedJRMaxwell.jrBranch_norms,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrBranch_zero_iff,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrCoupledEnergy_gauge,
      ``SeedCore.L5_EmbeddedJRMaxwell.embeddedJRMaxwell_gauge]⟩,
  ⟨"JR–Maxwell · Jednostajna granica energii pola", [.SeparateGaugeSector, .ExternalParameter],
    "Granica obowiązuje dla wszystkich czasów na ustalonej kracie. Zależy od parametrów i danych początkowych.",
    [], [], [
      ``SeedCore.L5_EmbeddedJRMaxwell.axialExpectation_bound,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrEnergy_abs_le,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrEM_uniform_bound]⟩,
  ⟨"Selekcja · Reprezentant sfery", [.UnconditionalCore],
    "Norma do kwadratu realizuje dowolną nieujemną wartość radialną. To konstrukcja punktu na sferze.",
    [], [], [
      ``SeedCore.L5_SeedSelectionHypotheses.norm_shell]⟩,
  ⟨"Selekcja · Testy symbolu Wilsona", [.ConditionalSelection],
    "Test przy m = 0 daje tylko r ≠ 0. Wykluczenie dodatkowych zer dla każdej masy m ≥ 0 wymusza r > 0. Klasa symboli najbliższych sąsiadów jest zadana.",
    [], [], [
      ``SeedCore.L5_SeedSelectionHypotheses.sine_coefficients,
      ``SeedCore.L5_SeedSelectionHypotheses.parity_samples,
      ``SeedCore.L5_SeedSelectionHypotheses.corner_iff_noExtra,
      ``SeedCore.L5_SeedSelectionHypotheses.massless_iff]⟩,
  ⟨"Selekcja · Od próbek do współczynników", [.ConditionalSelection, .ExternalParameter],
    "Wybieramy symbol najbliższych sąsiadów, zerowanie w początku, parzystość, izotropię końców osi i test wszystkich m ≥ 0. Skala dodatniego r pozostaje swobodna.",
    [], [], [
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.symbol,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.noExtra,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.r_pos,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.coefficients]⟩,
  ⟨"Selekcja · Potencjał dubletu", [.ConditionalSelection, .SeparateGaugeSector, .ExternalParameter],
    "Niezmienniczość SU(2), stopień najwyżej cztery na osi i ścisłe minimum między sferami dają κ > 0 oraz V − Vmin = κ (normSq u − s)². Wartości κ i s są parametrami.",
    [], [], [
      ``SeedCore.L5_SeedSelectionHypotheses.radial_samples,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.quartic,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.vacuum]⟩,
  ⟨"Selekcja · Dwa potencjały Higgsa", [.ConditionalSelection, .SeparateGaugeSector, .ExternalParameter],
    "Zgodność zbiorów minimów wymaga λ > 0 i s = v. Nie oznacza równości potencjału dubletu i potencjału w reprezentacji dołączonej.",
    [], [], [
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.adj_axis,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.adj_vacuum,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.same_vacua,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.adj_factor,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.distinct_potentials]⟩,
  ⟨"Selekcja · Droga w SU(3) i centrum", [.SeparateGaugeSector],
    "Osobny czynnik barwny określa fazę końcową trypletu. Sam rachunek na drodze nie konstruuje dynamiki materii.",
    [], [], [
      ``SeedCore.L5_SeedSelectionHypotheses.center_path,
      ``SeedCore.L5_SeedSelectionHypotheses.color_endpoint,
      ``SeedCore.L5_SeedSelectionHypotheses.bare_on_cell,
      ``SeedCore.L5_SeedSelectionHypotheses.color_not_scalar,
      ``SeedCore.L5_SeedSelectionHypotheses.singlet_of_triplets]⟩,
  ⟨"Selekcja · Dwa warunki fazowe", [.ConditionalSelection, .SeparateGaugeSector, .ExternalParameter],
    "Przy g₀ ≠ 0 i ℏ ≠ 0 testy fazowe dają 2 q g₀/ℏ ∈ ℤ i y ∈ 1/6 + ℤ. Wybór y = 1/6 wymaga normalizacji lub dodatkowego warunku.",
    [], [], [
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.dirac,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.hypercharge,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.normalization,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.scaled_colors,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.multiplet,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.lattice_phases]⟩,
  ⟨"Selekcja · Koszt poprawki Wilsona", [.ConditionalSelection, .ExternalParameter],
    "Dodatniość poprawki jest testowana w ustalonej formie spinorowej przy dodatnim koszcie łączy. Kalibracja przez π/q wymaga q ≠ 0.",
    [], [], [
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.operator_cost,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.calibrated_signal]⟩,
  ⟨"Selekcja · Klasy ładunku", [.ConditionalSelection, .SeparateGaugeSector, .ExternalParameter],
    "Zgodność dwóch sond barwnych jest warunkiem arytmetycznym przy zadanej normalizacji. Nie wyprowadza wartości sprzężenia.",
    [], [], [
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.charge_class]⟩,
  ⟨"Selekcja · Reprezentacja dołączona i próżnia", [.ConditionalSelection, .SeparateGaugeSector, .ExternalParameter],
    "Reprezentacja dołączona ma własną skalę v i współczynnik λ. Zależność od zmiennej radialnej zmienia stopień potencjału. Wniosek o widmie wymaga odpowiedniej próżni.",
    [], [], [
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.adj_degree,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.vacuum_spectrum,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.adj_bfm]⟩,
  ⟨"Selekcja · Masa w sektorze EYMH", [.ConditionalSelection, .SeparateGaugeSector, .ExternalParameter],
    "Zakładamy αG ≥ 0, v > 0 oraz λ ≥ 0. Ścisły wzrost wymaga dodatkowych warunków na parametry, znak N i równanie pochodnej. Nie dowodzi istnienia rozwiązania brzegowego.",
    [], [], [
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.mass_gap,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.bfm_signs,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.mass_zero,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.mass_positive_iff,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.mass_strict]⟩,
  ⟨"Selekcja · Parametryzacja pakietu", [.ConditionalSelection, .SeparateGaugeSector, .ExternalParameter],
    "Jawne parametry i pakiety założeń są w bijekcji. Parametry opisują pełną rodzinę dopuszczalnych modeli, bez wyróżniania jednego z nich.",
    [], [], [
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.ext,
      ``SeedCore.L5_SeedSelectionHypotheses.SelectionParameters.raw_symbol,
      ``SeedCore.L5_SeedSelectionHypotheses.SelectionParameters.recover,
      ``SeedCore.L5_SeedSelectionHypotheses.SelectionParameters.realize_injective,
      ``SeedCore.L5_SeedSelectionHypotheses.SelectionParameters.realize_surjective,
      ``SeedCore.L5_SeedSelectionHypotheses.SelectionParameters.realize_bijective]⟩,
  ⟨"Selekcja · 22 konsekwencje i dwa świadki", [.ConditionalSelection, .SeparateGaugeSector, .ExternalParameter],
    "Każdy pakiet spełnia 22 wnioski. Dwa różne modele S i T dowodzą niesprzeczności założeń oraz braku jednoznacznego wyboru parametrów.",
    [], [], [
      ``SeedCore.L5_SeedSelectionHypotheses.two_witnesses,
      ``SeedCore.L5_SeedSelectionHypotheses.selection_consequences,
      ``SeedCore.L5_SeedSelectionHypotheses.simultaneous_witnesses]⟩,
  ⟨"Architektura · Jedna trajektoria w sektorze JR", [.SeparateGaugeSector, .ExternalParameter],
    "Przy gY = 0 osadzenie w gałęzi +q zachowuje start, dynamikę, tło, więz Gaussa, normę i energię. Istnienie trajektorii z zerowym więzem wymaga zgodnych danych.",
    [], [], [
      ``SeedCore.L7_UnifiedArchitecture.oneFlow_restricted,
      ``SeedCore.L7_UnifiedArchitecture.unique_lifted]⟩,
  ⟨"Architektura · Przeniesienie startu B", [.SeparateGaugeSector, .ExternalParameter],
    "Na każdej ustalonej siatce o boku N + 1 ≥ 3 bierzemy m = meshH N, r = q = 1 i pierwotne tło. Wynik dotyczy trajektorii na tej siatce.",
    [], [], [
      ``SeedCore.L7_UnifiedArchitecture.lifted_variantB]⟩,
  ⟨"Architektura · Selekcja i rzeczywiste masy", [.ConditionalSelection, .SeparateGaugeSector, .ExternalParameter],
    "Ponieważ S.r > 0, wyjątek m = r = 0 odpada. Już testy z A = 0 na jednym i dwóch węzłach wymuszają gY = 0, również dla S.q = 0.",
    [], [], [
      ``SeedCore.L7_UnifiedArchitecture.selected_real_split,
      ``SeedCore.L7_UnifiedArchitecture.selected_two_grids_iff]⟩,
  ⟨"Architektura · Powiązania na każdym torusie", [.SeparateGaugeSector, .ExternalParameter],
    "Każdy sektor ma własne dane i hipotezy. Wagi pełnego operatora optycznego mogą być ujemne. Dynamika JR–Maxwella ma stałe tło Higgsa.",
    [], [], [
      ``SeedCore.L7_UnifiedArchitecture.all_tori]⟩,
  ⟨"Architektura · Świadek UnifiedArchitecture", [.ConditionalSelection, .SeparateGaugeSector, .ExternalParameter],
    "Łączymy wyniki 31B i 32, implikacje warunkowe oraz kontrprzykłady. Nie zakładamy wspólnej dynamiki wszystkich sektorów. Obydwie bramki pozostają osobnymi pytaniami o istnienie.",
    [], [], [
      ``SeedCore.L7_UnifiedArchitecture.unified]⟩,
  ⟨"Rejestr Fali 32 · 74 moduły rdzenia", [.UnconditionalCore],
    "Liczność dotyczy bezpośrednich importów SeedCoreV2 wraz z adapterem zgodności. L7_UnifiedArchitecture korzysta z 72 modułów bez adaptera.",
    [], [], [
      ``SeedCoreV2Registry.Wave32.module_count]⟩] ++ [
  ⟨"BPS · Szeregi w kwadracie promienia", [.UnconditionalCore],
    "Współczynniki 1/(2n+k)! dają szeregi o nieskończonym promieniu zbieżności. Dodatniości używamy dla nieujemnego argumentu.",
    [], [], [
      ``SeedCore.L5_BPSProfiles.series_expansion,
      ``SeedCore.L5_BPSProfiles.series_analytic,
      ``SeedCore.L5_BPSProfiles.series_hasSum,
      ``SeedCore.L5_BPSProfiles.series_split,
      ``SeedCore.L5_BPSProfiles.series_zero,
      ``SeedCore.L5_BPSProfiles.series_cosh,
      ``SeedCore.L5_BPSProfiles.series_sinh,
      ``SeedCore.L5_BPSProfiles.series_pos]⟩,
  ⟨"BPS · Usunięcie osobliwości w początku", [.SeparateGaugeSector],
    "Surowe bpsW ma w Lean wartość 0 w zerze. Analityczne regularW ma tam wartość 1 i zgadza się z bpsW poza zerem.",
    [], [], [
      ``SeedCore.L5_BPSProfiles.higgsCoeff_zero,
      ``SeedCore.L5_BPSProfiles.gaugeCoeff_zero,
      ``SeedCore.L5_BPSProfiles.regularW_zero,
      ``SeedCore.L5_BPSProfiles.bpsW_zero,
      ``SeedCore.L5_BPSProfiles.bpsH_zero,
      ``SeedCore.L5_BPSProfiles.regularW_eq,
      ``SeedCore.L5_BPSProfiles.regularW_factor,
      ``SeedCore.L5_BPSProfiles.bpsH_factor]⟩,
  ⟨"BPS · Analityczność profili", [.SeparateGaugeSector],
    "Współczynniki są analityczne przy t ≥ 0. Złożenie z t = r² daje regularność na całej prostej.",
    [], [], [
      ``SeedCore.L5_BPSProfiles.higgsCoeff_analytic,
      ``SeedCore.L5_BPSProfiles.gaugeCoeff_analytic,
      ``SeedCore.L5_BPSProfiles.regularW_analytic,
      ``SeedCore.L5_BPSProfiles.bpsH_analytic,
      ``SeedCore.L5_BPSProfiles.regularW_continuous,
      ``SeedCore.L5_BPSProfiles.bpsH_continuous]⟩,
  ⟨"BPS · Granice i pochodne w środku", [.SeparateGaugeSector],
    "W granicy nakłutego otoczenia H/r → 1/3 i (1−W)/r² → 1/6. Pochodna W w zerze dotyczy przedłużenia.",
    [], [], [
      ``SeedCore.L5_BPSProfiles.bpsH_div_tendsto,
      ``SeedCore.L5_BPSProfiles.bpsW_deficit_tendsto,
      ``SeedCore.L5_BPSProfiles.origin_limits,
      ``SeedCore.L5_BPSProfiles.bpsW_tendsto_one_zero,
      ``SeedCore.L5_BPSProfiles.bpsH_deriv_zero,
      ``SeedCore.L5_BPSProfiles.regularW_deriv_zero]⟩,
  ⟨"BPS · Równania radialne i monotoniczność", [.SeparateGaugeSector],
    "Dodatni promień daje 0 < H ≤ r/3 i 0 < W < 1. Równania na domkniętej półosi korzystają z regularW.",
    [], [], [
      ``SeedCore.L5_BPSProfiles.coeff_bounds,
      ``SeedCore.L5_BPSProfiles.profiles_bounds,
      ``SeedCore.L5_BPSProfiles.higgsSlope_eq,
      ``SeedCore.L5_BPSProfiles.regular_first_order,
      ``SeedCore.L5_BPSProfiles.regularW_bounds,
      ``SeedCore.L5_BPSProfiles.slope_bounds,
      ``SeedCore.L5_BPSProfiles.bpsH_strictMono,
      ``SeedCore.L5_BPSProfiles.regularW_strictAnti]⟩,
  ⟨"BPS · Gęstość objętościowa i radialna", [.SeparateGaugeSector],
    "W środku ρ(0) = 1/3, a gęstość radialna r²ρ(r) znika. Miarą przestrzenną po normalizacji jest d³x/(4π).",
    [], [], [
      ``SeedCore.L5_BPSProfiles.volumeDensity_zero,
      ``SeedCore.L5_BPSProfiles.volumeDensity_bounds,
      ``SeedCore.L5_BPSProfiles.volumeDensity_lt_center,
      ``SeedCore.L5_BPSProfiles.radialEnergy_zero,
      ``SeedCore.L5_BPSProfiles.radialEnergy_deriv,
      ``SeedCore.L5_BPSProfiles.radialEnergy_factor,
      ``SeedCore.L5_BPSProfiles.radialEnergy_bounds,
      ``SeedCore.L5_BPSProfiles.radialEnergy_pos]⟩,
  ⟨"BPS · Granica gęstości radialnej", [.SeparateGaugeSector],
    "Analityczne przedłużenie daje radialEnergy(r)/r² → 1/3 dla r → 0 z prawej.",
    [], [], [
      ``SeedCore.L5_BPSProfiles.volumeDensity_analytic,
      ``SeedCore.L5_BPSProfiles.radialEnergy_analytic,
      ``SeedCore.L5_BPSProfiles.volumeDensity_limit,
      ``SeedCore.L5_BPSProfiles.density_limits]⟩,
  ⟨"BPS · Człon brzegowy", [.SeparateGaugeSector],
    "Pochodna bpsBoundary jest gęstością radialną. Ścisły wzrost na półosi pozwala odwrócić zawartość energetyczną kuli.",
    [], [], [
      ``SeedCore.L5_BPSProfiles.boundary_regular,
      ``SeedCore.L5_BPSProfiles.boundary_analytic,
      ``SeedCore.L5_BPSProfiles.boundary_zero,
      ``SeedCore.L5_BPSProfiles.boundary_deriv,
      ``SeedCore.L5_BPSProfiles.boundary_strictMono]⟩,
  ⟨"BPS · Całki energii", [.SeparateGaugeSector],
    "W płaskim sektorze statycznym λ = 0 całka na półosi wynosi 1. Podział na wnętrze i ogon stosujemy dla R ≥ 0.",
    [], [], [
      ``SeedCore.L5_BPSProfiles.interval_energy_exact,
      ``SeedCore.L5_BPSProfiles.core_energy,
      ``SeedCore.L5_BPSProfiles.radialEnergy_integrable,
      ``SeedCore.L5_BPSProfiles.exterior_energy,
      ``SeedCore.L5_BPSProfiles.total_energy,
      ``SeedCore.L5_BPSProfiles.core_plus_exterior]⟩,
  ⟨"BPS · Centrum i objętość małej kuli", [.SeparateGaugeSector],
    "Masa wewnątrz promienia R jest ograniczona przez R³/9 i ma ten sam wyraz wiodący. Gęstość względem d³x w środku wynosi 1/(12π).",
    [], [], [
      ``SeedCore.L5_BPSProfiles.boundary_factor,
      ``SeedCore.L5_BPSProfiles.core_energy_cubic,
      ``SeedCore.L5_BPSProfiles.core_energy_cubic_limit,
      ``SeedCore.L5_BPSProfiles.normalized_density_zero]⟩,
  ⟨"BPS · Kolejne współczynniki profili", [.SeparateGaugeSector],
    "Zmiana zmiennej na r² wyznacza współczynniki −1/45 przy r³ w H i 7/360 przy r⁴ w W.",
    [], [], [
      ``SeedCore.L5_BPSProfiles.series_deriv_zero,
      ``SeedCore.L5_BPSProfiles.higgsCoeff_deriv_zero,
      ``SeedCore.L5_BPSProfiles.gaugeCoeff_deriv_zero,
      ``SeedCore.L5_BPSProfiles.higher_origin_limits]⟩,
  ⟨"BPS · Współczynniki pochodnej podłużnej", [.SeparateGaugeSector],
    "Równania skalarne kontrolują przedłużenie części podłużnej również w zerze.",
    [], [], [
      ``SeedCore.L5_BPSProfiles.higgsCoeff_ode,
      ``SeedCore.L5_BPSProfiles.gaugeCoeff_ode,
      ``SeedCore.L5_BPSProfiles.longitudinal_eq,
      ``SeedCore.L5_BPSProfiles.longitudinal_radial]⟩,
  ⟨"BPS · Dokładny iloraz wykładniczy", [.SeparateGaugeSector],
    "Dla r > 0 mamy W(r) > 2r exp(−r). Odwrócenie tej nierówności dałoby fałszywe oszacowanie.",
    [], [], [
      ``SeedCore.L5_BPSTail.exp_denom_pos,
      ``SeedCore.L5_BPSTail.bpsW_exp_exact,
      ``SeedCore.L5_BPSTail.bpsW_exp_strict_lower,
      ``SeedCore.L5_BPSTail.bpsW_exp_ratio]⟩,
  ⟨"BPS · Ostra stała zaniku", [.SeparateGaugeSector, .ExternalParameter],
    "Najmniejsza stała na [a,∞) to 2/(1−exp(−2a)) dla a > 0. Od r = 1 wystarcza 7/3.",
    [], [], [
      ``SeedCore.L5_BPSTail.bpsW_exp_best,
      ``SeedCore.L5_BPSTail.bpsW_exp_upper]⟩,
  ⟨"BPS · Asymptotyka pola cechowania", [.SeparateGaugeSector],
    "Stosunek W do r exp(−r) dąży do 2. Ta granica nie jest górnym ograniczeniem ilorazu na dodatniej półosi.",
    [], [], [
      ``SeedCore.L5_BPSTail.exp_neg_limit,
      ``SeedCore.L5_BPSTail.exp_neg_two_limit,
      ``SeedCore.L5_BPSTail.bpsW_exp_limit,
      ``SeedCore.L5_BPSTail.bpsW_atTop]⟩,
  ⟨"BPS · Deficyt Higgsa", [.SeparateGaugeSector],
    "Dla dodatniego r profil H pozostaje poniżej 1 i zbliża się do tej wartości z deficytem rzędu 1/r.",
    [], [], [
      ``SeedCore.L5_BPSTail.bpsH_deficit,
      ``SeedCore.L5_BPSTail.bpsH_lt_one,
      ``SeedCore.L5_BPSTail.bpsH_deficit_limit,
      ``SeedCore.L5_BPSTail.bpsH_atTop]⟩,
  ⟨"BPS · Ogon kulombowski", [.SeparateGaugeSector],
    "T(R) = 1−bpsBoundary R spełnia RT(R) → 1. Dla R ≥ 2 jest ściśle większy niż 1/R. Pierwsza poprawka ma skalę 4R² exp(−2R).",
    [], [], [
      ``SeedCore.L5_BPSTail.boundary_tail_identity,
      ``SeedCore.L5_BPSTail.tail_gt_coulomb,
      ``SeedCore.L5_BPSTail.tail_coulomb_error,
      ``SeedCore.L5_BPSTail.tail_factor,
      ``SeedCore.L5_BPSTail.tailCoeff_limit,
      ``SeedCore.L5_BPSTail.exterior_second_limit,
      ``SeedCore.L5_BPSTail.boundary_tail_limit,
      ``SeedCore.L5_BPSTail.core_tail_limit]⟩,
  ⟨"BPS · Jednostajna granica ogona", [.SeparateGaugeSector],
    "Dla każdego R > 0 otrzymujemy T(R) ≤ 19/(15R). Stała jest wystarczająca, bez twierdzenia o jej optymalności.",
    [], [], [
      ``SeedCore.L5_BPSTail.bpsW_sq_deficit_lower,
      ``SeedCore.L5_BPSTail.boundary_tail_le_of_one_le,
      ``SeedCore.L5_BPSTail.boundary_bounds,
      ``SeedCore.L5_BPSTail.boundary_tail_le,
      ``SeedCore.L5_BPSTail.tail_integral_bounds]⟩,
  ⟨"BPS · Jawny promień zawartości", [.SeparateGaugeSector, .ExternalParameter],
    "Każde ε > 0 dopuszcza R ≥ 19/(15ε). Przy ε ≥ 1 nierówność od dołu jest trywialna.",
    [], [], [
      ``SeedCore.L5_BPSTail.localizationRadius_pos,
      ``SeedCore.L5_BPSTail.quantitative_localization,
      ``SeedCore.L5_BPSTail.localization_at_radius]⟩,
  ⟨"BPS · Korekta promienia", [.SeparateGaugeSector, .ExternalParameter],
    "Przy 0 < ε ≤ 1/2 i x = 1/ε wystarcza promień x + x(x−1)W(x)². Samo x jest za małe.",
    [], [], [
      ``SeedCore.L5_BPSTail.correction_strictAnti,
      ``SeedCore.L5_BPSTail.upper_tail_from_profile,
      ``SeedCore.L5_BPSTail.refinedRadius_lower,
      ``SeedCore.L5_BPSTail.refined_localization,
      ``SeedCore.L5_BPSTail.necessary_radius]⟩,
  ⟨"BPS · Jednoznaczność i szerokość przedziału", [.SeparateGaugeSector, .ExternalParameter],
    "Rozwiązanie istnieje dla 0 < ε ≤ 1. Węższy przedział wymaga ε ≤ 1/2. Szerokość dla ε = 1/x jest asymptotycznie równa 4x⁴ exp(−2x).",
    [], [], [
      ``SeedCore.L5_BPSTail.unique_mass_radius,
      ``SeedCore.L5_BPSTail.mass_radius_window,
      ``SeedCore.L5_BPSTail.refined_width_asymptotic,
      ``SeedCore.L5_BPSTail.refined_width_limit]⟩,
  ⟨"BPS · Najmniejszy promień", [.SeparateGaugeSector, .ExternalParameter],
    "Na (0,1] massRadius jest ściśle malejący. Dla x → ∞ różnica massRadius(1/x) − x jest asymptotycznie równa 4x⁴ exp(−2x).",
    [], [], [
      ``SeedCore.L5_BPSTail.massRadius_spec,
      ``SeedCore.L5_BPSTail.massRadius_le_iff,
      ``SeedCore.L5_BPSTail.massRadius_strictAnti,
      ``SeedCore.L5_BPSTail.massRadius_inverse_bounds,
      ``SeedCore.L5_BPSTail.massRadius_error_limit,
      ``SeedCore.L5_BPSTail.massRadius_asymptotic]⟩,
  ⟨"BPS · Rozbieżny pierwszy moment", [.SeparateGaugeSector],
    "Energia jest skończona i ρ(r) ∼ r⁻⁴. Pierwszy moment promienia na całej półosi jest rozbieżny.",
    [], [], [
      ``SeedCore.L5_BPSTail.r_mul_bpsW_atTop,
      ``SeedCore.L5_BPSTail.volumeDensity_atTop,
      ``SeedCore.L5_BPSTail.radial_first_moment_diverges]⟩,
  ⟨"BPS · Niezmiennik układu radialnego", [.SeparateGaugeSector, .ConditionalSelection],
    "Wymagamy równań RadialBPS na otwartej półosi oraz wskazanych wartości granicznych członu brzegowego.",
    [], [], [
      ``SeedCore.L5_BPSTail.radial_vacuum_samples,
      ``SeedCore.L5_BPSTail.radial_invariant,
      ``SeedCore.L5_BPSTail.radial_origin_decay]⟩,
  ⟨"BPS · Jedyność profilu i znak W", [.SeparateGaugeSector, .ConditionalSelection],
    "Przy członie brzegowym od 0 do 1 profil H jest ustalony, a W jest wyznaczone z dokładnością do stałego znaku. Granica W → 1 wybiera gałąź dodatnią.",
    [], [], [
      ``SeedCore.L5_BPSTail.radial_higgs_unique,
      ``SeedCore.L5_BPSTail.radial_bps_classification,
      ``SeedCore.L5_BPSTail.radial_bps_unique]⟩,
  ⟨"Pauli · Kierunek i macierz bezśladowa", [.UnconditionalCore],
    "Trzy współrzędne rzeczywiste definiują macierz hermitowską o kwadracie ‖x‖²I. Normę operatorową odróżniamy od definicji przez ślad.",
    [], [], [
      ``SeedCore.L5_BPSHedgehog.pauli_apply,
      ``SeedCore.L5_BPSHedgehog.pauli_hermOf,
      ``SeedCore.L5_BPSHedgehog.pauli_explicit,
      ``SeedCore.L5_BPSHedgehog.pauli_hermitian,
      ``SeedCore.L5_BPSHedgehog.pauli_traceless,
      ``SeedCore.L5_BPSHedgehog.space_norm_sq,
      ``SeedCore.L5_BPSHedgehog.pauli_sq,
      ``SeedCore.L5_BPSHedgehog.pauli_norm,
      ``SeedCore.L5_BPSHedgehog.pauli_physicalNorm]⟩,
  ⟨"BPS · Pole jeża w trzech wymiarach", [.SeparateGaugeSector],
    "Φ(x) = H(‖x‖)σ(x)/‖x‖ dla x ≠ 0, zaś Φ(0) = 0. Norma operatorowa jest równa H(‖x‖).",
    [], [], [
      ``SeedCore.L5_BPSHedgehog.hedgehog_zero,
      ``SeedCore.L5_BPSHedgehog.hedgehog_radial,
      ``SeedCore.L5_BPSHedgehog.hedgehog_as_pauli,
      ``SeedCore.L5_BPSHedgehog.hedgehog_hermitian,
      ``SeedCore.L5_BPSHedgehog.hedgehog_traceless,
      ``SeedCore.L5_BPSHedgehog.higgs_vector_norm,
      ``SeedCore.L5_BPSHedgehog.hedgehog_sq,
      ``SeedCore.L5_BPSHedgehog.hedgehog_norm,
      ``SeedCore.L5_BPSHedgehog.hedgehog_physicalNorm,
      ``SeedCore.L5_BPSHedgehog.hedgehog_eq_zero_iff]⟩,
  ⟨"BPS · Wartość próżniowa", [.SeparateGaugeSector],
    "Obie normy pola dążą do 1 gdy ‖x‖ → ∞. Kierunek macierzy zależy od kierunku przestrzennego.",
    [], [], [
      ``SeedCore.L5_BPSHedgehog.hedgehog_norm_at_infty,
      ``SeedCore.L5_BPSHedgehog.hedgehog_physicalNorm_at_infty]⟩,
  ⟨"BPS · Regularność jeża", [.SeparateGaugeSector],
    "Analityczność w ℝ³ obejmuje środek dzięki zależności współczynników od ‖x‖². Pochodna w zerze to σ/3.",
    [], [], [
      ``SeedCore.L5_BPSHedgehog.space_norm_sq_analytic,
      ``SeedCore.L5_BPSHedgehog.higgsCoeff_space_analytic,
      ``SeedCore.L5_BPSHedgehog.hedgehog_analytic,
      ``SeedCore.L5_BPSHedgehog.hedgehog_continuous,
      ``SeedCore.L5_BPSHedgehog.hedgehog_tendsto_zero,
      ``SeedCore.L5_BPSHedgehog.hedgehog_fderiv_zero]⟩,
  ⟨"BPS · Kierunek na promieniu", [.SeparateGaugeSector],
    "Poza środkiem normalizacja usuwa H. Granicę macierzową wyznaczamy na ustalonym promieniu.",
    [], [], [
      ``SeedCore.L5_BPSHedgehog.hedgehog_on_ray,
      ``SeedCore.L5_BPSHedgehog.hedgehog_direction,
      ``SeedCore.L5_BPSHedgehog.hedgehog_on_ray_limit]⟩,
  ⟨"BPS · Sfera Blocha w orientacji SEED", [.SeparateGaugeSector],
    "Obowiązuje (X, Im C, Re C). Dla jednostkowego spinora Φ(r·blochPoint u) = H(r)·blochHiggs u dla każdego r ∈ ℝ, także przy odwróceniu kierunku.",
    [], [], [
      ``SeedCore.L5_BPSHedgehog.pauli_blochPoint,
      ``SeedCore.L5_BPSHedgehog.blochPoint_norm,
      ``SeedCore.L5_BPSHedgehog.hedgehog_bloch_ray,
      ``SeedCore.L5_BPSHedgehog.hedgehog_bloch_limit]⟩,
  ⟨"BPS · Punktowe podniesienie Hopfa", [.SeparateGaugeSector],
    "Przeciwobrazy tej samej macierzy różnią się fazą. Wybór spinora jest punktowy. Nie konstruujemy globalnego ciągłego przekroju.",
    [], [], [
      ``SeedCore.L5_BPSHedgehog.pointLift_rightInverse,
      ``SeedCore.L5_BPSHedgehog.pointLift_spec,
      ``SeedCore.L5_BPSHedgehog.hedgehog_unit_seed,
      ``SeedCore.L5_BPSHedgehog.hedgehogSeed_spec,
      ``SeedCore.L5_BPSHedgehog.hedgehog_fiber,
      ``SeedCore.L5_BPSHedgehog.hedgehog_eigen_seed]⟩,
  ⟨"BPS · Potencjał w reprezentacji sprzężonej", [.SeparateGaugeSector, .ExternalParameter],
    "Tożsamość śladowa obowiązuje dla dowolnych λ i v. Równania i minimum monopola używają λ = 0.",
    [], [], [
      ``SeedCore.L5_BPSHedgehog.hedgehog_adjoint_potential]⟩,
  ⟨"BPS · Gęstość względem miary Lebesgue’a", [.SeparateGaugeSector],
    "Energia znormalizowana ma gęstość ρ(‖x‖)/(4π) o jedynym maksimum 1/(12π) w środku.",
    [], [], [
      ``SeedCore.L5_BPSHedgehog.density3D_zero,
      ``SeedCore.L5_BPSHedgehog.density3D_center_max,
      ``SeedCore.L5_BPSHedgehog.density3D_analytic,
      ``SeedCore.L5_BPSHedgehog.density3D_integrable]⟩,
  ⟨"BPS · Całki po kulach i powłokach", [.SeparateGaugeSector],
    "Czynnik 4π pochodzi z miary sfery w ℝ³. Brzeg kuli ma miarę objętościową zero.",
    [], [], [
      ``SeedCore.L5_BPSHedgehog.integral_radial_3D,
      ``SeedCore.L5_BPSHedgehog.density3D_shell,
      ``SeedCore.L5_BPSHedgehog.density3D_total,
      ``SeedCore.L5_BPSHedgehog.density3D_ball,
      ``SeedCore.L5_BPSHedgehog.density3D_closedBall,
      ``SeedCore.L5_BPSHedgehog.density3D_exterior]⟩,
  ⟨"BPS · Energia na zewnątrz kuli", [.SeparateGaugeSector, .ExternalParameter],
    "Dla ε > 0 i R ≥ 19/(15ε) na zewnątrz pozostaje najwyżej ε. Dokładna skala asymptotyczna ogona to 1/R.",
    [], [], [
      ``SeedCore.L5_BPSHedgehog.localization_3D,
      ``SeedCore.L5_BPSHedgehog.exterior_3D_limit]⟩,
  ⟨"Geometria · Pochodna pola radialnego", [.UnconditionalCore],
    "Współczynniki zależą od ‖x‖². Reguła różniczkowania iloczynu z odwzorowaniem liniowym obejmuje x = 0.",
    [], [], [
      ``SeedCore.L5_BPSConnection.crossAxis_apply,
      ``SeedCore.L5_BPSConnection.radial_linear_derivative]⟩,
  ⟨"BPS · Koneksja i pole w bazie wektorowej", [.SeparateGaugeSector],
    "Analityczność koneksji w środku wynika z regularnego współczynnika (1−W)/r². Wzór z ilorazem stosujemy poza środkiem.",
    [], [], [
      ``SeedCore.L5_BPSConnection.higgsVector_analytic,
      ``SeedCore.L5_BPSConnection.connectionVector_analytic,
      ``SeedCore.L5_BPSConnection.connectionVector_radial,
      ``SeedCore.L5_BPSConnection.connectionVector_zero,
      ``SeedCore.L5_BPSConnection.higgsVector_deriv,
      ``SeedCore.L5_BPSConnection.connectionVector_deriv]⟩,
  ⟨"BPS · Tensor pola i równanie pierwszego rzędu", [.SeparateGaugeSector],
    "Dla jawnego jeża w płaskiej przestrzeni tensor magnetyczny równa się gradientowi kowariantnemu. Wynik obejmuje centrum.",
    [], [], [
      ``SeedCore.L5_BPSConnection.covariantVector_tensor,
      ``SeedCore.L5_BPSConnection.magneticVector_tensor,
      ``SeedCore.L5_BPSConnection.bogomolny_vector,
      ``SeedCore.L5_BPSConnection.magneticVector_zero,
      ``SeedCore.L5_BPSConnection.radialTensor_norm_sq,
      ``SeedCore.L5_BPSConnection.covariantVector_norm_sq]⟩,
  ⟨"BPS · Generatory i komutatory", [.SeparateGaugeSector],
    "Baza Pauliego realizuje iloczyn wektorowy przez komutator z czynnikiem 2i. Koneksja jest zapisana w bazie antyhermitowskiej.",
    [], [], [
      ``SeedCore.L5_BPSConnection.generator_apply,
      ``SeedCore.L5_BPSConnection.generator_to_pauli,
      ``SeedCore.L5_BPSConnection.pauli_commutator,
      ``SeedCore.L5_BPSConnection.generator_pauli_commutator,
      ``SeedCore.L5_BPSConnection.generator_commutator,
      ``SeedCore.L5_BPSConnection.axisDeriv_comp_linear]⟩,
  ⟨"BPS · Bogomolny w zapisie macierzowym", [.SeparateGaugeSector],
    "Koneksja ma wartości w su(2) i jest analityczna. Przy λ = 0 pola Bᵢ = DᵢΦ w całej przestrzeni mają w zerze wartość σᵢ/3.",
    [], [], [
      ``SeedCore.L5_BPSConnection.connection_su2,
      ``SeedCore.L5_BPSConnection.connection_analytic,
      ``SeedCore.L5_BPSConnection.connection_zero,
      ``SeedCore.L5_BPSConnection.hedgehog_pauli_vector,
      ``SeedCore.L5_BPSConnection.covariantHiggs_eq,
      ``SeedCore.L5_BPSConnection.curvature_eq,
      ``SeedCore.L5_BPSConnection.magneticField_eq,
      ``SeedCore.L5_BPSConnection.bogomolny_3D,
      ``SeedCore.L5_BPSConnection.magneticField_zero]⟩,
  ⟨"BPS · Energia z norm pól", [.SeparateGaugeSector],
    "Połówka sumy norm kwadratowych B i DΦ daje dokładnie ρ. Dzielenie przez 4π prowadzi do całkowitej masy 1.",
    [], [], [
      ``SeedCore.L5_BPSConnection.fieldDensity_eq,
      ``SeedCore.L5_BPSConnection.fieldDensity_to_radial,
      ``SeedCore.L5_BPSConnection.fieldMass_eq,
      ``SeedCore.L5_BPSConnection.fieldMass_total,
      ``SeedCore.L5_BPSConnection.fieldMass_ball]⟩,
  ⟨"BPS · Lokalizacja energii macierzy", [.SeparateGaugeSector, .ExternalParameter],
    "Promień R ≥ 19/(15ε) przy ε > 0 zapewnia masę co najmniej 1−ε wewnątrz kuli.",
    [], [], [
      ``SeedCore.L5_BPSConnection.fieldMass_localization]⟩,
  ⟨"BPS · Centrum w normalizacji jednostkowej", [.SeparateGaugeSector],
    "Z gęstości obliczonej wprost z B i DΦ wynika fieldMass(0) = 1/(12π).",
    [], [], [
      ``SeedCore.L5_BPSConnection.fieldMass_zero]⟩,
  ⟨"BPS · Tożsamość Bianchiego i krzywizna", [.SeparateGaugeSector],
    "Komutator pochodnych kowariantnych działa przez krzywiznę. Rachunek korzysta z regularności odpowiednich pól.",
    [], [], [
      ``SeedCore.L5_BPSConnection.axisDeriv_comm,
      ``SeedCore.L5_BPSConnection.bianchi_3D,
      ``SeedCore.L5_BPSConnection.gaugeDeriv_comm,
      ``SeedCore.L5_BPSConnection.adjointHiggs_analytic,
      ``SeedCore.L5_BPSConnection.bogomolny_antihermitian,
      ``SeedCore.L5_BPSConnection.curvature_swap,
      ``SeedCore.L5_BPSConnection.curvature_diag]⟩,
  ⟨"BPS · Równania drugiego rzędu", [.SeparateGaugeSector],
    "Statyczne równania Yanga–Millsa–Higgsa obowiązują w płaskiej przestrzeni przy λ = 0. Nie dowodzą stabilności czasowej.",
    [], [], [
      ``SeedCore.L5_BPSConnection.higgs_equation_3D,
      ``SeedCore.L5_BPSConnection.yangMills_equation_3D]⟩,
  ⟨"BPS · Strumień przez sfery", [.SeparateGaugeSector],
    "Dla tej konfiguracji strumień jest równy bpsBoundary(R) i ma granicę 1. Nie wynika stąd kwantowanie stopnia ogólnej konfiguracji.",
    [], [], [
      ``SeedCore.L5_BPSConnection.radialTensor_normal,
      ``SeedCore.L5_BPSConnection.normalMagnetic_eq,
      ``SeedCore.L5_BPSConnection.pauli_pairing,
      ``SeedCore.L5_BPSConnection.fluxDensity_eq,
      ``SeedCore.L5_BPSConnection.sphere_measure,
      ``SeedCore.L5_BPSConnection.surfaceFlux_eq,
      ``SeedCore.L5_BPSConnection.mass_equals_flux,
      ``SeedCore.L5_BPSConnection.surfaceFlux_limit]⟩,
  ⟨"BPS · Jawny świadek przestrzenny", [.SeparateGaugeSector],
    "Jeż i koneksja spełniają warunki regularności. Gęstość świadka to fieldMass, a defekt znika punktowo.",
    [], [], [
      ``SeedCore.L5_BPSConnection.monopole_regular,
      ``SeedCore.L5_BPSConnection.monopole_spatialMass,
      ``SeedCore.L5_BPSConnection.monopole_spatialDefect]⟩,
  ⟨"BPS · Rozkład gęstości dla pól nieradialnych", [.SeparateGaugeSector],
    "Przy koneksji C² i polu Higgsa C¹ gęstość to dywergencja prądu podzielona przez 4π oraz nieujemny defekt. Tutaj nie zakłada się jeszcze strumienia 1.",
    [], [], [
      ``SeedCore.L5_BPSConnection.spatialMagnetic_contDiff,
      ``SeedCore.L5_BPSConnection.spatialGradient_continuous,
      ``SeedCore.L5_BPSConnection.spatialCurrent_contDiff,
      ``SeedCore.L5_BPSConnection.spatialBianchi,
      ``SeedCore.L5_BPSConnection.spatialCurrent_divergence,
      ``SeedCore.L5_BPSConnection.spatial_bogomolny_identity,
      ``SeedCore.L5_BPSConnection.spatialDefect_nonneg,
      ``SeedCore.L5_BPSConnection.spatialDefect_eq_zero_iff,
      ``SeedCore.L5_BPSConnection.spatialMass_continuous,
      ``SeedCore.L5_BPSConnection.spatialDefect_continuous]⟩,
  ⟨"BPS · Pola ogólne i parowanie śladowe", [.SeparateGaugeSector],
    "Przejście między wektorami a macierzami zachowuje normalizację przez połowę rzeczywistej części śladu. Stosujemy ten sam wybór bazy dla prądu i masy.",
    [], [], [
      ``SeedCore.L5_BPSConnection.spatialCurvature_matrix,
      ``SeedCore.L5_BPSConnection.spatialGradient_matrix,
      ``SeedCore.L5_BPSConnection.pauli_pairing_general,
      ``SeedCore.L5_BPSConnection.spatialCurrent_matrix,
      ``SeedCore.L5_BPSConnection.spatialMass_matrix]⟩,
  ⟨"BPS · Minimum radialne", [.SeparateGaugeSector, .ExternalParameter],
    "Dopuszczalność obejmuje nieujemne λ, dane na końcach oraz całkowalność energii. Wartość 1 jest osiągana przy λ = 0.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.cutoff_limit,
      ``SeedCore.L5_BPSMinimum3D.profileEnergy_ge_one,
      ``SeedCore.L5_BPSMinimum3D.regular_profile_eq,
      ``SeedCore.L5_BPSMinimum3D.regular_admissible,
      ``SeedCore.L5_BPSMinimum3D.regular_profile_energy,
      ``SeedCore.L5_BPSMinimum3D.regular_radial_minimum,
      ``SeedCore.L5_BPSMinimum3D.fieldMass_le_profileEnergy]⟩,
  ⟨"BPS · Równość w oszacowaniu radialnym", [.SeparateGaugeSector, .ConditionalSelection, .ExternalParameter],
    "Dla profili Admissible zanik nadwyżki energii jest równoważny λ = 0 i równaniom RadialBPS na r > 0.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.profileSlope_abs_le,
      ``SeedCore.L5_BPSMinimum3D.profileSlope_integrable,
      ``SeedCore.L5_BPSMinimum3D.profileSlope_total,
      ``SeedCore.L5_BPSMinimum3D.profileEnergy_gap,
      ``SeedCore.L5_BPSMinimum3D.profileEnergy_eq_iff_pointwise,
      ``SeedCore.L5_BPSMinimum3D.profileEnergy_eq_iff_bps]⟩,
  ⟨"BPS · Klasyfikacja radialnych minimizatorów", [.SeparateGaugeSector, .ConditionalSelection, .ExternalParameter],
    "Warunki na człon brzegowy dopuszczają oba znaki W. Dodatkowa granica W → 1 ustala znak dodatni. Energia obu gałęzi w każdej kuli jest taka sama.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.profileEnergy_rigidity,
      ``SeedCore.L5_BPSMinimum3D.profileEnergy_strict_of_positive,
      ``SeedCore.L5_BPSMinimum3D.profileEnergy_unique_positive,
      ``SeedCore.L5_BPSMinimum3D.profileDensity_neg,
      ``SeedCore.L5_BPSMinimum3D.negative_radial_witness,
      ``SeedCore.L5_BPSMinimum3D.profileDensity_eq_of_unit,
      ``SeedCore.L5_BPSMinimum3D.minimizer_core_energy]⟩,
  ⟨"Całkowanie w ℝ³ · Twierdzenie Gaussa na kuli", [.UnconditionalCore],
    "Rozkład biegunowy i tożsamość dywergencji dotyczą pól o jawnie podanej regularności. Strumień jest liczony względem miary powierzchniowej.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.sphericalLayer_continuous,
      ``SeedCore.L5_BPSMinimum3D.sphereCurrent_continuous,
      ``SeedCore.L5_BPSMinimum3D.cartesianDiv_continuous,
      ``SeedCore.L5_BPSMinimum3D.continuous_ball_integrable,
      ``SeedCore.L5_BPSMinimum3D.polar_integral,
      ``SeedCore.L5_BPSMinimum3D.polar_ball,
      ``SeedCore.L5_BPSMinimum3D.gauss_ball]⟩,
  ⟨"BPS · Strumień pól ogólnych", [.SeparateGaugeSector],
    "Regularność i całkowalność energii pozwalają przejść od rozkładu w kuli do granicy strumienia bez symetrii sferycznej.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.spatialDefect_le,
      ``SeedCore.L5_BPSMinimum3D.spatialDefect_integrable,
      ``SeedCore.L5_BPSMinimum3D.spatial_ball_identity,
      ``SeedCore.L5_BPSMinimum3D.spatialFlux_tendsto]⟩,
  ⟨"BPS · Granica w sektorze strumienia", [.SeparateGaugeSector, .ConditionalSelection, .ExternalParameter],
    "Przy zadanej granicy q zachodzi E ≥ |q|. Równanie B = DΦ charakteryzuje E = q. Dla q < 0 nie zastępujemy q wartością bezwzględną w tej równoważności.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.spatial_energy_gap,
      ``SeedCore.L5_BPSMinimum3D.spatial_energy_lower,
      ``SeedCore.L5_BPSMinimum3D.spatial_energy_eq_iff]⟩,
  ⟨"BPS · Globalne minimum w FluxSector 1", [.SeparateGaugeSector, .ConditionalSelection],
    "Koneksja jest C², Higgs C¹, energia całkowalna i strumień dąży do 1. Jeż minimalizuje energię także względem konkurentów nieradialnych. Nie wynika z tego jednoznaczność minimizatora.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.monopole_spatialFlux,
      ``SeedCore.L5_BPSMinimum3D.monopole_flux_sector,
      ``SeedCore.L5_BPSMinimum3D.monopole_spatialEnergy,
      ``SeedCore.L5_BPSMinimum3D.monopole_minimum_3D,
      ``SeedCore.L5_BPSMinimum3D.spatial_energy_strict]⟩,
  ⟨"BPS · Ekwipartycja energii", [.SeparateGaugeSector],
    "W rozwiązaniu Bogomolnego energia skalarna i magnetyczna są punktowo równe. Każda z całek wynosi 1/2.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.radialEnergy_split,
      ``SeedCore.L5_BPSMinimum3D.energy_equipartition,
      ``SeedCore.L5_BPSMinimum3D.integrated_equipartition]⟩,
  ⟨"BPS · Skala Derricka profili", [.SeparateGaugeSector, .ExternalParameter],
    "Dla a > 0 energia dylatacji wynosi (a + 1/a)/2. W tej rodzinie minimum jest ścisłe i wypada przy a = 1.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.dilate_deriv,
      ``SeedCore.L5_BPSMinimum3D.dilation_split,
      ``SeedCore.L5_BPSMinimum3D.dilatedEnergy_factor,
      ``SeedCore.L5_BPSMinimum3D.dilatedEnergy_integrable,
      ``SeedCore.L5_BPSMinimum3D.scaleEnergy_eq,
      ``SeedCore.L5_BPSMinimum3D.scaleEnergy_eq_integrals,
      ``SeedCore.L5_BPSMinimum3D.derrick_radius,
      ``SeedCore.L5_BPSMinimum3D.scaleEnergy_gap,
      ``SeedCore.L5_BPSMinimum3D.scaleEnergy_strict_min,
      ``SeedCore.L5_BPSMinimum3D.dilated_core_energy]⟩,
  ⟨"BPS · Dylatacja pól 3D", [.SeparateGaugeSector, .ExternalParameter],
    "Skalujemy argument i współczynniki koneksji. Dodatnia dylatacja zachowuje graniczny strumień monopola.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.scaleFields_regular,
      ``SeedCore.L5_BPSMinimum3D.scaleFields_gradient,
      ``SeedCore.L5_BPSMinimum3D.scaleFields_magnetic,
      ``SeedCore.L5_BPSMinimum3D.scaleFields_flux,
      ``SeedCore.L5_BPSMinimum3D.scaleFields_mass,
      ``SeedCore.L5_BPSMinimum3D.scaled_monopole_sector]⟩,
  ⟨"BPS · Energia i promień po dylatacji", [.SeparateGaugeSector, .ExternalParameter],
    "Równanie pierwszego rzędu pozostaje spełnione dokładnie dla a = 1. Próg zadanej frakcji całkowitej energii skaluje się przez a.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.scaled_monopole_energy,
      ``SeedCore.L5_BPSMinimum3D.scaled_monopole_gap,
      ``SeedCore.L5_BPSMinimum3D.scaled_monopole_bps_iff,
      ``SeedCore.L5_BPSMinimum3D.scaled_monopole_ball,
      ``SeedCore.L5_BPSMinimum3D.scaled_monopole_threshold]⟩,
  ⟨"BPS · Zmiana środka", [.SeparateGaugeSector, .ExternalParameter],
    "Translacja obu pól zachowuje energię i sektor strumienia. Całkę po zbiorze przenosimy przez tę samą zmianę zmiennych.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.translate_regular,
      ``SeedCore.L5_BPSMinimum3D.translate_gradient,
      ``SeedCore.L5_BPSMinimum3D.translate_magnetic,
      ``SeedCore.L5_BPSMinimum3D.translate_mass,
      ``SeedCore.L5_BPSMinimum3D.translate_defect,
      ``SeedCore.L5_BPSMinimum3D.translate_energy,
      ``SeedCore.L5_BPSMinimum3D.translate_sector,
      ``SeedCore.L5_BPSMinimum3D.translate_setIntegral]⟩,
  ⟨"BPS · Brak wspólnej kuli dla minimizatorów", [.SeparateGaugeSector, .ConditionalSelection, .ExternalParameter],
    "Przesunięty monopol ma ten sam profil względem własnego środka. W dowolnej ustalonej kuli jego energia może być dowolnie mała.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.translated_center,
      ``SeedCore.L5_BPSMinimum3D.translated_ball,
      ``SeedCore.L5_BPSMinimum3D.translated_exterior,
      ``SeedCore.L5_BPSMinimum3D.translated_threshold,
      ``SeedCore.L5_BPSMinimum3D.no_fixed_ball_for_minimizers]⟩,
  ⟨"BPS · Poziomice radialnej masy", [.SeparateGaugeSector],
    "Ścisły spadek gęstości na półosi wyznacza jej zbiory nadpoziomowe i sfery stałej wartości.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.volumeDensity_deriv,
      ``SeedCore.L5_BPSMinimum3D.volumeDensity_strictAnti,
      ``SeedCore.L5_BPSMinimum3D.shellValue_pos,
      ``SeedCore.L5_BPSMinimum3D.shellValue_strictAnti,
      ``SeedCore.L5_BPSMinimum3D.mass_superlevel,
      ``SeedCore.L5_BPSMinimum3D.mass_level]⟩,
  ⟨"BPS · Największa masa przy zadanej objętości", [.SeparateGaugeSector],
    "Dla ustalonej gęstości monopola kula o środku 0 osiąga maksimum. Równość rozstrzygamy z dokładnością do zbiorów miary zero.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.mass_comparison,
      ``SeedCore.L5_BPSMinimum3D.mass_le_centered_ball,
      ``SeedCore.L5_BPSMinimum3D.mass_eq_centered_ball_iff]⟩,
  ⟨"BPS · Najmniejsza objętość rdzenia", [.SeparateGaugeSector, .ExternalParameter],
    "Przy 0 < ε ≤ 1 porównujemy mierzalne zbiory zawierające co najmniej 1−ε energii konkretnego monopola. Kula jest jedyna z dokładnością do zbiorów miary zero.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.massRadius_3D,
      ``SeedCore.L5_BPSMinimum3D.massRadius_ball,
      ``SeedCore.L5_BPSMinimum3D.minimum_core_volume,
      ``SeedCore.L5_BPSMinimum3D.minimum_core_unique]⟩,
  ⟨"BPS · Wzrost objętości rdzenia", [.SeparateGaugeSector, .ExternalParameter],
    "Gdy ε → 0⁺, iloczyn ε razy dokładny promień dąży do 1. Objętość pomnożona przez ε³ dąży do 4π/3.",
    [], [], [
      ``SeedCore.L5_BPSMinimum3D.core_volume_formula,
      ``SeedCore.L5_BPSMinimum3D.massRadius_limit,
      ``SeedCore.L5_BPSMinimum3D.core_volume_asymptotic]⟩,
  ⟨"BPS · Pierwszy moment w ℝ³", [.SeparateGaugeSector],
    "Masa 1 oraz ilościowe uwięzienie dowolnej frakcji poniżej 1 są zgodne z rozbieżnością całki z ‖x‖ fieldMass(x).",
    [], [], [
      ``SeedCore.L5_BPSLocalization.fieldMass_first_moment_diverges]⟩,
  ⟨"BPS · Ostry próg w polu macierzowym", [.SeparateGaugeSector, .ExternalParameter],
    "Dla 0 < ε ≤ 1/2 dokładny promień jest większy niż 1/ε i co najwyżej równy refinedRadius ε.",
    [], [], [
      ``SeedCore.L5_BPSLocalization.fieldMass_refined,
      ``SeedCore.L5_BPSLocalization.fieldMass_unique_radius]⟩,
  ⟨"BPS · Frakcja energii przy dylatacji", [.SeparateGaugeSector, .ExternalParameter],
    "Dla a > 0 i ε > 0 wystarczy a razy promień jawny. Porównujemy z masą przeskalowanego pola.",
    [], [], [
      ``SeedCore.L5_BPSLocalization.dilated_localization]⟩,
  ⟨"BPS · Stacjonarna lokalizacja w płaskiej przestrzeni", [.SeparateGaugeSector, .ExternalParameter],
    "Przy λ = 0 i strumieniu 1 masa wynosi 1, a R ≥ 19/(15ε) wystarcza dla ε > 0. Wynik nie dowodzi dynamicznego wiązania czystego OneFlow ani kwantowania stopnia.",
    [], [], [
      ``SeedCore.L5_BPSLocalization.stationary_localization]⟩,
  ⟨"BPS · Statyczne równania pól", [.SeparateGaugeSector],
    "Wszystkie punkty ℝ³, w tym początek, spełniają oba równania drugiego rzędu. Przy λ = 0 używamy Y = (i/2)Φ. Wynik nie dowodzi wiązania czystego OneFlow.",
    [], [], [
      ``SeedCore.L5_BPSLocalization.stationary_second_order]⟩,
  ⟨"BPS · Wspólny próg w klasie radialnej", [.SeparateGaugeSector, .ConditionalSelection, .ExternalParameter],
    "Wymagamy energii 1 i dopuszczalności profili. Różne wartości profili w pojedynczym punkcie nie zmieniają całki.",
    [], [], [
      ``SeedCore.L5_BPSLocalization.radial_minimizer_threshold]⟩,
  ⟨"BPS · Osiągnięcie minimum w sektorze 3D", [.SeparateGaugeSector, .ConditionalSelection],
    "Sektor płaski z Higgsem ma zadaną granicę strumienia 1 i λ = 0. Nie zakładamy symetrii radialnej konkurentów ani nie dowodzimy kwantowania stopnia.",
    [], [], [
      ``SeedCore.L5_BPSLocalization.stationary_minimum]⟩,
  ⟨"BPS · Optymalny rdzeń i skala statyczna", [.SeparateGaugeSector, .ExternalParameter],
    "Minimalność objętości dotyczy rozkładu ustalonego świadka. Dylatacja zachowuje strumień, przy czym energia ma minimum w skali a = 1. Wiązanie czystego OneFlow pozostaje odrębne.",
    [], [], [
      ``SeedCore.L5_BPSLocalization.stationary_optimal_core,
      ``SeedCore.L5_BPSLocalization.stationary_derrick]⟩,
  ⟨"SO(4) · Dwie algebry macierzowe", [.UnconditionalCore],
    "so(4) jest rzeczywistą algebrą macierzy antysymetrycznych, a su(2) bezśladowych macierzy antyhermitowskich. Obie rozpatrujemy nad ℝ.",
    [], [], [
      ``SeedCore.L5_SO4Lie.mem_so4,
      ``SeedCore.L5_SO4Lie.mem_su2,
      ``SeedCore.L5_SO4Lie.mem_su2_iff_hermitian,
      ``SeedCore.L5_SO4Lie.rotation_mem,
      ``SeedCore.L5_SO4Lie.rotation_read,
      ``SeedCore.L5_SO4Lie.spin_mem,
      ``SeedCore.L5_SO4Lie.spin_read]⟩,
  ⟨"SO(4) · Izomorfizm chiralny", [.UnconditionalCore],
    "Dwie kopie su(2) o wymiarze 3 dają całą sześciowymiarową algebrę so(4). Wynik dotyczy algebr Liego i nie identyfikuje globalnie grup.",
    [], [], [
      ``SeedCore.L5_SO4Lie.rotation_bracket,
      ``SeedCore.L5_SO4Lie.spin_bracket,
      ``SeedCore.L5_SO4Lie.chiralLinear_rotation,
      ``SeedCore.L5_SO4Lie.chiralLinear_bracket,
      ``SeedCore.L5_SO4Lie.so4Equiv_rotation,
      ``SeedCore.L5_SO4Lie.so4Equiv_symm,
      ``SeedCore.L5_SO4Lie.finrank_so4,
      ``SeedCore.L5_SO4Lie.finrank_su2]⟩,
  ⟨"SO(4) · Wybór generatorów", [.UnconditionalCore],
    "Przyjmujemy J± = (L ± A)/2. A jest generatorem algebry zwartej. Przejście do surowego wektora Rungego–Lenza wymaga osobnego skalowania.",
    [], [], [
      ``SeedCore.L5_SO4Lie.L_val,
      ``SeedCore.L5_SO4Lie.A_val,
      ``SeedCore.L5_SO4Lie.rotation_LA,
      ``SeedCore.L5_SO4Lie.Jplus_eq,
      ``SeedCore.L5_SO4Lie.Jminus_eq,
      ``SeedCore.L5_SO4Lie.so4Equiv_L,
      ``SeedCore.L5_SO4Lie.so4Equiv_A,
      ``SeedCore.L5_SO4Lie.so4Equiv_Jplus,
      ``SeedCore.L5_SO4Lie.so4Equiv_Jminus,
      ``SeedCore.L5_SO4Lie.L_eq_J,
      ``SeedCore.L5_SO4Lie.A_eq_J]⟩,
  ⟨"SO(4) · Komutatory i orientacja", [.UnconditionalCore],
    "Komutator XY−YX i orientacja e₁ × e₂ = e₃ ustalają znaki. Dwa czynniki chiralne komutują ze sobą.",
    [], [], [
      ``SeedCore.L5_SO4Lie.bracket_LL,
      ``SeedCore.L5_SO4Lie.bracket_LA,
      ``SeedCore.L5_SO4Lie.bracket_AL,
      ``SeedCore.L5_SO4Lie.bracket_AA,
      ``SeedCore.L5_SO4Lie.bracket_Jplus,
      ``SeedCore.L5_SO4Lie.bracket_Jminus,
      ``SeedCore.L5_SO4Lie.bracket_mixed,
      ``SeedCore.L5_SO4Lie.axis_cycle,
      ``SeedCore.L5_SO4Lie.cyclic_brackets,
      ``SeedCore.L5_SO4Lie.spin_axis_pauli]⟩,
  ⟨"SO(4) · Przedłużenie z osi", [.UnconditionalCore],
    "Dwie trójki o zadanych komutatorach wewnętrznych i zerowych komutatorach mieszanych wyznaczają jednoznacznie homomorfizm algebr Liego.",
    [], [], [
      ``SeedCore.L5_SO4Lie.chiralBasis_apply,
      ``SeedCore.L5_SO4Lie.chiralBasis_bracket,
      ``SeedCore.L5_SO4Lie.axis_expansion,
      ``SeedCore.L5_SO4Lie.onAxes_axis,
      ``SeedCore.L5_SO4Lie.onAxes_bracket,
      ``SeedCore.L5_SO4Lie.onAxes_mixed,
      ``SeedCore.L5_SO4Lie.existsUnique_chiralHom,
      ``SeedCore.L5_SO4Lie.existsUnique_of_i_brackets]⟩,
  ⟨"SO(4) · Kryterium ortogonalności", [.UnconditionalCore],
    "L·A jest różnicą dwóch chiralnych Casimirów. Zerowanie wymaga równości obu operatorów w danej reprezentacji.",
    [], [], [
      ``SeedCore.L5_SO4Lie.chiral_commute,
      ``SeedCore.L5_SO4Lie.LA_direction,
      ``SeedCore.L5_SO4Lie.LA_eq_casimir_sub,
      ``SeedCore.L5_SO4Lie.LA_zero_iff,
      ``SeedCore.L5_SO4Lie.casimir_add]⟩,
  ⟨"SO(4) · Reprezentacja definiująca", [.UnconditionalCore],
    "W rzeczywistych macierzach 4 × 4 iloczyn L·A jest zerowy, a oba kwadraty chiralne wynoszą −3I/4.",
    [], [], [
      ``SeedCore.L5_SO4Lie.defining_LA_direction,
      ``SeedCore.L5_SO4Lie.defining_LA,
      ``SeedCore.L5_SO4Lie.defining_casimir_eq,
      ``SeedCore.L5_SO4Lie.Jplus_val,
      ``SeedCore.L5_SO4Lie.defining_Jplus_sq,
      ``SeedCore.L5_SO4Lie.defining_Jminus_sq,
      ``SeedCore.L5_SO4Lie.axis_dot,
      ``SeedCore.L5_SO4Lie.defining_casimirs]⟩,
  ⟨"SO(4) · Kontrprzykład z lewego czynnika", [.UnconditionalCore],
    "Projekcja na lewy czynnik daje L·A = −3I/4 w bazie antyhermitowskiej. Relacja L·A = 0 nie jest uniwersalna.",
    [], [], [
      ``SeedCore.L5_SO4Lie.leftRep_LA,
      ``SeedCore.L5_SO4Lie.spin_sq,
      ``SeedCore.L5_SO4Lie.leftRep_LA_value,
      ``SeedCore.L5_SO4Lie.leftRep_LA_ne]⟩,
  ⟨"SO(4) · Konwencja hermitowska", [.UnconditionalCore],
    "Zmiana konwencji wprowadza czynnik i w komutatorach i zmienia znaki kwadratów. Ortogonalność dotyczy reprezentacji definiującej.",
    [], [], [
      ``SeedCore.L5_SO4Lie.H_hermitian,
      ``SeedCore.L5_SO4Lie.H_mul,
      ``SeedCore.L5_SO4Lie.H_bracket,
      ``SeedCore.L5_SO4Lie.H_brackets,
      ``SeedCore.L5_SO4Lie.H_dot,
      ``SeedCore.L5_SO4Lie.H_LA,
      ``SeedCore.L5_SO4Lie.H_casimirs]⟩,
  ⟨"SO(4) · Kierunki styczne sfery", [.UnconditionalCore],
    "Na sferze jednostkowej w ℝ⁴ algebra obrotów realizuje każdy wektor prostopadły do promienia.",
    [], [], [
      ``SeedCore.L5_SO4Lie.rotation_tangent,
      ``SeedCore.L5_SO4Lie.sphere_tangent_iff]⟩,
  ⟨"SO(4) · Kierunki styczne w obrazie Focka", [.ExternalParameter],
    "Dodatnia skala p₀ definiuje punkt sfery S³. Charakteryzujemy działania infinitezymalne, bez postulowania równania ruchu atomu.",
    [], [], [
      ``SeedCore.L5_SO4Lie.fock_tangent_iff]⟩,
  ⟨"Spin · Macierze drabinkowe", [.UnconditionalCore],
    "W bazie o k+1 elementach krok drabinki ma współczynnik będący pierwiastkiem z iloczynu dwóch czynników. Na krańcach odpowiedni krok znika.",
    [], [], [
      ``SeedCore.L5_SO4Spin.rung_mul,
      ``SeedCore.L5_SO4Spin.rung_ne_zero,
      ``SeedCore.L5_SO4Spin.raising_apply,
      ``SeedCore.L5_SO4Spin.lowering_apply,
      ``SeedCore.L5_SO4Spin.raising_lowering,
      ``SeedCore.L5_SO4Spin.lowering_raising]⟩,
  ⟨"Spin · Operatory hermitowskie", [.UnconditionalCore],
    "Przy j = k/2 macierze J spełniają relacje cykliczne z czynnikiem i. Konstrukcja zawiera przypadek k = 0.",
    [], [], [
      ``SeedCore.L5_SO4Spin.lie_raising_lowering,
      ``SeedCore.L5_SO4Spin.lie_Jz_raising,
      ``SeedCore.L5_SO4Spin.lie_Jz_lowering,
      ``SeedCore.L5_SO4Spin.J_hermitian,
      ``SeedCore.L5_SO4Spin.lie_Jx_Jy,
      ``SeedCore.L5_SO4Spin.lie_Jy_Jz,
      ``SeedCore.L5_SO4Spin.lie_Jz_Jx]⟩,
  ⟨"Spin · Casimir i pełna tablica", [.UnconditionalCore],
    "Suma kwadratów J wynosi j(j+1)I. Parametr j etykietuje czynnik reprezentacji chiralnej.",
    [], [], [
      ``SeedCore.L5_SO4Spin.transverse_identity,
      ``SeedCore.L5_SO4Spin.spin_transverse,
      ``SeedCore.L5_SO4Spin.spin_casimir,
      ``SeedCore.L5_SO4Spin.lie_table,
      ``SeedCore.L5_SO4Spin.lie_J_J]⟩,
  ⟨"Spin · Reprezentacja su(2)", [.UnconditionalCore],
    "Hermitowskie J wraz z czynnikiem −i realizują generatory algebry su(2). Macierze ich działania są bezśladowe.",
    [], [], [
      ``SeedCore.L5_SO4Spin.trace_of_lie,
      ``SeedCore.L5_SO4Spin.J_trace,
      ``SeedCore.L5_SO4Spin.su2_diagonal,
      ``SeedCore.L5_SO4Spin.su2_star,
      ``SeedCore.L5_SO4Spin.spin_one_mul,
      ``SeedCore.L5_SO4Spin.spinAction_lie,
      ``SeedCore.L5_SO4Spin.spinLie_mem,
      ``SeedCore.L5_SO4Spin.spinLie_axis]⟩,
  ⟨"Spin · Jądro reprezentacji", [.UnconditionalCore],
    "Dla k > 0 homomorfizm spinLie jest injektywny. Reprezentacja k = 0 jest trywialna.",
    [], [], [
      ``SeedCore.L5_SO4Spin.spinLie_corner,
      ``SeedCore.L5_SO4Spin.spinLie_injective,
      ``SeedCore.L5_SO4Spin.spinLie_ground]⟩,
  ⟨"Spin · Generowanie całej algebry macierzy", [.UnconditionalCore],
    "Różne wagi i niezerowe sąsiednie współczynniki pozwalają odtworzyć jednostki macierzowe z Jx i Jz.",
    [], [], [
      ``SeedCore.L5_SO4Spin.weight_injective,
      ``SeedCore.L5_SO4Spin.weight_projector_mem,
      ``SeedCore.L5_SO4Spin.spin_unit_of_entry,
      ``SeedCore.L5_SO4Spin.Jx_adjacent,
      ``SeedCore.L5_SO4Spin.spin_units_mem,
      ``SeedCore.L5_SO4Spin.full_of_units,
      ``SeedCore.L5_SO4Spin.spin_generates]⟩,
  ⟨"Spin · Nieprzywiedlność", [.UnconditionalCore],
    "Podprzestrzeń zespolona zachowywana przez wszystkie generatory jest zerowa albo pełna.",
    [], [], [
      ``SeedCore.L5_SO4Spin.trivial_of_preserving_top,
      ``SeedCore.L5_SO4Spin.spin_irreducible]⟩,
  ⟨"Powłoka · Dwie kopie algebry macierzy", [.UnconditionalCore],
    "W iloczynie Vⱼ ⊗ Vⱼ działanie na pierwszym czynniku komutuje z działaniem na drugim. Wymiar wynosi (k+1)².",
    [], [], [
      ``SeedCore.L5_SO4Shell.index_card,
      ``SeedCore.L5_SO4Shell.state_finrank,
      ``SeedCore.L5_SO4Shell.leftAlg_apply,
      ``SeedCore.L5_SO4Shell.rightAlg_apply,
      ``SeedCore.L5_SO4Shell.left_mul_right,
      ``SeedCore.L5_SO4Shell.left_right_commute,
      ``SeedCore.L5_SO4Shell.lie_left_right]⟩,
  ⟨"Powłoka · Generatory chiralne i ich sumy", [.UnconditionalCore],
    "L = J₊ + J₋ oraz A = J₊ − J₋ są hermitowskie. A jest generatorem przeskalowanym.",
    [], [], [
      ``SeedCore.L5_SO4Shell.Jplus_eq,
      ``SeedCore.L5_SO4Shell.Jminus_eq,
      ``SeedCore.L5_SO4Shell.Jplus_hermitian,
      ``SeedCore.L5_SO4Shell.Jminus_hermitian,
      ``SeedCore.L5_SO4Shell.L_hermitian,
      ``SeedCore.L5_SO4Shell.A_hermitian]⟩,
  ⟨"Powłoka · Komutatory so(4)", [.UnconditionalCore],
    "Oba argumenty komutatora są macierzami na tej samej powłoce. W konwencji hermitowskiej występuje czynnik i.",
    [], [], [
      ``SeedCore.L5_SO4Shell.lie_mapped_J,
      ``SeedCore.L5_SO4Shell.lie_plus_plus,
      ``SeedCore.L5_SO4Shell.lie_minus_minus,
      ``SeedCore.L5_SO4Shell.lie_plus_minus,
      ``SeedCore.L5_SO4Shell.lie_minus_plus,
      ``SeedCore.L5_SO4Shell.lie_L_L,
      ``SeedCore.L5_SO4Shell.lie_L_A,
      ``SeedCore.L5_SO4Shell.lie_A_L,
      ``SeedCore.L5_SO4Shell.lie_A_A]⟩,
  ⟨"Powłoka · Dwa równe spiny", [.UnconditionalCore],
    "Równość Casimirów daje L·A = A·L = 0 oraz L² + A² = (n²−1)I, gdzie n = k+1. Równość spinów jest częścią konstrukcji.",
    [], [], [
      ``SeedCore.L5_SO4Shell.square_mapped_J,
      ``SeedCore.L5_SO4Shell.square_plus,
      ``SeedCore.L5_SO4Shell.square_minus,
      ``SeedCore.L5_SO4Shell.square_plus_eq_minus,
      ``SeedCore.L5_SO4Shell.L_dot_A,
      ``SeedCore.L5_SO4Shell.A_dot_L,
      ``SeedCore.L5_SO4Shell.square_L_add_square_A,
      ``SeedCore.L5_SO4Shell.casimir]⟩,
  ⟨"Powłoka · Działanie algebry produktu", [.UnconditionalCore],
    "Homomorfizm dwóch kopii su(2) jest wierny dla k > 0. Dla k = 0 oba działania znikają.",
    [], [], [
      ``SeedCore.L5_SO4Shell.map_commutator,
      ``SeedCore.L5_SO4Shell.pairLie_apply,
      ``SeedCore.L5_SO4Shell.pairLie_skew_trace,
      ``SeedCore.L5_SO4Shell.pairLie_plus,
      ``SeedCore.L5_SO4Shell.pairLie_minus,
      ``SeedCore.L5_SO4Shell.pairLie_L,
      ``SeedCore.L5_SO4Shell.pairLie_A,
      ``SeedCore.L5_SO4Shell.pairLie_trace_second,
      ``SeedCore.L5_SO4Shell.pairLie_trace_first,
      ``SeedCore.L5_SO4Shell.pairLie_injective,
      ``SeedCore.L5_SO4Shell.pairLie_ground]⟩,
  ⟨"Powłoka · Nieprzywiedlność produktu", [.UnconditionalCore],
    "Na tensorach prostych działa suma dwóch operatorów. Nieprzywiedlność dotyczy pełnego produktu. Obroty diagonalne mają własny rozkład.",
    [], [], [
      ``SeedCore.L5_SO4Shell.pairLie_tensor,
      ``SeedCore.L5_SO4Shell.pairLie_mulVec_tensor,
      ``SeedCore.L5_SO4Shell.chiral_generates,
      ``SeedCore.L5_SO4Shell.shell_generates,
      ``SeedCore.L5_SO4Shell.irreducible,
      ``SeedCore.L5_SO4Shell.pairLie_irreducible]⟩,
  ⟨"Powłoka · Wagi diagonalne i charakter", [.UnconditionalCore],
    "Etykiety orbitalne dają n² stanów. Dla całkowitego m ≥ 0 krotność Lz to n−m z odejmowaniem w ℕ.",
    [], [], [
      ``SeedCore.L5_SO4Shell.Lz_diagonal,
      ``SeedCore.L5_SO4Shell.orbitalEquiv_weight,
      ``SeedCore.L5_SO4Shell.diagonal_weights,
      ``SeedCore.L5_SO4Shell.orbital_count,
      ``SeedCore.L5_SO4Shell.trace_exp_diagonal,
      ``SeedCore.L5_SO4Shell.diagonal_character,
      ``SeedCore.L5_SO4Shell.totalWeight_eq_nat,
      ``SeedCore.L5_SO4Shell.Lz_eigenspace_finrank]⟩,
  ⟨"Powłoka · Wektory najwyższej wagi", [.UnconditionalCore],
    "Drabinki orbitalne i wymiar przestrzeni wagi dają unormowany najwyższy wektor dla każdego ℓ < n. Faza pozostaje dowolna.",
    [], [], [
      ``SeedCore.L5_SO4Shell.orbitalDown_adjoint,
      ``SeedCore.L5_SO4Shell.lie_Lz_up,
      ``SeedCore.L5_SO4Shell.lie_Lz_down,
      ``SeedCore.L5_SO4Shell.lie_up_down,
      ``SeedCore.L5_SO4Shell.orbitalUp_maps,
      ``SeedCore.L5_SO4Shell.exists_highest,
      ``SeedCore.L5_SO4Shell.Lx_ladders,
      ``SeedCore.L5_SO4Shell.Ly_ladders,
      ``SeedCore.L5_SO4Shell.square_L_ladders,
      ``SeedCore.L5_SO4Shell.exists_unit_highest,
      ``SeedCore.L5_SO4Shell.highest_spec,
      ``SeedCore.L5_SO4Shell.highest_unit]⟩,
  ⟨"Powłoka · Łańcuch orbitalny", [.UnconditionalCore],
    "Po kolejnych obniżeniach wektor ma etykiety ℓ i m = ℓ−s. Łańcuch kończy się po 2ℓ+1 stanach.",
    [], [], [
      ``SeedCore.L5_SO4Shell.chain_Lz,
      ``SeedCore.L5_SO4Shell.chain_up,
      ``SeedCore.L5_SO4Shell.chain_ne_zero,
      ``SeedCore.L5_SO4Shell.chain_end,
      ``SeedCore.L5_SO4Shell.chain_square_L,
      ``SeedCore.L5_SO4Shell.chainScale_succ,
      ``SeedCore.L5_SO4Shell.chainScale_ne_zero,
      ``SeedCore.L5_SO4Shell.angularState_ne_zero,
      ``SeedCore.L5_SO4Shell.angularState_Lz,
      ``SeedCore.L5_SO4Shell.angularState_square_L]⟩,
  ⟨"Powłoka · Wspólne widmo L² i Lz", [.UnconditionalCore],
    "Wartości L² to ℓ(ℓ+1) z krotnościami 2ℓ+1 dla ℓ = 0,…,k. Każda para etykiet (ℓ,m) występuje raz.",
    [], [], [
      ``SeedCore.L5_SO4Shell.angularValue_injective,
      ``SeedCore.L5_SO4Shell.jointLabel_injective,
      ``SeedCore.L5_SO4Shell.angularState_independent,
      ``SeedCore.L5_SO4Shell.angularBasis_apply,
      ``SeedCore.L5_SO4Shell.joint_spectrum,
      ``SeedCore.L5_SO4Shell.matrix_in_eigenbasis,
      ``SeedCore.L5_SO4Shell.square_L_diagonal,
      ``SeedCore.L5_SO4Shell.square_L_spectrum,
      ``SeedCore.L5_SO4Shell.eigenspace_finrank_of_basis,
      ``SeedCore.L5_SO4Shell.square_L_eigenspace_finrank]⟩,
  ⟨"Powłoka · Bloki Clebscha–Gordana", [.UnconditionalCore],
    "Po ograniczeniu do przekątnej każdy spin całkowity od 0 do k występuje raz. Używamy równości macierzy w skonstruowanej bazie.",
    [], [], [
      ``SeedCore.L5_SO4Shell.angularBasis_up_zero,
      ``SeedCore.L5_SO4Shell.angularBasis_up_succ,
      ``SeedCore.L5_SO4Shell.angularBasis_down_last,
      ``SeedCore.L5_SO4Shell.angularBasis_down_castSucc,
      ``SeedCore.L5_SO4Shell.orbital_mk_injective,
      ``SeedCore.L5_SO4Shell.orbitalUp_blocks,
      ``SeedCore.L5_SO4Shell.orbitalDown_blocks,
      ``SeedCore.L5_SO4Shell.Lz_blocks,
      ``SeedCore.L5_SO4Shell.clebsch_gordan,
      ``SeedCore.L5_SO4Shell.diagonalLie_blocks]⟩,
  ⟨"Powłoka · Charakter i dopełniający Casimir", [.UnconditionalCore],
    "Eksponenty generatorów respektują zmianę bazy. Na podpowłoce ℓ operator A² ma wartość n²−1−ℓ(ℓ+1).",
    [], [], [
      ``SeedCore.L5_SO4Shell.angularChange_exp,
      ``SeedCore.L5_SO4Shell.diagonal_character_su2,
      ``SeedCore.L5_SO4Shell.angularBasis_square_A]⟩,
  ⟨"Powłoka · Unitarna zmiana bazy", [.UnconditionalCore],
    "Kolumny CG są ortonormalne. Sprzężenie CGᴴ Lᵢ CG daje rozkład na bloki, a wielomian charakterystyczny L² zachowuje krotności.",
    [], [], [
      ``SeedCore.L5_SO4Shell.square_L_hermitian,
      ``SeedCore.L5_SO4Shell.same_value_of_overlap,
      ``SeedCore.L5_SO4Shell.angularBasis_orthogonal,
      ``SeedCore.L5_SO4Shell.angularBasis_unit,
      ``SeedCore.L5_SO4Shell.CG_unitary,
      ``SeedCore.L5_SO4Shell.CG_coordinates,
      ``SeedCore.L5_SO4Shell.angularChange_eq,
      ``SeedCore.L5_SO4Shell.CG_decomposition,
      ``SeedCore.L5_SO4Shell.square_L_charpoly]⟩,
  ⟨"Powłoka · Podwójny komutator", [.UnconditionalCore],
    "Cykliczne uporządkowanie trzech osi ustala znaki komutatorów i tożsamość dla podwójnego działania L² na A.",
    [], [], [
      ``SeedCore.L5_SO4Shell.Cycle.rotate,
      ``SeedCore.L5_SO4Shell.cycle_exists,
      ``SeedCore.L5_SO4Shell.Cycle.sum,
      ``SeedCore.L5_SO4Shell.Cycle.LL,
      ``SeedCore.L5_SO4Shell.Cycle.LA,
      ``SeedCore.L5_SO4Shell.lie_L_A_same,
      ``SeedCore.L5_SO4Shell.comm_product,
      ``SeedCore.L5_SO4Shell.comm_square,
      ``SeedCore.L5_SO4Shell.lie_square_L_L,
      ``SeedCore.L5_SO4Shell.Cycle.lie_square_A,
      ``SeedCore.L5_SO4Shell.Cycle.cross_cross_A,
      ``SeedCore.L5_SO4Shell.Cycle.lie_square_cross_A,
      ``SeedCore.L5_SO4Shell.double_commutator_A]⟩,
  ⟨"Powłoka · Reguła orbitalna A", [.UnconditionalCore],
    "Niezerowy element macierzowy składowej przeskalowanego A wymaga |Δℓ| = 1. Nie wnioskujemy o prawdopodobieństwach przejść radiacyjnych.",
    [], [], [
      ``SeedCore.L5_SO4Shell.A_entry_factor,
      ``SeedCore.L5_SO4Shell.J_ground,
      ``SeedCore.L5_SO4Shell.L_singlet,
      ``SeedCore.L5_SO4Shell.A_no_singlet_diagonal,
      ``SeedCore.L5_SO4Shell.A_selection]⟩,
  ⟨"Powłoka · Reguła magnetyczna A", [.UnconditionalCore],
    "Niezerowy element składowej osiowej wymaga Δm = 0, a poprzecznej Δm = ±1. Są to konieczne warunki algebraiczne.",
    [], [], [
      ``SeedCore.L5_SO4Shell.angular_Lz_diagonal,
      ``SeedCore.L5_SO4Shell.double_commutator_Lz_A,
      ``SeedCore.L5_SO4Shell.A_magnetic_selection]⟩,
  ⟨"Powłoka · Sąsiedztwo podpowłok", [.UnconditionalCore],
    "Istnienie jakiegoś niezerowego elementu A między dwiema podpowłokami jest równoważne ich sąsiedztwu. Nie oznacza niezerowości wszystkich takich elementów.",
    [], [], [
      ``SeedCore.L5_SO4Shell.A_crosses_cut,
      ``SeedCore.L5_SO4Shell.A_subshell_iff]⟩,
  ⟨"Coulomb · R a generator A", [.ExternalParameter],
    "Gdy e > 0 i E < 0, surowy wektor R = √(−E/e) A ma skalę zależną od energii. Używamy uporządkowanych iloczynów operatorów.",
    [], [], [
      ``SeedCore.L5_CoulombCasimir.scale_squared,
      ``SeedCore.L5_CoulombCasimir.normalized_again,
      ``SeedCore.L5_CoulombCasimir.raw_square,
      ``SeedCore.L5_CoulombCasimir.raw_orthogonal,
      ``SeedCore.L5_CoulombCasimir.raw_bracket,
      ``SeedCore.L5_CoulombCasimir.raw_vector]⟩,
  ⟨"Coulomb · Tożsamość i energia", [.ConditionalSelection, .ExternalParameter],
    "Warunkiem modelowym jest R² = I + (E/e)(L²+I). Przy zadanym Casimirze i e > 0 dostajemy E = −e/(k+1)², a w jednostkach atomowych e = 1/2.",
    [], [], [
      ``SeedCore.L5_CoulombCasimir.coulomb_balance,
      ``SeedCore.L5_CoulombCasimir.casimir_scalar,
      ``SeedCore.L5_CoulombCasimir.scalar_level_iff,
      ``SeedCore.L5_CoulombCasimir.pauli_of_casimir,
      ``SeedCore.L5_CoulombCasimir.atomic_units]⟩,
  ⟨"Coulomb · Reprezentacja na tensorze", [.UnconditionalCore],
    "Izomorfizm algebr Liego i reprezentacja tensorowa mają zgodne osie. Działanie jest nieprzywiedlne, a dla k > 0 również wierne.",
    [], [], [
      ``SeedCore.L5_CoulombCasimir.axis_match,
      ``SeedCore.L5_CoulombCasimir.rep_apply,
      ``SeedCore.L5_CoulombCasimir.rep_axes,
      ``SeedCore.L5_CoulombCasimir.faithful,
      ``SeedCore.L5_CoulombCasimir.irreducible,
      ``SeedCore.L5_CoulombCasimir.rep_tensor]⟩,
  ⟨"Coulomb · Kryterium Pauliego na powłoce", [.ConditionalSelection, .ExternalParameter],
    "Przy e > 0 tożsamość Coulomba dla R i E < 0 wybiera dokładnie E = −e/(k+1)². Nie wyprowadzamy tego założenia z dynamiki SEED.",
    [], [], [
      ``SeedCore.L5_CoulombCasimir.shell_pauli,
      ``SeedCore.L5_CoulombCasimir.shell_energy_unique]⟩,
  ⟨"Coulomb · Krotności orbitalne", [.ExternalParameter],
    "W jednej kopii powłoki n² jest sumą krotności L², przy e > 0. Pomijamy dodatkowy spin elektronu.",
    [], [], [
      ``SeedCore.L5_CoulombCasimir.orbital_multiplicities]⟩,
  ⟨"Coulomb · Sprzeczność błędnej skali", [.ConditionalSelection, .ExternalParameter],
    "Dla k > 0 podstawienie samego A w miejsce R jest sprzeczne dla dowolnych e i E. Kontrprzykład korzysta z dwóch różnych podpowłok.",
    [], [], [
      ``SeedCore.L5_CoulombCasimir.wrong_scale_constraint,
      ``SeedCore.L5_CoulombCasimir.wrong_scale_impossible]⟩,
  ⟨"Coulomb · Symetria operatora blokowego", [.ExternalParameter],
    "Działanie so(4) zachowuje każdą powłokę i komutuje z operatorem Pauliego na wektorach o skończonym nośniku.",
    [], [], [
      ``SeedCore.L5_CoulombCasimir.block_apply,
      ``SeedCore.L5_CoulombCasimir.block_commutes,
      ``SeedCore.L5_CoulombCasimir.symmetry]⟩,
  ⟨"Pauli · Operatory blokowe", [.UnconditionalCore],
    "Wektory w BoundSpace mają skończony nośnik. To pozwala łączyć powłoki bez warunków zbieżności sum nieskończonych.",
    [], [], [
      ``SeedCore.L5_HydrogenOperator.block_add,
      ``SeedCore.L5_HydrogenOperator.block_mul,
      ``SeedCore.L5_HydrogenOperator.block_one,
      ``SeedCore.L5_HydrogenOperator.whole_dot,
      ``SeedCore.L5_HydrogenOperator.whole_orthogonal]⟩,
  ⟨"Pauli · Odwracalność operatora głównego", [.UnconditionalCore],
    "L²+A²+I działa jak (k+1)² na każdej powłoce. Odwrotność działa blokowo na sumie algebraicznej.",
    [], [], [
      ``SeedCore.L5_HydrogenOperator.principal_diagonal,
      ``SeedCore.L5_HydrogenOperator.principal_inverse]⟩,
  ⟨"Pauli · Jednoznaczność hamiltonianu", [.ConditionalSelection, .ExternalParameter],
    "Równanie H·principal = −eI w algebrze endomorfizmów wymusza H = pauliH e. Pełny wynik o krotnościach wymaga e > 0. Bez dopełnienia Hilberta i bez wyprowadzenia dynamiki atomu.",
    [], [], [
      ``SeedCore.L5_HydrogenOperator.hamiltonian_relation,
      ``SeedCore.L5_HydrogenOperator.hamiltonian_iff,
      ``SeedCore.L5_HydrogenOperator.operator_solution]⟩,
  ⟨"Pauli · Surowy wektor na sumie powłok", [.ExternalParameter],
    "R jest skalowany oddzielnie na każdej powłoce. Relację Coulomba dla e > 0 wyrażamy przez operator pauliH e, również dla e = 1/2.",
    [], [], [
      ``SeedCore.L5_HydrogenOperator.block_unit_scale,
      ``SeedCore.L5_HydrogenOperator.runge_orthogonal,
      ``SeedCore.L5_HydrogenOperator.runge_coulomb,
      ``SeedCore.L5_HydrogenOperator.atomic_operator]⟩,
  ⟨"Pauli · Klasyfikacja energii blokowych", [.ConditionalSelection, .ExternalParameter],
    "Dla dodatniej skali e i ujemnych energii wszystkich powłok tożsamość Coulomba jest równoważna całej rodzinie E(k) = −e/(k+1)².",
    [], [], [
      ``SeedCore.L5_HydrogenOperator.diagonal_family_iff]⟩,
  ⟨"Pauli · Punkt skupienia zero", [.ConditionalSelection, .ExternalParameter],
    "Przy e > 0 i H·principal = −eI zero jest jedynym punktem dodanym przez domknięcie widma w ℂ. Nie należy do widma algebraicznego. Nie konstruujemy dopełnienia Hilberta.",
    [], [], [
      ``SeedCore.L5_HydrogenOperator.spectrum_closure]⟩,
  ⟨"Fock · Indeksy i degeneracja orbitalna", [.UnconditionalCore],
    "Dla n = k+1 iloczyn dwóch przestrzeni wymiaru n ma wymiar n² = ∑(2ℓ+1) dla ℓ < n. Indeksy te są dokładnie dopuszczalne w Madelung.Valid true.",
    [], [], [
      ``SeedCore.L5_HydrogenLevels.level_dimension,
      ``SeedCore.L5_HydrogenLevels.tensor_dimension,
      ``SeedCore.L5_HydrogenLevels.orbital_sum,
      ``SeedCore.L5_HydrogenLevels.valid_physical,
      ``SeedCore.L5_HydrogenLevels.admissible_count]⟩,
  ⟨"Fock · Rozdzielenie poziomów", [.ExternalParameter],
    "Dla e > 0 poziomy −e/(k+1)² są ujemne i parami różne. W tym module poziomy definiujemy, a równoważność z tożsamością Coulomba ma osobny dowód.",
    [], [], [
      ``SeedCore.L5_HydrogenLevels.energy_neg,
      ``SeedCore.L5_HydrogenLevels.energy_injective]⟩,
  ⟨"Fock · Widmo diagonalne na sumie algebraicznej", [.UnconditionalCore],
    "Widmo diagonalnego endomorfizmu jest obrazem ciągu skalarów. Przy injektywności każdy wektor własny jest skupiony na jednej powłoce. Bez dopełnienia Hilberta.",
    [], [], [
      ``SeedCore.L5_HydrogenLevels.diagonal_apply,
      ``SeedCore.L5_HydrogenLevels.diagonal_lof,
      ``SeedCore.L5_HydrogenLevels.diagonal_eigen,
      ``SeedCore.L5_HydrogenLevels.algebraic_spectrum,
      ``SeedCore.L5_HydrogenLevels.diagonal_eigen_iff,
      ``SeedCore.L5_HydrogenLevels.support_one]⟩,
  ⟨"Fock · Pełne widmo algebraiczne", [.ExternalParameter],
    "Dla e > 0 krotność poziomu n wynosi n² w modelu jednoelektronowym bez dodatkowego spinu. Nośnik jest skończony, bez dopełnienia Hilberta.",
    [], [], [
      ``SeedCore.L5_HydrogenLevels.pauli_spectrum,
      ``SeedCore.L5_HydrogenLevels.multiplicity,
      ``SeedCore.L5_HydrogenLevels.bound_levels]⟩,
  ⟨"Fock · Dodatnia skala pędu", [.ExternalParameter],
    "Przy m,e > 0 skala p₀ = √(2me)/(k+1) daje wzajemnie odwrotne mapy ℝ³ i S³ bez bieguna południowego. Samo rzutowanie nie ustanawia dynamiki atomu.",
    [], [], [
      ``SeedCore.L5_HydrogenLevels.momentum_eq,
      ``SeedCore.L5_HydrogenLevels.momentum_pos,
      ``SeedCore.L5_HydrogenLevels.fock_level]⟩,
  ⟨"Fock i Madelung · Progi zgodności", [.ConditionalSelection, .ExternalParameter],
    "Dla zadanej wagi ostre okna to (0,4/5) i (0,6/7). Zgodność indeksów modelu Pauliego–Focka nie wyprowadza ekranowania wieloelektronowego z SEED. 31.b pozostaje otwarte.",
    [], [], [
      ``SeedCore.L5_HydrogenLevels.shell_and_madelung]⟩,
  ⟨"Rejestr Fali 33A · 86 modułów rdzenia", [.UnconditionalCore],
    "Liczność dotyczy bezpośrednich importów SeedCoreV2. Dwanaście dodatkowych modułów L5 pozostaje poza zależnościami L7_UnifiedArchitecture z Fali 32.",
    [], [], [
      ``SeedCoreV2Registry.Wave33A.module_count]⟩] ++ [
  ⟨"Taylor · Różnice na odcinku symetrycznym", [.UnconditionalCore],
    "Oszacowania w rzeczywistej przestrzeni unormowanej korzystają z pochodnych na odcinku. Części parzysta i nieparzysta mają odrębne granice.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.norm_le_majorant,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_reflect,
      ``SeedCore.L6_LocalConsistency.Local.even_taylor_bound,
      ``SeedCore.L6_LocalConsistency.Local.odd_taylor_bound,
      ``SeedCore.L6_LocalConsistency.Local.centered_error,
      ``SeedCore.L6_LocalConsistency.Local.wilsonAxis_bound,
      ``SeedCore.L6_LocalConsistency.Local.centered_error_C2]⟩,
  ⟨"Torus · Przesunięcia osi i okresowość", [.UnconditionalCore],
    "Na torusie jednostkowym próbki po obu stronach brzegu identyfikujemy przez okresowość. Liczba węzłów na osi wynosi N+1.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.shift_zero,
      ``SeedCore.L6_LocalConsistency.Local.shift_add,
      ``SeedCore.L6_LocalConsistency.Local.shift_comm,
      ``SeedCore.L6_LocalConsistency.Local.mid_eq_shift,
      ``SeedCore.L6_LocalConsistency.Local.mesh_le_one,
      ``SeedCore.L6_LocalConsistency.Local.TorusPeriodic.shifted,
      ``SeedCore.L6_LocalConsistency.Local.TorusPeriodic.fract_axis,
      ``SeedCore.L6_LocalConsistency.Local.TorusPeriodic.fract,
      ``SeedCore.L6_LocalConsistency.Local.TorusPeriodic.after_eq,
      ``SeedCore.L6_LocalConsistency.Local.TorusPeriodic.before_eq]⟩,
  ⟨"Torus · Regularność przekrojów", [.UnconditionalCore],
    "Ciągłe pochodne na zwartej komórce dają wspólne ograniczenia kierunkowe. Wskaźnik zaniku dotyczy zagęszczania siatki.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.contDiff_shift,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_line,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_slice_deriv,
      ``SeedCore.L6_LocalConsistency.Local.continuous_slice_iteratedDeriv,
      ``SeedCore.L6_LocalConsistency.Local.exists_family_bound,
      ``SeedCore.L6_LocalConsistency.Local.norm_sum_three_le,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_slice,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_shift,
      ``SeedCore.L6_LocalConsistency.Local.partialD_eq_fderiv,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_line,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_partialD,
      ``SeedCore.L6_LocalConsistency.Local.periodic_partialD,
      ``SeedCore.L6_LocalConsistency.Local.meshRate_of_bound]⟩,
  ⟨"Transport · Faza i pochodna kowariantna", [.ExternalParameter],
    "Współczynnik q jest rzeczywisty. Stały potencjał wzdłuż pojedynczej próbki daje człon fazowy. Dla q=0 transport znika.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.transported_free,
      ``SeedCore.L6_LocalConsistency.Local.transported_origin,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_transported,
      ``SeedCore.L6_LocalConsistency.Local.periodic_transported,
      ``SeedCore.L6_LocalConsistency.Local.exists_weyl_bound,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_phase_curve,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_transport_at,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_transported,
      ``SeedCore.L6_LocalConsistency.Local.forward_transport,
      ``SeedCore.L6_LocalConsistency.Local.backward_transport]⟩,
  ⟨"Dirac · Różnica kowariantna i laplasjan Wilsona", [.ExternalParameter],
    "Porównujemy wartości transportowane z obu stron. Wspólne ograniczenia pochodnych obowiązują dla zadanej klasy danych.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.covDiff_scaled,
      ``SeedCore.L6_LocalConsistency.Local.wilsonLap_scaled,
      ``SeedCore.L6_LocalConsistency.Local.covDiff_error,
      ``SeedCore.L6_LocalConsistency.Local.wilsonLap_bound,
      ``SeedCore.L6_LocalConsistency.Local.exists_spin_bound]⟩,
  ⟨"Dirac · Dwa bloki chiralne", [.ExternalParameter],
    "Normy macierzy Pauliego i suma po trzech osiach kontrolują błąd części kinetycznej i członu Wilsona. Masa na kracie to h m.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.norm_pauli,
      ``SeedCore.L6_LocalConsistency.Local.pauli_real_smul,
      ``SeedCore.L6_LocalConsistency.Local.weylKin_sum_le,
      ``SeedCore.L6_LocalConsistency.Local.weylKin_axis_sum,
      ``SeedCore.L6_LocalConsistency.Local.weylKin_error,
      ``SeedCore.L6_LocalConsistency.Local.massWilsonOp_lap_bound,
      ``SeedCore.L6_LocalConsistency.Local.massWilsonOp_error,
      ``SeedCore.L6_LocalConsistency.Local.chiral_error,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_error]⟩,
  ⟨"Dirac · Normalizacja próbek", [.ExternalParameter],
    "Waga h√h zachowuje skalę trójwymiarowej gęstości. Rekonstrukcja usuwa wagę i czynnik czasu siatkowego.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_free_links,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_free_error,
      ``SeedCore.L6_LocalConsistency.Local.spinScale_ne_zero,
      ``SeedCore.L6_LocalConsistency.Local.weightedSpin_initial,
      ``SeedCore.L6_LocalConsistency.Local.covDiff_const_smul,
      ``SeedCore.L6_LocalConsistency.Local.weylKin_const_smul,
      ``SeedCore.L6_LocalConsistency.Local.massWilsonOp_const_smul,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_const_smul,
      ``SeedCore.L6_LocalConsistency.Local.recovered_dirac]⟩,
  ⟨"Dirac · Zgodność z operatorem ciągłym", [.ExternalParameter],
    "Pochodna kierunkowa i definicja operatora w bramce mają tę samą konwencję znaków. Granica dotyczy lokalnej reszty.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.partialD_eq_of_hasDerivAt,
      ``SeedCore.L6_LocalConsistency.Local.spinPartial_eq,
      ``SeedCore.L6_LocalConsistency.Local.weylC_pos_one,
      ``SeedCore.L6_LocalConsistency.Local.weylC_neg_one,
      ``SeedCore.L6_LocalConsistency.Local.diracC_eq_contDiracH,
      ``SeedCore.L6_LocalConsistency.Local.diracDefect_bound,
      ``SeedCore.L6_LocalConsistency.Local.diracDefect_free_eq]⟩,
  ⟨"Dirac · Jednostajny błąd na torusie", [.ExternalParameter],
    "Stałe zależą od danych i ich regularności. Słabsza regularność C² daje odrębny wynik pierwszego rzędu.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_uniform,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_free_uniform,
      ``SeedCore.L6_LocalConsistency.Local.dirac_rates_of_bound,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_rates,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_free_rates,
      ``SeedCore.L6_LocalConsistency.Local.covDiff_error_C2,
      ``SeedCore.L6_LocalConsistency.Local.chiral_error_C2,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_C2_uniform,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_free_C2_rate]⟩,
  ⟨"Maxwell · Środki łączy i ścian", [.UnconditionalCore],
    "Symetryczne punkty pomiaru dla różnic przednich i tylnych pozwalają zachować drugi rząd.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.exists_link_bound,
      ``SeedCore.L6_LocalConsistency.Local.face_comm,
      ``SeedCore.L6_LocalConsistency.Local.staggerD_error,
      ``SeedCore.L6_LocalConsistency.Local.diff_links_eq,
      ``SeedCore.L6_LocalConsistency.Local.forward_links_eq,
      ``SeedCore.L6_LocalConsistency.Local.flux_links_eq,
      ``SeedCore.L6_LocalConsistency.Local.staggerD_error_mesh,
      ``SeedCore.L6_LocalConsistency.Local.divergence_error]⟩,
  ⟨"Maxwell · Dywergencja i strumień", [.UnconditionalCore],
    "Przy wspólnym ograniczeniu trzecich pochodnych K₃ błędy są co najwyżej K₃h²/8 i K₃h²/12 w odpowiednich punktach.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.flux_error,
      ``SeedCore.L6_LocalConsistency.Local.divergence_scaled,
      ``SeedCore.L6_LocalConsistency.Local.flux_scaled,
      ``SeedCore.L6_LocalConsistency.Local.divDefect_bound,
      ``SeedCore.L6_LocalConsistency.Local.fluxDefect_bound,
      ``SeedCore.L6_LocalConsistency.Local.maxwell_uniform,
      ``SeedCore.L6_LocalConsistency.Local.maxwell_rates]⟩,
  ⟨"Maxwell · Złożenie różnic", [.UnconditionalCore],
    "Czwarte pochodne ograniczają błąd mieszany. W sumie po osiach znika składnik diagonalny rotacji.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.partialD_twice,
      ``SeedCore.L6_LocalConsistency.Local.partialD_comm,
      ``SeedCore.L6_LocalConsistency.Local.exists_fourth_bound,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_staggerD,
      ``SeedCore.L6_LocalConsistency.Local.staggerD_le_deriv,
      ``SeedCore.L6_LocalConsistency.Local.staggerD_twice_error,
      ``SeedCore.L6_LocalConsistency.Local.periodic_curlH,
      ``SeedCore.L6_LocalConsistency.Local.diff_flux_eq,
      ``SeedCore.L6_LocalConsistency.Local.partialD_curlC,
      ``SeedCore.L6_LocalConsistency.Local.staggerD_curlH_error,
      ``SeedCore.L6_LocalConsistency.Local.norm_sum_off_axis_le]⟩,
  ⟨"Maxwell · Część magnetyczna", [.UnconditionalCore],
    "Dla okresowego pola o wymaganych czterech pochodnych otrzymujemy błąd do K₄h²/3. To ocena przestrzenna.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.magnetic_error,
      ``SeedCore.L6_LocalConsistency.Local.magnetic_scaled,
      ``SeedCore.L6_LocalConsistency.Local.magneticDefect_bound,
      ``SeedCore.L6_LocalConsistency.Local.magnetic_uniform,
      ``SeedCore.L6_LocalConsistency.Local.magnetic_rate]⟩,
  ⟨"Holonomia · Całka na łączu", [.ExternalParameter],
    "Odwrócenie orientacji zmienia znak. Dla gładkiej zmiany cechowania całka po łączu daje dokładną transformację faz.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.periodic_edgeInt,
      ``SeedCore.L6_LocalConsistency.Local.edgeInt_reverse,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_edgeInt,
      ``SeedCore.L6_LocalConsistency.Local.edgeInt_addGauge,
      ``SeedCore.L6_LocalConsistency.Local.integralLinks_gauge,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_integral_gauge]⟩,
  ⟨"Holonomia · Kolejne pochodne transportu", [.ExternalParameter],
    "Kontrola krzywej równoległej wykorzystuje regularność pola i potencjału. Ograniczenia wyznaczamy na zwartej komórce.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.parallel_origin,
      ``SeedCore.L6_LocalConsistency.Local.norm_parallelCurve,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_parallel,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_edgeInt,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_parallel,
      ``SeedCore.L6_LocalConsistency.Local.exists_field_bound,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_covD,
      ``SeedCore.L6_LocalConsistency.Local.periodic_covPower,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_covPower,
      ``SeedCore.L6_LocalConsistency.Local.iteratedDeriv_parallel,
      ``SeedCore.L6_LocalConsistency.Local.parallel_derivative_bound,
      ``SeedCore.L6_LocalConsistency.Local.exists_cov_bound,
      ``SeedCore.L6_LocalConsistency.Local.exists_cov_spin_bound]⟩,
  ⟨"Holonomia · Pełny operator na próbkach", [.ExternalParameter],
    "Spinor C³ i potencjał C² wystarczają do oceny pierwszego rzędu z członem Wilsona i drugiego przy r=0.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.integral_forward,
      ``SeedCore.L6_LocalConsistency.Local.integral_backward,
      ``SeedCore.L6_LocalConsistency.Local.covDiff_integral_error,
      ``SeedCore.L6_LocalConsistency.Local.wilsonLap_integral_bound,
      ``SeedCore.L6_LocalConsistency.Local.chiral_integral_error,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_integral_error,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_integral_uniform,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_integral_rates]⟩,
  ⟨"Wilson · Współczynnik wiodący", [.ExternalParameter],
    "Wiodącą poprawkę wyznacza laplasjan kowariantny. W szczególnych danych współczynnik może znikać.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.wilsonAxis_leading,
      ``SeedCore.L6_LocalConsistency.Local.wilsonLap_leading,
      ``SeedCore.L6_LocalConsistency.Local.massWilsonOp_leading,
      ``SeedCore.L6_LocalConsistency.Local.chiral_leading,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_leading,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_free_leading]⟩,
  ⟨"Wilson · Ostrość rzędu", [.ExternalParameter],
    "Maksima próbek gęstej siatki mają granicę wyznaczoną normą ciągłą. O drugim rzędzie rozstrzyga zanik składnika wiodącego.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.lowerSite_sandwich,
      ``SeedCore.L6_LocalConsistency.Local.lowerSite_tendsto,
      ``SeedCore.L6_LocalConsistency.Local.spinSup_attained,
      ``SeedCore.L6_LocalConsistency.Local.spinSamples_norm_tendsto,
      ``SeedCore.L6_LocalConsistency.Local.scaled_defect_limit,
      ``SeedCore.L6_LocalConsistency.Local.defect_order_two_iff,
      ``SeedCore.L6_LocalConsistency.Local.periodic_wilsonLead,
      ``SeedCore.L6_LocalConsistency.Local.continuous_wilsonLead,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_integral_asymptotic,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_free_asymptotic]⟩,
  ⟨"Kwadratura · Stabilność łączy", [.ExternalParameter],
    "Błąd reguły środka przenosimy przez fazę i Hamiltonian. Zależność od rzeczywistego q jest jawna.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.midpoint_integral,
      ``SeedCore.L6_LocalConsistency.Local.midpoint_quadrature,
      ``SeedCore.L6_LocalConsistency.Local.phase_lipschitz,
      ``SeedCore.L6_LocalConsistency.Local.gridLink_lipschitz,
      ``SeedCore.L6_LocalConsistency.Local.link_transport_lipschitz,
      ``SeedCore.L6_LocalConsistency.Local.covDiff_link_lipschitz,
      ``SeedCore.L6_LocalConsistency.Local.wilsonLap_link_lipschitz,
      ``SeedCore.L6_LocalConsistency.Local.chiral_link_lipschitz,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_link_lipschitz,
      ``SeedCore.L6_LocalConsistency.Local.dirac_quadrature]⟩,
  ⟨"Kwadratura · Porównanie dwóch transportów", [.ExternalParameter],
    "Dla gładkich pól kwadratura i dokładna całka dają ten sam składnik wiodący. Zgodność nie obejmuje dowolnych szorstkich próbek.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_midpoint_leading,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_midpoint_asymptotic,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_midpoint_uniform,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_midpoint_rates]⟩,
  ⟨"Prąd · Parzystość na wiązaniu", [.ExternalParameter],
    "Odwrócenie kierunku rozdziela część kinetyczną i poprawkę Wilsona. Stałe dotyczą zadanej rodziny okresowych pól.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.bondD_reverse,
      ``SeedCore.L6_LocalConsistency.Local.bondW_reverse,
      ``SeedCore.L6_LocalConsistency.Local.bondPhase_reverse,
      ``SeedCore.L6_LocalConsistency.Local.currentD_even,
      ``SeedCore.L6_LocalConsistency.Local.currentW_odd,
      ``SeedCore.L6_LocalConsistency.Local.currentD_zero,
      ``SeedCore.L6_LocalConsistency.Local.currentW_zero,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_pairInner,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_pauli,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_currents,
      ``SeedCore.L6_LocalConsistency.Local.periodic_currents,
      ``SeedCore.L6_LocalConsistency.Local.exists_current_bounds]⟩,
  ⟨"Prąd · Skala i błąd w środku łącza", [.ExternalParameter],
    "Po normalizacji h³ część parzysta ma błąd kwadratowy. Część Wilsona wnosi wyraz proporcjonalny do |r| h.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.mid_left,
      ``SeedCore.L6_LocalConsistency.Local.mid_right,
      ``SeedCore.L6_LocalConsistency.Local.spinScale_sq,
      ``SeedCore.L6_LocalConsistency.Local.bondD_scale,
      ``SeedCore.L6_LocalConsistency.Local.bondW_scale,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonCurrent_bonds,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonCurrent_scaled,
      ``SeedCore.L6_LocalConsistency.Local.even_increment,
      ``SeedCore.L6_LocalConsistency.Local.first_increment,
      ``SeedCore.L6_LocalConsistency.Local.currentDefect_point,
      ``SeedCore.L6_LocalConsistency.Local.current_uniform,
      ``SeedCore.L6_LocalConsistency.Local.current_rates]⟩,
  ⟨"Źródła · Gauss i Ampère", [.ExternalParameter],
    "Skala gęstości odpowiada objętości komórki. Więz ciągły lub jawne pochodne wchodzą do hipotez. Wynik kontroluje lokalną resztę.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.norm_spinScale_sq,
      ``SeedCore.L6_LocalConsistency.Local.density_scaled,
      ``SeedCore.L6_LocalConsistency.Local.gaussDefect_eq,
      ``SeedCore.L6_LocalConsistency.Local.gaussDW_residual,
      ``SeedCore.L6_LocalConsistency.Local.divC_of_gauss,
      ``SeedCore.L6_LocalConsistency.Local.gauss_rate,
      ``SeedCore.L6_LocalConsistency.Local.ampereDefect_eq,
      ``SeedCore.L6_LocalConsistency.Local.ampere_uniform,
      ``SeedCore.L6_LocalConsistency.Local.ampere_rates]⟩,
  ⟨"Czas · Równania reszt na kracie", [.ExternalParameter],
    "Czas kraty to t/h. Równanie Faradaya zachowuje się dokładnie na próbkach, pozostałe równania wymagają oszacowań przestrzennych.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_grid_time,
      ``SeedCore.L6_LocalConsistency.Local.spinPath_deriv,
      ``SeedCore.L6_LocalConsistency.Local.linkPath_deriv,
      ``SeedCore.L6_LocalConsistency.Local.spinResidual_eq,
      ``SeedCore.L6_LocalConsistency.Local.faradayResidual_zero,
      ``SeedCore.L6_LocalConsistency.Local.ampereResidual_eq,
      ``SeedCore.L6_LocalConsistency.Local.residual_rates,
      ``SeedCore.L6_LocalConsistency.Local.base_magneticC,
      ``SeedCore.L6_LocalConsistency.Local.base_localPDE,
      ``SeedCore.L6_LocalConsistency.Local.base_residual_rates]⟩,
  ⟨"Czas · Wspólne stałe na zwartym przedziale", [.ExternalParameter],
    "Wspólna regularność czasoprzestrzenna daje stałe niezależne od węzła i czasu w zadanym oknie. Nie ma tu stabilności sprzężonej ewolucji.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.contDiff_time_slice,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_time_shift,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_time_partial,
      ``SeedCore.L6_LocalConsistency.Local.exists_time_bound,
      ``SeedCore.L6_LocalConsistency.Local.JointForm.slice,
      ``SeedCore.L6_LocalConsistency.Local.time_link_bound,
      ``SeedCore.L6_LocalConsistency.Local.time_fourth_bound,
      ``SeedCore.L6_LocalConsistency.Local.time_weyl_bound,
      ``SeedCore.L6_LocalConsistency.Local.time_spin_bound,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_time_currents,
      ``SeedCore.L6_LocalConsistency.Local.time_current_bounds,
      ``SeedCore.L6_LocalConsistency.Local.time_maxwell_uniform,
      ``SeedCore.L6_LocalConsistency.Local.time_dirac_uniform,
      ``SeedCore.L6_LocalConsistency.Local.time_ampere_uniform]⟩,
  ⟨"Spójność lokalna · Spinor C³ i potencjał C²", [.ExternalParameter],
    "Na wszystkich węzłach dla zadanych gładkich pól błąd Diraca–Wilsona wynosi O(h), a przy r=0 wynosi O(h²). Dotyczy próbkowania, bez wniosku o trajektoriach dla q≠0.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.local_consistency_free,
      ``SeedCore.L6_LocalConsistency.Local.local_consistency_charged]⟩,
  ⟨"Spójność lokalna · Koszt poprawki Wilsona", [.ExternalParameter],
    "Dla q=0 część kinetyczna kosztuje do B₃h²/2, a poprawka do 3|r|B₂h/2. Stałe mierzą pochodne danych.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.spinBound_free_iff,
      ``SeedCore.L6_LocalConsistency.Local.covD_free,
      ``SeedCore.L6_LocalConsistency.Local.mass_without_wilson,
      ``SeedCore.L6_LocalConsistency.Local.kinetic_defect_eq,
      ``SeedCore.L6_LocalConsistency.Local.wilson_correction_bound,
      ``SeedCore.L6_LocalConsistency.Local.free_split_uniform]⟩,
  ⟨"Spójność lokalna · Wzdłuż trajektorii", [.ConditionalSelection, .ExternalParameter],
    "Dla zadanej gładkiej trajektorii w ograniczonym oknie reszta jest co najwyżej C₂h² + |r|C₁h. Istnienie i stabilność sprzężonej granicy pozostają otwarte.",
    [], [], [
      ``SeedCore.L6_LocalConsistency.Local.local_residual_uniform,
      ``SeedCore.L6_LocalConsistency.Local.local_residual_limit,
      ``SeedCore.L6_LocalConsistency.Local.base_local_residual_limit]⟩,
  ⟨"Symbol Diraca · Mod na siatce", [.ExternalParameter],
    "Częstotliwości kierunkowe po dyskretyzacji to sin(hωₐ)/h. Efektywna masa zawiera r razy sumę (1−cos(hωₐ))/h.",
    [], [], [
      ``SeedCore.L6_FourierSymbols.Fourier.angle_eq,
      ``SeedCore.L6_FourierSymbols.Fourier.d_ham_blocks,
      ``SeedCore.L6_FourierSymbols.Fourier.dGen_apply,
      ``SeedCore.L6_FourierSymbols.Fourier.d_symbol_scaled,
      ``SeedCore.L6_FourierSymbols.Fourier.d_neutral,
      ``SeedCore.L6_FourierSymbols.Fourier.d_grid]⟩,
  ⟨"Symbol Diraca · Norma błędu", [.ExternalParameter],
    "Kontrola dla pojedynczej częstotliwości ma składniki h²∑|ωₐ|³/6 i h|r|∑ωₐ²/2. Stałe zależą od modu.",
    [], [], [
      ``SeedCore.L6_FourierSymbols.Fourier.d_pauli_norm,
      ``SeedCore.L6_FourierSymbols.Fourier.d_weyl_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.d_gen_sub,
      ``SeedCore.L6_FourierSymbols.Fourier.d_op_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.d_mass_lower,
      ``SeedCore.L6_FourierSymbols.Fourier.d_mass_exact,
      ``SeedCore.L6_FourierSymbols.Fourier.dErr_nonneg,
      ``SeedCore.L6_FourierSymbols.Fourier.d_sid_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.d_mass_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.d_kinetic_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.d_wilson_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.d_bound_split,
      ``SeedCore.L6_FourierSymbols.Fourier.d_bound]⟩,
  ⟨"Symbol Diraca · Granica pierwszego rzędu", [.ExternalParameter],
    "Dla ustalonego modu granica normy błędu podzielonej przez h wynosi |r|∑ωₐ²/2. Częstotliwość zerowa lub r=0 usuwa ten składnik.",
    [], [], [
      ``SeedCore.L6_FourierSymbols.Fourier.d_mass_ratio,
      ``SeedCore.L6_FourierSymbols.Fourier.d_mass_limit,
      ``SeedCore.L6_FourierSymbols.Fourier.d_error_limit,
      ``SeedCore.L6_FourierSymbols.Fourier.d_wilsonErr_eq_zero]⟩,
  ⟨"Symbol Diraca · Hermitowskość i dyspersja", [.ExternalParameter],
    "Zależności macierzowe dotyczą swobodnego modu. Nie przyjmujemy nieprzemiennej dynamiki tła.",
    [], [], [
      ``SeedCore.L6_FourierSymbols.Fourier.d_weyl_hermitian,
      ``SeedCore.L6_FourierSymbols.Fourier.d_ham_hermitian,
      ``SeedCore.L6_FourierSymbols.Fourier.d_gen_skew,
      ``SeedCore.L6_FourierSymbols.Fourier.d_weyl_sq,
      ``SeedCore.L6_FourierSymbols.Fourier.d_ham_sq,
      ``SeedCore.L6_FourierSymbols.Fourier.d_gen_sq]⟩,
  ⟨"Symbol Maxwella · Fazowanie półkroku", [.UnconditionalCore],
    "Pola na łączach używają 2 sin(hωₐ/2)/h. Po fazowaniu operator rotacji i dywergencja mają dokładne symbole.",
    [], [], [
      ``SeedCore.L6_FourierSymbols.Fourier.mGen_apply,
      ``SeedCore.L6_FourierSymbols.Fourier.m_hsim,
      ``SeedCore.L6_FourierSymbols.Fourier.m_forward,
      ``SeedCore.L6_FourierSymbols.Fourier.m_divTest,
      ``SeedCore.L6_FourierSymbols.Fourier.m_block,
      ``SeedCore.L6_FourierSymbols.Fourier.m_grid,
      ``SeedCore.L6_FourierSymbols.Fourier.m_div]⟩,
  ⟨"Symbol Maxwella · Błąd kwadratowy", [.UnconditionalCore],
    "Dla ustalonego modu granica z góry to h²‖ω‖∞⁴/3. Obejmuje także mod zerowy.",
    [], [], [
      ``SeedCore.L6_FourierSymbols.Fourier.m_freq_le,
      ``SeedCore.L6_FourierSymbols.Fourier.m_sim_abs,
      ``SeedCore.L6_FourierSymbols.Fourier.m_sim_sub,
      ``SeedCore.L6_FourierSymbols.Fourier.m_coeff_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.mErr_nonneg,
      ``SeedCore.L6_FourierSymbols.Fourier.m_row_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.m_bound]⟩,
  ⟨"Symbol Maxwella · Dwie poprzeczności", [.UnconditionalCore],
    "Ciągła poprzeczność nie gwarantuje dyskretnego więzu. Wspólna polaryzacja istnieje dla ustalonej siatki i modu.",
    [], [], [
      ``SeedCore.L6_FourierSymbols.Fourier.m_curl_transverse,
      ``SeedCore.L6_FourierSymbols.Fourier.m_gauss_iff,
      ``SeedCore.L6_FourierSymbols.Fourier.m_gauss,
      ``SeedCore.L6_FourierSymbols.Fourier.m_common_transverse]⟩,
  ⟨"Symbol Maxwella · Próżnia optyczna", [.ExternalParameter],
    "Przeniesienie do optyki zakłada próżniowe współczynniki. Zmienny ośrodek wymaga osobnego argumentu.",
    [], [], [
      ``SeedCore.L6_FourierSymbols.Fourier.m_optical_grid,
      ``SeedCore.L6_FourierSymbols.Fourier.m_optical_div]⟩,
  ⟨"Propagator · Wykładnicza operatora", [.UnconditionalCore],
    "Interpolacja Duhamela kontroluje różnicę przepływów w przestrzeni zupełnej. Nie wymaga przemienności obu generatorów.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.exp_bound,
      ``SeedCore.L6_LinearContinuum.Fourier.exp_segment,
      ``SeedCore.L6_LinearContinuum.Fourier.exp_difference,
      ``SeedCore.L6_LinearContinuum.Fourier.flow_zero,
      ``SeedCore.L6_LinearContinuum.Fourier.flow_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.flow_continuous,
      ``SeedCore.L6_LinearContinuum.Fourier.flow_add,
      ``SeedCore.L6_LinearContinuum.Fourier.flow_size,
      ``SeedCore.L6_LinearContinuum.Fourier.flow_stability]⟩,
  ⟨"Fourier · Faza i przesunięcie próbki", [.UnconditionalCore],
    "Okresowość wymaga całkowitego wektora fali. Suma może zawierać powtórzenia i mody nierozróżnialne na danej siatce.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.hle,
      ``SeedCore.L6_LinearContinuum.Fourier.hlim,
      ``SeedCore.L6_LinearContinuum.Fourier.norm_rot_one,
      ``SeedCore.L6_LinearContinuum.Fourier.phase_norm,
      ``SeedCore.L6_LinearContinuum.Fourier.phase_shift,
      ``SeedCore.L6_LinearContinuum.Fourier.phase_period,
      ``SeedCore.L6_LinearContinuum.Fourier.phase_mid,
      ``SeedCore.L6_LinearContinuum.Fourier.phase_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.phase_continuous,
      ``SeedCore.L6_LinearContinuum.Fourier.sample_angle,
      ``SeedCore.L6_LinearContinuum.Fourier.sample_phase,
      ``SeedCore.L6_LinearContinuum.Fourier.wave_preceding,
      ``SeedCore.L6_LinearContinuum.Fourier.gridSpin_eval,
      ``SeedCore.L6_LinearContinuum.Fourier.gridLink_eval,
      ``SeedCore.L6_LinearContinuum.Fourier.adjacent_average,
      ``SeedCore.L6_LinearContinuum.Fourier.cos_quadratic,
      ``SeedCore.L6_LinearContinuum.Fourier.rot_linear]⟩,
  ⟨"Fourier · Rozwiązanie ciągłe", [.ExternalParameter],
    "Dla q=0 skończona suma spełnia równania ewolucji z parametrem masy. Prawo Gaussa wymaga sprawdzenia oddzielnego warunku startowego.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.deriv_left,
      ``SeedCore.L6_LinearContinuum.Fourier.deriv_right,
      ``SeedCore.L6_LinearContinuum.Fourier.deriv_real,
      ``SeedCore.L6_LinearContinuum.Fourier.freeH_seed,
      ``SeedCore.L6_LinearContinuum.Fourier.pauli_superpose,
      ``SeedCore.L6_LinearContinuum.Fourier.freeH_sum,
      ``SeedCore.L6_LinearContinuum.Fourier.atSpin_spatial,
      ``SeedCore.L6_LinearContinuum.Fourier.atLink_spatial,
      ``SeedCore.L6_LinearContinuum.Fourier.dFlux_spatial,
      ``SeedCore.L6_LinearContinuum.Fourier.atSpin_mode,
      ``SeedCore.L6_LinearContinuum.Fourier.atLink_mode,
      ``SeedCore.L6_LinearContinuum.Fourier.atSpin_time,
      ``SeedCore.L6_LinearContinuum.Fourier.atLink_time,
      ``SeedCore.L6_LinearContinuum.Fourier.finite_fourier_pde]⟩,
  ⟨"Fourier · Składowa podłużna", [.UnconditionalCore],
    "Swobodna ewolucja zachowuje dywergencję pola E, również wtedy, gdy jest ona różna od zera.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.longitudinal_curl,
      ``SeedCore.L6_LinearContinuum.Fourier.longitudinal_conserved,
      ``SeedCore.L6_LinearContinuum.Fourier.divLink_eq,
      ``SeedCore.L6_LinearContinuum.Fourier.div_continuum]⟩,
  ⟨"Fourier · Ewolucja i jednoznaczność na siatce", [.ExternalParameter],
    "Przy q=0 i ustalonych danych na kracie rozwiązanie jest jednoznaczne. Iniekcja częstotliwości modulo N+1 jest zbędna.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.magnetic_scale,
      ``SeedCore.L6_LinearContinuum.Fourier.magnetic_sum,
      ``SeedCore.L6_LinearContinuum.Fourier.dirac_sum,
      ``SeedCore.L6_LinearContinuum.Fourier.gridSpin_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.gridLink_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.onSpin_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.onA_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.onE_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.finite_fourier_grid,
      ``SeedCore.L6_LinearContinuum.Fourier.grid_unique,
      ``SeedCore.L6_LinearContinuum.Fourier.grid_div_constant]⟩,
  ⟨"Odczyt · Węzeł i środek łącza", [.UnconditionalCore],
    "Surowy odczyt pola na łączu porównany z węzłem traci jeden rząd. Średnia sąsiednich łączy kasuje pierwszy wyraz przesunięcia.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.readSpin,
      ``SeedCore.L6_LinearContinuum.Fourier.readLink,
      ``SeedCore.L6_LinearContinuum.Fourier.averageLink,
      ``SeedCore.L6_LinearContinuum.Fourier.read_grid,
      ``SeedCore.L6_LinearContinuum.Fourier.read_average,
      ``SeedCore.L6_LinearContinuum.Fourier.spin_nonexpanding,
      ``SeedCore.L6_LinearContinuum.Fourier.link_size,
      ``SeedCore.L6_LinearContinuum.Fourier.link_nonexpanding,
      ``SeedCore.L6_LinearContinuum.Fourier.link_mid_shift,
      ``SeedCore.L6_LinearContinuum.Fourier.link_avg_shift,
      ``SeedCore.L6_LinearContinuum.Fourier.link_estimates]⟩,
  ⟨"Amplitudy · Warunki początkowe i oszacowania", [.ExternalParameter],
    "Nośnik jest skończony. Stałe zależą od danych, masy, członu Wilsona i długości przedziału.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.Data.psiAmp_ode,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.fieldAmp_ode,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.fieldN_ode,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.estimateD,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.estimateD_zero,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.estimateM,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.estimateSize,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.psiAmp_zero,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.fieldAmp_zero,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.psiN_zero,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.fieldN_zero]⟩,
  ⟨"Ewolucja · Pełna para rozwiązań dla q=0", [.ExternalParameter],
    "Równania, start i zgodność odczytów obowiązują dla skończonych wielomianów trygonometrycznych. Nie zakładamy zerowej dywergencji każdego modu.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.Data.pde,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.solves,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.limit_init,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.lattice_init,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.unique,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.exact_probe,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.div_fixed]⟩,
  ⟨"Fourier · Analityczność", [.UnconditionalCore],
    "Analityczność wynika ze skończonej sumy faz i wykładniczych propagatorów. Rozszerzenie na szeregi wymaga dodatkowego uzasadnienia.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.flow_analytic,
      ``SeedCore.L6_LinearContinuum.Fourier.phase_analytic,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.analytic,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.smooth]⟩,
  ⟨"Granica liniowa · Wszystkie węzły", [.ExternalParameter],
    "Jednostajnie dla każdego |t|≤T przy ustalonym T. Dopuszczamy błąd O(h²) amplitud Maxwella. Wynik nie zawiera supremum po nieograniczonym czasie.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.pair_dist,
      ``SeedCore.L6_LinearContinuum.Fourier.Rates.maxwell,
      ``SeedCore.L6_LinearContinuum.Fourier.Rates.total,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.rates,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.no_wilson,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.uniform,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.uniform_exact,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.rates_exact]⟩,
  ⟨"Stabilność · Energia każdego modu", [.ExternalParameter],
    "Spinor porównujemy w normie zachowywanej. Energia Maxwella kontroluje E i rotację, bez koercywności na całym potencjale.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.pair_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.dirac_isometry,
      ``SeedCore.L6_LinearContinuum.Fourier.dirac_norm,
      ``SeedCore.L6_LinearContinuum.Fourier.spin_norm_compare,
      ``SeedCore.L6_LinearContinuum.Fourier.dirac_exp_bound,
      ``SeedCore.L6_LinearContinuum.Fourier.curlPair_skew,
      ``SeedCore.L6_LinearContinuum.Fourier.curl_weak,
      ``SeedCore.L6_LinearContinuum.Fourier.curlPair_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.fieldEnergy_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.fieldEnergy_conserved,
      ``SeedCore.L6_LinearContinuum.Fourier.fieldEnergy_bounds,
      ``SeedCore.L6_LinearContinuum.Fourier.maxwell_exp_bound]⟩,
  ⟨"Duhamel · Wielomianowy wzrost oszacowań", [.ExternalParameter],
    "Oszacowania w czasie dla zaburzeń liniowych obowiązują bez sprzężenia ze źródłem. Dostępne są też mocniejsze granice przez rekonstrukcję potencjału.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.variation,
      ``SeedCore.L6_LinearContinuum.Fourier.stability_energy,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.estimateD_linear,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.estimateM_cubic,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.sizeM_linear,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.polynomial_rates]⟩,
  ⟨"Maxwell · Transport pól E i B", [.UnconditionalCore],
    "Przejście od potencjału do rotacji daje izometrię w energii pól. Odzyskanie potencjału wymaga również kontroli części podłużnej.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.rotor_apply,
      ``SeedCore.L6_LinearContinuum.Fourier.rotor_square,
      ``SeedCore.L6_LinearContinuum.Fourier.rotor_sub,
      ``SeedCore.L6_LinearContinuum.Fourier.rotor_bound,
      ``SeedCore.L6_LinearContinuum.Fourier.transport_apply,
      ``SeedCore.L6_LinearContinuum.Fourier.ebGen_apply,
      ``SeedCore.L6_LinearContinuum.Fourier.field_flow,
      ``SeedCore.L6_LinearContinuum.Fourier.rotor_skew,
      ``SeedCore.L6_LinearContinuum.Fourier.field_isometry,
      ``SeedCore.L6_LinearContinuum.Fourier.ebNorm_bounds,
      ``SeedCore.L6_LinearContinuum.Fourier.eb_exp_bound,
      ``SeedCore.L6_LinearContinuum.Fourier.transport_bound,
      ``SeedCore.L6_LinearContinuum.Fourier.eb_perturb,
      ``SeedCore.L6_LinearContinuum.Fourier.eb_init,
      ``SeedCore.L6_LinearContinuum.Fourier.eb_comparison]⟩,
  ⟨"Maxwell · Odzyskanie potencjału", [.UnconditionalCore],
    "Niezerowy wektor fali pozwala odwrócić część poprzeczną. Kierunek podłużny ewoluuje afinicznie. Mod zerowy obsługujemy osobno.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.waveSq_pos,
      ``SeedCore.L6_LinearContinuum.Fourier.resolve_potential,
      ``SeedCore.L6_LinearContinuum.Fourier.potential_bound,
      ``SeedCore.L6_LinearContinuum.Fourier.long_affine,
      ``SeedCore.L6_LinearContinuum.Fourier.long_dist,
      ``SeedCore.L6_LinearContinuum.Fourier.long_sub,
      ``SeedCore.L6_LinearContinuum.Fourier.long_difference,
      ``SeedCore.L6_LinearContinuum.Fourier.reconstruction_errors,
      ``SeedCore.L6_LinearContinuum.Fourier.flow_max,
      ``SeedCore.L6_LinearContinuum.Fourier.ebSlope_bound,
      ``SeedCore.L6_LinearContinuum.Fourier.nonzero_error,
      ``SeedCore.L6_LinearContinuum.Fourier.maxwell_linear_time]⟩,
  ⟨"Granica liniowa · Cztery błędy z czynnikiem 1+T", [.ExternalParameter],
    "Dla q=0 spinor ma rząd pierwszy lub drugi przy r=0. Maxwell w środkach łączy i po centrowaniu ma rząd drugi, a surowy odczyt rząd pierwszy.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.Data.linD_estimate,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.linD_zero,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.time_rates]⟩,
  ⟨"Granica liniowa · Rosnące okna czasu", [.ExternalParameter],
    "T(N)h→0 wystarcza dla surowego odczytu. T(N)h²→0 wystarcza dla centrowanego przy r=0 i odpowiednich odczytów Maxwella. To warunki wystarczające.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.small_window,
      ``SeedCore.L6_LinearContinuum.Fourier.hlim_sq,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.growing,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.growing_maxwell,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.growing_centered_zero]⟩,
  ⟨"Rekonstrukcja · Cały torus", [.UnconditionalCore],
    "Przedłużenie komórkowe stosuje część ułamkową i wartości w węzłach. Ciągłość i okresowość granicy pozwalają przejść na cały torus, na każdym zwartym przedziale czasu.",
    [], [], [
      ``SeedCore.L6_LinearContinuum.Fourier.wrap_mem,
      ``SeedCore.L6_LinearContinuum.Fourier.wrap_periodic,
      ``SeedCore.L6_LinearContinuum.Fourier.AllNodes.torus,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.limit_periodic,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.uniform_torus]⟩,
  ⟨"Gauss · Bezpieczne odwracanie sinc", [.UnconditionalCore],
    "Dla |x|≤1 zachodzi sinc x ≥ 5/6. Dzielenie jest dopuszczalne także dla argumentu zero.",
    [], [], [
      ``SeedCore.L6_LinearGauss.Fourier.sinc_control,
      ``SeedCore.L6_LinearGauss.Fourier.sinc_control_abs,
      ``SeedCore.L6_LinearGauss.Fourier.inv_sinc_close,
      ``SeedCore.L6_LinearGauss.Fourier.sim_sinc]⟩,
  ⟨"Gauss · Przygotowanie pola elektrycznego", [.UnconditionalCore],
    "Na rozdzielonej siatce dzielimy amplitudę składowej a przez sinc(hωₐ/2). Dywergencja siatkowa jest h³ razy próbką ciągłej. Na grubych siatkach stosujemy osobną gałąź.",
    [], [], [
      ``SeedCore.L6_LinearGauss.Fourier.adjusted_div,
      ``SeedCore.L6_LinearGauss.Fourier.adjusted_norm,
      ``SeedCore.L6_LinearGauss.Fourier.eventually_resolved,
      ``SeedCore.L6_LinearGauss.Fourier.onLink_divergence,
      ``SeedCore.L6_LinearGauss.Fourier.continuum_gauss_iff]⟩,
  ⟨"Gauss · Zachowanie więzu przy q=0", [.ExternalParameter],
    "Przygotowanie ma koszt O(h²) dla ustalonego skończonego nośnika. Na zbyt grubych siatkach przyjmujemy całe początkowe E=0. Wymagana jest zerowa dywergencja startowa sumy.",
    [], [], [
      ``SeedCore.L6_LinearGauss.Fourier.Data.prepared_bound,
      ``SeedCore.L6_LinearGauss.Fourier.Data.prepared_uniform,
      ``SeedCore.L6_LinearGauss.Fourier.Data.divergence_exact,
      ``SeedCore.L6_LinearGauss.Fourier.Data.gauss_free]⟩,
  ⟨"Wariant B · Dokładne starty", [.ExternalParameter],
    "Sześć modów Diraca i cztery Maxwella odtwarzają pełne dane. Odróżniamy składową poprzeczną od korekty podłużnej i kontrolujemy warunki rozmiaru siatki.",
    [], [], [
      ``SeedCore.L6_VariantB.Fourier.VariantB.phase_axis,
      ``SeedCore.L6_VariantB.Fourier.VariantB.cos_pair,
      ``SeedCore.L6_VariantB.Fourier.VariantB.sin_pair,
      ``SeedCore.L6_VariantB.Fourier.VariantB.spin_init,
      ``SeedCore.L6_VariantB.Fourier.VariantB.spin_grid,
      ``SeedCore.L6_VariantB.Fourier.VariantB.a_transverse,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_transverse,
      ``SeedCore.L6_VariantB.Fourier.VariantB.a_sum,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_sum,
      ``SeedCore.L6_VariantB.Fourier.VariantB.a_init,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_init,
      ``SeedCore.L6_VariantB.Fourier.VariantB.transverse_mid,
      ``SeedCore.L6_VariantB.Fourier.VariantB.a_grid_all,
      ``SeedCore.L6_VariantB.Fourier.VariantB.grid_fields,
      ``SeedCore.L6_VariantB.Fourier.VariantB.a_grid,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_grid]⟩,
  ⟨"Wariant B · Koszt przygotowania", [.ExternalParameter],
    "Dla N≥7 amplitudy pól Maxwella różnią się od granicznych najwyżej o (π/5)h². Nie jest to błąd surowego odczytu w węźle.",
    [], [], [
      ``SeedCore.L6_VariantB.Fourier.VariantB.C_nonneg,
      ``SeedCore.L6_VariantB.Fourier.VariantB.delta_le_one,
      ``SeedCore.L6_VariantB.Fourier.VariantB.factor_bound,
      ``SeedCore.L6_VariantB.Fourier.VariantB.weight_bound,
      ``SeedCore.L6_VariantB.Fourier.VariantB.em_bound]⟩,
  ⟨"Wariant B · Więz ciągły", [.ExternalParameter],
    "Dla pełnego startu z tłem B prawo Gaussa zachodzi dokładnie przy q=1. Przy q=0 start poprzeczny spełnia więz.",
    [], [], [
      ``SeedCore.L6_VariantB.Fourier.VariantB.gaussQ_one,
      ``SeedCore.L6_VariantB.Fourier.VariantB.gaussQ_zero,
      ``SeedCore.L6_VariantB.Fourier.VariantB.rho_quarter,
      ``SeedCore.L6_VariantB.Fourier.VariantB.div_quarter,
      ``SeedCore.L6_VariantB.Fourier.VariantB.free_gauss_cont_false,
      ``SeedCore.L6_VariantB.Fourier.VariantB.free_gauss_cont_L6,
      ``SeedCore.L6_VariantB.Fourier.VariantB.gauss_cont_iff,
      ``SeedCore.L6_VariantB.Fourier.VariantB.free_gauss_cont_transverse]⟩,
  ⟨"Wariant B · Więz na kracie", [.ExternalParameter],
    "Dla N≥2 pełne dane z ustalonym tłem spełniają więz dokładnie przy q=1. Na siatkach N<2 aliasowanie zmienia wniosek.",
    [], [], [
      ``SeedCore.L6_VariantB.Fourier.VariantB.rho_first,
      ``SeedCore.L6_VariantB.Fourier.VariantB.free_gauss_first,
      ``SeedCore.L6_VariantB.Fourier.VariantB.free_gauss_grid_false,
      ``SeedCore.L6_VariantB.Fourier.VariantB.gauss_grid_iff,
      ``SeedCore.L6_VariantB.Fourier.VariantB.free_gauss_grid_transverse,
      ``SeedCore.L6_VariantB.Fourier.VariantB.rho_small,
      ``SeedCore.L6_VariantB.Fourier.VariantB.sampled_small,
      ``SeedCore.L6_VariantB.Fourier.VariantB.free_gauss_grid_iff,
      ``SeedCore.L6_VariantB.Fourier.VariantB.transverse_grid]⟩,
  ⟨"Wariant B · Koszt odczytu E", [.ExternalParameter],
    "W początku surowy odczyt ma błąd h/2. Wyklucza to jednostajny drugi rząd mimo dokładniejszego przygotowania.",
    [], [], [
      ``SeedCore.L6_VariantB.Fourier.VariantB.a_mid_exact,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_mid_error,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_mid_bound,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_half_step,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_node_bound,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_node_origin,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_node_origin_eq,
      ``SeedCore.L6_VariantB.Fourier.VariantB.readState_origin,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_node_no_quadratic]⟩,
  ⟨"Wariant B · Centrowanie", [.ExternalParameter],
    "Średnia dwóch sąsiednich łączy redukuje błąd początkowego odczytu E do rzędu h². Nie zmieniamy historycznego readState.",
    [], [], [
      ``SeedCore.L6_VariantB.Fourier.VariantB.avgE_error,
      ``SeedCore.L6_VariantB.Fourier.VariantB.avg_factor_bound,
      ``SeedCore.L6_VariantB.Fourier.VariantB.avgE_bound]⟩,
  ⟨"Wariant B · Dwie swobodne ewolucje", [.ExternalParameter],
    "Pełny start B i start neutralny wyznaczają dwie ewolucje dla q=0. Tylko druga spełnia wymagany więz dla wszystkich siatek.",
    [], [], [
      ``SeedCore.L6_VariantB.Fourier.VariantB.full_init,
      ``SeedCore.L6_VariantB.Fourier.VariantB.neutral_init,
      ``SeedCore.L6_VariantB.Fourier.VariantB.start_spin,
      ``SeedCore.L6_VariantB.Fourier.VariantB.neutral_lattice_init,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_init,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_solves,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_unique,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_rates,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_uniform,
      ``SeedCore.L6_VariantB.Fourier.VariantB.neutral_uniform]⟩,
  ⟨"Wariant B · Niezmienna dywergencja", [.ExternalParameter],
    "Pełny start ewoluuje z zachowaną niezerową dywergencją, a neutralny z zerową. Siatki z N<2 wymagają osobnego odczytu.",
    [], [], [
      ``SeedCore.L6_VariantB.Fourier.VariantB.full_grid_constraint,
      ``SeedCore.L6_VariantB.Fourier.VariantB.neutral_grid_constraint,
      ``SeedCore.L6_VariantB.Fourier.VariantB.constraint_iff,
      ``SeedCore.L6_VariantB.Fourier.VariantB.full_constraint_fails,
      ``SeedCore.L6_VariantB.Fourier.VariantB.neutral_constraint,
      ``SeedCore.L6_VariantB.Fourier.VariantB.quadratic_impossible]⟩,
  ⟨"Wariant B · Wystarczające okna", [.ExternalParameter],
    "Warunek na wzrost czasu zależy od tego, czy odczyt jest centrowany i czy włączono człon Wilsona. Pełny start nie spełnia więzu q=0 na drobnych siatkach.",
    [], [], [
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_growing,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_growing_zero]⟩,
  ⟨"Wariant B · Kierunek podłużny", [.ExternalParameter],
    "Pole E na pierwszej osi jest stałe w czasie, a odpowiadający mu potencjał ma wyraz afiniczny. Ustalenie dotyczy dokładnej dekompozycji B.",
    [], [], [
      ``SeedCore.L6_VariantB.Fourier.VariantB.flow_of_kernel,
      ``SeedCore.L6_VariantB.Fourier.VariantB.supported_on_axis,
      ``SeedCore.L6_VariantB.Fourier.VariantB.fixed_e,
      ``SeedCore.L6_VariantB.Fourier.VariantB.affine_a,
      ``SeedCore.L6_VariantB.Fourier.VariantB.first_axis,
      ``SeedCore.L6_VariantB.Fourier.VariantB.first_axis_cont,
      ``SeedCore.L6_VariantB.Fourier.VariantB.first_axis_grid]⟩,
  ⟨"Wariant B · Ostre okno dla surowego odczytu", [.ExternalParameter],
    "Wyraz −th/2 w potencjale w początku wymusza T(N)h→0. Dla pełnej ewolucji q=0 warunek jest też wystarczający. Nie jest to zbieżność sprzężonej trajektorii dla q=1.",
    [], [], [
      ``SeedCore.L6_VariantB.Fourier.VariantB.secular_error,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_distance_lower,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_window_iff]⟩,
  ⟨"Ładunek · Rodzina spójnych danych", [.ExternalParameter],
    "Podłużna składowa E₀ i jej próbka są mnożone przez q. Zmieniają się też sprzężenie qA i źródło. Dla q=1 wracają pełne dane B.",
    [], [], [
      ``SeedCore.L6_NonlinearCoupledContinuumGate.E0_zero,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.E0_one,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.E0N_zero,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.E0N_one,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.initial_gauss_q,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.start_grid_q]⟩,
  ⟨"Ładunek · Świadek neutralny", [.ExternalParameter],
    "Jawny świadek ChargeProblem 0 pochodzi z poprzecznego startu. Równania i więzy dla ogólnego q są polami wymaganego świadectwa.",
    [], [], [
      ``SeedCore.L6_NonlinearCoupledContinuumGate.ChargeProblem.grid_gauss,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.charge_zero,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.dirac_coordinates]⟩,
  ⟨"Ładunek · Dokładne przeformułowanie GateV2", [.ExternalParameter, .OpenGate],
    "Nonempty GateV2 jest równoważne NonlinearCoupledContinuumGate 1. Obie strony opisują ten sam otwarty problem. Równoważność nie daje świadka.",
    [.continuum], [], [
      ``SeedCore.L6_NonlinearCoupledContinuumGate.gateV2_iff]⟩,
  ⟨"Ładunek · Część nierozstrzygnięta", [.ExternalParameter, .OpenGate],
    "Przypadek q=0 ma świadka. Dla q≠0 wymagane jest osobne istnienie rozwiązania z granicą siatek.",
    [.continuum], [], [
      ``SeedCore.L6_NonlinearCoupledContinuumGate.split_gate]⟩,
  ⟨"Ładunek · Jednoznaczność granicy", [.ExternalParameter],
    "Wszystkie świadectwa dla danego q mają wspólne siatki i ten sam ślad. Nie jest to jednoznaczność dowolnego słabego rozwiązania równań ciągłych.",
    [], [], [
      ``SeedCore.L6_NonlinearCoupledContinuumGate.ChargeProblem.periodic,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.ChargeProblem.grid_unique,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.ChargeProblem.recover,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.ChargeProblem.fields_unique,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.ChargeProblem.unique,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.ChargeProblem.unique_linear]⟩,
  ⟨"GateV2 · Co najwyżej jeden świadek", [.ExternalParameter, .OpenGate],
    "Wniosek porównuje dwóch zadanych świadków GateV2. Nie rozstrzyga istnienia dla q=1.",
    [.continuum], [], [
      ``SeedCore.L6_NonlinearCoupledContinuumGate.gateV2_unique]⟩,
  ⟨"Fale stojące · Współrzędne i antyokresowość", [.ExternalParameter],
    "L=N+1, θ=π/L. Faza kompensuje znaki przy przejściu przez brzeg. Używamy dokładnego kierunku kroku kraty.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.side_pos,
      ``SeedCore.L6_StandingModes.Standing.angle_side,
      ``SeedCore.L6_StandingModes.Standing.angle_pos,
      ``SeedCore.L6_StandingModes.Standing.angle_le,
      ``SeedCore.L6_StandingModes.Standing.sine_pos,
      ``SeedCore.L6_StandingModes.Standing.cosine_nonneg,
      ``SeedCore.L6_StandingModes.Standing.slide_add,
      ``SeedCore.L6_StandingModes.Standing.slide_zero,
      ``SeedCore.L6_StandingModes.Standing.slide_sum,
      ``SeedCore.L6_StandingModes.Standing.chart_next,
      ``SeedCore.L6_StandingModes.Standing.factor_norm,
      ``SeedCore.L6_StandingModes.Standing.factor_slide,
      ``SeedCore.L6_StandingModes.Standing.rot_sign_pi,
      ``SeedCore.L6_StandingModes.Standing.factor_pi,
      ``SeedCore.L6_StandingModes.Standing.Anti.slide_pair,
      ``SeedCore.L6_StandingModes.Standing.Anti.next,
      ``SeedCore.L6_StandingModes.Standing.Anti.prev,
      ``SeedCore.L6_StandingModes.Standing.Anti.forward,
      ``SeedCore.L6_StandingModes.Standing.Anti.backward]⟩,
  ⟨"Fale stojące · Dwie składowe pakietu", [.ExternalParameter],
    "Obwiednia iloczynu kosinusów i odpowiednie składowe sinusowe tworzą rodzinę zamkniętą na działanie części kinetycznej.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.g0,
      ``SeedCore.L6_StandingModes.Standing.g1,
      ``SeedCore.L6_StandingModes.Standing.g2,
      ``SeedCore.L6_StandingModes.Standing.base_anti,
      ``SeedCore.L6_StandingModes.Standing.kin_anti,
      ``SeedCore.L6_StandingModes.Standing.base_even,
      ``SeedCore.L6_StandingModes.Standing.kin_even,
      ``SeedCore.L6_StandingModes.Standing.base_kin,
      ``SeedCore.L6_StandingModes.Standing.kin_kin,
      ``SeedCore.L6_StandingModes.Standing.Anti.lin,
      ``SeedCore.L6_StandingModes.Standing.EvenMode.lin,
      ``SeedCore.L6_StandingModes.Standing.kin_lin]⟩,
  ⟨"Fale stojące · Sumy wzdłuż osi", [.UnconditionalCore],
    "Sumy kwadratów i iloczynów funkcji trygonometrycznych uwzględniają oba końce wycięcia. Szerokość zależy od klasy rozmiaru siatki.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.cut_left,
      ``SeedCore.L6_StandingModes.Standing.cut_right,
      ``SeedCore.L6_StandingModes.Standing.squareC_sum,
      ``SeedCore.L6_StandingModes.Standing.crossCS_sum,
      ``SeedCore.L6_StandingModes.Standing.cut_all,
      ``SeedCore.L6_StandingModes.Standing.cut_core,
      ``SeedCore.L6_StandingModes.Standing.total_C,
      ``SeedCore.L6_StandingModes.Standing.total_cross,
      ``SeedCore.L6_StandingModes.Standing.core_cross,
      ``SeedCore.L6_StandingModes.Standing.core_square,
      ``SeedCore.L6_StandingModes.Standing.width_cases,
      ``SeedCore.L6_StandingModes.Standing.core_sine_bound,
      ``SeedCore.L6_StandingModes.Standing.core_fraction]⟩,
  ⟨"Fale stojące · Sześcian rdzenia", [.UnconditionalCore],
    "Rozkład iloczynowy daje normę i udział w physCoreBox. Wycięcie pozostaje tym z pierwotnej bramki.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.box_full,
      ``SeedCore.L6_StandingModes.Standing.box_core,
      ``SeedCore.L6_StandingModes.Standing.width_le,
      ``SeedCore.L6_StandingModes.Standing.axis_sum,
      ``SeedCore.L6_StandingModes.Standing.box_sum,
      ``SeedCore.L6_StandingModes.Standing.square_sc,
      ``SeedCore.L6_StandingModes.Standing.total_S,
      ``SeedCore.L6_StandingModes.Standing.box_f,
      ``SeedCore.L6_StandingModes.Standing.box_g,
      ``SeedCore.L6_StandingModes.Standing.box_fg]⟩,
  ⟨"Wilson · Dwie gałęzie dyspersji", [.ExternalParameter],
    "Masa i częstość są dodatnie dla rozpatrywanych rozmiarów. Częstość siatkowa ma niezerową granicę przy h→0.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.tau_nonneg,
      ``SeedCore.L6_StandingModes.Standing.tau_le,
      ``SeedCore.L6_StandingModes.Standing.omega_sq,
      ``SeedCore.L6_StandingModes.Standing.omega_ge,
      ``SeedCore.L6_StandingModes.Standing.mass_large,
      ``SeedCore.L6_StandingModes.Standing.omega_large,
      ``SeedCore.L6_StandingModes.Standing.coeff_large,
      ``SeedCore.L6_StandingModes.Standing.dispersion]⟩,
  ⟨"Wilson · Własne pakiety falowe", [.ExternalParameter],
    "Przy masie h i r=1 dwie składowe mają energie ±ω. Przejście przez brzeg korzysta z dokładnej antyokresowości.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.wave_kin,
      ``SeedCore.L6_StandingModes.Standing.wave_mass,
      ``SeedCore.L6_StandingModes.Standing.lane_anti,
      ``SeedCore.L6_StandingModes.Standing.packet_anti,
      ``SeedCore.L6_StandingModes.Standing.lane_even,
      ``SeedCore.L6_StandingModes.Standing.lane_kin,
      ``SeedCore.L6_StandingModes.Standing.packet_eigen,
      ``SeedCore.L6_StandingModes.Standing.high_eigen,
      ``SeedCore.L6_StandingModes.Standing.low_eigen]⟩,
  ⟨"Fale stojące · Udział masy w rdzeniu", [.ExternalParameter],
    "Ortogonalność po zsumowaniu usuwa wyrazy mieszane. Dolne ograniczenie udziału w pudełku nie dowodzi wiązania.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.high_sq,
      ``SeedCore.L6_StandingModes.Standing.low_sq,
      ``SeedCore.L6_StandingModes.Standing.high_low,
      ``SeedCore.L6_StandingModes.Standing.low_high,
      ``SeedCore.L6_StandingModes.Standing.size_pos,
      ``SeedCore.L6_StandingModes.Standing.box_amount,
      ``SeedCore.L6_StandingModes.Standing.total_amount,
      ``SeedCore.L6_StandingModes.Standing.amount_floor,
      ``SeedCore.L6_StandingModes.Standing.half_amount]⟩,
  ⟨"Fale stojące · Mieszanie pasm", [.ExternalParameter],
    "Dodatnie wagi zapewniają kontrolę normy i średniej energii. W drugim momencie oba pasma wnoszą wkład tego samego znaku.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.blend_anti,
      ``SeedCore.L6_StandingModes.Standing.states_split,
      ``SeedCore.L6_StandingModes.Standing.pair_common,
      ``SeedCore.L6_StandingModes.Standing.wave_inner,
      ``SeedCore.L6_StandingModes.Standing.inner_blend,
      ``SeedCore.L6_StandingModes.Standing.states_inner,
      ``SeedCore.L6_StandingModes.Standing.norm_star,
      ``SeedCore.L6_StandingModes.Standing.box_norm,
      ``SeedCore.L6_StandingModes.Standing.states_norm,
      ``SeedCore.L6_StandingModes.Standing.core_norm,
      ``SeedCore.L6_StandingModes.Standing.states_H,
      ``SeedCore.L6_StandingModes.Standing.states_energy,
      ``SeedCore.L6_StandingModes.Standing.states_square]⟩,
  ⟨"Fale stojące · Brak źródła", [.ExternalParameter],
    "Gęstości obu gatunków są równe, prąd całkowity, strumień i pole elektryczne znikają. To mechanizm spełnienia dawnych testów bez oddziaływania wiążącego.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.linkForm_common,
      ``SeedCore.L6_StandingModes.Standing.wave_current,
      ``SeedCore.L6_StandingModes.Standing.wave_density,
      ``SeedCore.L6_StandingModes.Standing.wave_neutral,
      ``SeedCore.L6_StandingModes.Standing.wave_source_zero,
      ``SeedCore.L6_StandingModes.Standing.flux_zero,
      ``SeedCore.L6_StandingModes.Standing.magnetic_zero,
      ``SeedCore.L6_StandingModes.Standing.electromagnetic_zero,
      ``SeedCore.L6_StandingModes.Standing.no_current,
      ``SeedCore.L6_StandingModes.Standing.empty_gauss]⟩,
  ⟨"Fale stojące · Stała średnia energii", [.ExternalParameter],
    "Wagi (1±h/ω)/2 i zespolone fazy utrzymują normy jednostkowe oraz ustaloną średnią pomimo rozbieżności drugiego momentu.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.scale_le_one,
      ``SeedCore.L6_StandingModes.Standing.speed_pos,
      ``SeedCore.L6_StandingModes.Standing.weightP_pos,
      ``SeedCore.L6_StandingModes.Standing.weightM_pos,
      ``SeedCore.L6_StandingModes.Standing.harmonic_norm,
      ``SeedCore.L6_StandingModes.Standing.plus_norm,
      ``SeedCore.L6_StandingModes.Standing.minus_norm,
      ``SeedCore.L6_StandingModes.Standing.unit_weight,
      ``SeedCore.L6_StandingModes.Standing.net_weight,
      ``SeedCore.L6_StandingModes.Standing.field_norm,
      ``SeedCore.L6_StandingModes.Standing.field_core,
      ``SeedCore.L6_StandingModes.Standing.field_bound,
      ``SeedCore.L6_StandingModes.Standing.field_energy,
      ``SeedCore.L6_StandingModes.Standing.field_square]⟩,
  ⟨"Fale stojące · Dokładna trajektoria", [.ExternalParameter],
    "Dla N≥3 i wszystkich czasów oba gatunki mają normę 1, tło jest zerowe, energia po przeskalowaniu wynosi 2, a udział w rdzeniu przekracza połowę.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.harmonic_deriv,
      ``SeedCore.L6_StandingModes.Standing.field_deriv,
      ``SeedCore.L6_StandingModes.Standing.orbit_deriv,
      ``SeedCore.L6_StandingModes.Standing.orbit_solves,
      ``SeedCore.L6_StandingModes.Standing.orbit_energy,
      ``SeedCore.L6_StandingModes.Standing.orbit_moment,
      ``SeedCore.L6_StandingModes.Standing.large_moment,
      ``SeedCore.L6_StandingModes.Standing.moment_diverges,
      ``SeedCore.L6_StandingModes.Standing.core_strict]⟩,
  ⟨"Dawna bramka · Bezźródłowy kontrprzykład", [.ExternalParameter],
    "Standing.literal_gate dowodzi Nonempty PhysicalSolitonLocalizationGate przez bezźródłowe fale stojące. Ujawnia słabość dawnej definicji. Nie dowodzi fizycznego wiązania solitona. Nonempty LocalizationCandidate pozostaje otwarte.",
    [.localization], [], [
      ``SeedCore.L6_StandingModes.Standing.literal_gate]⟩,
  ⟨"Fale stojące · Zmiana cechowania i małe łącza", [.ExternalParameter],
    "Po zmianie fazy i wykorzystaniu okresowości transportu zachowujemy źródła, gęstości, energię i drugi moment. Dla parzystego N nowe łącza są zerowe.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.small_A_bound,
      ``SeedCore.L6_StandingModes.Standing.small_A_even,
      ``SeedCore.L6_StandingModes.Standing.winding,
      ``SeedCore.L6_StandingModes.Standing.shift_phases,
      ``SeedCore.L6_StandingModes.Standing.shift_H,
      ``SeedCore.L6_StandingModes.Standing.shift_current,
      ``SeedCore.L6_StandingModes.Standing.shift_flat,
      ``SeedCore.L6_StandingModes.Standing.shift_magnetic,
      ``SeedCore.L6_StandingModes.Standing.shift_source,
      ``SeedCore.L6_StandingModes.Standing.gauge_density,
      ``SeedCore.L6_StandingModes.Standing.shift_density,
      ``SeedCore.L6_StandingModes.Standing.shift_moment,
      ``SeedCore.L6_StandingModes.Standing.shift_energy]⟩,
  ⟨"Fale stojące · Drugi reprezentant", [.ExternalParameter],
    "Rozwiązanie z |A|≤πh ma te same normy i udział w rdzeniu. Dla N=2j realizuje się przy A=E=0.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.shift_solves,
      ``SeedCore.L6_StandingModes.Standing.shift_free,
      ``SeedCore.L6_StandingModes.Standing.shift_total,
      ``SeedCore.L6_StandingModes.Standing.shift_unit,
      ``SeedCore.L6_StandingModes.Standing.shift_box,
      ``SeedCore.L6_StandingModes.Standing.shift_gauss]⟩,
  ⟨"Fale stojące · Granice przy zagęszczaniu", [.ExternalParameter],
    "Udział w rdzeniu ma dodatnią granicę, a h² razy drugi moment dąży do 36 dla dowolnych ciągów czasów i obu znaków ładunku.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.limit_h,
      ``SeedCore.L6_StandingModes.Standing.limit_angle,
      ``SeedCore.L6_StandingModes.Standing.limit_width,
      ``SeedCore.L6_StandingModes.Standing.core_ratio_eq,
      ``SeedCore.L6_StandingModes.Standing.limit_core_ratio,
      ``SeedCore.L6_StandingModes.Standing.side_ratio_eq,
      ``SeedCore.L6_StandingModes.Standing.limit_side_ratio,
      ``SeedCore.L6_StandingModes.Standing.limit_mass,
      ``SeedCore.L6_StandingModes.Standing.limit_tau,
      ``SeedCore.L6_StandingModes.Standing.limit_omega,
      ``SeedCore.L6_StandingModes.Standing.limit_coeff,
      ``SeedCore.L6_StandingModes.Standing.amount_eq,
      ``SeedCore.L6_StandingModes.Standing.amount_limit,
      ``SeedCore.L6_StandingModes.Standing.concentration_limit,
      ``SeedCore.L6_StandingModes.Standing.scaled_moment_limit]⟩,
  ⟨"Fale stojące · Ostre infimum", [.ExternalParameter],
    "Największa wspólna dolna granica udziału w rdzeniu dla N≥3 wynosi (1/2+1/π)³. Wynik dotyczy tej rodziny i ustalonego pudełka.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.sin_half,
      ``SeedCore.L6_StandingModes.Standing.cos_half,
      ``SeedCore.L6_StandingModes.Standing.half_bound,
      ``SeedCore.L6_StandingModes.Standing.sharp_sine,
      ``SeedCore.L6_StandingModes.Standing.cLimit_pos,
      ``SeedCore.L6_StandingModes.Standing.cLimit_pi,
      ``SeedCore.L6_StandingModes.Standing.ratio_sharp,
      ``SeedCore.L6_StandingModes.Standing.tau_strict,
      ``SeedCore.L6_StandingModes.Standing.strict_amount,
      ``SeedCore.L6_StandingModes.Standing.optimal_fraction]⟩,
  ⟨"Fale stojące · Niezmiennik chiralny", [.ExternalParameter],
    "Różnica norm chiralnych jest niewrażliwa na wspólną lokalną fazę. Całkowita gęstość nie wyznacza jej wartości.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.imbalance_common,
      ``SeedCore.L6_StandingModes.Standing.polarization_gauge,
      ``SeedCore.L6_StandingModes.Standing.imbalance_blend,
      ``SeedCore.L6_StandingModes.Standing.shape_sum,
      ``SeedCore.L6_StandingModes.Standing.polarization_eq]⟩,
  ⟨"Fale stojące · Sprzeczne granice przy t=0", [.ExternalParameter],
    "Obserwabla ma granicę +1 w chwili 0 i −1 po czasie hπ/(2ω)→0. Wyklucza to wspólną ciągłą granicę tej obserwabli w zerze.",
    [], [], [
      ``SeedCore.L6_StandingModes.Standing.obs_zero,
      ``SeedCore.L6_StandingModes.Standing.obs_later,
      ``SeedCore.L6_StandingModes.Standing.contrast_eq,
      ``SeedCore.L6_StandingModes.Standing.contrast_limit,
      ``SeedCore.L6_StandingModes.Standing.tick_limit,
      ``SeedCore.L6_StandingModes.Standing.opposite_limits,
      ``SeedCore.L6_StandingModes.Standing.no_continuous_limit_at_zero]⟩,
  ⟨"Filtr · Pierwsza fala bez źródła", [.ExternalParameter],
    "Konstrukcja gate jest bezźródłowa i ma nieograniczony drugi moment. Spełnienie starego testu nie zapewnia fizycznego wiązania.",
    [], [], [
      ``SeedCore.L6_LocalizationCriterion.flat_source_free,
      ``SeedCore.L6_LocalizationCriterion.second_moment_unbounded]⟩,
  ⟨"Filtr · Niewystarczalność średniej energii", [.ExternalParameter],
    "Stała energia 2 współistnieje z nieograniczonym drugim momentem i brakiem źródła w dawnej PhysicalSolitonLocalizationGate.",
    [.localization], [], [
      ``SeedCore.L6_LocalizationCriterion.insufficiency]⟩,
  ⟨"Filtr · Zredukowane łącza", [.ExternalParameter],
    "To samo naruszenie obu dodatkowych wymagań zachodzi po przejściu do łączy o rozmiarze co najwyżej πh.",
    [], [], [
      ``SeedCore.L6_LocalizationCriterion.reduced_flat,
      ``SeedCore.L6_LocalizationCriterion.reduced_unbounded]⟩,
  ⟨"Filtr · Niewystarczalność małych łączy", [.ExternalParameter],
    "Świadek dawnej bramki ma energię 2, |A|≤πh i A=0 dla parzystego N. Jest bezźródłowy, a jego drugi moment jest nieograniczony. Nie dowodzi wiązania.",
    [.localization], [], [
      ``SeedCore.L6_LocalizationCriterion.small_scale_insufficiency]⟩,
  ⟨"LocalizationCandidate · Otwarty filtr", [.ConditionalSelection, .OpenGate],
    "Wymagamy ograniczenia drugiego momentu dla obu gatunków i wykluczenia FlatSourceFree. Istnienie kandydata pozostaje otwarte. Filtr nie rozstrzyga fizycznego wiązania, stabilności ani kontroli obserwabli w granicy.",
    [.localization], [], [
      ``SeedCore.L6_LocalizationCriterion.candidate_iff]⟩,
  ⟨"LocalizationCandidate · Rozdzielenie stanów", [.ConditionalSelection, .OpenGate],
    "Warunkowo dla każdego kandydata drugi moment oddziela go od rodziny fal stojących na wszystkich dostatecznie drobnych siatkach nawet przy niezależnym wyborze czasów. Nie konstruujemy kandydata.",
    [.localization], [], [
      ``SeedCore.L6_LocalizationCriterion.moment_separates,
      ``SeedCore.L6_LocalizationCriterion.candidate_excludes_standing]⟩,
  ⟨"LocalizationCandidate · Ścisłość wzmocnienia", [.ConditionalSelection, .OpenGate],
    "Pewnego świadka dawnej definicji nie można uzyskać przez zapomnienie warunków filtra. Nie wyklucza to istnienia innego kandydata.",
    [.localization], [], [
      ``SeedCore.L6_LocalizationCriterion.strict_filter]⟩,
  ⟨"Przepływ · Wszystkie siatki", [.ExternalParameter],
    "Dla każdego q i N ustalony start oraz rzeczywista średnia wyznaczają jedyną trajektorię OneFlow. Jednoznaczność na kracie nie daje zbieżności przy N→∞.",
    [], [], [
      ``SeedCore.L7_CanonicalFlow.unique_grid,
      ``SeedCore.L7_CanonicalFlow.trajectory_spec,
      ``SeedCore.L7_CanonicalFlow.grid_iff,
      ``SeedCore.L7_CanonicalFlow.charge_grid,
      ``SeedCore.L7_CanonicalFlow.free_grid,
      ``SeedCore.L7_CanonicalFlow.charged_grid]⟩,
  ⟨"Przepływ · Kraty świadka GateV2", [.ExternalParameter, .OpenGate],
    "Każdy hipotetyczny świadek musi używać kanonicznej trajektorii dla q=1. Jej granica jest otwarta.",
    [.continuum], [], [
      ``SeedCore.L7_CanonicalFlow.gate_grid]⟩,
  ⟨"Przepływ · Ślad początkowy", [.ExternalParameter],
    "Granica startu jest afiniczną kombinacją odczytów. Przy q=0 pełny start B narusza więz dla N≥2. Afinną zależność wykorzystujemy w chwili początkowej.",
    [], [], [
      ``SeedCore.L7_CanonicalFlow.linear_all_nodes,
      ``SeedCore.L7_CanonicalFlow.wrong_free_data,
      ``SeedCore.L7_CanonicalFlow.blend_continuous,
      ``SeedCore.L7_CanonicalFlow.reconstructed_start,
      ``SeedCore.L7_CanonicalFlow.initial_limit]⟩,
  ⟨"Siatki · Konieczność MeshCauchy", [.ExternalParameter],
    "Porównujemy odczyty różnych siatek w bliskich punktach czasoprzestrzeni na zbiorach ograniczonych. Istnienie ChargeProblem q implikuje to kryterium.",
    [], [], [
      ``SeedCore.L7_MeshCauchy.sample_periodic,
      ``SeedCore.L7_MeshCauchy.node_read,
      ``SeedCore.L7_MeshCauchy.required]⟩,
  ⟨"Siatki · Kanoniczny ślad", [.ConditionalSelection],
    "Przy MeshCauchy q granica traceAt q jest ciągła, okresowa i osiągana jednostajnie w całym ograniczonym oknie. Sam zapis limUnder nie dowodzi zbieżności.",
    [], [], [
      ``SeedCore.L7_MeshCauchy.MeshCauchy.pointwise,
      ``SeedCore.L7_MeshCauchy.MeshCauchy.uniform,
      ``SeedCore.L7_MeshCauchy.MeshCauchy.continuous,
      ``SeedCore.L7_MeshCauchy.MeshCauchy.all_sites,
      ``SeedCore.L7_MeshCauchy.MeshCauchy.initial,
      ``SeedCore.L7_MeshCauchy.MeshCauchy.periodic]⟩,
  ⟨"Siatki · Odzyskanie równań", [.ConditionalSelection],
    "Równanie Faradaya przechodzi z siatek już przy MeshCauchy. RemainingLaws wyodrębnia dalsze warunki konieczne do rekonstrukcji świadka.",
    [], [], [
      ``SeedCore.L7_MeshCauchy.grid_faraday,
      ``SeedCore.L7_MeshCauchy.MeshCauchy.faraday,
      ``SeedCore.L7_MeshCauchy.trace_agrees,
      ``SeedCore.L7_MeshCauchy.limit_laws,
      ``SeedCore.L7_MeshCauchy.canonical_criterion,
      ``SeedCore.L7_MeshCauchy.unique_criterion]⟩,
  ⟨"Siatki · GateV2 bez dodatkowej regularności", [.ConditionalSelection, .OpenGate],
    "Nonempty GateV2 odpowiada dokładnie MeshCauchy 1 wraz z RemainingLaws na śladzie. Nie usuwamy pozostałych praw bez dalszych założeń.",
    [.continuum], [], [
      ``SeedCore.L7_MeshCauchy.gateV2_canonical]⟩,
  ⟨"Siatki · Problem przy niezerowym ładunku", [.ConditionalSelection, .OpenGate],
    "NonlinearCoupledContinuumGate q wymaga q≠0, warunku Cauchy’ego i RemainingLaws. Istnienie dla q=1 pozostaje otwarte.",
    [.continuum], [], [
      ``SeedCore.L7_MeshCauchy.nonlinear_canonical]⟩,
  ⟨"Siatki · Problem neutralny", [.ExternalParameter],
    "Dla q=0 istnieje osobna konstrukcja analityczna. Nie wymusza zbieżności przy niezerowym sprzężeniu.",
    [], [], [
      ``SeedCore.L7_MeshCauchy.linear_canonical]⟩,
  ⟨"Przejście blokowe · Zgodność reszt", [.ConditionalSelection, .ExternalParameter],
    "Dla dostatecznie gładkiego śladu z prawami granicznymi mamy lokalne reszty. Wyprowadzenie samych praw opiera się dalej na przejściu blokowym.",
    [], [], [
      ``SeedCore.L7_BlockPassage.magnetic_formula,
      ``SeedCore.L7_BlockPassage.spinor_formula,
      ``SeedCore.L7_BlockPassage.charged_local,
      ``SeedCore.L7_BlockPassage.charged_residual,
      ``SeedCore.L7_BlockPassage.trace_residual]⟩,
  ⟨"Przejście blokowe · Zbieżność lokalna", [.UnconditionalCore],
    "Zbieżność wzdłuż zbliżających się punktów kontroluje również małe przesunięcia. Na zwartych zbiorach można przejść do oszacowania jednostajnego.",
    [], [], [
      ``SeedCore.L7_BlockPassage.Passage.Tracks.at,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.along,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.map,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.pair,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.pi,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.const,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.congr,
      ``SeedCore.L7_BlockPassage.Passage.move_add,
      ``SeedCore.L7_BlockPassage.Passage.move_zero,
      ``SeedCore.L7_BlockPassage.Passage.move_comm,
      ``SeedCore.L7_BlockPassage.Passage.move_dist,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.moved,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.continuous,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.local_uniform,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.of_uniform,
      ``SeedCore.L7_BlockPassage.Passage.sample_tracks]⟩,
  ⟨"Przejście blokowe · Wybór skali i teleskopowanie", [.UnconditionalCore],
    "Liczbę komórek k dobieramy tak, by kh i błąd/(kh) dążyły do zera. Sumy różnic redukują się do wyrazów na końcach bloku.",
    [], [], [
      ``SeedCore.L7_BlockPassage.Passage.choose_blocks,
      ``SeedCore.L7_BlockPassage.Passage.back_delta,
      ``SeedCore.L7_BlockPassage.Passage.avg_eval,
      ``SeedCore.L7_BlockPassage.Passage.avg_move,
      ``SeedCore.L7_BlockPassage.Passage.avg_comm,
      ``SeedCore.L7_BlockPassage.Passage.telescope,
      ``SeedCore.L7_BlockPassage.Passage.block_eval,
      ``SeedCore.L7_BlockPassage.Passage.block_move,
      ``SeedCore.L7_BlockPassage.Passage.block_back,
      ``SeedCore.L7_BlockPassage.Passage.TimeLaw.avg_time,
      ``SeedCore.L7_BlockPassage.Passage.TimeLaw.block_time]⟩,
  ⟨"Przejście blokowe · Granica pochodnych", [.ConditionalSelection],
    "Warunek Spatial obejmuje dokładnie wskazaną pochodną i jej ciągłość. Dokładność potrzebna do ilorazu różnicowego jest mierzona względem kh.",
    [], [], [
      ``SeedCore.L7_BlockPassage.Passage.avg_bound,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.avg_limit,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.block_limit,
      ``SeedCore.L7_BlockPassage.Passage.Spatial.line,
      ``SeedCore.L7_BlockPassage.Passage.Spatial.quotient,
      ``SeedCore.L7_BlockPassage.Passage.Accurate.component,
      ``SeedCore.L7_BlockPassage.Passage.Accurate.coarse,
      ``SeedCore.L7_BlockPassage.Passage.Accurate.forward,
      ``SeedCore.L7_BlockPassage.Passage.Accurate.backward]⟩,
  ⟨"Przejście blokowe · Bilanse całkowe", [.ConditionalSelection],
    "Dla drugich pochodnych stosujemy dwa uśrednienia. Wspólne oszacowanie na odcinku czasu pozwala przenieść granicę przez całkę.",
    [], [], [
      ``SeedCore.L7_BlockPassage.Passage.balance_apply,
      ``SeedCore.L7_BlockPassage.Passage.balance_block,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.time_limit,
      ``SeedCore.L7_BlockPassage.Passage.smoothed_balance,
      ``SeedCore.L7_BlockPassage.Passage.first_order,
      ``SeedCore.L7_BlockPassage.Passage.static_balance,
      ``SeedCore.L7_BlockPassage.Passage.second_order]⟩,
  ⟨"Przejście blokowe · Węzły komórek", [.ConditionalSelection],
    "Wybór dolnego węzła jest zgodny z przesunięciem o pełne kroki. Dla MeshCauchy odczyty odtwarzają spinor, potencjał, pole elektryczne i gęstość.",
    [], [], [
      ``SeedCore.L7_BlockPassage.Passage.node_int,
      ``SeedCore.L7_BlockPassage.Passage.node_next,
      ``SeedCore.L7_BlockPassage.Passage.node_prev,
      ``SeedCore.L7_BlockPassage.Passage.spin_tracks,
      ``SeedCore.L7_BlockPassage.Passage.link_tracks,
      ``SeedCore.L7_BlockPassage.Passage.field_tracks,
      ``SeedCore.L7_BlockPassage.Passage.spin_eq,
      ``SeedCore.L7_BlockPassage.Passage.spin_recover,
      ``SeedCore.L7_BlockPassage.Passage.link_recover,
      ``SeedCore.L7_BlockPassage.Passage.density_recover,
      ``SeedCore.L7_BlockPassage.Passage.grid_spin]⟩,
  ⟨"Przejście blokowe · Dirac", [.ConditionalSelection, .ExternalParameter],
    "Z bilansu na kracie, ekspansji fazy i regularności przestrzennej spinora wyprowadzamy równanie Diraca dla śladu. Nie zakładamy tego równania jako przesłanki.",
    [], [], [
      ``SeedCore.L7_BlockPassage.Passage.kinD_apply,
      ``SeedCore.L7_BlockPassage.Passage.fluxD_same,
      ``SeedCore.L7_BlockPassage.Passage.fluxD_smul,
      ``SeedCore.L7_BlockPassage.Passage.fluxD_difference,
      ``SeedCore.L7_BlockPassage.Passage.linkFlux_prev,
      ``SeedCore.L7_BlockPassage.Passage.divergence_dirac,
      ``SeedCore.L7_BlockPassage.Passage.continuum_dirac,
      ``SeedCore.L7_BlockPassage.Passage.expCoeff_exact,
      ``SeedCore.L7_BlockPassage.Passage.expCoeff_limit,
      ``SeedCore.L7_BlockPassage.Passage.edgeD_eval,
      ``SeedCore.L7_BlockPassage.Passage.edgeD_limit,
      ``SeedCore.L7_BlockPassage.Passage.lowerD_limit,
      ``SeedCore.L7_BlockPassage.Passage.edge_identity,
      ``SeedCore.L7_BlockPassage.Passage.dirac_balance,
      ``SeedCore.L7_BlockPassage.Passage.dirac_limit]⟩,
  ⟨"Przejście blokowe · Gauss", [.ConditionalSelection, .ExternalParameter],
    "Średnia siatkowa ma właściwą granicę. Przejście w dywergencji wymaga odpowiednich pochodnych przestrzennych E.",
    [], [], [
      ``SeedCore.L7_BlockPassage.Passage.bg_limit,
      ``SeedCore.L7_BlockPassage.Passage.source_limit,
      ``SeedCore.L7_BlockPassage.Passage.gauss_balance,
      ``SeedCore.L7_BlockPassage.Passage.gauss_limit]⟩,
  ⟨"Przejście blokowe · Ampère", [.ConditionalSelection, .ExternalParameter],
    "Granica prądu pochodzi z wiązań. W operatorze magnetycznym drugie różnice przechodzą przez podwójne uśrednianie przy regularnym potencjale i rotacji.",
    [], [], [
      ``SeedCore.L7_BlockPassage.Passage.bond_same,
      ``SeedCore.L7_BlockPassage.Passage.bond_continuous,
      ``SeedCore.L7_BlockPassage.Passage.amp_limit,
      ``SeedCore.L7_BlockPassage.Passage.current_scaled,
      ``SeedCore.L7_BlockPassage.Passage.face_scaled,
      ``SeedCore.L7_BlockPassage.Passage.magnetic_scaled,
      ``SeedCore.L7_BlockPassage.Passage.ampere_balance,
      ``SeedCore.L7_BlockPassage.Passage.ampere_limit]⟩,
  ⟨"Regularność · Rekonstrukcja świadectwa", [.ConditionalSelection],
    "MeshCauchy i SpatialRegular wystarczają do wyprowadzenia pozostałych praw. Równoważność istnienia dotyczy klasy regularnych świadków.",
    [], [], [
      ``SeedCore.L7_SpatialCriterion.MeshCauchy.derives_laws,
      ``SeedCore.L7_SpatialCriterion.classical_solution,
      ``SeedCore.L7_SpatialCriterion.classical_criterion]⟩,
  ⟨"Regularność · Warunek wystarczający przy q≠0", [.ConditionalSelection, .ExternalParameter, .OpenGate],
    "Przy q≠0 warunek Cauchy’ego i regularność śladu dają świadka. Hipotezy nie zostały wykazane dla q=1.",
    [.continuum], [], [
      ``SeedCore.L7_SpatialCriterion.nonlinear_of_spatial]⟩,
  ⟨"Regularność · Redukcja warunkowa GateV2", [.ConditionalSelection, .OpenGate],
    "Pod hipotezą SpatialRegular (traceAt 1) istnienie GateV2 jest równoważne MeshCauchy 1. Brak wniosku o tej hipotezie dla q=1.",
    [.continuum], [], [
      ``SeedCore.L7_SpatialCriterion.gateV2_spatial]⟩,
  ⟨"Regularność · Dokładne kryterium w klasie regularnej", [.ConditionalSelection, .OpenGate],
    "Istnienie regularnego świadka GateV2 jest równoważne MeshCauchy 1 ∧ SpatialRegular (traceAt 1). Dowód nie narzuca regularności każdemu hipotetycznemu świadkowi.",
    [.continuum], [], [
      ``SeedCore.L7_SpatialCriterion.regular_gateV2]⟩,
  ⟨"Regularność · Wystarczająca klasa gładkości", [.ConditionalSelection],
    "Wspólne C¹ spinora i E oraz C² potencjału wystarczają. SpatialRegular wymaga tylko wybranych ciągłych pochodnych przestrzennych.",
    [], [], [
      ``SeedCore.L7_SpatialCriterion.restriction_diff,
      ``SeedCore.L7_SpatialCriterion.axis_diff,
      ``SeedCore.L7_SpatialCriterion.axis_spatial,
      ``SeedCore.L7_SpatialCriterion.spatial_regular_of_smooth,
      ``SeedCore.L7_SpatialCriterion.spatial_of_C2]⟩,
  ⟨"Regularność · Silniejsza hipoteza C²", [.ConditionalSelection, .OpenGate],
    "MeshCauchy 1 i C² całego śladu wystarczają do istnienia GateV2. Oba warunki wymagają dowodu dla rzeczywistych danych B.",
    [.continuum], [], [
      ``SeedCore.L7_SpatialCriterion.gateV2_of_C2]⟩,
  ⟨"Ślad neutralny · Jawna realizacja", [.ExternalParameter],
    "Dla q=0 kanoniczny ślad jest analityczny. Dowód wykorzystuje przygotowanie poprzeczne, nie pełny start B. Na siatce torus ma N+1 węzłów na osi.",
    [], [], [
      ``SeedCore.L7_NeutralTrace.neutral_trace,
      ``SeedCore.L7_NeutralTrace.neutral_analytic,
      ``SeedCore.L7_NeutralTrace.neutral_spatial,
      ``SeedCore.L7_NeutralTrace.neutral_mesh,
      ``SeedCore.L7_NeutralTrace.neutral_unique,
      ``SeedCore.L7_NeutralTrace.neutral_residual]⟩,
  ⟨"Ślad neutralny · Rozdzielenie ładunków", [.ConditionalSelection, .ExternalParameter],
    "Zerowy ładunek jest rozstrzygnięty. W klasie regularnej dla q≠0 pozostają MeshCauchy q i SpatialRegular (traceAt q).",
    [], [], [
      ``SeedCore.L7_NeutralTrace.all_charge_split]⟩,
  ⟨"Architektura · Podniesienie siatek", [.SeparateGaugeSector, .ExternalParameter],
    "Dla jednostkowej osi Higgsa każda kanoniczna trajektoria przechodzi w ograniczony układ JR. Higgs jest ustalony.",
    [], [], [
      ``SeedCore.L7_UnifiedArchitectureV4.all_lifted_grids]⟩,
  ⟨"Architektura · Osadzona fala stojąca", [.SeparateGaugeSector, .ExternalParameter],
    "Dla zerowego sprzężenia Yukawy osadzenie zachowuje kolejność ładunków (−1,+1). Nie dowodzi dynamicznego wiązania.",
    [], [], [
      ``SeedCore.L7_UnifiedArchitectureV4.embedded_standing]⟩,
  ⟨"Architektura · Podniesienie dawnego świadka", [.SeparateGaugeSector, .ExternalParameter],
    "Osadzenie trajektorii z dawnej bramki zachowuje równania ograniczonego układu. Nie przenosi wniosków o stabilności ani o dynamicznym Higgsie.",
    [.localization], [], [
      ``SeedCore.L7_UnifiedArchitectureV4.gate_lifts]⟩,
  ⟨"Architektura · Sprzężona granica", [.ConditionalSelection, .OpenGate],
    "Tylko pod warunkiem SpatialRegular (traceAt 1) bramka NonlinearCoupledContinuumGate 1 jest równoważna MeshCauchy 1. Cel jest otwarty.",
    [.continuum], [], [
      ``SeedCore.L7_UnifiedArchitectureV4.coupled_under_regularity]⟩,
  ⟨"Architektura · Dawna bramka a wzmocnienie", [.ConditionalSelection, .OpenGate],
    "Fale stojące świadczą o słabości definicji PhysicalSolitonLocalizationGate. Nonempty LocalizationCandidate pozostaje otwarte. Sam filtr nie gwarantuje wiązania, stabilności ani kontroli obserwabli.",
    [.localization], [], [
      ``SeedCore.L7_UnifiedArchitectureV4.standing_filter]⟩,
  ⟨"Architektura · Certyfikat warstw L0–L7", [.ConditionalSelection, .SeparateGaugeSector, .ExternalParameter],
    "Dziedziczymy unified. BPS jest statyczny w FluxSector 1, a wodór algebraiczny. Otwarte są NonlinearCoupledContinuumGate 1, Nonempty LocalizationCandidate, dynamika atomu i ekranowanie 31.b oraz sprzężona dynamika Yanga–Millsa z dynamicznym Higgsem. Standing.literal_gate nie dowodzi fizycznego wiązania.",
    [], [], [
      ``SeedCore.L7_UnifiedArchitectureV4.unifiedV4]⟩,
  ⟨"Rejestr Fali 33B · 100 modułów rdzenia", [.UnconditionalCore],
    "Liczność dotyczy bezpośrednich importów SeedCoreV2. Warstwy L0–L7 obejmują 99 modułów. Moduł zgodności L8 jest dostępny wyłącznie powyżej tej architektury.",
    [], [], [
      ``SeedCoreV2Registry.Wave33B.module_count]⟩]

/-- Historyczna rola `.localization` nadal wskazuje definicję sprzed Fali 33B.
Świadek bez źródła realizuje tę definicję, co wyklucza utożsamienie jej
z fizycznym wiązaniem solitona. Aktualne pytania mają osobne identyfikatory. -/
def frontierV4 : List (Wave33B.OpenFrontierV4 × Assumption) :=
  Wave33B.openGoalsV4.map fun g => (g, .OpenGate)

def weakWitness : Name := ``SeedCore.L6_StandingModes.Standing.literal_gate

def proofNames : List Name := topics.flatMap Topic.declarations

/-- Uzupełnienie 3347 ról dowodowych. Nazwy występują w sumie zbiorów dokładnie raz. -/
def priorities : List Name := proofNames.filter fun n => !registryProofs.contains n

private def requireAxis (n : Name) (a : Assumption) : Elab.Command.CommandElabM Unit := do
  unless topics.any (fun t => t.declarations.contains n && t.axes.contains a) do
    throwError "Missing assumption {a.label} on {n}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let registered := registryProofs
  let names := proofNames
  unless registered.length == 3347 && registered.all names.contains &&
      names.length == 3609 && names.eraseDups.length == names.length &&
      priorities.length == 262 do
    throwError "The index must cover 3347 registered and 262 other distinct theorems"
  let baseProofs := entries.flatMap fun e => e.roles.filterMap Role.proofName?
  let proofB := Wave30B.entries.flatMap fun e => e.roles.filterMap Role.proofName?
  let proofC := Wave30C.entries.flatMap fun e => e.roles.filterMap Role.proofName?
  let proof31A := Wave31A.entries.flatMap fun e => e.roles.filterMap Role.proofName?
  let proof31B := Wave31B.entries.flatMap fun e => e.roles.filterMap Role.proofName?
  let proof32 := Wave32.entries.flatMap fun e => e.roles.filterMap Role.proofName?
  let proof33A := Wave33A.entries.flatMap fun e => e.roles.filterMap Role.proofName?
  let priorCards := proofC ++ priorities.take 257
  let cards33A := proof33A ++ priorities.take 261
  let cards32 := proof32 ++ priorities.take 260
  let cards31B := proof31B ++ priorities.take 259
  let cards31A := proof31A ++ priorities.take 258
  unless registered.take 136 == baseProofs && registered.take 337 == proofB &&
      registered.take 382 == proofC && priorCards.length == 639 &&
      (names.take 639).all priorCards.contains &&
      registered.take 689 == proof31A && cards31A.length == 947 &&
      (names.take 947).all cards31A.contains &&
      registered.take 1367 == proof31B && cards31B.length == 1626 &&
      (names.take 1626).all cards31B.contains &&
      registered.take 1813 == proof32 && cards32.length == 2073 &&
      (names.take 2073).all cards32.contains &&
      registered.take 2466 == proof33A && cards33A.length == 2727 &&
      (names.take 2727).all cards33A.contains &&
      (names.drop 2073).take 654 == proof33A.drop 1813 ++ [``SeedCoreV2Registry.Wave33A.module_count] &&
      names.drop 2727 == registered.drop 2466 ++ [``SeedCoreV2Registry.Wave33B.module_count] &&
      (names.take 593).all (fun n => !(`SeedCore.L5_FockSphereAndMadelungBounds).isPrefixOf n) &&
      (priorities.take 257).getLast? == some ``SeedCoreV2Registry.Wave30C.module_count &&
      (priorities.take 258).getLast? == some ``SeedCoreV2Registry.Wave31A.module_count &&
      (priorities.take 259).getLast? == some ``SeedCoreV2Registry.Wave31B.module_count &&
      (priorities.take 260).getLast? == some ``SeedCoreV2Registry.Wave32.module_count &&
      (priorities.take 261).getLast? == some ``SeedCoreV2Registry.Wave33A.module_count &&
      priorities.getLast? == some ``SeedCoreV2Registry.Wave33B.module_count &&
      priorities.contains ``SeedCoreV2Registry.module_count &&
      priorities.contains ``SeedCoreV2Registry.Wave30B.module_count do
    throwError "Missing baseline or current registry coverage"
  if (env.find? movedFromV24.1).isSome || !priorities.contains movedFromV24.2 then
    throwError "Incomplete migration of the neutral Dirac source"
  let gates := notices.filterMap fun (r, a) => match r with
    | .openClaims g => if a == .OpenGate then some g else none
    | _ => none
  let reports := notices.filterMap fun (r, a) => match r with
    | .numericalEvidence d => if a == .NumericalEvidence then some d.report.file else none
    | _ => none
  unless notices.length == 8 && gates.eraseDups.length == 2 && reports.eraseDups.length == 6 do
    throwError "Historical records and six protocols must remain separate"
  unless frontierV4.map Prod.fst == [.nonlinear, .candidate] &&
      frontierV4.all (fun (_, a) => a == .OpenGate) &&
      weakWitness == ``SeedCore.L6_StandingModes.Standing.literal_gate &&
      registered.contains weakWitness do
    throwError "Incorrect open questions for v4"
  let current := frontierV4.map Prod.fst
  let inherited := names.take 2727
  for t in topics do
    if t.model.isEmpty || t.boundary.isEmpty || t.axes.isEmpty || t.declarations.isEmpty ||
        t.axes.eraseDups != t.axes || t.axes.contains .NumericalEvidence ||
        (t.axes.contains .UnconditionalCore && t.axes.length != 1) then
      throwError "Invalid scope or assumption list for {t.model}"
    unless t.relatedGoals.eraseDups == t.relatedGoals && t.relatedGoals.all gates.contains &&
        (t.relatedRuns.map (·.report.file)).eraseDups.length == t.relatedRuns.length &&
        t.relatedRuns.all (fun d => reports.contains d.report.file) do
      throwError "Unknown or repeated reference for {t.model}"
    for n in t.declarations do
      let some (.thmInfo info) := env.find? n | throwError "Not a theorem: {n}"
      let some i := env.getModuleIdxFor? n | throwError "No module for {n}"
      let m := env.header.moduleNames[i.toNat]!
      unless [`SeedCore, `SeedCoreV2Registry, `SeedAlternatives, `Leaves].any (·.isPrefixOf m) do
        throwError "Nonlocal theorem {n} in {m}"
      if isPrivateName n || info.type.hasSorry || info.value.hasSorry then
        throwError "Private or incomplete theorem {n}"
      unless (← findDeclarationRanges? n).isSome do throwError "Missing source location for {n}"
      let used := info.type.getUsedConstants
      let previous := gates.filter fun g => used.contains g.source
      let fresh := current.filter fun g => used.contains g.source
      let openType := if inherited.contains n then !previous.isEmpty
        else previous.contains .continuum || !fresh.isEmpty
      unless (t.axes.contains .OpenGate == openType) &&
          previous.all t.relatedGoals.contains &&
          fresh.all (fun g => t.relatedGoals.contains g.predecessor) do
        throwError "Missing or spurious open goal for {n}"
      for a in (← collectAxioms n) do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "Unexpected axiom {a} in {n}"
  unless topics.any (fun t => t.declarations == [weakWitness] &&
      t.axes == [.ExternalParameter] && t.relatedGoals == [.localization] &&
      t.boundary.contains "bezźródłowe fale stojące" &&
      t.boundary.contains "Nie dowodzi fizycznego wiązania solitona" &&
      t.boundary.contains "Nonempty LocalizationCandidate pozostaje otwarte") do
    throwError "The weak witness must not be presented as physical binding"
  requireAxis ``SeedCore.L4_DiracKramersAndWilsonSelection.Wilson.sign .ConditionalSelection
  requireAxis ``SeedCore.L5_HiggsSelectionAndDerrickScale.Higgs.classify .ConditionalSelection
  requireAxis ``SeedCore.L5_DiracQuantizationAndColorCenter.Kolor.multiplet .SeparateGaugeSector
  requireAxis ``SeedCore.L5_CurvedJRAndLandauG2.bogomolny_global_ge_one .ExternalParameter
  requireAxis ``SeedCore.L5_SpinorLLLAndChiralHF.chiral_zeeman_no_go .ConditionalSelection
  requireAxis ``SeedCore.L5_BPSIntegralAndRNAsymptotics.harmonicFamily_full_vacuum_iff .ConditionalSelection
  requireAxis ``SeedCore.L6_UnifiedGatesV2.GateV2.toRefinedSubgrid .OpenGate
  requireAxis ``SeedCore.L7_OneFlowTrajectory.one_flow_variantB .ExternalParameter
  requireAxis ``SeedCore.L0_RayActionAndPhaseSymmetry.quad_positive .ConditionalSelection
  requireAxis ``SeedCore.L0_RayActionAndPhaseSymmetry.quad_positive .ExternalParameter
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.best_iff .ConditionalSelection
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.best_iff .ExternalParameter
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.return_forced .ConditionalSelection
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.return_forced .ExternalParameter
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.free_minimum .ConditionalSelection
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.free_minimum .ExternalParameter
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.precise_witness .ConditionalSelection
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.precise_witness .ExternalParameter
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.minimum_twelve .ConditionalSelection
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.minimum_twelve .ExternalParameter
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.minimum_sixty .ConditionalSelection
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.minimum_sixty .ExternalParameter
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.orbit_eighty_four .ConditionalSelection
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.orbit_eighty_four .ExternalParameter
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.irrational_tolerance .ConditionalSelection
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.irrational_tolerance .ExternalParameter
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.multiple_of_sixty .ConditionalSelection
  requireAxis ``SeedCore.L1_GeometricExtremaToClock.multiple_of_sixty .ExternalParameter
  requireAxis ``SeedCore.L2_DirectionHistoryMemory.no_two_bits_on_history .ConditionalSelection
  requireAxis ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.with_flow .ExternalParameter
  requireAxis ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.recover_charge_sq .ConditionalSelection
  requireAxis ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.recover_charge_sq .ExternalParameter
  requireAxis ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.zero_orientation_counterexample .ConditionalSelection
  requireAxis ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.zero_orientation_counterexample .ExternalParameter
  requireAxis ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.sign_counterexample .ConditionalSelection
  requireAxis ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell.sign_counterexample .ExternalParameter
  requireAxis ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.exterior .ConditionalSelection
  requireAxis ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.exterior .ExternalParameter
  requireAxis ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.delay_slope .ConditionalSelection
  requireAxis ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.delay_slope .ExternalParameter
  requireAxis ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.signed_gradient .ConditionalSelection
  requireAxis ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.signed_gradient .ExternalParameter
  requireAxis ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.deflection_slope .ConditionalSelection
  requireAxis ``SeedCore.L5_TransverseMaxwellAndOpticsImpact.Optics.deflection_slope .ExternalParameter
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.onS3_iff .UnconditionalCore
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.southPole_iff .UnconditionalCore
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.fock_omits_southPole .ExternalParameter
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.fock_unique_preimage .ExternalParameter
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.fockForward_fockInverse .ExternalParameter
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.fockInverse_fockForward .ExternalParameter
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.fock_seed_iff .ExternalParameter
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.fock_orientation .ExternalParameter
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.fock_positive_axis .ExternalParameter
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.fock_chord_sq .ExternalParameter
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.keyLE_antisymm .UnconditionalCore
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.full .ExternalParameter
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.physical_indices .ConditionalSelection
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.physical_indices .ExternalParameter
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.strict_sharp .ExternalParameter
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.four_fifths_tie .ExternalParameter
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.six_sevenths_tie .ExternalParameter
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.physical_only .ConditionalSelection
  requireAxis ``SeedCore.L5_FockSphereAndMadelungBounds.Madelung.physical_only .ExternalParameter
  requireAxis ``SeedCoreV2Registry.Wave30C.module_count .UnconditionalCore
  requireAxis ``SeedCore.L0_HilbertExchangeAndFlavorBounds.equal_swap .UnconditionalCore
  requireAxis ``SeedCore.L0_HilbertExchangeAndFlavorBounds.Channels.three .UnconditionalCore
  requireAxis ``SeedCore.L0_HilbertExchangeAndFlavorBounds.Channels.three_sharp .UnconditionalCore
  requireAxis ``SeedCore.L0_HilbertExchangeAndFlavorBounds.broken_symmetry .UnconditionalCore
  requireAxis ``SeedCore.L0_HilbertExchangeAndFlavorBounds.symmetry_zero .UnconditionalCore
  requireAxis ``SeedCore.L1_AxisSamplingAndDimension.full_turns_remainder .UnconditionalCore
  requireAxis ``SeedCore.L1_AxisSamplingAndDimension.least_return_iff_zmultiples .UnconditionalCore
  requireAxis ``SeedCore.L1_AxisSamplingAndDimension.arbitrary_hidden_directions .UnconditionalCore
  requireAxis ``SeedCore.L1_AxisSamplingAndDimension.no_unclocked_decoder .UnconditionalCore
  requireAxis ``SeedCore.L1_AxisSamplingAndDimension.chart60_edge_iff .UnconditionalCore
  requireAxis ``SeedCore.L1_AxisSamplingAndDimension.nearest .UnconditionalCore
  requireAxis ``SeedCore.L1_AxisSamplingAndDimension.directed .UnconditionalCore
  requireAxis ``SeedCore.L1_AxisSamplingAndDimension.cycle_spectrum_iff .UnconditionalCore
  requireAxis ``SeedCore.L1_AxisSamplingAndDimension.metric_first_eigenvalue .UnconditionalCore
  requireAxis ``SeedCore.L1_AxisSamplingAndDimension.unique_positive_weights .ExternalParameter
  requireAxis ``SeedCore.L1_AxisSamplingAndDimension.weights_from_intervals .ExternalParameter
  requireAxis ``SeedCore.L1_AxisSamplingAndDimension.two_amplitudes .ConditionalSelection
  requireAxis ``SeedCore.L1_AxisSamplingAndDimension.regular_iff .UnconditionalCore
  requireAxis ``SeedCore.L1_AxisSamplingAndDimension.four_phase_chords .UnconditionalCore
  requireAxis ``SeedCore.L1_AxisSamplingAndDimension.four_phase_tie_witness .UnconditionalCore
  requireAxis ``SeedCore.L2_OddAxisObstructionAndSheets.one_even .UnconditionalCore
  requireAxis ``SeedCore.L2_OddAxisObstructionAndSheets.no_checker .UnconditionalCore
  requireAxis ``SeedCore.L2_OddAxisObstructionAndSheets.impossible_tetra_field .UnconditionalCore
  requireAxis ``SeedCore.L2_OddAxisObstructionAndSheets.no_60_star .UnconditionalCore
  requireAxis ``SeedCore.L2_OddAxisObstructionAndSheets.two_sheet_obstruction .UnconditionalCore
  requireAxis ``SeedCore.L2_OddAxisObstructionAndSheets.three_sheet_obstruction .UnconditionalCore
  requireAxis ``SeedCore.L2_OddAxisObstructionAndSheets.four_sheet_construction .UnconditionalCore
  requireAxis ``SeedCore.L2_OddAxisObstructionAndSheets.commuting_fiber_minimum .UnconditionalCore
  requireAxis ``SeedCore.L2_OddAxisObstructionAndSheets.minimum_sheets .UnconditionalCore
  requireAxis ``SeedCore.L3_BondTransferAndWeightedLaplacian.one_bond_transfer .ExternalParameter
  requireAxis ``SeedCore.L3_BondTransferAndWeightedLaplacian.pairFlow_unique .ExternalParameter
  requireAxis ``SeedCore.L3_BondTransferAndWeightedLaplacian.reconstruction .ExternalParameter
  requireAxis ``SeedCore.L3_BondTransferAndWeightedLaplacian.seven_mimic_six .UnconditionalCore
  requireAxis ``SeedCore.L3_BondTransferAndWeightedLaplacian.no_degree_decoder .UnconditionalCore
  requireAxis ``SeedCore.L3_BondTransferAndWeightedLaplacian.energia_LcW .ExternalParameter
  requireAxis ``SeedCore.L3_BondTransferAndWeightedLaplacian.weighted_psd .ExternalParameter
  requireAxis ``SeedCore.L3_BondTransferAndWeightedLaplacian.weighted_torus_lap .UnconditionalCore
  requireAxis ``SeedCore.L5_BargmannTriangleAndKoideNoGo.int_eq_of_abs_sub_lt_one .UnconditionalCore
  requireAxis ``SeedCore.L5_BargmannTriangleAndKoideNoGo.lattice_charge_eq_of_gap_lt_one .UnconditionalCore
  requireAxis ``SeedCore.L5_BargmannTriangleAndKoideNoGo.two_site_obstruction .ExternalParameter
  requireAxis ``SeedCore.L5_BargmannTriangleAndKoideNoGo.via_product .UnconditionalCore
  requireAxis ``SeedCore.L5_BargmannTriangleAndKoideNoGo.three_site_current .ExternalParameter
  requireAxis ``SeedCore.L5_BargmannTriangleAndKoideNoGo.zero_phase .ConditionalSelection
  requireAxis ``SeedCore.L5_BargmannTriangleAndKoideNoGo.free_phase .ConditionalSelection
  requireAxis ``SeedCore.L5_BargmannTriangleAndKoideNoGo.extend_any .UnconditionalCore
  requireAxis ``SeedCore.L5_BargmannTriangleAndKoideNoGo.any_ratio .ExternalParameter
  requireAxis ``SeedCore.L5_BargmannTriangleAndKoideNoGo.append_scalar .UnconditionalCore
  requireAxis ``SeedCore.L5_BargmannTriangleAndKoideNoGo.append_half .UnconditionalCore
  requireAxis ``SeedCore.L5_BargmannTriangleAndKoideNoGo.half_missing_factor .UnconditionalCore
  requireAxis ``SeedCore.L5_BargmannTriangleAndKoideNoGo.upper_mass_ratio_unbounded .UnconditionalCore
  requireAxis ``SeedCoreV2Registry.Wave31A.module_count .UnconditionalCore
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.phase_split .ConditionalSelection
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.phase_split_iff .UnconditionalCore
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.phase_congruences .UnconditionalCore
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.independent_residues .UnconditionalCore
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.coprime_scan .ConditionalSelection
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.order_iff_least_period .ConditionalSelection
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.signature_tick .ConditionalSelection
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.signature_class .ConditionalSelection
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.signature_from_best .ConditionalSelection
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.first_invariant .ConditionalSelection
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.lower_constant .ConditionalSelection
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.first_degree_attained .ConditionalSelection
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.return_counterexample .UnconditionalCore
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.order_twelve_sign_change .UnconditionalCore
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.zero_clock_class .UnconditionalCore
  requireAxis ``SeedCore.L1_PhaseSplitAndPeriodSignature.zero_axis_counterexample .UnconditionalCore
  requireAxis ``SeedCore.L2_HistoryCoding240.Storage.memory_bound .UnconditionalCore
  requireAxis ``SeedCore.L2_HistoryCoding240.Storage.sharp_storage .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Storage.storage_iff .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Storage.autonomous_counter .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Storage.autonomous_sharp .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.FiveWords.complete .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.FiveWords.both_harmonics .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.FiveWords.count_valid .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.FiveWords.prepared_start .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Capacity.no_six .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Capacity.long_period .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Capacity.any_window .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Capacity.six_samples_iff .UnconditionalCore
  requireAxis ``SeedCore.L2_HistoryCoding240.Switch.one_angle .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Switch.one_angle_ray .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Switch.four_loose .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Switch.changed_interval .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Switch.two_switch_bound .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Switch.two_switch_bound .ExternalParameter
  requireAxis ``SeedCore.L2_HistoryCoding240.Switch.no_two_switches .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Switch.no_two_switches .ExternalParameter
  requireAxis ``SeedCore.L2_HistoryCoding240.Switch.memory_limit .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Switch.memory60 .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Switch.only_opposite .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.starts .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.preserve_shapes .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.labels_distinct .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.code_size .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.decode .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.ready .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.sharp60 .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.second_at_quarter .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.second_keeps_time_iff .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.both_opposite .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.write_iff .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.calibrated_writes .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Harmonic.low_impossible .UnconditionalCore
  requireAxis ``SeedCore.L2_HistoryCoding240.Harmonic.degree_sixty .UnconditionalCore
  requireAxis ``SeedCore.L2_HistoryCoding240.Harmonic.trig_threshold_impossible .UnconditionalCore
  requireAxis ``SeedCore.L2_HistoryCoding240.Harmonic.sharp_threshold .UnconditionalCore
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.arbitrary_tick .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.arbitrary_tick .ExternalParameter
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.transfer_shapes .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.calibrated_read .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.calibrated_read .ExternalParameter
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.calibrated_switch .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.calibrated_quarter .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.calibrated_quarter .ExternalParameter
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.harmonic_bit .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Code.code_from_maxima .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Switch.nonreal_limit .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Switch.opposite_every_order .ConditionalSelection
  requireAxis ``SeedCore.L2_HistoryCoding240.Switch.opposite_of_direction .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.upper_limit .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.upper_length .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.optimum_iff_square .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.best_label .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.observed_minimum .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.same_history_minimum .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Packing.latitude_counts .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.pack_exists .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.all_optima .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Selection.generator_list .UnconditionalCore
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Selection.sixteen .UnconditionalCore
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Selection.generator_iff .UnconditionalCore
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Selection.generator_angle .UnconditionalCore
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.label_inj .UnconditionalCore
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.history_code .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.optimal_range .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.edge_split .UnconditionalCore
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.edge_signature .UnconditionalCore
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.edge_invariants .UnconditionalCore
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.edge_even_counterexample .UnconditionalCore
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.orbit_iff .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.edge_same_history .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.same_orbits .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.edge_same_word .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.raw_amplitude .UnconditionalCore
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.harmonics .UnconditionalCore
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.unique_weights .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.projected_distance .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.stars .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Geometry.vertex_layer .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.image_edge .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.project_turn .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.tetra_degree .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex_degree .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex_minimum .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Degree.vertex_attained .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.degree_of_readout .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Moves.reversible .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Moves.directions_commute .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Moves.all_places .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Moves.chart_moves .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Regular.regular_chord .UnconditionalCore
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.actual_moves .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.compare_readouts .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.no_instant_star .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.reachable_states .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.quarter_formula .UnconditionalCore
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.price .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.sharp_cost .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.best_switch .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.SwitchCost.timed_counterexample .UnconditionalCore
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.calibrated_cost .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Selection.least_attainable .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Selection.selected .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Selection.shorter_example .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.realize_code .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.seed_to_histories .ConditionalSelection
  requireAxis ``SeedCore.L2_OptimalPackingAndTetraReadout.Readout.seed_witness .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.graph_phase_reduction .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.connected_phase_reduction .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.loop_factorization .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.gauge_iff_holonomies .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.holonomies_realizable .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.fundamental_count .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.gram_distance .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.edge_live_iff .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.phase_ratio_iff .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.all_signs .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.all_signs .ExternalParameter
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.initial_bijection .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.initial_bijection .ExternalParameter
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.prepared_count .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.prepared_count .ExternalParameter
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.class_count .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.class_count .ExternalParameter
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.box_current_iff .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.box_current_iff .ExternalParameter
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.full_box_classification .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.full_box_classification .ExternalParameter
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.full_box_count .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Phase.full_box_count .ExternalParameter
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.period_two_iff .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.stitch_read .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.sign_counts .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.array_count .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.same_field .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.prepared_iff_masks .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.prepared_iff_masks .ExternalParameter
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.prepared_count_128 .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.prepared_count_128 .ExternalParameter
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.period_two_bound .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.periodic_minimum .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.degree_zero .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.pattern_counts .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.zero_sum_split .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.zero_sum_iff_360 .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.word_distance .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.local_chords .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.six_lengths .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.local_regular_iff .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.regular_at_iff .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.regular_iff_checks .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.bands_irregular .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.one_site_test .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.geometric_split .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.torus_counts .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.four_incident_faces .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.fewest_edges .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.signed_product .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.negative_eq_iff .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.masked_bound .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.witness_count .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.sharp_bound .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.minimum_unbalanced .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.certified_minimum .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.quarter_balanced .UnconditionalCore
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.flat_links .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.overlap_product .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.overlap_minimum .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.prepared_minima .ConditionalSelection
  requireAxis ``SeedCore.L3_GraphPhaseReductionAndFaceSigns.Signs.prepared_minima .ExternalParameter
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Charge.charges .ConditionalSelection
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Charge.uud_udd .ConditionalSelection
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Charge.hypercharge_iff .ConditionalSelection
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Charge.colour_probes .ConditionalSelection
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.equation .UnconditionalCore
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.identify .UnconditionalCore
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.reconstruct .UnconditionalCore
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.noisy_energy .ExternalParameter
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.noisy_energy_sharp .ExternalParameter
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.residual_sharp .ExternalParameter
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.finite_witness .ExternalParameter
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.near_sharp .ExternalParameter
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.ProbeCycle.optimal_coefficients .ExternalParameter
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.dipole_trial .ExternalParameter
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.greenDipole_spec .ExternalParameter
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.greenDipole_minimum .ExternalParameter
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.greenDipole_energy_le .ExternalParameter
  requireAxis ``SeedCore.L5_LinearChargeProbeAndDipoleBounds.Cube.cubic .ExternalParameter
  requireAxis ``SeedCoreV2Registry.Wave31B.module_count .UnconditionalCore
  for n in [``SeedCore.L3_R63Hodge.graphForm_add,
      ``SeedCore.L3_R63Hodge.pair_weight_of_quadratic] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L3_R63Hodge.weightedLinkEnergy_dot,
      ``SeedCore.L3_R63Hodge.weightedLinkEnergy_one,
      ``SeedCore.L3_R63Hodge.weightedLinkEnergy_nonneg,
      ``SeedCore.L3_R63Hodge.weightedLinkEnergy_zero_iff] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L3_R63Hodge.siteWeights_symmetric,
      ``SeedCore.L3_R63Hodge.siteWeights_nonneg,
      ``SeedCore.L3_R63Hodge.siteWeights_pos_on_link,
      ``SeedCore.L3_R63Hodge.siteWeights_one] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L3_R63Hodge.LcW_siteWeights] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L3_R63Hodge.LcW_one_eq_lap] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L3_R63Hodge.graphForm_siteWeights,
      ``SeedCore.L3_R63Hodge.weightedLinkEnergy_electro,
      ``SeedCore.L3_R63Hodge.weightedLinkEnergy_pairs,
      ``SeedCore.L3_R63Hodge.linkEnergy_pairs] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L3_R63Hodge.LcW_siteWeights_kernel,
      ``SeedCore.L3_R63Hodge.unpinWeighted,
      ``SeedCore.L3_R63Hodge.pinnedWeighted_injective,
      ``SeedCore.L3_R63Hodge.weighted_poisson_iff] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L3_R63Hodge.weighted_energy_split,
      ``SeedCore.L3_R63Hodge.weighted_hodge_decompose,
      ``SeedCore.L3_R63Hodge.weighted_energy_minimum] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_R63Optical.onLinks_surjective,
      ``SeedCore.L5_R63Optical.onLinks_dot,
      ``SeedCore.L5_R63Optical.unitLink_dot,
      ``SeedCore.L5_R63Optical.flux_unitLink_sum,
      ``SeedCore.L5_R63Optical.opticalEntry_apply,
      ``SeedCore.L5_R63Optical.opticalEntry_row_zero] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_R63Optical.LcW_opticalWeights,
      ``SeedCore.L5_R63Optical.opticalEntry_incidence,
      ``SeedCore.L5_R63Optical.opticalWeights_symmetric] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_R63Optical.graphForm_optical,
      ``SeedCore.L5_R63Optical.graphForm_optical_ibp,
      ``SeedCore.L5_R63Optical.optical_pairs_bilinear,
      ``SeedCore.L5_R63Optical.optical_pairs_quadratic,
      ``SeedCore.L5_R63Optical.optical_graph_psd] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_R63Optical.after_coord_ne,
      ``SeedCore.L5_R63Optical.after_eq_of_short,
      ``SeedCore.L5_R63Optical.before_eq_of_short,
      ``SeedCore.L5_R63Optical.opticalWeights_corner,
      ``SeedCore.L5_R63Optical.opticalWeights_corner_reverse,
      ``SeedCore.L5_R63Optical.no_nonneg_optical_form] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_R63Optical.optical_ibp_iff_symmetric,
      ``SeedCore.L5_R63Optical.reciprocalAverage_symmetric,
      ``SeedCore.L5_R63Optical.reciprocalAverage_eq,
      ``SeedCore.L5_R63Optical.flux_form_average,
      ``SeedCore.L5_R63Optical.graphForm_flux_all] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_R63Optical.opticalGauss_electro,
      ``SeedCore.L5_R63Optical.opticalEnergy_graph,
      ``SeedCore.L5_R63Optical.opticalEnergy_electro,
      ``SeedCore.L5_R63Optical.shadowEnergy_graph,
      ``SeedCore.L5_R63Optical.graphShadow_iter,
      ``SeedCore.L5_R63Optical.flux_sub_electro,
      ``SeedCore.L5_R63Optical.optical_hodge_split] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_R63Optical.stateWeights_symmetric,
      ``SeedCore.L5_R63Optical.LcW_state_A,
      ``SeedCore.L5_R63Optical.LcW_state_E,
      ``SeedCore.L5_R63Optical.graphForm_state,
      ``SeedCore.L5_R63Optical.opticalEnergy_state,
      ``SeedCore.L5_R63Optical.shadowEnergy_state] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_R63Optical.LcW_massWeights,
      ``SeedCore.L5_R63Optical.massWeights_balance,
      ``SeedCore.L5_R63Optical.graphForm_mass_balance,
      ``SeedCore.L5_R63Optical.opticalDynamics_graph_iff,
      ``SeedCore.L5_R63Optical.graphEnergy_conserved,
      ``SeedCore.L5_R63Optical.stateForm_yee_invariant,
      ``SeedCore.L5_R63Optical.graph_eigenmode_dynamics] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_R63Optical.vacuum_component,
      ``SeedCore.L5_R63Optical.vacuum_scalar_iff,
      ``SeedCore.L5_R63Optical.optical_form_zero_iff,
      ``SeedCore.L5_R63Optical.opticalCurlB_zero_iff,
      ``SeedCore.L5_R63Optical.optical_kernel_hodge] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_R63Optical.weightedLinkEnergy_polarized,
      ``SeedCore.L5_R63Optical.opticalCurlB_component,
      ``SeedCore.L5_R63Optical.opticalCurlB_polarized_self,
      ``SeedCore.L5_R63Optical.opticalCurlB_polarized_other,
      ``SeedCore.L5_R63Optical.polarized_reduction_iff,
      ``SeedCore.L5_R63Optical.graphForm_polarized,
      ``SeedCore.L5_R63Optical.transverseW_positive,
      ``SeedCore.L5_R63Optical.opticalEnergy_polarized,
      ``SeedCore.L5_R63Optical.shadowEnergy_polarized] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_R63Optical.axisBlocks_nonneg,
      ``SeedCore.L5_R63Optical.LcW_axisBlocks,
      ``SeedCore.L5_R63Optical.axisBlocks_exact,
      ``SeedCore.L5_R63Optical.nonneg_form_iff_no_mixed,
      ``SeedCore.L5_R63Optical.positive_medium_nonneg_iff,
      ``SeedCore.L5_R63Optical.positive_magnetic_energy_iff] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_R63Optical.axial_after,
      ``SeedCore.L5_R63Optical.axial_polarization_iff,
      ``SeedCore.L5_R63Optical.axial_curl,
      ``SeedCore.L5_R63Optical.axial_full_LcW,
      ``SeedCore.L5_R63Optical.axial_positive_reduction,
      ``SeedCore.L5_R63Optical.axial_gauss,
      ``SeedCore.L5_R63Optical.axial_gauss_iff,
      ``SeedCore.L5_R63Optical.axial_LcW,
      ``SeedCore.L5_R63Optical.scalarForce_axial] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_R63Optical.axial_dynamics_iff,
      ``SeedCore.L5_R63Optical.axial_yee_step,
      ``SeedCore.L5_R63Optical.axial_yee_iter] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_R63Optical.demoIndex_eval,
      ``SeedCore.L5_R63Optical.demo_medium,
      ``SeedCore.L5_R63Optical.demo_axial,
      ``SeedCore.L5_R63Optical.demo_scalar_eigen,
      ``SeedCore.L5_R63Optical.demo_full_eigen,
      ``SeedCore.L5_R63Optical.demo_no_nonnegative_graph,
      ``SeedCore.L5_R63Optical.demo_weighted_norm,
      ``SeedCore.L5_R63Optical.demo_graph_value,
      ``SeedCore.L5_R63Optical.demo_energies,
      ``SeedCore.L5_R63Optical.demo_yee_iter,
      ``SeedCore.L5_R63Optical.demo_negative_corner,
      ``SeedCore.L5_R63Optical.demo_continuous,
      ``SeedCore.L5_R63Optical.optical_cube_witness] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_HopfEmbedding.frame_su2,
      ``SeedCore.L5_HopfEmbedding.frame_columns,
      ``SeedCore.L5_HopfEmbedding.higgs_in_frame,
      ``SeedCore.L5_HopfEmbedding.projector_in_frame,
      ``SeedCore.L5_HopfEmbedding.hopf_in_frame,
      ``SeedCore.L5_HopfEmbedding.hopf_conjugate,
      ``SeedCore.L5_HopfEmbedding.diag₂_mul,
      ``SeedCore.L5_HopfEmbedding.frame_conjugate_mul] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_HopfEmbedding.embedCircle_injective,
      ``SeedCore.L5_HopfEmbedding.embedCircle_exp,
      ``SeedCore.L5_HopfEmbedding.hopf_eq_iff_mod,
      ``SeedCore.L5_HopfEmbedding.hopf_add,
      ``SeedCore.L5_HopfEmbedding.hopf_adj,
      ``SeedCore.L5_HopfEmbedding.hopf_su2,
      ``SeedCore.L5_HopfEmbedding.diagonal_stabilizer,
      ``SeedCore.L5_HopfEmbedding.adj_higgs_frame,
      ``SeedCore.L5_HopfEmbedding.stabilizer_iff,
      ``SeedCore.L5_HopfEmbedding.embedCircle_range,
      ``SeedCore.L5_HopfEmbedding.generator_massless] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_HopfEmbedding.actPair_mul,
      ``SeedCore.L5_HopfEmbedding.actPair_one,
      ``SeedCore.L5_HopfEmbedding.actSpinor_mul,
      ``SeedCore.L5_HopfEmbedding.actSpinor_one,
      ``SeedCore.L5_HopfEmbedding.mixPair_apply,
      ``SeedCore.L5_HopfEmbedding.mix_as_iso,
      ``SeedCore.L5_HopfEmbedding.unmixPair_mixPair,
      ``SeedCore.L5_HopfEmbedding.mixPair_unmixPair,
      ``SeedCore.L5_HopfEmbedding.unmix_mix,
      ``SeedCore.L5_HopfEmbedding.mix_unmix,
      ``SeedCore.L5_HopfEmbedding.actPair_between,
      ``SeedCore.L5_HopfEmbedding.actPair_mixPair,
      ``SeedCore.L5_HopfEmbedding.actSpinor_mix,
      ``SeedCore.L5_HopfEmbedding.mixPair_add,
      ``SeedCore.L5_HopfEmbedding.mixPair_sub,
      ``SeedCore.L5_HopfEmbedding.mixPair_smul,
      ``SeedCore.L5_HopfEmbedding.mixPair_pauli,
      ``SeedCore.L5_HopfEmbedding.mixPair_sum] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_HopfEmbedding.jrInner_adj,
      ``SeedCore.L5_HopfEmbedding.jrInner_unitary,
      ``SeedCore.L5_HopfEmbedding.jrInner_mix,
      ``SeedCore.L5_HopfEmbedding.jrDensity_mix,
      ``SeedCore.L5_HopfEmbedding.decomposition,
      ``SeedCore.L5_HopfEmbedding.join_inj] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_HopfEmbedding.embed_eq_iff_mod,
      ``SeedCore.L5_HopfEmbedding.embed_stabilizes,
      ``SeedCore.L5_HopfEmbedding.residual_stabilizes,
      ``SeedCore.L5_HopfEmbedding.residual_surjective,
      ``SeedCore.L5_HopfEmbedding.embed_surjective] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_HopfEmbedding.residual_join,
      ``SeedCore.L5_HopfEmbedding.residual_seed,
      ``SeedCore.L5_HopfEmbedding.embed_gauge,
      ``SeedCore.L5_HopfEmbedding.jr_gauge] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_HopfEmbedding.plaquette_embed,
      ``SeedCore.L5_HopfEmbedding.wilsonAction_embed,
      ``SeedCore.L5_HopfEmbedding.tHooftInner_embed,
      ``SeedCore.L5_HopfEmbedding.tHooftPhase_embed,
      ``SeedCore.L5_HopfEmbedding.tHooftCharge_embed] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_HopfEmbedding.forward_frame,
      ``SeedCore.L5_HopfEmbedding.backward_frame,
      ``SeedCore.L5_HopfEmbedding.jrCovDiff_joinPair,
      ``SeedCore.L5_HopfEmbedding.jrWeylKin_joinPair,
      ``SeedCore.L5_HopfEmbedding.jrWilsonLap_joinPair,
      ``SeedCore.L5_HopfEmbedding.jrCovDiff_conjugacy,
      ``SeedCore.L5_HopfEmbedding.jrWilsonLap_conjugacy] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_HopfEmbedding.mix_smul,
      ``SeedCore.L5_HopfEmbedding.mix_add,
      ``SeedCore.L5_HopfEmbedding.embedCircle_closed] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_HopfEmbedding.edge_entry,
      ``SeedCore.L5_HopfEmbedding.parallel_edge_iff,
      ``SeedCore.L5_HopfEmbedding.pole_unit,
      ``SeedCore.L5_HopfEmbedding.frame_pole,
      ``SeedCore.L5_HopfEmbedding.frame_pole_act,
      ``SeedCore.L5_HopfEmbedding.localJoin_gauge,
      ``SeedCore.L5_HopfEmbedding.localEmbed_const,
      ``SeedCore.L5_HopfEmbedding.localEmbed_gauge] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_HopfEmbedding.parallel_iff_reconstruction,
      ``SeedCore.L5_HopfEmbedding.tHooftInner_local,
      ``SeedCore.L5_HopfEmbedding.unit_entry_diagonal,
      ``SeedCore.L5_HopfEmbedding.parallel_edge_iff_norm,
      ``SeedCore.L5_HopfEmbedding.projection_exact_iff,
      ``SeedCore.L5_HopfEmbedding.localEmbed_su2,
      ``SeedCore.L5_HopfEmbedding.localEmbed_exists_iff] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_HopfEmbedding.local_transport,
      ``SeedCore.L5_HopfEmbedding.jrCovDiff_local,
      ``SeedCore.L5_HopfEmbedding.jrWilsonLap_local] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRChiralReduction.chiralDW_explicit,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_join,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_conjugacy] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRChiralReduction.chiralDW_zero,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_zero,
      ``SeedCore.L5_JRChiralReduction.diracWilsonH_neg_potential,
      ``SeedCore.L5_JRChiralReduction.diracWilsonCurrent_neg_potential,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_zero_negA] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRChiralReduction.chiralDW_eq_real_iff,
      ``SeedCore.L5_JRChiralReduction.real_split_iff,
      ``SeedCore.L5_JRChiralReduction.real_operator_split_iff] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRChiralReduction.axialField_sq,
      ``SeedCore.L5_JRChiralReduction.axialField_linear,
      ``SeedCore.L5_JRChiralReduction.diracWilsonH_anticomm_axial,
      ``SeedCore.L5_JRChiralReduction.chiralDW_sq,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_sq_join,
      ``SeedCore.L5_JRChiralReduction.chiralDW_local_continuity] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRChiralReduction.scalarYukawaH_join,
      ``SeedCore.L5_JRChiralReduction.chiral_scalar_iff] do
    requireAxis n .ConditionalSelection
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRChiralReduction.actSpinor_apply,
      ``SeedCore.L5_JRChiralReduction.actSpinor_add,
      ``SeedCore.L5_JRChiralReduction.actSpinor_smul,
      ``SeedCore.L5_JRChiralReduction.jrInner_add,
      ``SeedCore.L5_JRChiralReduction.jrInner_smul,
      ``SeedCore.L5_JRChiralReduction.jrInner_sum,
      ``SeedCore.L5_JRChiralReduction.onSpin_comm,
      ``SeedCore.L5_JRChiralReduction.jrInner_tensor_adj,
      ``SeedCore.L5_JRChiralReduction.betaSpin_linear,
      ``SeedCore.L5_JRChiralReduction.axial_linear,
      ``SeedCore.L5_JRChiralReduction.betaSpin_hermitian,
      ``SeedCore.L5_JRChiralReduction.axial_hermitian,
      ``SeedCore.L5_JRChiralReduction.jrInner_self,
      ``SeedCore.L5_JRChiralReduction.jrDensity_scale,
      ``SeedCore.L5_JRChiralReduction.jrDensity_nonneg,
      ``SeedCore.L5_JRChiralReduction.jrTotalNorm_pos] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_JRChiralReduction.jrDiracH_sq,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_norm_identity,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_gap,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_no_zero_mode] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRChiralReduction.rightPhase_inverse,
      ``SeedCore.L5_JRChiralReduction.rightPhase_inner,
      ``SeedCore.L5_JRChiralReduction.polar_mass,
      ``SeedCore.L5_JRChiralReduction.chiralDW_phase_defect,
      ``SeedCore.L5_JRChiralReduction.chiralDW_no_Wilson,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_massless_rotated] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRChiralReduction.dw_zero_input,
      ``SeedCore.L5_JRChiralReduction.chiralDW_zero_input,
      ``SeedCore.L5_JRChiralReduction.pure_branches,
      ``SeedCore.L5_JRChiralReduction.jrDiracH_local,
      ``SeedCore.L5_JRChiralReduction.parallel_operator] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRChiralReduction.realSplitAt_of_degenerate,
      ``SeedCore.L5_JRChiralReduction.oneSite_hamiltonian,
      ``SeedCore.L5_JRChiralReduction.oneSite_square,
      ``SeedCore.L5_JRChiralReduction.oneSite_JR_square,
      ``SeedCore.L5_JRChiralReduction.realSplitAt_forces,
      ``SeedCore.L5_JRChiralReduction.real_split_one_site_iff] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRChiralReduction.twoSites_before,
      ``SeedCore.L5_JRChiralReduction.twoSites_twice,
      ``SeedCore.L5_JRChiralReduction.twoSites_hamiltonian,
      ``SeedCore.L5_JRChiralReduction.twoSites_square,
      ``SeedCore.L5_JRChiralReduction.twoSites_JR_square,
      ``SeedCore.L5_JRChiralReduction.alternatingSpin_ne,
      ``SeedCore.L5_JRChiralReduction.alternatingSpin_eigen,
      ``SeedCore.L5_JRChiralReduction.twoSites_spectral,
      ``SeedCore.L5_JRChiralReduction.twoSites_forces] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRChiralReduction.real_split_all_grids_iff] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRCurrent.hop_linear,
      ``SeedCore.L5_JRCurrent.hop_adj,
      ``SeedCore.L5_JRCurrent.jrBond_adj,
      ``SeedCore.L5_JRCurrent.jrBond_linear,
      ``SeedCore.L5_JRCurrent.jrBond_gauge,
      ``SeedCore.L5_JRCurrent.onsite_im_zero,
      ``SeedCore.L5_JRCurrent.jrDiracH_hopping,
      ``SeedCore.L5_JRCurrent.jrInner_hopping,
      ``SeedCore.L5_JRCurrent.jrEnergy_decomp,
      ``SeedCore.L5_JRCurrent.jrEnergy_replace,
      ``SeedCore.L5_JRCurrent.jrEnergy_link_deriv] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRCurrent.turn_zero,
      ``SeedCore.L5_JRCurrent.turn_one,
      ``SeedCore.L5_JRCurrent.turn_hopf,
      ``SeedCore.L5_JRCurrent.jrBond_turn_deriv,
      ``SeedCore.L5_JRCurrent.jrCurrent_eval,
      ``SeedCore.L5_JRCurrent.jrNumber_eval,
      ``SeedCore.L5_JRCurrent.jrCurrent_linear,
      ``SeedCore.L5_JRCurrent.jrEnergy_current,
      ``SeedCore.L5_JRCurrent.jrEnergy_number,
      ``SeedCore.L5_JRCurrent.jrBond_hopf_deriv] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRCurrent.jrCharge_eq_axis,
      ``SeedCore.L5_JRCurrent.jrEnergy_charge,
      ``SeedCore.L5_JRCurrent.embed_bump,
      ``SeedCore.L5_JRCurrent.jrEnergy_bump] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRCurrent.jrCurrent_gauge,
      ``SeedCore.L5_JRCurrent.jrNumber_gauge,
      ``SeedCore.L5_JRCurrent.jrCharge_residual] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRCurrent.jrNumber_continuity,
      ``SeedCore.L5_JRCurrent.onsite_torque,
      ``SeedCore.L5_JRCurrent.jrCurrent_ward,
      ``SeedCore.L5_JRCurrent.jrCurrent_stabilizer_continuity,
      ``SeedCore.L5_JRCurrent.jrCharge_continuity] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRCurrent.onSpin_mix,
      ``SeedCore.L5_JRCurrent.jrChargeDensity_mix,
      ``SeedCore.L5_JRCurrent.jrBond_diag,
      ``SeedCore.L5_JRCurrent.bondAt_join,
      ``SeedCore.L5_JRCurrent.weighted_link_current] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRCurrent.jrCurrent_diag,
      ``SeedCore.L5_JRCurrent.jrNumber_join,
      ``SeedCore.L5_JRCurrent.jrAxis_join,
      ``SeedCore.L5_JRCurrent.jrCharge_join,
      ``SeedCore.L5_JRCurrent.jrCharge_twoSpecies,
      ``SeedCore.L5_JRCurrent.jrEnergy_variation_twoSpecies,
      ``SeedCore.L5_JRCurrent.currents_all_fields] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRCurrent.jrEnergy_join,
      ``SeedCore.L5_JRCurrent.jrEnergy_twoSpecies,
      ``SeedCore.L5_JRCurrent.jrGauss_twoSpecies,
      ``SeedCore.L5_JRCurrent.currents_gauge_join] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRCurrent.jrBond_all,
      ``SeedCore.L5_JRCurrent.mixedCoeff_same,
      ``SeedCore.L5_JRCurrent.jrCurrent_all_generators,
      ``SeedCore.L5_JRCurrent.massless_current] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRCurrent.generator_unit_axis,
      ``SeedCore.L5_JRCurrent.turn_su2,
      ``SeedCore.L5_JRCurrent.turn_tangent,
      ``SeedCore.L5_JRCurrent.jrCurrent_SU2_path] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRCurrent.current_zero_input,
      ``SeedCore.L5_JRCurrent.pure_currents,
      ``SeedCore.L5_JRCurrent.currents_local] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_JRCurrent.projectedPhase_zero,
      ``SeedCore.L5_JRCurrent.projectedPhase_unitary,
      ``SeedCore.L5_JRCurrent.projectedPhase_both,
      ``SeedCore.L5_JRCurrent.jrBond_projected_deriv,
      ``SeedCore.L5_JRCurrent.jrEnergy_projected,
      ``SeedCore.L5_JRCurrent.jrCurrent_projectors,
      ``SeedCore.L5_JRCurrent.jrEnergy_two_phases,
      ``SeedCore.L5_JRCurrent.projectedPhase_hopf] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_EmbeddedJRMaxwell.SpinDeriv.linear,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.act,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.unitary_iff,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.mix_iff,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrEvolution_iff] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_EmbeddedJRMaxwell.embeddedJRMaxwell_iff_twoSpecies,
      ``SeedCore.L5_EmbeddedJRMaxwell.embeddedJRMaxwell_iff_all_fields,
      ``SeedCore.L5_EmbeddedJRMaxwell.embedded_single_iff,
      ``SeedCore.L5_EmbeddedJRMaxwell.liftState_injective,
      ``SeedCore.L5_EmbeddedJRMaxwell.restricted_global] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_EmbeddedJRMaxwell.jrGauss_lift,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrTotalNorm_lift,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrTotalEnergy_lift,
      ``SeedCore.L5_EmbeddedJRMaxwell.lift_oneFlow_iff,
      ``SeedCore.L5_EmbeddedJRMaxwell.lifted_flow_unique] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_EmbeddedJRMaxwell.SpinDeriv.inner,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.inner,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrInner_conj,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.observable,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrNumber_rate,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrCurrent_ward_rate,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrCharge_rate,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrCharge_conserved,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrGauss_conserved] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_EmbeddedJRMaxwell.SpinDeriv.iff_vector,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.onSpin,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.add,
      ``SeedCore.L5_EmbeddedJRMaxwell.IsoDeriv.smul,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrDeriv_frozen,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrEnergy_frozen_rate,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrBond_work,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrEnergy_links_rate,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrEnergy_work,
      ``SeedCore.L5_EmbeddedJRMaxwell.emEnergy_differential,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrEM_work,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrCoupledEnergy_conserved] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_EmbeddedJRMaxwell.derivative_prod_iff,
      ``SeedCore.L5_EmbeddedJRMaxwell.chiralSpeed_contDiff,
      ``SeedCore.L5_EmbeddedJRMaxwell.chiralSpeed_iff_embedded,
      ``SeedCore.L5_EmbeddedJRMaxwell.field_bound,
      ``SeedCore.L5_EmbeddedJRMaxwell.chiral_scaled_rate,
      ``SeedCore.L5_EmbeddedJRMaxwell.current_bound,
      ``SeedCore.L5_EmbeddedJRMaxwell.sourceBound_nonneg,
      ``SeedCore.L5_EmbeddedJRMaxwell.scaled_EM_bound] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_EmbeddedJRMaxwell.scaled_norm_on,
      ``SeedCore.L5_EmbeddedJRMaxwell.scaled_bound_forward,
      ``SeedCore.L5_EmbeddedJRMaxwell.scaled_bound_interval,
      ``SeedCore.L5_EmbeddedJRMaxwell.chiralSpeed_exists_Icc,
      ``SeedCore.L5_EmbeddedJRMaxwell.chiralSpeed_unique_Icc,
      ``SeedCore.L5_EmbeddedJRMaxwell.chiralSpeed_global] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_EmbeddedJRMaxwell.embeddedJRMaxwell_global,
      ``SeedCore.L5_EmbeddedJRMaxwell.embeddedJRMaxwell_Cauchy] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_EmbeddedJRMaxwell.jrBranch_norms,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrBranch_zero_iff,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrCoupledEnergy_gauge,
      ``SeedCore.L5_EmbeddedJRMaxwell.embeddedJRMaxwell_gauge] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_EmbeddedJRMaxwell.axialExpectation_bound,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrEnergy_abs_le,
      ``SeedCore.L5_EmbeddedJRMaxwell.jrEM_uniform_bound] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_SeedSelectionHypotheses.norm_shell] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SeedSelectionHypotheses.sine_coefficients,
      ``SeedCore.L5_SeedSelectionHypotheses.parity_samples,
      ``SeedCore.L5_SeedSelectionHypotheses.corner_iff_noExtra,
      ``SeedCore.L5_SeedSelectionHypotheses.massless_iff] do
    requireAxis n .ConditionalSelection
  for n in [``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.symbol,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.noExtra,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.r_pos,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.coefficients] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_SeedSelectionHypotheses.radial_samples,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.quartic,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.vacuum] do
    requireAxis n .ConditionalSelection
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.adj_axis,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.adj_vacuum,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.same_vacua,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.adj_factor,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.distinct_potentials] do
    requireAxis n .ConditionalSelection
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_SeedSelectionHypotheses.center_path,
      ``SeedCore.L5_SeedSelectionHypotheses.color_endpoint,
      ``SeedCore.L5_SeedSelectionHypotheses.bare_on_cell,
      ``SeedCore.L5_SeedSelectionHypotheses.color_not_scalar,
      ``SeedCore.L5_SeedSelectionHypotheses.singlet_of_triplets] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.dirac,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.hypercharge,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.normalization,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.scaled_colors,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.multiplet,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.lattice_phases] do
    requireAxis n .ConditionalSelection
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.operator_cost,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.calibrated_signal] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.charge_class] do
    requireAxis n .ConditionalSelection
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.adj_degree,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.vacuum_spectrum,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.adj_bfm] do
    requireAxis n .ConditionalSelection
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.mass_gap,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.bfm_signs,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.mass_zero,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.mass_positive_iff,
      ``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.mass_strict] do
    requireAxis n .ConditionalSelection
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_SeedSelectionHypotheses.SeedSelectionHypotheses.ext,
      ``SeedCore.L5_SeedSelectionHypotheses.SelectionParameters.raw_symbol,
      ``SeedCore.L5_SeedSelectionHypotheses.SelectionParameters.recover,
      ``SeedCore.L5_SeedSelectionHypotheses.SelectionParameters.realize_injective,
      ``SeedCore.L5_SeedSelectionHypotheses.SelectionParameters.realize_surjective,
      ``SeedCore.L5_SeedSelectionHypotheses.SelectionParameters.realize_bijective] do
    requireAxis n .ConditionalSelection
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_SeedSelectionHypotheses.two_witnesses,
      ``SeedCore.L5_SeedSelectionHypotheses.selection_consequences,
      ``SeedCore.L5_SeedSelectionHypotheses.simultaneous_witnesses] do
    requireAxis n .ConditionalSelection
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_UnifiedArchitecture.oneFlow_restricted,
      ``SeedCore.L7_UnifiedArchitecture.unique_lifted] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_UnifiedArchitecture.lifted_variantB] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_UnifiedArchitecture.selected_real_split,
      ``SeedCore.L7_UnifiedArchitecture.selected_two_grids_iff] do
    requireAxis n .ConditionalSelection
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_UnifiedArchitecture.all_tori] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_UnifiedArchitecture.unified] do
    requireAxis n .ConditionalSelection
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCoreV2Registry.Wave32.module_count] do
    requireAxis n .UnconditionalCore
  IO.println s!"Portal index: {registered.length} registry + {priorities.length} priority = {names.length} proofs, {gates.length} open goals, {reports.length} numerical protocols."

-- Osobny blok zachowuje limit rekurencji przy kontroli wszystkich nowych kart.
set_option maxHeartbeats 0 in
run_cmd do
  for n in [``SeedCore.L5_BPSProfiles.series_expansion,
      ``SeedCore.L5_BPSProfiles.series_analytic,
      ``SeedCore.L5_BPSProfiles.series_hasSum,
      ``SeedCore.L5_BPSProfiles.series_split,
      ``SeedCore.L5_BPSProfiles.series_zero,
      ``SeedCore.L5_BPSProfiles.series_cosh,
      ``SeedCore.L5_BPSProfiles.series_sinh,
      ``SeedCore.L5_BPSProfiles.series_pos] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_BPSProfiles.higgsCoeff_zero,
      ``SeedCore.L5_BPSProfiles.gaugeCoeff_zero,
      ``SeedCore.L5_BPSProfiles.regularW_zero,
      ``SeedCore.L5_BPSProfiles.bpsW_zero,
      ``SeedCore.L5_BPSProfiles.bpsH_zero,
      ``SeedCore.L5_BPSProfiles.regularW_eq,
      ``SeedCore.L5_BPSProfiles.regularW_factor,
      ``SeedCore.L5_BPSProfiles.bpsH_factor] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSProfiles.higgsCoeff_analytic,
      ``SeedCore.L5_BPSProfiles.gaugeCoeff_analytic,
      ``SeedCore.L5_BPSProfiles.regularW_analytic,
      ``SeedCore.L5_BPSProfiles.bpsH_analytic,
      ``SeedCore.L5_BPSProfiles.regularW_continuous,
      ``SeedCore.L5_BPSProfiles.bpsH_continuous] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSProfiles.bpsH_div_tendsto,
      ``SeedCore.L5_BPSProfiles.bpsW_deficit_tendsto,
      ``SeedCore.L5_BPSProfiles.origin_limits,
      ``SeedCore.L5_BPSProfiles.bpsW_tendsto_one_zero,
      ``SeedCore.L5_BPSProfiles.bpsH_deriv_zero,
      ``SeedCore.L5_BPSProfiles.regularW_deriv_zero] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSProfiles.coeff_bounds,
      ``SeedCore.L5_BPSProfiles.profiles_bounds,
      ``SeedCore.L5_BPSProfiles.higgsSlope_eq,
      ``SeedCore.L5_BPSProfiles.regular_first_order,
      ``SeedCore.L5_BPSProfiles.regularW_bounds,
      ``SeedCore.L5_BPSProfiles.slope_bounds,
      ``SeedCore.L5_BPSProfiles.bpsH_strictMono,
      ``SeedCore.L5_BPSProfiles.regularW_strictAnti] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSProfiles.volumeDensity_zero,
      ``SeedCore.L5_BPSProfiles.volumeDensity_bounds,
      ``SeedCore.L5_BPSProfiles.volumeDensity_lt_center,
      ``SeedCore.L5_BPSProfiles.radialEnergy_zero,
      ``SeedCore.L5_BPSProfiles.radialEnergy_deriv,
      ``SeedCore.L5_BPSProfiles.radialEnergy_factor,
      ``SeedCore.L5_BPSProfiles.radialEnergy_bounds,
      ``SeedCore.L5_BPSProfiles.radialEnergy_pos] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSProfiles.volumeDensity_analytic,
      ``SeedCore.L5_BPSProfiles.radialEnergy_analytic,
      ``SeedCore.L5_BPSProfiles.volumeDensity_limit,
      ``SeedCore.L5_BPSProfiles.density_limits] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSProfiles.boundary_regular,
      ``SeedCore.L5_BPSProfiles.boundary_analytic,
      ``SeedCore.L5_BPSProfiles.boundary_zero,
      ``SeedCore.L5_BPSProfiles.boundary_deriv,
      ``SeedCore.L5_BPSProfiles.boundary_strictMono] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSProfiles.interval_energy_exact,
      ``SeedCore.L5_BPSProfiles.core_energy,
      ``SeedCore.L5_BPSProfiles.radialEnergy_integrable,
      ``SeedCore.L5_BPSProfiles.exterior_energy,
      ``SeedCore.L5_BPSProfiles.total_energy,
      ``SeedCore.L5_BPSProfiles.core_plus_exterior] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSProfiles.boundary_factor,
      ``SeedCore.L5_BPSProfiles.core_energy_cubic,
      ``SeedCore.L5_BPSProfiles.core_energy_cubic_limit,
      ``SeedCore.L5_BPSProfiles.normalized_density_zero] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSProfiles.series_deriv_zero,
      ``SeedCore.L5_BPSProfiles.higgsCoeff_deriv_zero,
      ``SeedCore.L5_BPSProfiles.gaugeCoeff_deriv_zero,
      ``SeedCore.L5_BPSProfiles.higher_origin_limits] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSProfiles.higgsCoeff_ode,
      ``SeedCore.L5_BPSProfiles.gaugeCoeff_ode,
      ``SeedCore.L5_BPSProfiles.longitudinal_eq,
      ``SeedCore.L5_BPSProfiles.longitudinal_radial] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSTail.exp_denom_pos,
      ``SeedCore.L5_BPSTail.bpsW_exp_exact,
      ``SeedCore.L5_BPSTail.bpsW_exp_strict_lower,
      ``SeedCore.L5_BPSTail.bpsW_exp_ratio] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSTail.bpsW_exp_best,
      ``SeedCore.L5_BPSTail.bpsW_exp_upper] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSTail.exp_neg_limit,
      ``SeedCore.L5_BPSTail.exp_neg_two_limit,
      ``SeedCore.L5_BPSTail.bpsW_exp_limit,
      ``SeedCore.L5_BPSTail.bpsW_atTop] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSTail.bpsH_deficit,
      ``SeedCore.L5_BPSTail.bpsH_lt_one,
      ``SeedCore.L5_BPSTail.bpsH_deficit_limit,
      ``SeedCore.L5_BPSTail.bpsH_atTop] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSTail.boundary_tail_identity,
      ``SeedCore.L5_BPSTail.tail_gt_coulomb,
      ``SeedCore.L5_BPSTail.tail_coulomb_error,
      ``SeedCore.L5_BPSTail.tail_factor,
      ``SeedCore.L5_BPSTail.tailCoeff_limit,
      ``SeedCore.L5_BPSTail.exterior_second_limit,
      ``SeedCore.L5_BPSTail.boundary_tail_limit,
      ``SeedCore.L5_BPSTail.core_tail_limit] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSTail.bpsW_sq_deficit_lower,
      ``SeedCore.L5_BPSTail.boundary_tail_le_of_one_le,
      ``SeedCore.L5_BPSTail.boundary_bounds,
      ``SeedCore.L5_BPSTail.boundary_tail_le,
      ``SeedCore.L5_BPSTail.tail_integral_bounds] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSTail.localizationRadius_pos,
      ``SeedCore.L5_BPSTail.quantitative_localization,
      ``SeedCore.L5_BPSTail.localization_at_radius] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSTail.correction_strictAnti,
      ``SeedCore.L5_BPSTail.upper_tail_from_profile,
      ``SeedCore.L5_BPSTail.refinedRadius_lower,
      ``SeedCore.L5_BPSTail.refined_localization,
      ``SeedCore.L5_BPSTail.necessary_radius] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSTail.unique_mass_radius,
      ``SeedCore.L5_BPSTail.mass_radius_window,
      ``SeedCore.L5_BPSTail.refined_width_asymptotic,
      ``SeedCore.L5_BPSTail.refined_width_limit] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSTail.massRadius_spec,
      ``SeedCore.L5_BPSTail.massRadius_le_iff,
      ``SeedCore.L5_BPSTail.massRadius_strictAnti,
      ``SeedCore.L5_BPSTail.massRadius_inverse_bounds,
      ``SeedCore.L5_BPSTail.massRadius_error_limit,
      ``SeedCore.L5_BPSTail.massRadius_asymptotic] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSTail.r_mul_bpsW_atTop,
      ``SeedCore.L5_BPSTail.volumeDensity_atTop,
      ``SeedCore.L5_BPSTail.radial_first_moment_diverges] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSTail.radial_vacuum_samples,
      ``SeedCore.L5_BPSTail.radial_invariant,
      ``SeedCore.L5_BPSTail.radial_origin_decay] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ConditionalSelection
  for n in [``SeedCore.L5_BPSTail.radial_higgs_unique,
      ``SeedCore.L5_BPSTail.radial_bps_classification,
      ``SeedCore.L5_BPSTail.radial_bps_unique] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ConditionalSelection
  for n in [``SeedCore.L5_BPSHedgehog.pauli_apply,
      ``SeedCore.L5_BPSHedgehog.pauli_hermOf,
      ``SeedCore.L5_BPSHedgehog.pauli_explicit,
      ``SeedCore.L5_BPSHedgehog.pauli_hermitian,
      ``SeedCore.L5_BPSHedgehog.pauli_traceless,
      ``SeedCore.L5_BPSHedgehog.space_norm_sq,
      ``SeedCore.L5_BPSHedgehog.pauli_sq,
      ``SeedCore.L5_BPSHedgehog.pauli_norm,
      ``SeedCore.L5_BPSHedgehog.pauli_physicalNorm] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_BPSHedgehog.hedgehog_zero,
      ``SeedCore.L5_BPSHedgehog.hedgehog_radial,
      ``SeedCore.L5_BPSHedgehog.hedgehog_as_pauli,
      ``SeedCore.L5_BPSHedgehog.hedgehog_hermitian,
      ``SeedCore.L5_BPSHedgehog.hedgehog_traceless,
      ``SeedCore.L5_BPSHedgehog.higgs_vector_norm,
      ``SeedCore.L5_BPSHedgehog.hedgehog_sq,
      ``SeedCore.L5_BPSHedgehog.hedgehog_norm,
      ``SeedCore.L5_BPSHedgehog.hedgehog_physicalNorm,
      ``SeedCore.L5_BPSHedgehog.hedgehog_eq_zero_iff] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSHedgehog.hedgehog_norm_at_infty,
      ``SeedCore.L5_BPSHedgehog.hedgehog_physicalNorm_at_infty] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSHedgehog.space_norm_sq_analytic,
      ``SeedCore.L5_BPSHedgehog.higgsCoeff_space_analytic,
      ``SeedCore.L5_BPSHedgehog.hedgehog_analytic,
      ``SeedCore.L5_BPSHedgehog.hedgehog_continuous,
      ``SeedCore.L5_BPSHedgehog.hedgehog_tendsto_zero,
      ``SeedCore.L5_BPSHedgehog.hedgehog_fderiv_zero] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSHedgehog.hedgehog_on_ray,
      ``SeedCore.L5_BPSHedgehog.hedgehog_direction,
      ``SeedCore.L5_BPSHedgehog.hedgehog_on_ray_limit] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSHedgehog.pauli_blochPoint,
      ``SeedCore.L5_BPSHedgehog.blochPoint_norm,
      ``SeedCore.L5_BPSHedgehog.hedgehog_bloch_ray,
      ``SeedCore.L5_BPSHedgehog.hedgehog_bloch_limit] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSHedgehog.pointLift_rightInverse,
      ``SeedCore.L5_BPSHedgehog.pointLift_spec,
      ``SeedCore.L5_BPSHedgehog.hedgehog_unit_seed,
      ``SeedCore.L5_BPSHedgehog.hedgehogSeed_spec,
      ``SeedCore.L5_BPSHedgehog.hedgehog_fiber,
      ``SeedCore.L5_BPSHedgehog.hedgehog_eigen_seed] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSHedgehog.hedgehog_adjoint_potential] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSHedgehog.density3D_zero,
      ``SeedCore.L5_BPSHedgehog.density3D_center_max,
      ``SeedCore.L5_BPSHedgehog.density3D_analytic,
      ``SeedCore.L5_BPSHedgehog.density3D_integrable] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSHedgehog.integral_radial_3D,
      ``SeedCore.L5_BPSHedgehog.density3D_shell,
      ``SeedCore.L5_BPSHedgehog.density3D_total,
      ``SeedCore.L5_BPSHedgehog.density3D_ball,
      ``SeedCore.L5_BPSHedgehog.density3D_closedBall,
      ``SeedCore.L5_BPSHedgehog.density3D_exterior] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSHedgehog.localization_3D,
      ``SeedCore.L5_BPSHedgehog.exterior_3D_limit] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSConnection.crossAxis_apply,
      ``SeedCore.L5_BPSConnection.radial_linear_derivative] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_BPSConnection.higgsVector_analytic,
      ``SeedCore.L5_BPSConnection.connectionVector_analytic,
      ``SeedCore.L5_BPSConnection.connectionVector_radial,
      ``SeedCore.L5_BPSConnection.connectionVector_zero,
      ``SeedCore.L5_BPSConnection.higgsVector_deriv,
      ``SeedCore.L5_BPSConnection.connectionVector_deriv] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSConnection.covariantVector_tensor,
      ``SeedCore.L5_BPSConnection.magneticVector_tensor,
      ``SeedCore.L5_BPSConnection.bogomolny_vector,
      ``SeedCore.L5_BPSConnection.magneticVector_zero,
      ``SeedCore.L5_BPSConnection.radialTensor_norm_sq,
      ``SeedCore.L5_BPSConnection.covariantVector_norm_sq] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSConnection.generator_apply,
      ``SeedCore.L5_BPSConnection.generator_to_pauli,
      ``SeedCore.L5_BPSConnection.pauli_commutator,
      ``SeedCore.L5_BPSConnection.generator_pauli_commutator,
      ``SeedCore.L5_BPSConnection.generator_commutator,
      ``SeedCore.L5_BPSConnection.axisDeriv_comp_linear] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSConnection.connection_su2,
      ``SeedCore.L5_BPSConnection.connection_analytic,
      ``SeedCore.L5_BPSConnection.connection_zero,
      ``SeedCore.L5_BPSConnection.hedgehog_pauli_vector,
      ``SeedCore.L5_BPSConnection.covariantHiggs_eq,
      ``SeedCore.L5_BPSConnection.curvature_eq,
      ``SeedCore.L5_BPSConnection.magneticField_eq,
      ``SeedCore.L5_BPSConnection.bogomolny_3D,
      ``SeedCore.L5_BPSConnection.magneticField_zero] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSConnection.fieldDensity_eq,
      ``SeedCore.L5_BPSConnection.fieldDensity_to_radial,
      ``SeedCore.L5_BPSConnection.fieldMass_eq,
      ``SeedCore.L5_BPSConnection.fieldMass_total,
      ``SeedCore.L5_BPSConnection.fieldMass_ball] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSConnection.fieldMass_localization] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSConnection.fieldMass_zero] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSConnection.axisDeriv_comm,
      ``SeedCore.L5_BPSConnection.bianchi_3D,
      ``SeedCore.L5_BPSConnection.gaugeDeriv_comm,
      ``SeedCore.L5_BPSConnection.adjointHiggs_analytic,
      ``SeedCore.L5_BPSConnection.bogomolny_antihermitian,
      ``SeedCore.L5_BPSConnection.curvature_swap,
      ``SeedCore.L5_BPSConnection.curvature_diag] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSConnection.higgs_equation_3D,
      ``SeedCore.L5_BPSConnection.yangMills_equation_3D] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSConnection.radialTensor_normal,
      ``SeedCore.L5_BPSConnection.normalMagnetic_eq,
      ``SeedCore.L5_BPSConnection.pauli_pairing,
      ``SeedCore.L5_BPSConnection.fluxDensity_eq,
      ``SeedCore.L5_BPSConnection.sphere_measure,
      ``SeedCore.L5_BPSConnection.surfaceFlux_eq,
      ``SeedCore.L5_BPSConnection.mass_equals_flux,
      ``SeedCore.L5_BPSConnection.surfaceFlux_limit] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSConnection.monopole_regular,
      ``SeedCore.L5_BPSConnection.monopole_spatialMass,
      ``SeedCore.L5_BPSConnection.monopole_spatialDefect] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSConnection.spatialMagnetic_contDiff,
      ``SeedCore.L5_BPSConnection.spatialGradient_continuous,
      ``SeedCore.L5_BPSConnection.spatialCurrent_contDiff,
      ``SeedCore.L5_BPSConnection.spatialBianchi,
      ``SeedCore.L5_BPSConnection.spatialCurrent_divergence,
      ``SeedCore.L5_BPSConnection.spatial_bogomolny_identity,
      ``SeedCore.L5_BPSConnection.spatialDefect_nonneg,
      ``SeedCore.L5_BPSConnection.spatialDefect_eq_zero_iff,
      ``SeedCore.L5_BPSConnection.spatialMass_continuous,
      ``SeedCore.L5_BPSConnection.spatialDefect_continuous] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSConnection.spatialCurvature_matrix,
      ``SeedCore.L5_BPSConnection.spatialGradient_matrix,
      ``SeedCore.L5_BPSConnection.pauli_pairing_general,
      ``SeedCore.L5_BPSConnection.spatialCurrent_matrix,
      ``SeedCore.L5_BPSConnection.spatialMass_matrix] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSMinimum3D.cutoff_limit,
      ``SeedCore.L5_BPSMinimum3D.profileEnergy_ge_one,
      ``SeedCore.L5_BPSMinimum3D.regular_profile_eq,
      ``SeedCore.L5_BPSMinimum3D.regular_admissible,
      ``SeedCore.L5_BPSMinimum3D.regular_profile_energy,
      ``SeedCore.L5_BPSMinimum3D.regular_radial_minimum,
      ``SeedCore.L5_BPSMinimum3D.fieldMass_le_profileEnergy] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSMinimum3D.profileSlope_abs_le,
      ``SeedCore.L5_BPSMinimum3D.profileSlope_integrable,
      ``SeedCore.L5_BPSMinimum3D.profileSlope_total,
      ``SeedCore.L5_BPSMinimum3D.profileEnergy_gap,
      ``SeedCore.L5_BPSMinimum3D.profileEnergy_eq_iff_pointwise,
      ``SeedCore.L5_BPSMinimum3D.profileEnergy_eq_iff_bps] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSMinimum3D.profileEnergy_rigidity,
      ``SeedCore.L5_BPSMinimum3D.profileEnergy_strict_of_positive,
      ``SeedCore.L5_BPSMinimum3D.profileEnergy_unique_positive,
      ``SeedCore.L5_BPSMinimum3D.profileDensity_neg,
      ``SeedCore.L5_BPSMinimum3D.negative_radial_witness,
      ``SeedCore.L5_BPSMinimum3D.profileDensity_eq_of_unit,
      ``SeedCore.L5_BPSMinimum3D.minimizer_core_energy] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSMinimum3D.sphericalLayer_continuous,
      ``SeedCore.L5_BPSMinimum3D.sphereCurrent_continuous,
      ``SeedCore.L5_BPSMinimum3D.cartesianDiv_continuous,
      ``SeedCore.L5_BPSMinimum3D.continuous_ball_integrable,
      ``SeedCore.L5_BPSMinimum3D.polar_integral,
      ``SeedCore.L5_BPSMinimum3D.polar_ball,
      ``SeedCore.L5_BPSMinimum3D.gauss_ball] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_BPSMinimum3D.spatialDefect_le,
      ``SeedCore.L5_BPSMinimum3D.spatialDefect_integrable,
      ``SeedCore.L5_BPSMinimum3D.spatial_ball_identity,
      ``SeedCore.L5_BPSMinimum3D.spatialFlux_tendsto] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSMinimum3D.spatial_energy_gap,
      ``SeedCore.L5_BPSMinimum3D.spatial_energy_lower,
      ``SeedCore.L5_BPSMinimum3D.spatial_energy_eq_iff] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSMinimum3D.monopole_spatialFlux,
      ``SeedCore.L5_BPSMinimum3D.monopole_flux_sector,
      ``SeedCore.L5_BPSMinimum3D.monopole_spatialEnergy,
      ``SeedCore.L5_BPSMinimum3D.monopole_minimum_3D,
      ``SeedCore.L5_BPSMinimum3D.spatial_energy_strict] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ConditionalSelection
  for n in [``SeedCore.L5_BPSMinimum3D.radialEnergy_split,
      ``SeedCore.L5_BPSMinimum3D.energy_equipartition,
      ``SeedCore.L5_BPSMinimum3D.integrated_equipartition] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSMinimum3D.dilate_deriv,
      ``SeedCore.L5_BPSMinimum3D.dilation_split,
      ``SeedCore.L5_BPSMinimum3D.dilatedEnergy_factor,
      ``SeedCore.L5_BPSMinimum3D.dilatedEnergy_integrable,
      ``SeedCore.L5_BPSMinimum3D.scaleEnergy_eq,
      ``SeedCore.L5_BPSMinimum3D.scaleEnergy_eq_integrals,
      ``SeedCore.L5_BPSMinimum3D.derrick_radius,
      ``SeedCore.L5_BPSMinimum3D.scaleEnergy_gap,
      ``SeedCore.L5_BPSMinimum3D.scaleEnergy_strict_min,
      ``SeedCore.L5_BPSMinimum3D.dilated_core_energy] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSMinimum3D.scaleFields_regular,
      ``SeedCore.L5_BPSMinimum3D.scaleFields_gradient,
      ``SeedCore.L5_BPSMinimum3D.scaleFields_magnetic,
      ``SeedCore.L5_BPSMinimum3D.scaleFields_flux,
      ``SeedCore.L5_BPSMinimum3D.scaleFields_mass,
      ``SeedCore.L5_BPSMinimum3D.scaled_monopole_sector] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSMinimum3D.scaled_monopole_energy,
      ``SeedCore.L5_BPSMinimum3D.scaled_monopole_gap,
      ``SeedCore.L5_BPSMinimum3D.scaled_monopole_bps_iff,
      ``SeedCore.L5_BPSMinimum3D.scaled_monopole_ball,
      ``SeedCore.L5_BPSMinimum3D.scaled_monopole_threshold] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSMinimum3D.translate_regular,
      ``SeedCore.L5_BPSMinimum3D.translate_gradient,
      ``SeedCore.L5_BPSMinimum3D.translate_magnetic,
      ``SeedCore.L5_BPSMinimum3D.translate_mass,
      ``SeedCore.L5_BPSMinimum3D.translate_defect,
      ``SeedCore.L5_BPSMinimum3D.translate_energy,
      ``SeedCore.L5_BPSMinimum3D.translate_sector,
      ``SeedCore.L5_BPSMinimum3D.translate_setIntegral] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSMinimum3D.translated_center,
      ``SeedCore.L5_BPSMinimum3D.translated_ball,
      ``SeedCore.L5_BPSMinimum3D.translated_exterior,
      ``SeedCore.L5_BPSMinimum3D.translated_threshold,
      ``SeedCore.L5_BPSMinimum3D.no_fixed_ball_for_minimizers] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSMinimum3D.volumeDensity_deriv,
      ``SeedCore.L5_BPSMinimum3D.volumeDensity_strictAnti,
      ``SeedCore.L5_BPSMinimum3D.shellValue_pos,
      ``SeedCore.L5_BPSMinimum3D.shellValue_strictAnti,
      ``SeedCore.L5_BPSMinimum3D.mass_superlevel,
      ``SeedCore.L5_BPSMinimum3D.mass_level] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSMinimum3D.mass_comparison,
      ``SeedCore.L5_BPSMinimum3D.mass_le_centered_ball,
      ``SeedCore.L5_BPSMinimum3D.mass_eq_centered_ball_iff] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSMinimum3D.massRadius_3D,
      ``SeedCore.L5_BPSMinimum3D.massRadius_ball,
      ``SeedCore.L5_BPSMinimum3D.minimum_core_volume,
      ``SeedCore.L5_BPSMinimum3D.minimum_core_unique] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSMinimum3D.core_volume_formula,
      ``SeedCore.L5_BPSMinimum3D.massRadius_limit,
      ``SeedCore.L5_BPSMinimum3D.core_volume_asymptotic] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSLocalization.fieldMass_first_moment_diverges] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSLocalization.fieldMass_refined,
      ``SeedCore.L5_BPSLocalization.fieldMass_unique_radius] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSLocalization.dilated_localization] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSLocalization.stationary_localization] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSLocalization.stationary_second_order] do
    requireAxis n .SeparateGaugeSector
  for n in [``SeedCore.L5_BPSLocalization.radial_minimizer_threshold] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_BPSLocalization.stationary_minimum] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ConditionalSelection
  for n in [``SeedCore.L5_BPSLocalization.stationary_optimal_core,
      ``SeedCore.L5_BPSLocalization.stationary_derrick] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_SO4Lie.mem_so4,
      ``SeedCore.L5_SO4Lie.mem_su2,
      ``SeedCore.L5_SO4Lie.mem_su2_iff_hermitian,
      ``SeedCore.L5_SO4Lie.rotation_mem,
      ``SeedCore.L5_SO4Lie.rotation_read,
      ``SeedCore.L5_SO4Lie.spin_mem,
      ``SeedCore.L5_SO4Lie.spin_read] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Lie.rotation_bracket,
      ``SeedCore.L5_SO4Lie.spin_bracket,
      ``SeedCore.L5_SO4Lie.chiralLinear_rotation,
      ``SeedCore.L5_SO4Lie.chiralLinear_bracket,
      ``SeedCore.L5_SO4Lie.so4Equiv_rotation,
      ``SeedCore.L5_SO4Lie.so4Equiv_symm,
      ``SeedCore.L5_SO4Lie.finrank_so4,
      ``SeedCore.L5_SO4Lie.finrank_su2] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Lie.L_val,
      ``SeedCore.L5_SO4Lie.A_val,
      ``SeedCore.L5_SO4Lie.rotation_LA,
      ``SeedCore.L5_SO4Lie.Jplus_eq,
      ``SeedCore.L5_SO4Lie.Jminus_eq,
      ``SeedCore.L5_SO4Lie.so4Equiv_L,
      ``SeedCore.L5_SO4Lie.so4Equiv_A,
      ``SeedCore.L5_SO4Lie.so4Equiv_Jplus,
      ``SeedCore.L5_SO4Lie.so4Equiv_Jminus,
      ``SeedCore.L5_SO4Lie.L_eq_J,
      ``SeedCore.L5_SO4Lie.A_eq_J] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Lie.bracket_LL,
      ``SeedCore.L5_SO4Lie.bracket_LA,
      ``SeedCore.L5_SO4Lie.bracket_AL,
      ``SeedCore.L5_SO4Lie.bracket_AA,
      ``SeedCore.L5_SO4Lie.bracket_Jplus,
      ``SeedCore.L5_SO4Lie.bracket_Jminus,
      ``SeedCore.L5_SO4Lie.bracket_mixed,
      ``SeedCore.L5_SO4Lie.axis_cycle,
      ``SeedCore.L5_SO4Lie.cyclic_brackets,
      ``SeedCore.L5_SO4Lie.spin_axis_pauli] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Lie.chiralBasis_apply,
      ``SeedCore.L5_SO4Lie.chiralBasis_bracket,
      ``SeedCore.L5_SO4Lie.axis_expansion,
      ``SeedCore.L5_SO4Lie.onAxes_axis,
      ``SeedCore.L5_SO4Lie.onAxes_bracket,
      ``SeedCore.L5_SO4Lie.onAxes_mixed,
      ``SeedCore.L5_SO4Lie.existsUnique_chiralHom,
      ``SeedCore.L5_SO4Lie.existsUnique_of_i_brackets] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Lie.chiral_commute,
      ``SeedCore.L5_SO4Lie.LA_direction,
      ``SeedCore.L5_SO4Lie.LA_eq_casimir_sub,
      ``SeedCore.L5_SO4Lie.LA_zero_iff,
      ``SeedCore.L5_SO4Lie.casimir_add] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Lie.defining_LA_direction,
      ``SeedCore.L5_SO4Lie.defining_LA,
      ``SeedCore.L5_SO4Lie.defining_casimir_eq,
      ``SeedCore.L5_SO4Lie.Jplus_val,
      ``SeedCore.L5_SO4Lie.defining_Jplus_sq,
      ``SeedCore.L5_SO4Lie.defining_Jminus_sq,
      ``SeedCore.L5_SO4Lie.axis_dot,
      ``SeedCore.L5_SO4Lie.defining_casimirs] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Lie.leftRep_LA,
      ``SeedCore.L5_SO4Lie.spin_sq,
      ``SeedCore.L5_SO4Lie.leftRep_LA_value,
      ``SeedCore.L5_SO4Lie.leftRep_LA_ne] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Lie.H_hermitian,
      ``SeedCore.L5_SO4Lie.H_mul,
      ``SeedCore.L5_SO4Lie.H_bracket,
      ``SeedCore.L5_SO4Lie.H_brackets,
      ``SeedCore.L5_SO4Lie.H_dot,
      ``SeedCore.L5_SO4Lie.H_LA,
      ``SeedCore.L5_SO4Lie.H_casimirs] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Lie.rotation_tangent,
      ``SeedCore.L5_SO4Lie.sphere_tangent_iff] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Lie.fock_tangent_iff] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_SO4Spin.rung_mul,
      ``SeedCore.L5_SO4Spin.rung_ne_zero,
      ``SeedCore.L5_SO4Spin.raising_apply,
      ``SeedCore.L5_SO4Spin.lowering_apply,
      ``SeedCore.L5_SO4Spin.raising_lowering,
      ``SeedCore.L5_SO4Spin.lowering_raising] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Spin.lie_raising_lowering,
      ``SeedCore.L5_SO4Spin.lie_Jz_raising,
      ``SeedCore.L5_SO4Spin.lie_Jz_lowering,
      ``SeedCore.L5_SO4Spin.J_hermitian,
      ``SeedCore.L5_SO4Spin.lie_Jx_Jy,
      ``SeedCore.L5_SO4Spin.lie_Jy_Jz,
      ``SeedCore.L5_SO4Spin.lie_Jz_Jx] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Spin.transverse_identity,
      ``SeedCore.L5_SO4Spin.spin_transverse,
      ``SeedCore.L5_SO4Spin.spin_casimir,
      ``SeedCore.L5_SO4Spin.lie_table,
      ``SeedCore.L5_SO4Spin.lie_J_J] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Spin.trace_of_lie,
      ``SeedCore.L5_SO4Spin.J_trace,
      ``SeedCore.L5_SO4Spin.su2_diagonal,
      ``SeedCore.L5_SO4Spin.su2_star,
      ``SeedCore.L5_SO4Spin.spin_one_mul,
      ``SeedCore.L5_SO4Spin.spinAction_lie,
      ``SeedCore.L5_SO4Spin.spinLie_mem,
      ``SeedCore.L5_SO4Spin.spinLie_axis] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Spin.spinLie_corner,
      ``SeedCore.L5_SO4Spin.spinLie_injective,
      ``SeedCore.L5_SO4Spin.spinLie_ground] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Spin.weight_injective,
      ``SeedCore.L5_SO4Spin.weight_projector_mem,
      ``SeedCore.L5_SO4Spin.spin_unit_of_entry,
      ``SeedCore.L5_SO4Spin.Jx_adjacent,
      ``SeedCore.L5_SO4Spin.spin_units_mem,
      ``SeedCore.L5_SO4Spin.full_of_units,
      ``SeedCore.L5_SO4Spin.spin_generates] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Spin.trivial_of_preserving_top,
      ``SeedCore.L5_SO4Spin.spin_irreducible] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.index_card,
      ``SeedCore.L5_SO4Shell.state_finrank,
      ``SeedCore.L5_SO4Shell.leftAlg_apply,
      ``SeedCore.L5_SO4Shell.rightAlg_apply,
      ``SeedCore.L5_SO4Shell.left_mul_right,
      ``SeedCore.L5_SO4Shell.left_right_commute,
      ``SeedCore.L5_SO4Shell.lie_left_right] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.Jplus_eq,
      ``SeedCore.L5_SO4Shell.Jminus_eq,
      ``SeedCore.L5_SO4Shell.Jplus_hermitian,
      ``SeedCore.L5_SO4Shell.Jminus_hermitian,
      ``SeedCore.L5_SO4Shell.L_hermitian,
      ``SeedCore.L5_SO4Shell.A_hermitian] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.lie_mapped_J,
      ``SeedCore.L5_SO4Shell.lie_plus_plus,
      ``SeedCore.L5_SO4Shell.lie_minus_minus,
      ``SeedCore.L5_SO4Shell.lie_plus_minus,
      ``SeedCore.L5_SO4Shell.lie_minus_plus,
      ``SeedCore.L5_SO4Shell.lie_L_L,
      ``SeedCore.L5_SO4Shell.lie_L_A,
      ``SeedCore.L5_SO4Shell.lie_A_L,
      ``SeedCore.L5_SO4Shell.lie_A_A] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.square_mapped_J,
      ``SeedCore.L5_SO4Shell.square_plus,
      ``SeedCore.L5_SO4Shell.square_minus,
      ``SeedCore.L5_SO4Shell.square_plus_eq_minus,
      ``SeedCore.L5_SO4Shell.L_dot_A,
      ``SeedCore.L5_SO4Shell.A_dot_L,
      ``SeedCore.L5_SO4Shell.square_L_add_square_A,
      ``SeedCore.L5_SO4Shell.casimir] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.map_commutator,
      ``SeedCore.L5_SO4Shell.pairLie_apply,
      ``SeedCore.L5_SO4Shell.pairLie_skew_trace,
      ``SeedCore.L5_SO4Shell.pairLie_plus,
      ``SeedCore.L5_SO4Shell.pairLie_minus,
      ``SeedCore.L5_SO4Shell.pairLie_L,
      ``SeedCore.L5_SO4Shell.pairLie_A,
      ``SeedCore.L5_SO4Shell.pairLie_trace_second,
      ``SeedCore.L5_SO4Shell.pairLie_trace_first,
      ``SeedCore.L5_SO4Shell.pairLie_injective,
      ``SeedCore.L5_SO4Shell.pairLie_ground] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.pairLie_tensor,
      ``SeedCore.L5_SO4Shell.pairLie_mulVec_tensor,
      ``SeedCore.L5_SO4Shell.chiral_generates,
      ``SeedCore.L5_SO4Shell.shell_generates,
      ``SeedCore.L5_SO4Shell.irreducible,
      ``SeedCore.L5_SO4Shell.pairLie_irreducible] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.Lz_diagonal,
      ``SeedCore.L5_SO4Shell.orbitalEquiv_weight,
      ``SeedCore.L5_SO4Shell.diagonal_weights,
      ``SeedCore.L5_SO4Shell.orbital_count,
      ``SeedCore.L5_SO4Shell.trace_exp_diagonal,
      ``SeedCore.L5_SO4Shell.diagonal_character,
      ``SeedCore.L5_SO4Shell.totalWeight_eq_nat,
      ``SeedCore.L5_SO4Shell.Lz_eigenspace_finrank] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.orbitalDown_adjoint,
      ``SeedCore.L5_SO4Shell.lie_Lz_up,
      ``SeedCore.L5_SO4Shell.lie_Lz_down,
      ``SeedCore.L5_SO4Shell.lie_up_down,
      ``SeedCore.L5_SO4Shell.orbitalUp_maps,
      ``SeedCore.L5_SO4Shell.exists_highest,
      ``SeedCore.L5_SO4Shell.Lx_ladders,
      ``SeedCore.L5_SO4Shell.Ly_ladders,
      ``SeedCore.L5_SO4Shell.square_L_ladders,
      ``SeedCore.L5_SO4Shell.exists_unit_highest,
      ``SeedCore.L5_SO4Shell.highest_spec,
      ``SeedCore.L5_SO4Shell.highest_unit] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.chain_Lz,
      ``SeedCore.L5_SO4Shell.chain_up,
      ``SeedCore.L5_SO4Shell.chain_ne_zero,
      ``SeedCore.L5_SO4Shell.chain_end,
      ``SeedCore.L5_SO4Shell.chain_square_L,
      ``SeedCore.L5_SO4Shell.chainScale_succ,
      ``SeedCore.L5_SO4Shell.chainScale_ne_zero,
      ``SeedCore.L5_SO4Shell.angularState_ne_zero,
      ``SeedCore.L5_SO4Shell.angularState_Lz,
      ``SeedCore.L5_SO4Shell.angularState_square_L] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.angularValue_injective,
      ``SeedCore.L5_SO4Shell.jointLabel_injective,
      ``SeedCore.L5_SO4Shell.angularState_independent,
      ``SeedCore.L5_SO4Shell.angularBasis_apply,
      ``SeedCore.L5_SO4Shell.joint_spectrum,
      ``SeedCore.L5_SO4Shell.matrix_in_eigenbasis,
      ``SeedCore.L5_SO4Shell.square_L_diagonal,
      ``SeedCore.L5_SO4Shell.square_L_spectrum,
      ``SeedCore.L5_SO4Shell.eigenspace_finrank_of_basis,
      ``SeedCore.L5_SO4Shell.square_L_eigenspace_finrank] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.angularBasis_up_zero,
      ``SeedCore.L5_SO4Shell.angularBasis_up_succ,
      ``SeedCore.L5_SO4Shell.angularBasis_down_last,
      ``SeedCore.L5_SO4Shell.angularBasis_down_castSucc,
      ``SeedCore.L5_SO4Shell.orbital_mk_injective,
      ``SeedCore.L5_SO4Shell.orbitalUp_blocks,
      ``SeedCore.L5_SO4Shell.orbitalDown_blocks,
      ``SeedCore.L5_SO4Shell.Lz_blocks,
      ``SeedCore.L5_SO4Shell.clebsch_gordan,
      ``SeedCore.L5_SO4Shell.diagonalLie_blocks] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.angularChange_exp,
      ``SeedCore.L5_SO4Shell.diagonal_character_su2,
      ``SeedCore.L5_SO4Shell.angularBasis_square_A] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.square_L_hermitian,
      ``SeedCore.L5_SO4Shell.same_value_of_overlap,
      ``SeedCore.L5_SO4Shell.angularBasis_orthogonal,
      ``SeedCore.L5_SO4Shell.angularBasis_unit,
      ``SeedCore.L5_SO4Shell.CG_unitary,
      ``SeedCore.L5_SO4Shell.CG_coordinates,
      ``SeedCore.L5_SO4Shell.angularChange_eq,
      ``SeedCore.L5_SO4Shell.CG_decomposition,
      ``SeedCore.L5_SO4Shell.square_L_charpoly] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.Cycle.rotate,
      ``SeedCore.L5_SO4Shell.cycle_exists,
      ``SeedCore.L5_SO4Shell.Cycle.sum,
      ``SeedCore.L5_SO4Shell.Cycle.LL,
      ``SeedCore.L5_SO4Shell.Cycle.LA,
      ``SeedCore.L5_SO4Shell.lie_L_A_same,
      ``SeedCore.L5_SO4Shell.comm_product,
      ``SeedCore.L5_SO4Shell.comm_square,
      ``SeedCore.L5_SO4Shell.lie_square_L_L,
      ``SeedCore.L5_SO4Shell.Cycle.lie_square_A,
      ``SeedCore.L5_SO4Shell.Cycle.cross_cross_A,
      ``SeedCore.L5_SO4Shell.Cycle.lie_square_cross_A,
      ``SeedCore.L5_SO4Shell.double_commutator_A] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.A_entry_factor,
      ``SeedCore.L5_SO4Shell.J_ground,
      ``SeedCore.L5_SO4Shell.L_singlet,
      ``SeedCore.L5_SO4Shell.A_no_singlet_diagonal,
      ``SeedCore.L5_SO4Shell.A_selection] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.angular_Lz_diagonal,
      ``SeedCore.L5_SO4Shell.double_commutator_Lz_A,
      ``SeedCore.L5_SO4Shell.A_magnetic_selection] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_SO4Shell.A_crosses_cut,
      ``SeedCore.L5_SO4Shell.A_subshell_iff] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_CoulombCasimir.scale_squared,
      ``SeedCore.L5_CoulombCasimir.normalized_again,
      ``SeedCore.L5_CoulombCasimir.raw_square,
      ``SeedCore.L5_CoulombCasimir.raw_orthogonal,
      ``SeedCore.L5_CoulombCasimir.raw_bracket,
      ``SeedCore.L5_CoulombCasimir.raw_vector] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_CoulombCasimir.coulomb_balance,
      ``SeedCore.L5_CoulombCasimir.casimir_scalar,
      ``SeedCore.L5_CoulombCasimir.scalar_level_iff,
      ``SeedCore.L5_CoulombCasimir.pauli_of_casimir,
      ``SeedCore.L5_CoulombCasimir.atomic_units] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_CoulombCasimir.axis_match,
      ``SeedCore.L5_CoulombCasimir.rep_apply,
      ``SeedCore.L5_CoulombCasimir.rep_axes,
      ``SeedCore.L5_CoulombCasimir.faithful,
      ``SeedCore.L5_CoulombCasimir.irreducible,
      ``SeedCore.L5_CoulombCasimir.rep_tensor] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_CoulombCasimir.shell_pauli,
      ``SeedCore.L5_CoulombCasimir.shell_energy_unique] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_CoulombCasimir.orbital_multiplicities] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_CoulombCasimir.wrong_scale_constraint,
      ``SeedCore.L5_CoulombCasimir.wrong_scale_impossible] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_CoulombCasimir.block_apply,
      ``SeedCore.L5_CoulombCasimir.block_commutes,
      ``SeedCore.L5_CoulombCasimir.symmetry] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_HydrogenOperator.block_add,
      ``SeedCore.L5_HydrogenOperator.block_mul,
      ``SeedCore.L5_HydrogenOperator.block_one,
      ``SeedCore.L5_HydrogenOperator.whole_dot,
      ``SeedCore.L5_HydrogenOperator.whole_orthogonal] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_HydrogenOperator.principal_diagonal,
      ``SeedCore.L5_HydrogenOperator.principal_inverse] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_HydrogenOperator.hamiltonian_relation,
      ``SeedCore.L5_HydrogenOperator.hamiltonian_iff,
      ``SeedCore.L5_HydrogenOperator.operator_solution] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_HydrogenOperator.block_unit_scale,
      ``SeedCore.L5_HydrogenOperator.runge_orthogonal,
      ``SeedCore.L5_HydrogenOperator.runge_coulomb,
      ``SeedCore.L5_HydrogenOperator.atomic_operator] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_HydrogenOperator.diagonal_family_iff] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_HydrogenOperator.spectrum_closure] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_HydrogenLevels.level_dimension,
      ``SeedCore.L5_HydrogenLevels.tensor_dimension,
      ``SeedCore.L5_HydrogenLevels.orbital_sum,
      ``SeedCore.L5_HydrogenLevels.valid_physical,
      ``SeedCore.L5_HydrogenLevels.admissible_count] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_HydrogenLevels.energy_neg,
      ``SeedCore.L5_HydrogenLevels.energy_injective] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_HydrogenLevels.diagonal_apply,
      ``SeedCore.L5_HydrogenLevels.diagonal_lof,
      ``SeedCore.L5_HydrogenLevels.diagonal_eigen,
      ``SeedCore.L5_HydrogenLevels.algebraic_spectrum,
      ``SeedCore.L5_HydrogenLevels.diagonal_eigen_iff,
      ``SeedCore.L5_HydrogenLevels.support_one] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L5_HydrogenLevels.pauli_spectrum,
      ``SeedCore.L5_HydrogenLevels.multiplicity,
      ``SeedCore.L5_HydrogenLevels.bound_levels] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_HydrogenLevels.momentum_eq,
      ``SeedCore.L5_HydrogenLevels.momentum_pos,
      ``SeedCore.L5_HydrogenLevels.fock_level] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L5_HydrogenLevels.shell_and_madelung] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCoreV2Registry.Wave33A.module_count] do
    requireAxis n .UnconditionalCore

-- Osie dodanych kart i granice aktualnych bramek.
set_option maxHeartbeats 0 in
run_cmd do
  for n in [``SeedCore.L6_LocalConsistency.Local.norm_le_majorant,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_reflect,
      ``SeedCore.L6_LocalConsistency.Local.even_taylor_bound,
      ``SeedCore.L6_LocalConsistency.Local.odd_taylor_bound,
      ``SeedCore.L6_LocalConsistency.Local.centered_error,
      ``SeedCore.L6_LocalConsistency.Local.wilsonAxis_bound,
      ``SeedCore.L6_LocalConsistency.Local.centered_error_C2] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LocalConsistency.Local.shift_zero,
      ``SeedCore.L6_LocalConsistency.Local.shift_add,
      ``SeedCore.L6_LocalConsistency.Local.shift_comm,
      ``SeedCore.L6_LocalConsistency.Local.mid_eq_shift,
      ``SeedCore.L6_LocalConsistency.Local.mesh_le_one,
      ``SeedCore.L6_LocalConsistency.Local.TorusPeriodic.shifted,
      ``SeedCore.L6_LocalConsistency.Local.TorusPeriodic.fract_axis,
      ``SeedCore.L6_LocalConsistency.Local.TorusPeriodic.fract,
      ``SeedCore.L6_LocalConsistency.Local.TorusPeriodic.after_eq,
      ``SeedCore.L6_LocalConsistency.Local.TorusPeriodic.before_eq] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LocalConsistency.Local.contDiff_shift,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_line,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_slice_deriv,
      ``SeedCore.L6_LocalConsistency.Local.continuous_slice_iteratedDeriv,
      ``SeedCore.L6_LocalConsistency.Local.exists_family_bound,
      ``SeedCore.L6_LocalConsistency.Local.norm_sum_three_le,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_slice,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_shift,
      ``SeedCore.L6_LocalConsistency.Local.partialD_eq_fderiv,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_line,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_partialD,
      ``SeedCore.L6_LocalConsistency.Local.periodic_partialD,
      ``SeedCore.L6_LocalConsistency.Local.meshRate_of_bound] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LocalConsistency.Local.transported_free,
      ``SeedCore.L6_LocalConsistency.Local.transported_origin,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_transported,
      ``SeedCore.L6_LocalConsistency.Local.periodic_transported,
      ``SeedCore.L6_LocalConsistency.Local.exists_weyl_bound,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_phase_curve,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_transport_at,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_transported,
      ``SeedCore.L6_LocalConsistency.Local.forward_transport,
      ``SeedCore.L6_LocalConsistency.Local.backward_transport] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.covDiff_scaled,
      ``SeedCore.L6_LocalConsistency.Local.wilsonLap_scaled,
      ``SeedCore.L6_LocalConsistency.Local.covDiff_error,
      ``SeedCore.L6_LocalConsistency.Local.wilsonLap_bound,
      ``SeedCore.L6_LocalConsistency.Local.exists_spin_bound] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.norm_pauli,
      ``SeedCore.L6_LocalConsistency.Local.pauli_real_smul,
      ``SeedCore.L6_LocalConsistency.Local.weylKin_sum_le,
      ``SeedCore.L6_LocalConsistency.Local.weylKin_axis_sum,
      ``SeedCore.L6_LocalConsistency.Local.weylKin_error,
      ``SeedCore.L6_LocalConsistency.Local.massWilsonOp_lap_bound,
      ``SeedCore.L6_LocalConsistency.Local.massWilsonOp_error,
      ``SeedCore.L6_LocalConsistency.Local.chiral_error,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_error] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.diracWilsonH_free_links,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_free_error,
      ``SeedCore.L6_LocalConsistency.Local.spinScale_ne_zero,
      ``SeedCore.L6_LocalConsistency.Local.weightedSpin_initial,
      ``SeedCore.L6_LocalConsistency.Local.covDiff_const_smul,
      ``SeedCore.L6_LocalConsistency.Local.weylKin_const_smul,
      ``SeedCore.L6_LocalConsistency.Local.massWilsonOp_const_smul,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_const_smul,
      ``SeedCore.L6_LocalConsistency.Local.recovered_dirac] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.partialD_eq_of_hasDerivAt,
      ``SeedCore.L6_LocalConsistency.Local.spinPartial_eq,
      ``SeedCore.L6_LocalConsistency.Local.weylC_pos_one,
      ``SeedCore.L6_LocalConsistency.Local.weylC_neg_one,
      ``SeedCore.L6_LocalConsistency.Local.diracC_eq_contDiracH,
      ``SeedCore.L6_LocalConsistency.Local.diracDefect_bound,
      ``SeedCore.L6_LocalConsistency.Local.diracDefect_free_eq] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.diracWilsonH_uniform,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_free_uniform,
      ``SeedCore.L6_LocalConsistency.Local.dirac_rates_of_bound,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_rates,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_free_rates,
      ``SeedCore.L6_LocalConsistency.Local.covDiff_error_C2,
      ``SeedCore.L6_LocalConsistency.Local.chiral_error_C2,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_C2_uniform,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_free_C2_rate] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.exists_link_bound,
      ``SeedCore.L6_LocalConsistency.Local.face_comm,
      ``SeedCore.L6_LocalConsistency.Local.staggerD_error,
      ``SeedCore.L6_LocalConsistency.Local.diff_links_eq,
      ``SeedCore.L6_LocalConsistency.Local.forward_links_eq,
      ``SeedCore.L6_LocalConsistency.Local.flux_links_eq,
      ``SeedCore.L6_LocalConsistency.Local.staggerD_error_mesh,
      ``SeedCore.L6_LocalConsistency.Local.divergence_error] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LocalConsistency.Local.flux_error,
      ``SeedCore.L6_LocalConsistency.Local.divergence_scaled,
      ``SeedCore.L6_LocalConsistency.Local.flux_scaled,
      ``SeedCore.L6_LocalConsistency.Local.divDefect_bound,
      ``SeedCore.L6_LocalConsistency.Local.fluxDefect_bound,
      ``SeedCore.L6_LocalConsistency.Local.maxwell_uniform,
      ``SeedCore.L6_LocalConsistency.Local.maxwell_rates] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LocalConsistency.Local.partialD_twice,
      ``SeedCore.L6_LocalConsistency.Local.partialD_comm,
      ``SeedCore.L6_LocalConsistency.Local.exists_fourth_bound,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_staggerD,
      ``SeedCore.L6_LocalConsistency.Local.staggerD_le_deriv,
      ``SeedCore.L6_LocalConsistency.Local.staggerD_twice_error,
      ``SeedCore.L6_LocalConsistency.Local.periodic_curlH,
      ``SeedCore.L6_LocalConsistency.Local.diff_flux_eq,
      ``SeedCore.L6_LocalConsistency.Local.partialD_curlC,
      ``SeedCore.L6_LocalConsistency.Local.staggerD_curlH_error,
      ``SeedCore.L6_LocalConsistency.Local.norm_sum_off_axis_le] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LocalConsistency.Local.magnetic_error,
      ``SeedCore.L6_LocalConsistency.Local.magnetic_scaled,
      ``SeedCore.L6_LocalConsistency.Local.magneticDefect_bound,
      ``SeedCore.L6_LocalConsistency.Local.magnetic_uniform,
      ``SeedCore.L6_LocalConsistency.Local.magnetic_rate] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LocalConsistency.Local.periodic_edgeInt,
      ``SeedCore.L6_LocalConsistency.Local.edgeInt_reverse,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_edgeInt,
      ``SeedCore.L6_LocalConsistency.Local.edgeInt_addGauge,
      ``SeedCore.L6_LocalConsistency.Local.integralLinks_gauge,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_integral_gauge] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.parallel_origin,
      ``SeedCore.L6_LocalConsistency.Local.norm_parallelCurve,
      ``SeedCore.L6_LocalConsistency.Local.hasDerivAt_parallel,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_edgeInt,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_parallel,
      ``SeedCore.L6_LocalConsistency.Local.exists_field_bound,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_covD,
      ``SeedCore.L6_LocalConsistency.Local.periodic_covPower,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_covPower,
      ``SeedCore.L6_LocalConsistency.Local.iteratedDeriv_parallel,
      ``SeedCore.L6_LocalConsistency.Local.parallel_derivative_bound,
      ``SeedCore.L6_LocalConsistency.Local.exists_cov_bound,
      ``SeedCore.L6_LocalConsistency.Local.exists_cov_spin_bound] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.integral_forward,
      ``SeedCore.L6_LocalConsistency.Local.integral_backward,
      ``SeedCore.L6_LocalConsistency.Local.covDiff_integral_error,
      ``SeedCore.L6_LocalConsistency.Local.wilsonLap_integral_bound,
      ``SeedCore.L6_LocalConsistency.Local.chiral_integral_error,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_integral_error,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_integral_uniform,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_integral_rates] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.wilsonAxis_leading,
      ``SeedCore.L6_LocalConsistency.Local.wilsonLap_leading,
      ``SeedCore.L6_LocalConsistency.Local.massWilsonOp_leading,
      ``SeedCore.L6_LocalConsistency.Local.chiral_leading,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_leading,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_free_leading] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.lowerSite_sandwich,
      ``SeedCore.L6_LocalConsistency.Local.lowerSite_tendsto,
      ``SeedCore.L6_LocalConsistency.Local.spinSup_attained,
      ``SeedCore.L6_LocalConsistency.Local.spinSamples_norm_tendsto,
      ``SeedCore.L6_LocalConsistency.Local.scaled_defect_limit,
      ``SeedCore.L6_LocalConsistency.Local.defect_order_two_iff,
      ``SeedCore.L6_LocalConsistency.Local.periodic_wilsonLead,
      ``SeedCore.L6_LocalConsistency.Local.continuous_wilsonLead,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_integral_asymptotic,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_free_asymptotic] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.midpoint_integral,
      ``SeedCore.L6_LocalConsistency.Local.midpoint_quadrature,
      ``SeedCore.L6_LocalConsistency.Local.phase_lipschitz,
      ``SeedCore.L6_LocalConsistency.Local.gridLink_lipschitz,
      ``SeedCore.L6_LocalConsistency.Local.link_transport_lipschitz,
      ``SeedCore.L6_LocalConsistency.Local.covDiff_link_lipschitz,
      ``SeedCore.L6_LocalConsistency.Local.wilsonLap_link_lipschitz,
      ``SeedCore.L6_LocalConsistency.Local.chiral_link_lipschitz,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_link_lipschitz,
      ``SeedCore.L6_LocalConsistency.Local.dirac_quadrature] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.diracWilsonH_midpoint_leading,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_midpoint_asymptotic,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_midpoint_uniform,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonH_midpoint_rates] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.bondD_reverse,
      ``SeedCore.L6_LocalConsistency.Local.bondW_reverse,
      ``SeedCore.L6_LocalConsistency.Local.bondPhase_reverse,
      ``SeedCore.L6_LocalConsistency.Local.currentD_even,
      ``SeedCore.L6_LocalConsistency.Local.currentW_odd,
      ``SeedCore.L6_LocalConsistency.Local.currentD_zero,
      ``SeedCore.L6_LocalConsistency.Local.currentW_zero,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_pairInner,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_pauli,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_currents,
      ``SeedCore.L6_LocalConsistency.Local.periodic_currents,
      ``SeedCore.L6_LocalConsistency.Local.exists_current_bounds] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.mid_left,
      ``SeedCore.L6_LocalConsistency.Local.mid_right,
      ``SeedCore.L6_LocalConsistency.Local.spinScale_sq,
      ``SeedCore.L6_LocalConsistency.Local.bondD_scale,
      ``SeedCore.L6_LocalConsistency.Local.bondW_scale,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonCurrent_bonds,
      ``SeedCore.L6_LocalConsistency.Local.diracWilsonCurrent_scaled,
      ``SeedCore.L6_LocalConsistency.Local.even_increment,
      ``SeedCore.L6_LocalConsistency.Local.first_increment,
      ``SeedCore.L6_LocalConsistency.Local.currentDefect_point,
      ``SeedCore.L6_LocalConsistency.Local.current_uniform,
      ``SeedCore.L6_LocalConsistency.Local.current_rates] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.norm_spinScale_sq,
      ``SeedCore.L6_LocalConsistency.Local.density_scaled,
      ``SeedCore.L6_LocalConsistency.Local.gaussDefect_eq,
      ``SeedCore.L6_LocalConsistency.Local.gaussDW_residual,
      ``SeedCore.L6_LocalConsistency.Local.divC_of_gauss,
      ``SeedCore.L6_LocalConsistency.Local.gauss_rate,
      ``SeedCore.L6_LocalConsistency.Local.ampereDefect_eq,
      ``SeedCore.L6_LocalConsistency.Local.ampere_uniform,
      ``SeedCore.L6_LocalConsistency.Local.ampere_rates] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.hasDerivAt_grid_time,
      ``SeedCore.L6_LocalConsistency.Local.spinPath_deriv,
      ``SeedCore.L6_LocalConsistency.Local.linkPath_deriv,
      ``SeedCore.L6_LocalConsistency.Local.spinResidual_eq,
      ``SeedCore.L6_LocalConsistency.Local.faradayResidual_zero,
      ``SeedCore.L6_LocalConsistency.Local.ampereResidual_eq,
      ``SeedCore.L6_LocalConsistency.Local.residual_rates,
      ``SeedCore.L6_LocalConsistency.Local.base_magneticC,
      ``SeedCore.L6_LocalConsistency.Local.base_localPDE,
      ``SeedCore.L6_LocalConsistency.Local.base_residual_rates] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.contDiff_time_slice,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_time_shift,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_time_partial,
      ``SeedCore.L6_LocalConsistency.Local.exists_time_bound,
      ``SeedCore.L6_LocalConsistency.Local.JointForm.slice,
      ``SeedCore.L6_LocalConsistency.Local.time_link_bound,
      ``SeedCore.L6_LocalConsistency.Local.time_fourth_bound,
      ``SeedCore.L6_LocalConsistency.Local.time_weyl_bound,
      ``SeedCore.L6_LocalConsistency.Local.time_spin_bound,
      ``SeedCore.L6_LocalConsistency.Local.contDiff_time_currents,
      ``SeedCore.L6_LocalConsistency.Local.time_current_bounds,
      ``SeedCore.L6_LocalConsistency.Local.time_maxwell_uniform,
      ``SeedCore.L6_LocalConsistency.Local.time_dirac_uniform,
      ``SeedCore.L6_LocalConsistency.Local.time_ampere_uniform] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.local_consistency_free,
      ``SeedCore.L6_LocalConsistency.Local.local_consistency_charged] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.spinBound_free_iff,
      ``SeedCore.L6_LocalConsistency.Local.covD_free,
      ``SeedCore.L6_LocalConsistency.Local.mass_without_wilson,
      ``SeedCore.L6_LocalConsistency.Local.kinetic_defect_eq,
      ``SeedCore.L6_LocalConsistency.Local.wilson_correction_bound,
      ``SeedCore.L6_LocalConsistency.Local.free_split_uniform] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalConsistency.Local.local_residual_uniform,
      ``SeedCore.L6_LocalConsistency.Local.local_residual_limit,
      ``SeedCore.L6_LocalConsistency.Local.base_local_residual_limit] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_FourierSymbols.Fourier.angle_eq,
      ``SeedCore.L6_FourierSymbols.Fourier.d_ham_blocks,
      ``SeedCore.L6_FourierSymbols.Fourier.dGen_apply,
      ``SeedCore.L6_FourierSymbols.Fourier.d_symbol_scaled,
      ``SeedCore.L6_FourierSymbols.Fourier.d_neutral,
      ``SeedCore.L6_FourierSymbols.Fourier.d_grid] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_FourierSymbols.Fourier.d_pauli_norm,
      ``SeedCore.L6_FourierSymbols.Fourier.d_weyl_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.d_gen_sub,
      ``SeedCore.L6_FourierSymbols.Fourier.d_op_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.d_mass_lower,
      ``SeedCore.L6_FourierSymbols.Fourier.d_mass_exact,
      ``SeedCore.L6_FourierSymbols.Fourier.dErr_nonneg,
      ``SeedCore.L6_FourierSymbols.Fourier.d_sid_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.d_mass_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.d_kinetic_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.d_wilson_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.d_bound_split,
      ``SeedCore.L6_FourierSymbols.Fourier.d_bound] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_FourierSymbols.Fourier.d_mass_ratio,
      ``SeedCore.L6_FourierSymbols.Fourier.d_mass_limit,
      ``SeedCore.L6_FourierSymbols.Fourier.d_error_limit,
      ``SeedCore.L6_FourierSymbols.Fourier.d_wilsonErr_eq_zero] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_FourierSymbols.Fourier.d_weyl_hermitian,
      ``SeedCore.L6_FourierSymbols.Fourier.d_ham_hermitian,
      ``SeedCore.L6_FourierSymbols.Fourier.d_gen_skew,
      ``SeedCore.L6_FourierSymbols.Fourier.d_weyl_sq,
      ``SeedCore.L6_FourierSymbols.Fourier.d_ham_sq,
      ``SeedCore.L6_FourierSymbols.Fourier.d_gen_sq] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_FourierSymbols.Fourier.mGen_apply,
      ``SeedCore.L6_FourierSymbols.Fourier.m_hsim,
      ``SeedCore.L6_FourierSymbols.Fourier.m_forward,
      ``SeedCore.L6_FourierSymbols.Fourier.m_divTest,
      ``SeedCore.L6_FourierSymbols.Fourier.m_block,
      ``SeedCore.L6_FourierSymbols.Fourier.m_grid,
      ``SeedCore.L6_FourierSymbols.Fourier.m_div] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_FourierSymbols.Fourier.m_freq_le,
      ``SeedCore.L6_FourierSymbols.Fourier.m_sim_abs,
      ``SeedCore.L6_FourierSymbols.Fourier.m_sim_sub,
      ``SeedCore.L6_FourierSymbols.Fourier.m_coeff_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.mErr_nonneg,
      ``SeedCore.L6_FourierSymbols.Fourier.m_row_bound,
      ``SeedCore.L6_FourierSymbols.Fourier.m_bound] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_FourierSymbols.Fourier.m_curl_transverse,
      ``SeedCore.L6_FourierSymbols.Fourier.m_gauss_iff,
      ``SeedCore.L6_FourierSymbols.Fourier.m_gauss,
      ``SeedCore.L6_FourierSymbols.Fourier.m_common_transverse] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_FourierSymbols.Fourier.m_optical_grid,
      ``SeedCore.L6_FourierSymbols.Fourier.m_optical_div] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LinearContinuum.Fourier.exp_bound,
      ``SeedCore.L6_LinearContinuum.Fourier.exp_segment,
      ``SeedCore.L6_LinearContinuum.Fourier.exp_difference,
      ``SeedCore.L6_LinearContinuum.Fourier.flow_zero,
      ``SeedCore.L6_LinearContinuum.Fourier.flow_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.flow_continuous,
      ``SeedCore.L6_LinearContinuum.Fourier.flow_add,
      ``SeedCore.L6_LinearContinuum.Fourier.flow_size,
      ``SeedCore.L6_LinearContinuum.Fourier.flow_stability] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LinearContinuum.Fourier.hle,
      ``SeedCore.L6_LinearContinuum.Fourier.hlim,
      ``SeedCore.L6_LinearContinuum.Fourier.norm_rot_one,
      ``SeedCore.L6_LinearContinuum.Fourier.phase_norm,
      ``SeedCore.L6_LinearContinuum.Fourier.phase_shift,
      ``SeedCore.L6_LinearContinuum.Fourier.phase_period,
      ``SeedCore.L6_LinearContinuum.Fourier.phase_mid,
      ``SeedCore.L6_LinearContinuum.Fourier.phase_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.phase_continuous,
      ``SeedCore.L6_LinearContinuum.Fourier.sample_angle,
      ``SeedCore.L6_LinearContinuum.Fourier.sample_phase,
      ``SeedCore.L6_LinearContinuum.Fourier.wave_preceding,
      ``SeedCore.L6_LinearContinuum.Fourier.gridSpin_eval,
      ``SeedCore.L6_LinearContinuum.Fourier.gridLink_eval,
      ``SeedCore.L6_LinearContinuum.Fourier.adjacent_average,
      ``SeedCore.L6_LinearContinuum.Fourier.cos_quadratic,
      ``SeedCore.L6_LinearContinuum.Fourier.rot_linear] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LinearContinuum.Fourier.deriv_left,
      ``SeedCore.L6_LinearContinuum.Fourier.deriv_right,
      ``SeedCore.L6_LinearContinuum.Fourier.deriv_real,
      ``SeedCore.L6_LinearContinuum.Fourier.freeH_seed,
      ``SeedCore.L6_LinearContinuum.Fourier.pauli_superpose,
      ``SeedCore.L6_LinearContinuum.Fourier.freeH_sum,
      ``SeedCore.L6_LinearContinuum.Fourier.atSpin_spatial,
      ``SeedCore.L6_LinearContinuum.Fourier.atLink_spatial,
      ``SeedCore.L6_LinearContinuum.Fourier.dFlux_spatial,
      ``SeedCore.L6_LinearContinuum.Fourier.atSpin_mode,
      ``SeedCore.L6_LinearContinuum.Fourier.atLink_mode,
      ``SeedCore.L6_LinearContinuum.Fourier.atSpin_time,
      ``SeedCore.L6_LinearContinuum.Fourier.atLink_time,
      ``SeedCore.L6_LinearContinuum.Fourier.finite_fourier_pde] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LinearContinuum.Fourier.longitudinal_curl,
      ``SeedCore.L6_LinearContinuum.Fourier.longitudinal_conserved,
      ``SeedCore.L6_LinearContinuum.Fourier.divLink_eq,
      ``SeedCore.L6_LinearContinuum.Fourier.div_continuum] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LinearContinuum.Fourier.magnetic_scale,
      ``SeedCore.L6_LinearContinuum.Fourier.magnetic_sum,
      ``SeedCore.L6_LinearContinuum.Fourier.dirac_sum,
      ``SeedCore.L6_LinearContinuum.Fourier.gridSpin_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.gridLink_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.onSpin_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.onA_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.onE_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.finite_fourier_grid,
      ``SeedCore.L6_LinearContinuum.Fourier.grid_unique,
      ``SeedCore.L6_LinearContinuum.Fourier.grid_div_constant] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LinearContinuum.Fourier.readSpin,
      ``SeedCore.L6_LinearContinuum.Fourier.readLink,
      ``SeedCore.L6_LinearContinuum.Fourier.averageLink,
      ``SeedCore.L6_LinearContinuum.Fourier.read_grid,
      ``SeedCore.L6_LinearContinuum.Fourier.read_average,
      ``SeedCore.L6_LinearContinuum.Fourier.spin_nonexpanding,
      ``SeedCore.L6_LinearContinuum.Fourier.link_size,
      ``SeedCore.L6_LinearContinuum.Fourier.link_nonexpanding,
      ``SeedCore.L6_LinearContinuum.Fourier.link_mid_shift,
      ``SeedCore.L6_LinearContinuum.Fourier.link_avg_shift,
      ``SeedCore.L6_LinearContinuum.Fourier.link_estimates] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LinearContinuum.Fourier.Data.psiAmp_ode,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.fieldAmp_ode,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.fieldN_ode,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.estimateD,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.estimateD_zero,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.estimateM,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.estimateSize,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.psiAmp_zero,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.fieldAmp_zero,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.psiN_zero,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.fieldN_zero] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LinearContinuum.Fourier.Data.pde,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.solves,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.limit_init,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.lattice_init,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.unique,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.exact_probe,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.div_fixed] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LinearContinuum.Fourier.flow_analytic,
      ``SeedCore.L6_LinearContinuum.Fourier.phase_analytic,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.analytic,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.smooth] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LinearContinuum.Fourier.pair_dist,
      ``SeedCore.L6_LinearContinuum.Fourier.Rates.maxwell,
      ``SeedCore.L6_LinearContinuum.Fourier.Rates.total,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.rates,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.no_wilson,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.uniform,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.uniform_exact,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.rates_exact] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LinearContinuum.Fourier.pair_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.dirac_isometry,
      ``SeedCore.L6_LinearContinuum.Fourier.dirac_norm,
      ``SeedCore.L6_LinearContinuum.Fourier.spin_norm_compare,
      ``SeedCore.L6_LinearContinuum.Fourier.dirac_exp_bound,
      ``SeedCore.L6_LinearContinuum.Fourier.curlPair_skew,
      ``SeedCore.L6_LinearContinuum.Fourier.curl_weak,
      ``SeedCore.L6_LinearContinuum.Fourier.curlPair_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.fieldEnergy_deriv,
      ``SeedCore.L6_LinearContinuum.Fourier.fieldEnergy_conserved,
      ``SeedCore.L6_LinearContinuum.Fourier.fieldEnergy_bounds,
      ``SeedCore.L6_LinearContinuum.Fourier.maxwell_exp_bound] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LinearContinuum.Fourier.variation,
      ``SeedCore.L6_LinearContinuum.Fourier.stability_energy,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.estimateD_linear,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.estimateM_cubic,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.sizeM_linear,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.polynomial_rates] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LinearContinuum.Fourier.rotor_apply,
      ``SeedCore.L6_LinearContinuum.Fourier.rotor_square,
      ``SeedCore.L6_LinearContinuum.Fourier.rotor_sub,
      ``SeedCore.L6_LinearContinuum.Fourier.rotor_bound,
      ``SeedCore.L6_LinearContinuum.Fourier.transport_apply,
      ``SeedCore.L6_LinearContinuum.Fourier.ebGen_apply,
      ``SeedCore.L6_LinearContinuum.Fourier.field_flow,
      ``SeedCore.L6_LinearContinuum.Fourier.rotor_skew,
      ``SeedCore.L6_LinearContinuum.Fourier.field_isometry,
      ``SeedCore.L6_LinearContinuum.Fourier.ebNorm_bounds,
      ``SeedCore.L6_LinearContinuum.Fourier.eb_exp_bound,
      ``SeedCore.L6_LinearContinuum.Fourier.transport_bound,
      ``SeedCore.L6_LinearContinuum.Fourier.eb_perturb,
      ``SeedCore.L6_LinearContinuum.Fourier.eb_init,
      ``SeedCore.L6_LinearContinuum.Fourier.eb_comparison] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LinearContinuum.Fourier.waveSq_pos,
      ``SeedCore.L6_LinearContinuum.Fourier.resolve_potential,
      ``SeedCore.L6_LinearContinuum.Fourier.potential_bound,
      ``SeedCore.L6_LinearContinuum.Fourier.long_affine,
      ``SeedCore.L6_LinearContinuum.Fourier.long_dist,
      ``SeedCore.L6_LinearContinuum.Fourier.long_sub,
      ``SeedCore.L6_LinearContinuum.Fourier.long_difference,
      ``SeedCore.L6_LinearContinuum.Fourier.reconstruction_errors,
      ``SeedCore.L6_LinearContinuum.Fourier.flow_max,
      ``SeedCore.L6_LinearContinuum.Fourier.ebSlope_bound,
      ``SeedCore.L6_LinearContinuum.Fourier.nonzero_error,
      ``SeedCore.L6_LinearContinuum.Fourier.maxwell_linear_time] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LinearContinuum.Fourier.Data.linD_estimate,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.linD_zero,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.time_rates] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LinearContinuum.Fourier.small_window,
      ``SeedCore.L6_LinearContinuum.Fourier.hlim_sq,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.growing,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.growing_maxwell,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.growing_centered_zero] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LinearContinuum.Fourier.wrap_mem,
      ``SeedCore.L6_LinearContinuum.Fourier.wrap_periodic,
      ``SeedCore.L6_LinearContinuum.Fourier.AllNodes.torus,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.limit_periodic,
      ``SeedCore.L6_LinearContinuum.Fourier.Data.uniform_torus] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LinearGauss.Fourier.sinc_control,
      ``SeedCore.L6_LinearGauss.Fourier.sinc_control_abs,
      ``SeedCore.L6_LinearGauss.Fourier.inv_sinc_close,
      ``SeedCore.L6_LinearGauss.Fourier.sim_sinc] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LinearGauss.Fourier.adjusted_div,
      ``SeedCore.L6_LinearGauss.Fourier.adjusted_norm,
      ``SeedCore.L6_LinearGauss.Fourier.eventually_resolved,
      ``SeedCore.L6_LinearGauss.Fourier.onLink_divergence,
      ``SeedCore.L6_LinearGauss.Fourier.continuum_gauss_iff] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_LinearGauss.Fourier.Data.prepared_bound,
      ``SeedCore.L6_LinearGauss.Fourier.Data.prepared_uniform,
      ``SeedCore.L6_LinearGauss.Fourier.Data.divergence_exact,
      ``SeedCore.L6_LinearGauss.Fourier.Data.gauss_free] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_VariantB.Fourier.VariantB.phase_axis,
      ``SeedCore.L6_VariantB.Fourier.VariantB.cos_pair,
      ``SeedCore.L6_VariantB.Fourier.VariantB.sin_pair,
      ``SeedCore.L6_VariantB.Fourier.VariantB.spin_init,
      ``SeedCore.L6_VariantB.Fourier.VariantB.spin_grid,
      ``SeedCore.L6_VariantB.Fourier.VariantB.a_transverse,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_transverse,
      ``SeedCore.L6_VariantB.Fourier.VariantB.a_sum,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_sum,
      ``SeedCore.L6_VariantB.Fourier.VariantB.a_init,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_init,
      ``SeedCore.L6_VariantB.Fourier.VariantB.transverse_mid,
      ``SeedCore.L6_VariantB.Fourier.VariantB.a_grid_all,
      ``SeedCore.L6_VariantB.Fourier.VariantB.grid_fields,
      ``SeedCore.L6_VariantB.Fourier.VariantB.a_grid,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_grid] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_VariantB.Fourier.VariantB.C_nonneg,
      ``SeedCore.L6_VariantB.Fourier.VariantB.delta_le_one,
      ``SeedCore.L6_VariantB.Fourier.VariantB.factor_bound,
      ``SeedCore.L6_VariantB.Fourier.VariantB.weight_bound,
      ``SeedCore.L6_VariantB.Fourier.VariantB.em_bound] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_VariantB.Fourier.VariantB.gaussQ_one,
      ``SeedCore.L6_VariantB.Fourier.VariantB.gaussQ_zero,
      ``SeedCore.L6_VariantB.Fourier.VariantB.rho_quarter,
      ``SeedCore.L6_VariantB.Fourier.VariantB.div_quarter,
      ``SeedCore.L6_VariantB.Fourier.VariantB.free_gauss_cont_false,
      ``SeedCore.L6_VariantB.Fourier.VariantB.free_gauss_cont_L6,
      ``SeedCore.L6_VariantB.Fourier.VariantB.gauss_cont_iff,
      ``SeedCore.L6_VariantB.Fourier.VariantB.free_gauss_cont_transverse] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_VariantB.Fourier.VariantB.rho_first,
      ``SeedCore.L6_VariantB.Fourier.VariantB.free_gauss_first,
      ``SeedCore.L6_VariantB.Fourier.VariantB.free_gauss_grid_false,
      ``SeedCore.L6_VariantB.Fourier.VariantB.gauss_grid_iff,
      ``SeedCore.L6_VariantB.Fourier.VariantB.free_gauss_grid_transverse,
      ``SeedCore.L6_VariantB.Fourier.VariantB.rho_small,
      ``SeedCore.L6_VariantB.Fourier.VariantB.sampled_small,
      ``SeedCore.L6_VariantB.Fourier.VariantB.free_gauss_grid_iff,
      ``SeedCore.L6_VariantB.Fourier.VariantB.transverse_grid] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_VariantB.Fourier.VariantB.a_mid_exact,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_mid_error,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_mid_bound,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_half_step,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_node_bound,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_node_origin,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_node_origin_eq,
      ``SeedCore.L6_VariantB.Fourier.VariantB.readState_origin,
      ``SeedCore.L6_VariantB.Fourier.VariantB.e_node_no_quadratic] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_VariantB.Fourier.VariantB.avgE_error,
      ``SeedCore.L6_VariantB.Fourier.VariantB.avg_factor_bound,
      ``SeedCore.L6_VariantB.Fourier.VariantB.avgE_bound] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_VariantB.Fourier.VariantB.full_init,
      ``SeedCore.L6_VariantB.Fourier.VariantB.neutral_init,
      ``SeedCore.L6_VariantB.Fourier.VariantB.start_spin,
      ``SeedCore.L6_VariantB.Fourier.VariantB.neutral_lattice_init,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_init,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_solves,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_unique,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_rates,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_uniform,
      ``SeedCore.L6_VariantB.Fourier.VariantB.neutral_uniform] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_VariantB.Fourier.VariantB.full_grid_constraint,
      ``SeedCore.L6_VariantB.Fourier.VariantB.neutral_grid_constraint,
      ``SeedCore.L6_VariantB.Fourier.VariantB.constraint_iff,
      ``SeedCore.L6_VariantB.Fourier.VariantB.full_constraint_fails,
      ``SeedCore.L6_VariantB.Fourier.VariantB.neutral_constraint,
      ``SeedCore.L6_VariantB.Fourier.VariantB.quadratic_impossible] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_VariantB.Fourier.VariantB.path_growing,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_growing_zero] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_VariantB.Fourier.VariantB.flow_of_kernel,
      ``SeedCore.L6_VariantB.Fourier.VariantB.supported_on_axis,
      ``SeedCore.L6_VariantB.Fourier.VariantB.fixed_e,
      ``SeedCore.L6_VariantB.Fourier.VariantB.affine_a,
      ``SeedCore.L6_VariantB.Fourier.VariantB.first_axis,
      ``SeedCore.L6_VariantB.Fourier.VariantB.first_axis_cont,
      ``SeedCore.L6_VariantB.Fourier.VariantB.first_axis_grid] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_VariantB.Fourier.VariantB.secular_error,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_distance_lower,
      ``SeedCore.L6_VariantB.Fourier.VariantB.path_window_iff] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_NonlinearCoupledContinuumGate.E0_zero,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.E0_one,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.E0N_zero,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.E0N_one,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.initial_gauss_q,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.start_grid_q] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_NonlinearCoupledContinuumGate.ChargeProblem.grid_gauss,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.charge_zero,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.dirac_coordinates] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_NonlinearCoupledContinuumGate.gateV2_iff] do
    requireAxis n .ExternalParameter
    requireAxis n .OpenGate
  for n in [``SeedCore.L6_NonlinearCoupledContinuumGate.split_gate] do
    requireAxis n .ExternalParameter
    requireAxis n .OpenGate
  for n in [``SeedCore.L6_NonlinearCoupledContinuumGate.ChargeProblem.periodic,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.ChargeProblem.grid_unique,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.ChargeProblem.recover,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.ChargeProblem.fields_unique,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.ChargeProblem.unique,
      ``SeedCore.L6_NonlinearCoupledContinuumGate.ChargeProblem.unique_linear] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_NonlinearCoupledContinuumGate.gateV2_unique] do
    requireAxis n .ExternalParameter
    requireAxis n .OpenGate
  for n in [``SeedCore.L6_StandingModes.Standing.side_pos,
      ``SeedCore.L6_StandingModes.Standing.angle_side,
      ``SeedCore.L6_StandingModes.Standing.angle_pos,
      ``SeedCore.L6_StandingModes.Standing.angle_le,
      ``SeedCore.L6_StandingModes.Standing.sine_pos,
      ``SeedCore.L6_StandingModes.Standing.cosine_nonneg,
      ``SeedCore.L6_StandingModes.Standing.slide_add,
      ``SeedCore.L6_StandingModes.Standing.slide_zero,
      ``SeedCore.L6_StandingModes.Standing.slide_sum,
      ``SeedCore.L6_StandingModes.Standing.chart_next,
      ``SeedCore.L6_StandingModes.Standing.factor_norm,
      ``SeedCore.L6_StandingModes.Standing.factor_slide,
      ``SeedCore.L6_StandingModes.Standing.rot_sign_pi,
      ``SeedCore.L6_StandingModes.Standing.factor_pi,
      ``SeedCore.L6_StandingModes.Standing.Anti.slide_pair,
      ``SeedCore.L6_StandingModes.Standing.Anti.next,
      ``SeedCore.L6_StandingModes.Standing.Anti.prev,
      ``SeedCore.L6_StandingModes.Standing.Anti.forward,
      ``SeedCore.L6_StandingModes.Standing.Anti.backward] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_StandingModes.Standing.g0,
      ``SeedCore.L6_StandingModes.Standing.g1,
      ``SeedCore.L6_StandingModes.Standing.g2,
      ``SeedCore.L6_StandingModes.Standing.base_anti,
      ``SeedCore.L6_StandingModes.Standing.kin_anti,
      ``SeedCore.L6_StandingModes.Standing.base_even,
      ``SeedCore.L6_StandingModes.Standing.kin_even,
      ``SeedCore.L6_StandingModes.Standing.base_kin,
      ``SeedCore.L6_StandingModes.Standing.kin_kin,
      ``SeedCore.L6_StandingModes.Standing.Anti.lin,
      ``SeedCore.L6_StandingModes.Standing.EvenMode.lin,
      ``SeedCore.L6_StandingModes.Standing.kin_lin] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_StandingModes.Standing.cut_left,
      ``SeedCore.L6_StandingModes.Standing.cut_right,
      ``SeedCore.L6_StandingModes.Standing.squareC_sum,
      ``SeedCore.L6_StandingModes.Standing.crossCS_sum,
      ``SeedCore.L6_StandingModes.Standing.cut_all,
      ``SeedCore.L6_StandingModes.Standing.cut_core,
      ``SeedCore.L6_StandingModes.Standing.total_C,
      ``SeedCore.L6_StandingModes.Standing.total_cross,
      ``SeedCore.L6_StandingModes.Standing.core_cross,
      ``SeedCore.L6_StandingModes.Standing.core_square,
      ``SeedCore.L6_StandingModes.Standing.width_cases,
      ``SeedCore.L6_StandingModes.Standing.core_sine_bound,
      ``SeedCore.L6_StandingModes.Standing.core_fraction] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_StandingModes.Standing.box_full,
      ``SeedCore.L6_StandingModes.Standing.box_core,
      ``SeedCore.L6_StandingModes.Standing.width_le,
      ``SeedCore.L6_StandingModes.Standing.axis_sum,
      ``SeedCore.L6_StandingModes.Standing.box_sum,
      ``SeedCore.L6_StandingModes.Standing.square_sc,
      ``SeedCore.L6_StandingModes.Standing.total_S,
      ``SeedCore.L6_StandingModes.Standing.box_f,
      ``SeedCore.L6_StandingModes.Standing.box_g,
      ``SeedCore.L6_StandingModes.Standing.box_fg] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L6_StandingModes.Standing.tau_nonneg,
      ``SeedCore.L6_StandingModes.Standing.tau_le,
      ``SeedCore.L6_StandingModes.Standing.omega_sq,
      ``SeedCore.L6_StandingModes.Standing.omega_ge,
      ``SeedCore.L6_StandingModes.Standing.mass_large,
      ``SeedCore.L6_StandingModes.Standing.omega_large,
      ``SeedCore.L6_StandingModes.Standing.coeff_large,
      ``SeedCore.L6_StandingModes.Standing.dispersion] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_StandingModes.Standing.wave_kin,
      ``SeedCore.L6_StandingModes.Standing.wave_mass,
      ``SeedCore.L6_StandingModes.Standing.lane_anti,
      ``SeedCore.L6_StandingModes.Standing.packet_anti,
      ``SeedCore.L6_StandingModes.Standing.lane_even,
      ``SeedCore.L6_StandingModes.Standing.lane_kin,
      ``SeedCore.L6_StandingModes.Standing.packet_eigen,
      ``SeedCore.L6_StandingModes.Standing.high_eigen,
      ``SeedCore.L6_StandingModes.Standing.low_eigen] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_StandingModes.Standing.high_sq,
      ``SeedCore.L6_StandingModes.Standing.low_sq,
      ``SeedCore.L6_StandingModes.Standing.high_low,
      ``SeedCore.L6_StandingModes.Standing.low_high,
      ``SeedCore.L6_StandingModes.Standing.size_pos,
      ``SeedCore.L6_StandingModes.Standing.box_amount,
      ``SeedCore.L6_StandingModes.Standing.total_amount,
      ``SeedCore.L6_StandingModes.Standing.amount_floor,
      ``SeedCore.L6_StandingModes.Standing.half_amount] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_StandingModes.Standing.blend_anti,
      ``SeedCore.L6_StandingModes.Standing.states_split,
      ``SeedCore.L6_StandingModes.Standing.pair_common,
      ``SeedCore.L6_StandingModes.Standing.wave_inner,
      ``SeedCore.L6_StandingModes.Standing.inner_blend,
      ``SeedCore.L6_StandingModes.Standing.states_inner,
      ``SeedCore.L6_StandingModes.Standing.norm_star,
      ``SeedCore.L6_StandingModes.Standing.box_norm,
      ``SeedCore.L6_StandingModes.Standing.states_norm,
      ``SeedCore.L6_StandingModes.Standing.core_norm,
      ``SeedCore.L6_StandingModes.Standing.states_H,
      ``SeedCore.L6_StandingModes.Standing.states_energy,
      ``SeedCore.L6_StandingModes.Standing.states_square] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_StandingModes.Standing.linkForm_common,
      ``SeedCore.L6_StandingModes.Standing.wave_current,
      ``SeedCore.L6_StandingModes.Standing.wave_density,
      ``SeedCore.L6_StandingModes.Standing.wave_neutral,
      ``SeedCore.L6_StandingModes.Standing.wave_source_zero,
      ``SeedCore.L6_StandingModes.Standing.flux_zero,
      ``SeedCore.L6_StandingModes.Standing.magnetic_zero,
      ``SeedCore.L6_StandingModes.Standing.electromagnetic_zero,
      ``SeedCore.L6_StandingModes.Standing.no_current,
      ``SeedCore.L6_StandingModes.Standing.empty_gauss] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_StandingModes.Standing.scale_le_one,
      ``SeedCore.L6_StandingModes.Standing.speed_pos,
      ``SeedCore.L6_StandingModes.Standing.weightP_pos,
      ``SeedCore.L6_StandingModes.Standing.weightM_pos,
      ``SeedCore.L6_StandingModes.Standing.harmonic_norm,
      ``SeedCore.L6_StandingModes.Standing.plus_norm,
      ``SeedCore.L6_StandingModes.Standing.minus_norm,
      ``SeedCore.L6_StandingModes.Standing.unit_weight,
      ``SeedCore.L6_StandingModes.Standing.net_weight,
      ``SeedCore.L6_StandingModes.Standing.field_norm,
      ``SeedCore.L6_StandingModes.Standing.field_core,
      ``SeedCore.L6_StandingModes.Standing.field_bound,
      ``SeedCore.L6_StandingModes.Standing.field_energy,
      ``SeedCore.L6_StandingModes.Standing.field_square] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_StandingModes.Standing.harmonic_deriv,
      ``SeedCore.L6_StandingModes.Standing.field_deriv,
      ``SeedCore.L6_StandingModes.Standing.orbit_deriv,
      ``SeedCore.L6_StandingModes.Standing.orbit_solves,
      ``SeedCore.L6_StandingModes.Standing.orbit_energy,
      ``SeedCore.L6_StandingModes.Standing.orbit_moment,
      ``SeedCore.L6_StandingModes.Standing.large_moment,
      ``SeedCore.L6_StandingModes.Standing.moment_diverges,
      ``SeedCore.L6_StandingModes.Standing.core_strict] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_StandingModes.Standing.literal_gate] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_StandingModes.Standing.small_A_bound,
      ``SeedCore.L6_StandingModes.Standing.small_A_even,
      ``SeedCore.L6_StandingModes.Standing.winding,
      ``SeedCore.L6_StandingModes.Standing.shift_phases,
      ``SeedCore.L6_StandingModes.Standing.shift_H,
      ``SeedCore.L6_StandingModes.Standing.shift_current,
      ``SeedCore.L6_StandingModes.Standing.shift_flat,
      ``SeedCore.L6_StandingModes.Standing.shift_magnetic,
      ``SeedCore.L6_StandingModes.Standing.shift_source,
      ``SeedCore.L6_StandingModes.Standing.gauge_density,
      ``SeedCore.L6_StandingModes.Standing.shift_density,
      ``SeedCore.L6_StandingModes.Standing.shift_moment,
      ``SeedCore.L6_StandingModes.Standing.shift_energy] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_StandingModes.Standing.shift_solves,
      ``SeedCore.L6_StandingModes.Standing.shift_free,
      ``SeedCore.L6_StandingModes.Standing.shift_total,
      ``SeedCore.L6_StandingModes.Standing.shift_unit,
      ``SeedCore.L6_StandingModes.Standing.shift_box,
      ``SeedCore.L6_StandingModes.Standing.shift_gauss] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_StandingModes.Standing.limit_h,
      ``SeedCore.L6_StandingModes.Standing.limit_angle,
      ``SeedCore.L6_StandingModes.Standing.limit_width,
      ``SeedCore.L6_StandingModes.Standing.core_ratio_eq,
      ``SeedCore.L6_StandingModes.Standing.limit_core_ratio,
      ``SeedCore.L6_StandingModes.Standing.side_ratio_eq,
      ``SeedCore.L6_StandingModes.Standing.limit_side_ratio,
      ``SeedCore.L6_StandingModes.Standing.limit_mass,
      ``SeedCore.L6_StandingModes.Standing.limit_tau,
      ``SeedCore.L6_StandingModes.Standing.limit_omega,
      ``SeedCore.L6_StandingModes.Standing.limit_coeff,
      ``SeedCore.L6_StandingModes.Standing.amount_eq,
      ``SeedCore.L6_StandingModes.Standing.amount_limit,
      ``SeedCore.L6_StandingModes.Standing.concentration_limit,
      ``SeedCore.L6_StandingModes.Standing.scaled_moment_limit] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_StandingModes.Standing.sin_half,
      ``SeedCore.L6_StandingModes.Standing.cos_half,
      ``SeedCore.L6_StandingModes.Standing.half_bound,
      ``SeedCore.L6_StandingModes.Standing.sharp_sine,
      ``SeedCore.L6_StandingModes.Standing.cLimit_pos,
      ``SeedCore.L6_StandingModes.Standing.cLimit_pi,
      ``SeedCore.L6_StandingModes.Standing.ratio_sharp,
      ``SeedCore.L6_StandingModes.Standing.tau_strict,
      ``SeedCore.L6_StandingModes.Standing.strict_amount,
      ``SeedCore.L6_StandingModes.Standing.optimal_fraction] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_StandingModes.Standing.imbalance_common,
      ``SeedCore.L6_StandingModes.Standing.polarization_gauge,
      ``SeedCore.L6_StandingModes.Standing.imbalance_blend,
      ``SeedCore.L6_StandingModes.Standing.shape_sum,
      ``SeedCore.L6_StandingModes.Standing.polarization_eq] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_StandingModes.Standing.obs_zero,
      ``SeedCore.L6_StandingModes.Standing.obs_later,
      ``SeedCore.L6_StandingModes.Standing.contrast_eq,
      ``SeedCore.L6_StandingModes.Standing.contrast_limit,
      ``SeedCore.L6_StandingModes.Standing.tick_limit,
      ``SeedCore.L6_StandingModes.Standing.opposite_limits,
      ``SeedCore.L6_StandingModes.Standing.no_continuous_limit_at_zero] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalizationCriterion.flat_source_free,
      ``SeedCore.L6_LocalizationCriterion.second_moment_unbounded] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalizationCriterion.insufficiency] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalizationCriterion.reduced_flat,
      ``SeedCore.L6_LocalizationCriterion.reduced_unbounded] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalizationCriterion.small_scale_insufficiency] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L6_LocalizationCriterion.candidate_iff] do
    requireAxis n .ConditionalSelection
    requireAxis n .OpenGate
  for n in [``SeedCore.L6_LocalizationCriterion.moment_separates,
      ``SeedCore.L6_LocalizationCriterion.candidate_excludes_standing] do
    requireAxis n .ConditionalSelection
    requireAxis n .OpenGate
  for n in [``SeedCore.L6_LocalizationCriterion.strict_filter] do
    requireAxis n .ConditionalSelection
    requireAxis n .OpenGate
  for n in [``SeedCore.L7_CanonicalFlow.unique_grid,
      ``SeedCore.L7_CanonicalFlow.trajectory_spec,
      ``SeedCore.L7_CanonicalFlow.grid_iff,
      ``SeedCore.L7_CanonicalFlow.charge_grid,
      ``SeedCore.L7_CanonicalFlow.free_grid,
      ``SeedCore.L7_CanonicalFlow.charged_grid] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_CanonicalFlow.gate_grid] do
    requireAxis n .ExternalParameter
    requireAxis n .OpenGate
  for n in [``SeedCore.L7_CanonicalFlow.linear_all_nodes,
      ``SeedCore.L7_CanonicalFlow.wrong_free_data,
      ``SeedCore.L7_CanonicalFlow.blend_continuous,
      ``SeedCore.L7_CanonicalFlow.reconstructed_start,
      ``SeedCore.L7_CanonicalFlow.initial_limit] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_MeshCauchy.sample_periodic,
      ``SeedCore.L7_MeshCauchy.node_read,
      ``SeedCore.L7_MeshCauchy.required] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_MeshCauchy.MeshCauchy.pointwise,
      ``SeedCore.L7_MeshCauchy.MeshCauchy.uniform,
      ``SeedCore.L7_MeshCauchy.MeshCauchy.continuous,
      ``SeedCore.L7_MeshCauchy.MeshCauchy.all_sites,
      ``SeedCore.L7_MeshCauchy.MeshCauchy.initial,
      ``SeedCore.L7_MeshCauchy.MeshCauchy.periodic] do
    requireAxis n .ConditionalSelection
  for n in [``SeedCore.L7_MeshCauchy.grid_faraday,
      ``SeedCore.L7_MeshCauchy.MeshCauchy.faraday,
      ``SeedCore.L7_MeshCauchy.trace_agrees,
      ``SeedCore.L7_MeshCauchy.limit_laws,
      ``SeedCore.L7_MeshCauchy.canonical_criterion,
      ``SeedCore.L7_MeshCauchy.unique_criterion] do
    requireAxis n .ConditionalSelection
  for n in [``SeedCore.L7_MeshCauchy.gateV2_canonical] do
    requireAxis n .ConditionalSelection
    requireAxis n .OpenGate
  for n in [``SeedCore.L7_MeshCauchy.nonlinear_canonical] do
    requireAxis n .ConditionalSelection
    requireAxis n .OpenGate
  for n in [``SeedCore.L7_MeshCauchy.linear_canonical] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_BlockPassage.magnetic_formula,
      ``SeedCore.L7_BlockPassage.spinor_formula,
      ``SeedCore.L7_BlockPassage.charged_local,
      ``SeedCore.L7_BlockPassage.charged_residual,
      ``SeedCore.L7_BlockPassage.trace_residual] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_BlockPassage.Passage.Tracks.at,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.along,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.map,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.pair,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.pi,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.const,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.congr,
      ``SeedCore.L7_BlockPassage.Passage.move_add,
      ``SeedCore.L7_BlockPassage.Passage.move_zero,
      ``SeedCore.L7_BlockPassage.Passage.move_comm,
      ``SeedCore.L7_BlockPassage.Passage.move_dist,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.moved,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.continuous,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.local_uniform,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.of_uniform,
      ``SeedCore.L7_BlockPassage.Passage.sample_tracks] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L7_BlockPassage.Passage.choose_blocks,
      ``SeedCore.L7_BlockPassage.Passage.back_delta,
      ``SeedCore.L7_BlockPassage.Passage.avg_eval,
      ``SeedCore.L7_BlockPassage.Passage.avg_move,
      ``SeedCore.L7_BlockPassage.Passage.avg_comm,
      ``SeedCore.L7_BlockPassage.Passage.telescope,
      ``SeedCore.L7_BlockPassage.Passage.block_eval,
      ``SeedCore.L7_BlockPassage.Passage.block_move,
      ``SeedCore.L7_BlockPassage.Passage.block_back,
      ``SeedCore.L7_BlockPassage.Passage.TimeLaw.avg_time,
      ``SeedCore.L7_BlockPassage.Passage.TimeLaw.block_time] do
    requireAxis n .UnconditionalCore
  for n in [``SeedCore.L7_BlockPassage.Passage.avg_bound,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.avg_limit,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.block_limit,
      ``SeedCore.L7_BlockPassage.Passage.Spatial.line,
      ``SeedCore.L7_BlockPassage.Passage.Spatial.quotient,
      ``SeedCore.L7_BlockPassage.Passage.Accurate.component,
      ``SeedCore.L7_BlockPassage.Passage.Accurate.coarse,
      ``SeedCore.L7_BlockPassage.Passage.Accurate.forward,
      ``SeedCore.L7_BlockPassage.Passage.Accurate.backward] do
    requireAxis n .ConditionalSelection
  for n in [``SeedCore.L7_BlockPassage.Passage.balance_apply,
      ``SeedCore.L7_BlockPassage.Passage.balance_block,
      ``SeedCore.L7_BlockPassage.Passage.Tracks.time_limit,
      ``SeedCore.L7_BlockPassage.Passage.smoothed_balance,
      ``SeedCore.L7_BlockPassage.Passage.first_order,
      ``SeedCore.L7_BlockPassage.Passage.static_balance,
      ``SeedCore.L7_BlockPassage.Passage.second_order] do
    requireAxis n .ConditionalSelection
  for n in [``SeedCore.L7_BlockPassage.Passage.node_int,
      ``SeedCore.L7_BlockPassage.Passage.node_next,
      ``SeedCore.L7_BlockPassage.Passage.node_prev,
      ``SeedCore.L7_BlockPassage.Passage.spin_tracks,
      ``SeedCore.L7_BlockPassage.Passage.link_tracks,
      ``SeedCore.L7_BlockPassage.Passage.field_tracks,
      ``SeedCore.L7_BlockPassage.Passage.spin_eq,
      ``SeedCore.L7_BlockPassage.Passage.spin_recover,
      ``SeedCore.L7_BlockPassage.Passage.link_recover,
      ``SeedCore.L7_BlockPassage.Passage.density_recover,
      ``SeedCore.L7_BlockPassage.Passage.grid_spin] do
    requireAxis n .ConditionalSelection
  for n in [``SeedCore.L7_BlockPassage.Passage.kinD_apply,
      ``SeedCore.L7_BlockPassage.Passage.fluxD_same,
      ``SeedCore.L7_BlockPassage.Passage.fluxD_smul,
      ``SeedCore.L7_BlockPassage.Passage.fluxD_difference,
      ``SeedCore.L7_BlockPassage.Passage.linkFlux_prev,
      ``SeedCore.L7_BlockPassage.Passage.divergence_dirac,
      ``SeedCore.L7_BlockPassage.Passage.continuum_dirac,
      ``SeedCore.L7_BlockPassage.Passage.expCoeff_exact,
      ``SeedCore.L7_BlockPassage.Passage.expCoeff_limit,
      ``SeedCore.L7_BlockPassage.Passage.edgeD_eval,
      ``SeedCore.L7_BlockPassage.Passage.edgeD_limit,
      ``SeedCore.L7_BlockPassage.Passage.lowerD_limit,
      ``SeedCore.L7_BlockPassage.Passage.edge_identity,
      ``SeedCore.L7_BlockPassage.Passage.dirac_balance,
      ``SeedCore.L7_BlockPassage.Passage.dirac_limit] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_BlockPassage.Passage.bg_limit,
      ``SeedCore.L7_BlockPassage.Passage.source_limit,
      ``SeedCore.L7_BlockPassage.Passage.gauss_balance,
      ``SeedCore.L7_BlockPassage.Passage.gauss_limit] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_BlockPassage.Passage.bond_same,
      ``SeedCore.L7_BlockPassage.Passage.bond_continuous,
      ``SeedCore.L7_BlockPassage.Passage.amp_limit,
      ``SeedCore.L7_BlockPassage.Passage.current_scaled,
      ``SeedCore.L7_BlockPassage.Passage.face_scaled,
      ``SeedCore.L7_BlockPassage.Passage.magnetic_scaled,
      ``SeedCore.L7_BlockPassage.Passage.ampere_balance,
      ``SeedCore.L7_BlockPassage.Passage.ampere_limit] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_SpatialCriterion.MeshCauchy.derives_laws,
      ``SeedCore.L7_SpatialCriterion.classical_solution,
      ``SeedCore.L7_SpatialCriterion.classical_criterion] do
    requireAxis n .ConditionalSelection
  for n in [``SeedCore.L7_SpatialCriterion.nonlinear_of_spatial] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
    requireAxis n .OpenGate
  for n in [``SeedCore.L7_SpatialCriterion.gateV2_spatial] do
    requireAxis n .ConditionalSelection
    requireAxis n .OpenGate
  for n in [``SeedCore.L7_SpatialCriterion.regular_gateV2] do
    requireAxis n .ConditionalSelection
    requireAxis n .OpenGate
  for n in [``SeedCore.L7_SpatialCriterion.restriction_diff,
      ``SeedCore.L7_SpatialCriterion.axis_diff,
      ``SeedCore.L7_SpatialCriterion.axis_spatial,
      ``SeedCore.L7_SpatialCriterion.spatial_regular_of_smooth,
      ``SeedCore.L7_SpatialCriterion.spatial_of_C2] do
    requireAxis n .ConditionalSelection
  for n in [``SeedCore.L7_SpatialCriterion.gateV2_of_C2] do
    requireAxis n .ConditionalSelection
    requireAxis n .OpenGate
  for n in [``SeedCore.L7_NeutralTrace.neutral_trace,
      ``SeedCore.L7_NeutralTrace.neutral_analytic,
      ``SeedCore.L7_NeutralTrace.neutral_spatial,
      ``SeedCore.L7_NeutralTrace.neutral_mesh,
      ``SeedCore.L7_NeutralTrace.neutral_unique,
      ``SeedCore.L7_NeutralTrace.neutral_residual] do
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_NeutralTrace.all_charge_split] do
    requireAxis n .ConditionalSelection
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_UnifiedArchitectureV4.all_lifted_grids] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_UnifiedArchitectureV4.embedded_standing] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_UnifiedArchitectureV4.gate_lifts] do
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCore.L7_UnifiedArchitectureV4.coupled_under_regularity] do
    requireAxis n .ConditionalSelection
    requireAxis n .OpenGate
  for n in [``SeedCore.L7_UnifiedArchitectureV4.standing_filter] do
    requireAxis n .ConditionalSelection
    requireAxis n .OpenGate
  for n in [``SeedCore.L7_UnifiedArchitectureV4.unifiedV4] do
    requireAxis n .ConditionalSelection
    requireAxis n .SeparateGaugeSector
    requireAxis n .ExternalParameter
  for n in [``SeedCoreV2Registry.Wave33B.module_count] do
    requireAxis n .UnconditionalCore

/-! ## Aksjomaty indeksu i wszystkich wskazanych twierdzeń

Wydruk nazw jest generowany z tej samej listy co karty. Osobny wydruk uzupełnia
jedyną rolę rejestru bez własnego wydruku w v2.4.
-/
#print axioms Assumption
#print axioms Assumption.label
#print axioms Topic
#print axioms registryProofs
#print axioms notices
#print axioms movedFromV24
#print axioms topics
#print axioms frontierV4
#print axioms weakWitness
#print axioms proofNames
#print axioms priorities
#print axioms requireAxis
#print axioms SeedCore.L5_SeedLorentzLinks.invariantSq_SL2C

set_option maxHeartbeats 0 in
run_cmd do
  for n in proofNames do
    if n != ``SeedCore.L5_SeedLorentzLinks.invariantSq_SL2C then
      Elab.Command.elabCommand (← `(command| #print axioms $(mkIdent n)))

end SeedCoreV2PortalIndex
