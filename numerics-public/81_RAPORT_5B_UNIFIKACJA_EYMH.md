# 81 — Raport Etapu 5B: jeden monopol Einsteina–Yanga–Millsa–Higgsa daje i ładunek 1B/2B, i optykę 4B (bez ręcznego γ i bez zewnętrznego Φ)

- Etap 5B. [Usunięto cytat z prywatnej korespondencji.]
- Protokół: `80_PROTOKOL_5B_UNIFIKACJA_EYMH.md` (sha256 `5a096cce…a0a8`). Zamrożony 2026-12-19T22:37:43Z razem z kodem, progami i skryptem (`80_FREEZE_5B.sha256`, sha256 `13f8429d…2c90`).
- Przebieg produkcyjny: start 2026-12-19T22:40:07Z, koniec 2026-12-20T00:07:16Z (1 h 27 min). Kolejno: Część I, Część III, bramka L, 8 przebiegów kratowych, analiza. Wszystkie 12 kroków zakończyło się rc = 0, a kontrola SHA na końcu dała 11/11 OK.
- Sprzęt: lokalny Mac, Intel Core i7-7920HQ (4 rdzenie / 8 wątków), 16 GB RAM. Oprogramowanie: Python 3.9.6, NumPy 1.26.4, SciPy 1.13.1, PyTorch 2.2.2 (float64, 4 wątki). Zdalne maszyny były nieosiągalne, więc liczyłem lokalnie.
- Werdykty liczy wyłącznie zamrożony `analyse_5b.py`. Tabele składa skrypt post-hoc `make_tables_5b.py`, który tylko formatuje wyniki i nie liczy werdyktów.

## 0. Werdykt

| pozycja | werdykt |
|---|---|
| Część I — grawitujący monopol (BVP, 6 kryteriów numerycznych + 5 fizycznych × 2 warianty + falsyfikator) | **PASS (17/17)** |
| Część II — bramka L na ośrodkach 5B | **PASS (L1–L5)** |
| Część II — bramki produkcyjne P1–P9 (8 przebiegów) | **64/64 PASS** |
| Część II — fizyka: A5, B5, S5, M5, N5 | **PASS (14/14)** |
| Część III — ładunek DT/Bargmanna na tle grawitującym | **PASS (5/5)** |
| **Werdykt 5B** | **PASS** |

**W jednym zdaniu:** jedno działanie EYMH z wejściami (v, λ, α_G) daje jednocześnie trzy rzeczy, bez ręcznego γ i bez zewnętrznego Φ:
- **metrykę** z defektem wiązania, α(0) < 1, γ_eff → 1 (dokładność 4e-8) i (n−1)ρ/(G M_ADM) → 2 z jawną poprawką RN;
- **foton na kracie 4B** w tym ośrodku, który odtwarza prognozę Lean z γ = 1 i masą ADM:
  - ugięcie: ρ_θ = 0,985 / 0,980 przy b = 32 oraz 0,994 / 0,991 przy b = 48;
  - Shapiro: ρ_τ = 1,007 / 1,000 oraz 1,005 / 1,001;
- **ładunek magnetyczny** Q = 1 (dokładność 2e-14) na tle grawitującym, równy ładunkowi RN odczytanemu z metryki (Q_RN = 1 z dokładnością 8e-6).

Falsyfikator α_G = 0 przeszedł cały potok BVP i dał na kracie wynik bitowo równy próżni 4B (ten sam SHA pól).

**Co to znaczy, a czego nie znaczy.** Etap 4B pokazał, że krata optyczna z Lean odtwarza ugięcie i opóźnienie Shapiro dla *zadanego z zewnątrz* γ i Φ. W 5B nic takiego nie jest zadane. Wejściami są tylko (v, λ, α_G = 4πGv²), a ośrodek n_opt = ψ²/α wychodzi z samouzgodnionego rozwiązania tego samego monopola 't Hoofta–Polyakova, którego ładunek liczyły etapy 1B/2B (Higgs adjointowy = wektor Blocha ziarna). To jest znana fizyka: Breitenlohner–Forgács–Maison 1992 dla monopola, Plebański 1960 dla optyki (§7). Etap 5B pokazuje, że osadza się ona w SEED bez ręcznych parametrów optycznych. Nie wyprowadza wartości G (α_G jest wejściem) ani koloru SU(3).

## 1. Integralność i kolejność zdarzeń

| czas (UTC) | zdarzenie |
|---|---|
| 22:37:43 | zamrożenie: `80_FREEZE_5B.sha256` (11 plików: protokół, 5 plików kodu 5B, 3 kopie 4B/v2, progi, skrypt) |
| 22:38:20 | `80_FREEZE_5B.sha256` na Drive, `cmp` IDENTYCZNY (przed startem) |
| 22:39:49 | `80_PROTOKOL_5B_UNIFIKACJA_EYMH.md` na Drive, `cmp` IDENTYCZNY (przed startem) |
| 22:40:07 | start `run_5b.sh`; kontrola SHA na starcie: 11/11 OK |
| 22:40:25 – 22:46:05 | kod 80_* na Drive (`run_5b.sh`, progi, `derive_einstein_sympy.py`, `charge5b.py`, `optics5b.py`, `analyse_5b.py`, `bvp5b.py`), każdy `cmp` IDENTYCZNY |
| 22:40:50 | Część I zakończona (42 s), rc = 0 |
| 22:41:04 | Część III zakończona, rc = 0 |
| 22:42:38 | bramka L zakończona, rc = 0 |
| 22:49:16 | b1_vac, rc = 0; SHA pól `723d0ef3…` = próżnia 4B |
| 22:56:10 | b1_A00 (α_G = 0, pełny potok BVP), rc = 0; bitowo = b1_vac |
| 23:02:50 | b1_A15, rc = 0 |
| 23:09:27 | b1_A05, rc = 0 |
| 23:23:51 | b2_vac, rc = 0; SHA pól `8ae345ff…` = próżnia 4B |
| 23:38:20 | b2_A00, rc = 0; bitowo = b2_vac |
| 23:52:50 | b2_A15, rc = 0 |
| 00:07:15 | b2_A05, rc = 0; `analyse_5b.py`, rc = 0: WERDYKT 5B PASS |
| 00:07:16 | kontrola SHA na końcu: 11/11 OK |

**Odstępstwo (jawne).** Protokół (akapit „Zasada” przed §0) zapowiadał wysyłkę wszystkich plików 80_* na Drive przed startem produkcji. Przed startem trafiły tam tylko manifest `80_FREEZE_5B.sha256` i protokół. Pliki kodu wysłałem 18 s – 6 min po starcie. Wpływu na wynik to nie ma:
- manifest, wysłany przed startem, wiąże każdy plik kodu sumą SHA-256;
- skrypt sprawdził te sumy na starcie (11/11 OK) i na końcu (11/11 OK);
- każda kopia na Drive jest bajtowo identyczna z plikiem lokalnym (`cmp`).

Kopie kodu 4B/v2 (`optics4b.py`, `analyse_4b.py`, `gg.py`) porównałem `cmp` z oryginałami na Drive (`66_optics4b.py`, `66_analyse_4b.py`, `43_code_gg_v2.py`): są identyczne, więc nie wysyłałem ich ponownie.

## 2. Część I — grawitujący monopol w metryce izotropowej

Metoda (§2 protokołu):
- `solve_bvp`, tol = 1e-10, R = 400, x₀ = 1e-2;
- szeregi przy zerze do rzędu x⁴;
- warunki Robina z ogonem Reissnera–Nordströma (Q_m = 1) i ładunkiem skalarnym c;
- kontynuacja α_G = 0 → 0,001 → 0,01 → 0,05 → 0,15.

Więź G^ρ_ρ = 8πG p_r nie jest używana przy rozwiązywaniu, służy wyłącznie jako sprawdzian.

### Tabela I-a. Monopol grawitujący, wartości referencyjne (R = 400, tol = 1e-10, x₀ = 1e-2)

| wariant | α_G | M_ADM [4πv/g] | defekt wiązania | α(0) | n_opt(0) | γ_eff (śr. 60–150) | (n−1)ρ/(GM) (śr. 60–150) | ładunek skalarny c |
|---|---|---|---|---|---|---|---|---|
| BPS (λ = 0) | 0.0 | 1.000000000 | — | 1.000000 | 1.00000 | 1.00000 | 1.98981 | 1.0000 |
| BPS (λ = 0) | 0.001 | 0.999853253 | 1.47e-04 | 0.999500 | 1.00100 | 1.00001 | 1.98983 | 0.9996 |
| BPS (λ = 0) | 0.01 | 0.998532753 | 0.0014672 | 0.995003 | 1.01007 | 1.00010 | 1.98999 | 0.9956 |
| BPS (λ = 0) | 0.05 | 0.992668791 | 0.0073312 | 0.975079 | 1.05173 | 1.00049 | 1.99073 | 0.9780 |
| BPS (λ = 0) | 0.15 | 0.978043229 | 0.021957 | 0.925699 | 1.16658 | 1.00144 | 1.99251 | 0.9342 |
| miękki (λ = 0,5) | 0.0 | 1.237701040 | — | 1.000000 | 1.00000 | 1.00207 | 1.99383 | 0 |
| miękki (λ = 0,5) | 0.001 | 1.237411956 | 2.89e-04 | 0.999157 | 1.00187 | 1.00208 | 1.99385 | 0 |
| miękki (λ = 0,5) | 0.01 | 1.234810729 | 0.0028903 | 0.991576 | 1.01889 | 1.00217 | 1.99403 | 0 |
| miękki (λ = 0,5) | 0.05 | 1.223261332 | 0.01444 | 0.958120 | 1.09910 | 1.00256 | 1.99484 | 0 |
| miękki (λ = 0,5) | 0.15 | 1.194471867 | 0.043229 | 0.876155 | 1.33777 | 1.00351 | 1.99678 | 0 |

### Tabela I-b. Asymptotyka: dopasowanie w oknie x ∈ [60, 150] a przewidywanie RN + ładunek skalarny

| wariant | α_G | g₀ | g₁ | g₁ pred | max\|γ−1−g₁ᵖ/x\| | d₀ | d₁ | d₁ pred | max\|D−2−d₁ᵖ/x\| | max\|D−2\| surowe | Q_RN |
|---|---|---|---|---|---|---|---|---|---|---|---|
| BPS | 0.01 | 1 | 0.00968803 | 0.009688 | 1.4e-06 | 2 | -0.981797 | -0.981796 | 3.7e-06 | 0.01637 | 1.0000008 |
| BPS | 0.05 | 0.999999999 | 0.0481754 | 0.0481751 | 6.8e-06 | 2.00000002 | -0.909582 | -0.909577 | 1.8e-05 | 0.01518 | 1.0000035 |
| BPS | 0.15 | 0.999999995 | 0.142545 | 0.142543 | 1.9e-05 | 2.00000004 | -0.733211 | -0.7332 | 4.8e-05 | 0.01227 | 1.0000076 |
| miękki | 0.01 | 1.00000004 | 0.211709 | 0.211721 | 2.2e-05 | 2 | -0.585772 | -0.585771 | 2.7e-06 | 0.009766 | 1.0000006 |
| miękki | 0.05 | 1.00000004 | 0.250233 | 0.250244 | 2.0e-05 | 2.00000001 | -0.506083 | -0.50608 | 1.3e-05 | 0.008447 | 1.0000024 |
| miękki | 0.15 | 1.00000003 | 0.343667 | 0.343676 | 1.5e-05 | 2.00000002 | -0.314349 | -0.314344 | 3.3e-05 | 0.005272 | 1.0000042 |

### Tabela I-c. Kryteria Części I (progi z `thresholds_5b.json`)

| ID | kryterium | wynik | próg | werdykt |
|---|---|---|---|---|
| I1 | solve_bvp success (ref., zbieżność, Schwarzschild) | — | — | PASS |
| I2 | BPS α_G = 0 a rozwiązanie dokładne: \|ΔM\|, max\|ΔK\|, max\|ΔH\| | 8.6e-11 / 9.5e-13 / 9.0e-13 | ≤ 1e-09 | PASS |
| I3 | więź G^ρ_ρ = 8πG p_r (nieużyta), max względnie | 2.0e-11 | ≤ 1e-08 | PASS |
| I4 | M_ADM = M_Komar, max względnie | 6.1e-10 | ≤ 1e-08 | PASS |
| I5 | izotropowe a Schwarzschild/BFM: \|ΔM\|, max\|Δψ\|, max\|Δα\| | 4.2e-10 / 2.8e-10 / 4.0e-10 | ≤ 1e-08 | PASS |
| I6 | zbieżność: \|ΔM\| R200, \|ΔD(100)\| R200, \|ΔM\| tol 1e-9, \|ΔM\| x₀ 3e-3 | 4.1e-10 / 7.0e-10 / 2.6e-11 / 1.0e-10 | ≤ 1e-8 / 1e-7 / 1e-8 / 1e-8 | PASS |
| P-I1 BPS | M_ADM ściśle malejąca w α_G (0; 0,01; 0,05; 0,15) | 1.000000 > 0.998533 > 0.992669 > 0.978043 | — | PASS |
| P-I2 BPS | α(0) < 1 | 0.995003 / 0.975079 / 0.925699 | < 1 | PASS |
| P-I3 BPS | γ_eff → 1: max\|g₀−1\|, max\|g₁−g₁ᵖ\|, max odchyłka po korekcji | 5.2e-09 / 1.5e-06 / 1.9e-05 | 1e-4 / 2e-3 / 1e-3 | PASS |
| P-I4 BPS | (n−1)ρ/(GM) → 2: max\|d₀−2\|, max\|d₁−d₁ᵖ\|, max odchyłka po korekcji | 4.0e-08 / 1.2e-05 / 4.8e-05 | 1e-4 / 2e-3 / 1e-3 | PASS |
| P-I5 BPS | \|Q_RN − 1\| (ładunek RN z metryki) | 7.6e-06 | ≤ 0.0001 | PASS |
| P-I1 miękki | M_ADM ściśle malejąca w α_G (0; 0,01; 0,05; 0,15) | 1.237701 > 1.234811 > 1.223261 > 1.194472 | — | PASS |
| P-I2 miękki | α(0) < 1 | 0.991576 / 0.958120 / 0.876155 | < 1 | PASS |
| P-I3 miękki | γ_eff → 1: max\|g₀−1\|, max\|g₁−g₁ᵖ\|, max odchyłka po korekcji | 4.2e-08 / 1.2e-05 / 2.2e-05 | 1e-4 / 2e-3 / 1e-3 | PASS |
| P-I4 miękki | (n−1)ρ/(GM) → 2: max\|d₀−2\|, max\|d₁−d₁ᵖ\|, max odchyłka po korekcji | 1.8e-08 / 5.2e-06 / 3.3e-05 | 1e-4 / 2e-3 / 1e-3 | PASS |
| P-I5 miękki | \|Q_RN − 1\| (ładunek RN z metryki) | 4.2e-06 | ≤ 0.0001 | PASS |
| F-I | α_G = 0: ψ ≡ α ≡ n ≡ 1 bitowo na [x₀, 2R] | tak | bitowo | PASS |

Informacyjnie: |ΔM| przy R = 100 to 3.3e-09, przy tol = 1e-8 to 2.8e-10; Schwarzschild max|Δn|/(n−1) = 5.7e-08.

**Odczyt.**
- **Defekt wiązania.** M_ADM maleje ściśle z α_G. Przy α_G = 0,15 ubywa 3,5% masy płaskiej w wariancie miękkim (1,23770 → 1,19447) i 2,2% w BPS (1 → 0,97804). To grawitacyjna energia wiązania rdzenia.
- **Spowolnienie czasu w rdzeniu.** α(0) = 0,876 (miękki) i 0,926 (BPS) przy α_G = 0,15. Wewnętrzny współczynnik załamania n_opt(0) wynosi wtedy 1,338 i 1,167.
- **γ_eff → 1 wychodzi z rozwiązania.** W żadnym miejscu nie wpisałem γ. Dopasowanie γ_eff = g₀ + g₁/x + g₂/x² daje g₀ = 1 z dokładnością ≤ 4e-8. Współczynnik g₁ zgadza się z wyprowadzonym a priori wzorem 3m/4 + α_G(1−c²)/(4m) z dokładnością ≤ 1,2e-5.
- **(n−1)ρ/(G M_ADM) → 2 = 1 + γ.** d₀ = 2 z dokładnością ≤ 4e-8, a d₁ zgadza się z przewidywaniem RN z dokładnością ≤ 1,2e-5. Surowe D odchyla się od 2 w oknie [60, 150] maksymalnie o 0,005–0,016 (0,3–0,8%). Po odjęciu jawnej poprawki RN d₁/x reszta spada do ≤ 5e-5.
- **Ładunek RN z samej metryki: Q_RN = 1** z dokładnością ≤ 8e-6. Metryka „wie”, że źródło niesie jeden kwant ładunku magnetycznego (§4).
- **Spójność.** M_ADM = M_Komar (twierdzenie wiriałowe Tolmana) z dokładnością 6e-10. Niezależny solver w cechowaniu Schwarzschilda/BFM, po dokładnej transformacji do współrzędnych izotropowych, zgadza się z dokładnością 4e-10. BPS przy α_G = 0 odtwarza rozwiązanie dokładne Prasada–Sommerfielda (|M − 1| = 9e-11).

### 2.1 Porównanie ze wstępną tabelą użytkownika

| wariant | α_G | M: tabela / 5B | min α: tabela / 5B | γ: tabela / 5B (śr. 60–150) / 5B przy c = 0 (x = 100) | (n−1)ρ/GM: tabela / 5B (śr. 60–150) |
|---|---|---|---|---|---|
| BPS | 0.001 | 0.999853 / 0.999853 | 0.99950 / 0.99950 | 1.0026 / 1.00001 / 1.00251 | 1.9891 / 1.98983 |
| BPS | 0.05 | 0.992669 / 0.992669 | 0.97508 / 0.97508 | 1.0029 / 1.00049 / 1.00289 | 1.9900 / 1.99073 |
| BPS | 0.15 | 0.978045 / 0.978043 | 0.92570 / 0.92570 | 1.0037 / 1.00144 / 1.00366 | 1.9918 / 1.99251 |
| miękki | 0.001 | 1.237412 / 1.237412 | 0.99916 / 0.99916 | 1.0028 / 1.00208 / — | 1.9940 / 1.99385 |
| miękki | 0.05 | 1.223261 / 1.223261 | 0.95812 / 0.95812 | 1.0032 / 1.00256 / — | 1.9949 / 1.99484 |
| miękki | 0.15 | 1.194472 / 1.194472 | 0.87615 / 0.87616 | 1.0040 / 1.00351 / — | 1.9967 / 1.99678 |

Co z tego wynika:
- **Masy i α się zgadzają.** M_ADM i min α zgadzają się do 6 cyfr (0,87615 a 0,87616 to tylko zaokrąglenie wartości 0,876155). Jedyny wyjątek to 0,978045 a 0,978043 dla BPS przy 0,15, czyli różnica 2e-6. Ta różnica jest ok. 5000 razy większa niż błąd zbieżności 5B (|ΔM| ≤ 4e-10 między R = 200 a 400), więc pochodzi z dyskretyzacji obliczenia wstępnego.
- **(n−1)ρ/GM się zgadza.** Różnica nie przekracza ±0,0008. Zależy ona od sposobu uśredniania w oknie, bo D zmienia się w nim nawet o 0,5%.
- **γ_eff dla BPS się nie zgadza, i to jest wynik merytoryczny.** Bezmasowy ogon Higgsa BPS, H = 1 − c/x, niesie ładunek skalarny c ≈ 1 (0,996 / 0,978 / 0,934). Jego ciśnienie kasuje człon Reissnera–Nordströma w γ_eff, więc γ_eff − 1 ≈ 3m/(4x). Wartości tabeli pokrywają się do 1e-4 z przewidywaniem dla c = 0 przy x = 100 (ostatnia liczba w kolumnie γ). To sugeruje, że w obliczeniu wstępnym ładunek skalarny nie wszedł do metryki. Wynik 5B dla BPS potwierdzają trzy niezależne drogi:
  - dopasowanie g₁ do wzoru z c zmierzonym z ogona H (zgodność 2e-6);
  - więź G^ρ_ρ;
  - solver Schwarzschilda.
- **γ_eff dla wariantu miękkiego: mała systematyczna różnica.** Tabela daje wartości wyższe o 0,0005–0,0007 przy tych samych M. Nie znam estymatora γ użytego w tabeli wstępnej (okna, definicji). Wartości 5B mają definicję z protokołu: (ψ²−1)/(1−α), średnia na [60, 150]. Ich część 1/x zgadza się z przewidywaniem RN do 1e-5.

**Wzory RN i ładunku skalarnego** (protokół §2, wyprowadzone przed produkcją, potwierdzone dopasowaniem). Oznaczenia: m = α_G M_ADM, M_ADM w jednostkach 4πv/g.
- γ_eff = 1 + [3m/4 + α_G(1−c²)/(4m)]/x + O(x⁻²);
- (n−1)x/m = 2 + [7m/4 − α_G(3+c²)/(4m)]/x + O(x⁻²);
- Q_RN² = (7m/4 − d₁)·4M/3 − c²/3.

## 3. Część II — foton na kracie 4B w ośrodku n_opt(r) z Części I

Kod kratowy to bitowo kod 4B: `optics4b.py`, sha256 `d27b37ca…afbaa`, sprawdzany przy każdym starcie. Podmieniona jest tylko funkcja budowy ośrodka:
- n_opt(p) = n̂(g v_lat |p − s|), v_lat = 2, λ = 0,5;
- G M_ADM(lat) = 0,08959 (α_G = 0,15) i 0,03058 (α_G = 0,05).

Prognoza odniesienia to Lean z γ = 1 i masą ADM. Ani γ, ani GM nie wchodzą do ośrodka.

### Tabela II-a. Bramka L na ośrodkach 5B (24×20×16, ziarno 50501)

| ID | test | wynik | próg | zaliczone |
|---|---|---|---|---|
| L1 | Lean 1:1 (pętle a wektorowo), energia | 1.8e-15 / 2.6e-16 | ≤ 1e-13 | tak |
| L2 | div(curlB) = 0, całkowanie przez części | 3.5e-16 / 4.1e-18 | ≤ 1e-13 | tak |
| L3 | Gauss 2000 kroków (dowolne E / E₀ = ne⁻¹curl / G0) | 1.8e-14 / 9.6e-15 / 3.5e-16 | ≤ 1e-13 | tak |
| L4 | odwracalność 1 kroku (diag. 1000/1000) | 6.2e-16 (1.3e-12) | ≤ 1e-14 | tak |
| L5 | energia cienia; \|ΔH\|/ograniczenie; stosunek dt² | 4.4e-15; 0.005528; 3.562 / 3.548 | ≤ 1e-12; < 1; [3, 5] | tak |

Ośrodki bramki: M1_soft_aG0.15: n ∈ [1.04058, 1.33037]; M2_bps_aG0.15: n ∈ [1.0324, 1.16517].

### Tabela II-b. Przebiegi produkcyjne i bramki P

| przebieg | α_G | GM_lat (ADM) | n_opt | Gauss / cień / brzeg | P1–P9 | SHA pól końcowych | czas [s] |
|---|---|---|---|---|---|---|---|
| b1_vac | — | 0 | — | 2.6e-15 / 1.8e-16 / 1.9e-06 | PASS | 723d0ef304d13a9d… | 396 |
| b1_A00 | 0.0 | 0 | [1, 1] | 2.6e-15 / 1.8e-16 / 1.9e-06 | PASS | 723d0ef304d13a9d… | 392 |
| b1_A15 | 0.15 | 0.0895854 | [1.00101, 1.25334] | 3.4e-15 / 5.4e-16 / 1.9e-06 | PASS | 99d1a8f65a3dc99b… | 380 |
| b1_A05 | 0.05 | 0.0305815 | [1.00035, 1.07845] | 3.4e-15 / 3.6e-16 / 1.9e-06 | PASS | ed6a428a629ea169… | 376 |
| b2_vac | — | 0 | — | 2.3e-15 / 3.2e-16 / 3.2e-06 | PASS | 8ae345ffe3728994… | 862 |
| b2_A00 | 0.0 | 0 | [1, 1] | 2.3e-15 / 3.2e-16 / 3.2e-06 | PASS | 8ae345ffe3728994… | 840 |
| b2_A15 | 0.15 | 0.0895854 | [1.00084, 1.25334] | 2.8e-15 / 3.2e-16 / 3.2e-06 | PASS | d79ed3ae0f1890cb… | 841 |
| b2_A05 | 0.05 | 0.0305815 | [1.00029, 1.07845] | 2.8e-15 / 3.2e-16 / 3.2e-06 | PASS | 7970c5260d9fcbe7… | 836 |

Bramki produkcyjne przeszły wszystkie: 64/64 (8 przebiegów × 8 bramek, P1–P7 oraz P8 dla próżni albo P9 dla ośrodków). Maksima po wszystkich przebiegach:
- Gauss 3,4e-15;
- energia cienia 5,4e-16;
- ułamek energii przy brzegu 3,2e-6;
- fala wsteczna 1,3e-6;
- |z_c| 1,3e-15;
- konstrukcja próżniowa 2,5e-15.

**P8: bitowa odtwarzalność 4B.** Przebiegi próżniowe 5B dały SHA pól końcowych identyczne z próżnią 4B (b1 `723d0ef3…`, b2 `8ae345ff…`). Kod kraty w 5B to zatem bitowo ten sam kod co w 4B, a różnice w ośrodkach pochodzą wyłącznie z n_opt.

### Tabela II-c. Ugięcie i opóźnienie Shapiro a Lean (γ = 1, masa ADM)

| przebieg | θ_k | θ_Lean | ρ_θ | ρ_θ^RN | ρ_θ^c | τ | τ_pred | ρ_τ | ρ_τ^RN | δ_RN (θ / τ) |
|---|---|---|---|---|---|---|---|---|---|---|
| b1_A15 | 0.00986744 | 0.010016 | 0.9852 | 0.9893 | 0.9826 | 0.615551 | 0.611276 | 1.0070 | 1.0090 | -0.42% / -0.19% |
| b1_A05 | 0.00335005 | 0.00341912 | 0.9798 | 0.9864 | 0.9774 | 0.208595 | 0.208677 | 0.9996 | 1.0028 | -0.67% / -0.30% |
| b2_A15 | 0.00663742 | 0.0066773 | 0.9940 | 0.9968 | 0.9929 | 0.611005 | 0.607738 | 1.0054 | 1.0067 | -0.28% / -0.13% |
| b2_A05 | 0.00225787 | 0.00227941 | 0.9905 | 0.9950 | 0.9895 | 0.20758 | 0.207468 | 1.0005 | 1.0027 | -0.44% / -0.20% |

### Tabela II-d. Kryteria fizyczne Części II

| ID | kryterium | wynik | próg | werdykt |
|---|---|---|---|---|
| A5_b1_A15 | \|ρ_θ − 1\| | 0.01483 | ≤ 0.04 | PASS |
| B5_b1_A15 | \|ρ_τ − 1\| | 0.00699 | ≤ 0.05 | PASS |
| A5_b1_A05 | \|ρ_θ − 1\| | 0.0202 | ≤ 0.04 | PASS |
| B5_b1_A05 | \|ρ_τ − 1\| | 3.9e-04 | ≤ 0.05 | PASS |
| A5_b2_A15 | \|ρ_θ − 1\| | 0.005973 | ≤ 0.04 | PASS |
| B5_b2_A15 | \|ρ_τ − 1\| | 0.00538 | ≤ 0.05 | PASS |
| A5_b2_A05 | \|ρ_θ − 1\| | 0.009453 | ≤ 0.04 | PASS |
| B5_b2_A05 | \|ρ_τ − 1\| | 5.4e-04 | ≤ 0.05 | PASS |
| S5_A15 | \|ρ_θ(b1)/ρ_θ(b2) − 1\| (wykładnik p) | 0.008908 (p = 0.97793) | ≤ 0.03 | PASS |
| S5_A05 | \|ρ_θ(b1)/ρ_θ(b2) − 1\| (wykładnik p) | 0.01085 (p = 0.9731) | ≤ 0.03 | PASS |
| M5_b1 | \|ρ_θ(A15)/ρ_θ(A05) − 1\|; \|ρ_τ(A15)/ρ_τ(A05) − 1\| | 0.00548; 0.00739 | ≤ 0.015; ≤ 0.03 | PASS |
| M5_b2 | \|ρ_θ(A15)/ρ_θ(A05) − 1\|; \|ρ_τ(A15)/ρ_τ(A05) − 1\| | 0.00351; 0.00483 | ≤ 0.015; ≤ 0.03 | PASS |
| N5_b1 | α_G = 0 bitowo = próżnia; n ≡ 1; τ = 0 | tak; tak; τ = 0 | bitowo | PASS |
| N5_b2 | α_G = 0 bitowo = próżnia; n ≡ 1; τ = 0 | tak; tak; τ = 0 | bitowo | PASS |

### Tabela II-e. Stosunek mas i krzywe L (informacyjnie)

| konfiguracja | θ(A15)/θ(A05) | stosunek mas ADM | stosunek mas gołych | θ/ADM − 1 | θ/goła − 1 |
|---|---|---|---|---|---|
| b1 | 2.94546 | 2.92939 | 3 | +0.0055 | -0.0182 |
| b2 | 2.93969 | 2.92939 | 3 | +0.0035 | -0.0201 |

| przebieg | L = 0,5b (ρ_θ / ρ_τ) | L = b | L = 1,5b | L = 2b |
|---|---|---|---|---|
| b1_A15 | 0.9540 / 0.9940 | 0.9760 / 1.0016 | 0.9837 / 1.0056 | 0.9852 / 1.0070 |
| b1_A05 | 0.9466 / 0.9873 | 0.9693 / 0.9948 | 0.9778 / 0.9985 | 0.9798 / 0.9996 |
| b2_A15 | 0.9947 / 1.0045 | 0.9954 / 1.0052 | 0.9948 / 1.0054 | 0.9940 / 1.0054 |
| b2_A05 | 0.9898 / 1.0002 | 0.9911 / 1.0008 | 0.9910 / 1.0008 | 0.9905 / 1.0005 |

**Odczyt.**
- **Ugięcie.** Ugięcie fali na kracie zgadza się z prognozą Lean dla γ = 1 i masy ADM monopola:
  - ρ_θ = 0,985 i 0,980 przy b = 32;
  - ρ_θ = 0,994 i 0,991 przy b = 48.

  Wszystko mieści się w progu ±0,04; najgorszy przypadek to b1_A05 z odchyłką 0,020, czyli z zapasem ok. 2×. Odchyłka maleje ze wzrostem b, tak jak w 4B (część liniowa przy b = 32 wynosiła tam 0,981 θ_Lean). Po odjęciu jawnej poprawki RN (prognoza z pełnym profilem n_opt, δ_RN = −0,3 … −0,7%) wychodzi ρ_θ^RN = 0,989 / 0,986 (b1) i 0,997 / 0,995 (b2).
- **Opóźnienie Shapiro.** ρ_τ = 1,007 / 1,000 (b1) i 1,005 / 1,001 (b2), przy progu ±0,05. Krzywe L w tabeli II-e są płaskie dla b2 (0,990–0,995 dla θ i 1,000–1,005 dla τ na całym odcinku L = 0,5b … 2b).
- **Skalowanie 1/b (S5).** Q = 0,991 i 0,989, wykładnik p = 0,978 i 0,973. Kryterium ±0,03 jest spełnione.
- **Skalowanie z masą (M5).** Stosunek ρ_θ(A15)/ρ_θ(A05) wynosi 1,0055 (b1) i 1,0035 (b2) przy progu ±0,015. Stosunek ugięć θ(A15)/θ(A05) = 2,945 (b1) i 2,940 (b2):
  - jest bliski stosunkowi mas ADM 2,929 (+0,55% i +0,35%);
  - wyraźnie odbiega od stosunku mas „gołych” 3 (−1,8% i −2,0%).

  Około połowę nadwyżki nad stosunkiem ADM wyjaśnia różnica poprawek RN między A15 a A05: poprawka zawiera człon 7m/4, który rośnie z α_G i częściowo kasuje człon −3α_G/(4m). Po jej odjęciu zostaje +0,3% (b1) i +0,2% (b2). Znak i rząd wielkości tej reszty odpowiadają efektowi drugiego rzędu w GM z diagnozy 4B. Zgodnie z protokołem (§4.4) rozróżnienie ADM a masa goła podaję tylko informacyjnie. Wynik wskazuje jednak, że krata „widzi” masę ADM, czyli masę z defektem wiązania.
- **Prognozy a priori (§9 protokołu)** sprawdziły się:
  - ρ_θ(b1, A15) ≈ 0,985 → 0,9852;
  - ρ_θ(b1, A05) ≈ 0,980 → 0,9798;
  - ρ_θ(b2) ≈ 0,99–1,00 → 0,994 / 0,991;
  - S5 ≈ 0,99 → 0,991 / 0,989;
  - M5 ≈ 1,006 → 1,0055 / 1,0035;
  - ρ_τ ≈ 1,005–1,012: dla A15 trafione (1,007 / 1,005), dla A05 wyszło nieco niżej (1,000 / 1,001).
- **Porównanie z 4B** (tam γ i Φ zadane ręcznie): przy b = 32 4B dało ρ_θ = 0,9906 dla GM = 0,1, a 5B daje ρ_θ^RN = 0,9893 dla GM = 0,0896. Przy b = 48 jest to 0,9988 w 4B i 0,9968 w 5B. Optyka 4B i optyka z samouzgodnionego monopola zgadzają się więc na poziomie 0,1–0,2%.

## 4. Część III — ładunek magnetyczny na tle grawitującym

Tło 3D (N = 64, v = 0,4, konwencje `gg.py` v2):
- Higgs Φ = v H(g v r) x̂;
- linki 't Hoofta–Polyakova z K(g v r);
- α i ψ z tego samego łańcucha BVP co w Części I.

Ładunek liczę trzema definicjami z 1B/2B:
- (a) kąty bryłowe (niezmiennik Bargmanna);
- (b) fazy krawędziowe pary ziarna (`lean/SeedCharge.lean`);
- (c) DeGrand–Toussaint, wraz ze strumieniem przez zamknięte powierzchnie.

### Tabela III. Ładunek magnetyczny na tle grawitującym (N = 64, v = 0,4)

| przypadek | α_min | ψ_max | \|Q−1\| winding / seed / DT | max odchyłka od ℤ | \|Σ torus\| | powierzchnie max\|Φ−1\| | niezgodności kostek | werdykt |
|---|---|---|---|---|---|---|---|---|
| soft_aG0 | 1 | 1 | 2.2e-16 / 1.3e-14 / 1.4e-14 | 4.2e-16 | 8.6e-16 | 1.4e-14 | 0 | PASS |
| soft_aG0.15 | 0.879958 | 1.07934 | 2.2e-16 / 1.1e-14 / 1.8e-14 | 4.2e-16 | 2.4e-15 | 1.8e-14 | 0 | PASS |
| bps_aG0.15 | 0.926775 | 1.03859 | 4.4e-16 / 1.1e-14 / 2.0e-14 | 4.2e-16 | 9.8e-16 | 1.8e-14 | 0 | PASS |

III_gravity_independent: Q zaokrąglone = [1, 1, 1] → PASS. III_Q_RN_eq_Q_DT: Q_DT = 1, Q_RN ∈ [1.0000006, 1.0000076] → PASS.

**Odczyt.**
- **Ładunek nie zależy od grawitacji.** Przy α_min = 0,880 (miękki) i 0,927 (BPS), czyli przy spowolnieniu czasu w rdzeniu o 12% i 7%, ładunek wynosi Q = 1 z dokładnością ≤ 2e-14 w każdej definicji. Suma po torusie znika (≤ 2,4e-15, zgodnie z `sum_latticeMonopoleCharge_eq_zero`). Każda zamknięta powierzchnia niesie strumień 1 z dokładnością ≤ 1,8e-14. Ładunek jest topologiczny, więc metryka nie może go zmienić. Kryterium to sprawdza, że w potoku 5B nic go nie psuje.
- **Ładunek z metryki jest równy ładunkowi z topologii.** Kryterium III_Q_RN_eq_Q_DT łączy części:
  - ładunek RN odczytany z samej metryki Części I (współczynnik d₁ w n_opt), Q_RN = 1,0000006–1,0000076;
  - ładunek topologiczny Q_DT = 1 z kraty (Część III).

  Jedno działanie daje więc i grawitację, i optykę, i ładunek, a ładunek widziany przez metrykę to ten sam ładunek, który liczy topologia ziarna.
- **Część III-b nie była wykonana.** Przesunięcie modu Jackiwa–Rebbiego ku czerwieni pod α(r) jest w protokole opcjonalne (§0 pkt 5). Nie ma kryterium ani werdyktu.

## 5. Jak części składają się w jedno

| wielkość | skąd | wartość 5B (α_G = 0,15) | w 1B/2B/4B było |
|---|---|---|---|
| ładunek magnetyczny | topologia ziarna (Część III) | Q_DT = 1 (≤ 2e-14) | 1B/2B: Q = 1, ale bez grawitacji |
| ładunek w metryce | ogon RN (Część I) | Q_RN = 1,000004 (miękki), 1,000008 (BPS) | brak |
| masa grawitacyjna | M_ADM z BVP | 1,19447 (miękki), 0,97804 (BPS) [4πv/g] | 4B: GM zadane ręcznie |
| γ (PPN) | asymptotyka ψ, α | g₀ = 1 z dokładnością ≤ 4e-8 | 4B: γ wpisane ręcznie |
| ugięcie / Shapiro na kracie | `opticalYeeStep` w n_opt z BVP | ρ_θ = 0,985 / 0,994, ρ_τ = 1,007 / 1,005 (b1 / b2), bez γ i Φ | 4B: ρ_θ = 0,991 / 0,999, ρ_τ do 1,1% przy zadanym γ, Φ |

## 6. Odstępstwa i ujawnienia

1. **Kolejność wysyłki kodu na Drive.** Opisana w §1: kod wysłałem po starcie, ale był związany sumami SHA z manifestu wysłanego przed startem. Wszystkie pliki są identyczne (`cmp`).
2. **Podgląd wyników w trakcie przebiegu.** W trakcie produkcji podglądałem wyniki pośrednie. Robiłem to tylko w trybie odczytu: funkcją `measure` z zamrożonego `analyse_4b.py` oraz przebiegiem `analyse_5b.py` z wyjściem do katalogu tymczasowego, na częściowych danych. Nie ingerowałem w przebieg ani w pliki `run/`. Werdykty pochodzą wyłącznie z końcowego wywołania `analyse_5b.py` przez `run_5b.sh`.
3. **Prace eksploracyjne przed zamrożeniem** są ujawnione w §8 protokołu. Produkcja powtórzyła wartości rozwojowe Części I i III co do cyfry (np. M_ADM BPS 0,999853253 / 0,992668791 / 0,978043229). Na konfiguracjach b1 i b2 przed zamrożeniem nie wykonałem żadnego przebiegu.
4. **Narzędzia post-hoc** (`make_tables_5b.py`, `assemble_81.py`, `make_manifest_5b.sh`) tylko formatują wyniki i nie liczą werdyktów. Są poza zamrożeniem i wymienione w manifeście 81.

## 7. Uczciwe granice

1. **To znana fizyka.** Grawitujący monopol EYMH opisali Breitenlohner, Forgács i Maison (Nucl. Phys. B 383, 1992), w tym defekt wiązania, α(0) < 1 i asymptotykę RN. Optykę metryki statycznej n = ψ²/α opisał Plebański (Phys. Rev. 118, 1960). Etap 5B nie odkrywa nowej fizyki. Pokazuje, że w SEED (Higgs adjointowy = wektor Blocha ziarna) ta znana fizyka wychodzi bez ręcznych parametrów optycznych.
2. **α_G = 4πGv² jest wejściem.** Etap 5B nie wyprowadza wartości G ani stosunku skali Plancka do skali v.
3. **SU(3) z 3B nie wchodzi do tego działania.** Grupa cechowania to SU(2) z Higgsem adjointowym. Połączenie z kolorem wymaga osobnego czynnika SU(3)×SU(2), poza zakresem 5B.
4. **Skala kraty v_lat = 2 to wybór jednostek.** Ustala, ile komórek ma rdzeń, i nie jest parametrem dopasowania. Wyniki Części II porównuję z prognozą dla tej samej masy ADM.
5. **Reżim słabego pola.** G M_ADM ≈ 0,09 i 0,03 w jednostkach kraty. Silne pole (α(0) → 0, gdzie przy α_G rzędu 1 kończy się gałąź rozwiązań BFM) nie jest tu badane.

## 8. Pliki i odtworzenie

Na Drive ([folder prywatny]), każdy plik zweryfikowany `cmp` po pobraniu:

| plik | Drive id |
|---|---|
| `80_FREEZE_5B.sha256` | `[identyfikator usunięty]` |
| `80_PROTOKOL_5B_UNIFIKACJA_EYMH.md` | `[identyfikator usunięty]` |
| `80_run_5b.sh` | `[identyfikator usunięty]` |
| `80_thresholds_5b.json` | `[identyfikator usunięty]` |
| `80_derive_einstein_sympy.py` | `[identyfikator usunięty]` |
| `80_charge5b.py` | `[identyfikator usunięty]` |
| `80_optics5b.py` | `[identyfikator usunięty]` |
| `80_analyse_5b.py` | `[identyfikator usunięty]` |
| `80_bvp5b.py` | `[identyfikator usunięty]` |
| `66_optics4b.py`, `66_analyse_4b.py`, `43_code_gg_v2.py` (kopie bez zmian) | już na Drive |
| `81_RAPORT_5B_UNIFIKACJA_EYMH.md` (ten plik), `81_results_5b.json`, `81_RUN_5B_SHA256.txt` | wysłane razem z tym raportem |

**Odtworzenie.** Pliki 80_* należy umieścić w katalogu `code/` pod nazwami bez prefiksu, a protokół i manifest w katalogu nadrzędnym. Do `code/` trzeba też skopiować `66_optics4b.py` jako `optics4b.py`, `66_analyse_4b.py` jako `analyse_4b.py` i `43_code_gg_v2.py` jako `gg.py`. Następnie z katalogu `code/` uruchomić `bash run_5b.sh`. Skrypt najpierw sprawdzi SHA. Przebiegi próżniowe muszą dać bitowo SHA pól z 4B: b1 `723d0ef3…`, b2 `8ae345ff…`.
