# Raport z publicznego przebiegu zamrożonego protokołu — monopol SEED (soft), karty 01/04/08/20/29 + nowy ślepy test ruchu

Data: 2026-12-19.
- Przebieg: 05:30:19–07:16:12 UTC, 19 zadań + 2 rozwiązania radialne, wszystkie rc = 0.
- Sprzęt: Intel i7-7920HQ, 8 wątków; Python 3.9.6, torch 2.2.2, numpy 1.26.4, scipy 1.13.1.
- Zamrożenie: `FREEZE.sha256` = `80a73523051623262f16139a24f60af1105e6913ecd39d8cc1797df67bd1ab90`. Hash wpisany przez skrypt do `run/environment.txt` przed startem; wszystkie 7 plików zweryfikowane przez `shasum -c`.
- Zamrożony protokół i kod wgrane na Drive ([folder prywatny], prefiks 38_) o 05:32–05:35 UTC, czyli po starcie, ale przed pierwszym wynikiem. Pierwsze zadanie skończyło się o 05:53.
- Werdykty wydał wyłącznie zamrożony `check_protocol.py` (`run/results.json`, `run/RESULTS.md`). Nic w kodzie ani progach nie zmieniono po starcie.

## 1. Werdykty (zamrożony checker)

| karta | werdykt | jednym zdaniem |
|---|---|---|
| 29 fala bezmasowa | **PASS** | foton ω = 2 sin(k/2) z dokładnością 6e-5; przerwa μ zgodna z zerem (maleje z dt i L); W z masą m_W = v (1.6e-5); dt/2 daje 4.0× mniejszy błąd |
| 04 stabilność kształtu | **PASS** | 4 przebiegi (N = 24/32/32/40, v = 0.4 i 0.3): jeden rdzeń, E_c i r_half stabilne; masa sieciowa / kontinuum = 0.994–0.996, lepsza przy v = 0.3; kontrola bez topologii znika |
| 20 pole 1/r² | **PASS** | strumień 2π przez każdą zamkniętą powierzchnię (1e-15), 1/6 na ścianę (4e-4), B r² ∈ [0.499, 0.505], wykładnik −1.997; na torusie błąd 3.7% → 2.0% po korekcie obrazów i modu harmonicznego (bez korekty 33–51%) |
| 01 ładunek całkowity | **FAIL** | Q = 1 dokładnie (do 1e-14) we wszystkich trzech definicjach na każdej sondzie, ale 10 z 306 ocenianych sond ma „niezgodność = 2” (plus 1 w R01hot, gdzie wartość jest tylko raportowana), a protokół wymagał 0 |
| 08 anihilacja pary | **FAIL** | obie pary anihilują przy t = 30 bez zera Φ po anihilacji; w R08a gęstość energii wraca do 22% wartości rdzenia przy t ≈ 125 (próg 15%); R08b przechodzi (7%) |
| NOWY ślepy test: pchnięcie + h → h/2 | **FAIL** | wszystkie 3 przebiegi spełniają kryteria pojedyncze, w tym ślepą predykcję v₀ = 0.196 (B1: **0.1957**); nie przechodzi porównanie h vs h/2 w deceleracji: Δa = 0.0041 przy progu 0.002 |

Bilans: 3 karty PASS, 3 FAIL (w tym nowy test) według zamrożonych reguł. Werdykty są ostateczne dla tego przebiegu.

## 2. Kluczowe liczby

- **Karta 29** (R29a–f):
  - dyspersja fotonu ≤ 6.1e-5 (L = 64) i 4.4e-5 (L = 128);
  - μ = 0.0044 (L = 64, dt = 0.05) → 0.0022 (dt = 0.025) → 0.0012 (L = 128): artefakt skończonego T i dt, nie masa;
  - prędkość przy najmniejszym k: 3.9e-4 (L = 64), 5.6e-5 (L = 128);
  - niezmienniczość polaryzacji i kierunku: 1.8e-10;
  - dryf energii ≤ 2.9e-4.
- **Karta 04:**
  - E_c/E_c,ref ∈ [0.92, 1.12], r_half ∈ [0.88, 1.24];
  - skoki centrum ≤ 0.33 komórki na jednostkę czasu;
  - |ΔH| ≤ 3e-4 M; Gauss ≤ 9e-16;
  - masa w R = N/2 − 2: 0.9938 (N32 ×2), 0.9928 (N24), 0.9964 (N40, v = 0.3);
  - zbieżność: odchyłka 0.0036 (v = 0.3) < 0.0065 (v = 0.4);
  - dryf (raportowany bez progu) ≤ 0.016c;
  - kontrola: średnia energia dziury w [T/2, T] / E(0) = 0.75 (próg 0.8; wynik blisko progu), zero naładowanych kostek, wygaszenie 2.5e-7.
- **Karta 20-a:** |strumień/2π − 1| ≤ 4.7e-15 także w ewolucji swobodnej; blokada kostek = 0 w stanie zrelaksowanym.
- **Karta 20-b:**
  - błąd L² względem pola Coulomba z obrazami i modem harmonicznym: 0.0371 (N28, D14) i 0.0203 (N36, D18);
  - przewaga nad modelami niepełnymi: 10.4× i 16.3×;
  - daleki pas (≥ 9 komórek): 1.8% i 0.55%;
  - strumienie płaszczyzn ∈ 2πℤ (1e-15) i niezmienne.
- **Karta 08:**
  - anihilacja przy t = 30 w obu pudłach;
  - Gauss 3e-15; |ΔH|/H ≤ 8e-5;
  - poza r = 8 jest 94% (R08a) i 99% (R08b) energii;
  - min |Φ|/v po anihilacji ≥ 0.71, więc nie powstał żaden nowy rdzeń.
- **Nowy test:**
  - B1: K/K_cov = 0.988, Laue 0.988, v₀ = 0.1957 (predykcja 0.196), dryf poprzeczny 0.013 komórki, E_c ∈ [1.013, 1.025], |ΔH|/E = 1.1e-8;
  - PN: B1 ≤ 0.0117 E, B2h ≤ 0.0084 E, B2h2 ≤ 0.0086 E (próg 0.02);
  - h vs h/2: v₀ 0.1931 vs 0.1948 (Δ 0.0017 ≤ 0.01 ✓), średnie E_c 1.016 vs 1.018 (✓), deceleracja a_phys 0.0103 vs 0.0062 (Δ 0.0041 > 0.002 ✗).

## 3. Diagnostyka po fakcie (POZA PROTOKOŁEM — nie zmienia żadnego werdyktu)

### 3.1 Karta 01: niezgodność = 2

Na wszystkich 10 sondach z niezgodnością obraz jest ten sam:
- każda definicja (nawinięcie n̂, ładunek ziarna z konstrukcji Lean, liczba DeGrand–Toussainta rzutu U(1)) daje dokładnie jedną kostkę +1;
- Q = 1 do 1e-14, a strumień przez zewnętrzną powierzchnię = 2π do 1e-15.

„2” oznacza, że ładunek siedzi w kostce A według jednej definicji i w sąsiedniej kostce B według drugiej. Dzieje się tak, gdy centrum rdzenia leży przy ścianie kostki, np. w B1 przy x = 2.27, 3.23, 4.24, 5.27: rdzeń w ruchu przekracza kolejne ściany.

To niejednoznaczność lokalizacji całego ładunku w chwili przejścia przez ścianę. Nie jest to ułamkowy ani dodatkowy ładunek. Kryterium „0 na każdej sondzie” było źle postawione dla rdzenia w ruchu, ale tak je zamroziłem, więc wynik to FAIL.

### 3.2 Karta 08: R08a

Przebieg max gęstości energii względem rdzenia:
- t = 35: 0.23;
- t = 45–80: 0.03–0.06;
- narasta do 0.17–0.22 przy t = 115–125;
- spada do 0.05 przy t = 150.

W większym pudle (R08b, 40×40×56) w tym samym oknie nie ma takiego wzrostu (≤ 0.07).

Obraz pasuje do ponownego ogniskowania promieniowania przez obrazy na torusie: promieniowanie nie ma dokąd uciec, a w pudle 32×32×48 powrót wypada w okolicy t ≈ 30 + 96. Nie wykluczam jednak przejściowego oscylonu. Zapisane dane (samo e_max, bez położenia) nie rozstrzygają między tymi wyjaśnieniami.

Błąd projektu: okno „po anihilacji + 20 do końca” obejmowało czas powrotu, który dało się przewidzieć z geometrii.

### 3.3 Nowy test: h → h/2

Trajektorie w jednostkach fizycznych zgadzają się do 0.048/m_W, czyli 3.5% przemieszczenia. Kryterium nie przeszło z dwóch powodów.

- **Zmiana znaczenia statystyki.** Statystyka `a_phys` jest liczona z dopasowania sześciennego, które wprowadziłem przed zamrożeniem dla estymatora PN. Przy dopasowaniu sześciennym `a_phys` staje się przyspieszeniem w t = 0. W studni od zamrożonych ścian wynosi ono ~0 (siła rośnie liniowo z wychyleniem), więc to wielkość źle uwarunkowana. Próg 0.002 ustawiłem z myślą o średniej deceleracji z dopasowania kwadratowego.
- **Kontrola po fakcie.** Z dopasowaniem kwadratowym wychodzi −0.0105 vs −0.0085, czyli |Δ| = 0.0021. To nadal ponad progiem 0.002, więc zmiana statystyki nie dałaby PASS. Deceleracja różni się o ~20% między h a h/2: przy tej rozdzielczości nie jest zbieżna.

Co do PN: modulacja z okresem sieci jest wykryta (~0.018 komórki), ale jej amplituda w komórkach jest taka sama przy h i h/2. Fizyczna bariera PN gładkiego solitonu powinna przy zagęszczeniu silnie maleć. To wskazuje na periodyczny błąd estymatora centroidu, a nie na barierę. Wartości ≤ 0.012 E należy więc czytać jako górne ograniczenie bariery.

## 4. Co z tego wynika uczciwie

- **Udowodnione w zamrożonym przebiegu:**
  - bezmasowy foton (29);
  - stabilny kształt rdzenia z masą zgodną z kontinuum do 0.4–0.7% i zbieżną z zagęszczaniem (04);
  - kwantowany, izotropowy strumień 2π i pole 1/r², także na torusie po poprawnej korekcie (20).
- **Ślepa predykcja ruchu się sprawdziła:**
  - predykcja u = P/E ≈ v(1 − v²/2) = 0.196 dała zmierzone 0.1957;
  - energia kinetyczna i relacja Laue zgadzają się do 1.2%;
  - rdzeń pozostaje nienaruszony w ruchu.

  Zbieżność deceleracji przy h → h/2 jednak nie przeszła.
- **Nie przeszło według zamrożonych reguł:** 01 (lokalizacja przy ścianie kostki), 08 (późny pik w jednym pudle), zbieżność deceleracji.

  Żadnej z tych porażek nie wolno „naprawić” w tym przebiegu. Wersja 2 protokołu wymaga nowej rejestracji, nowych ziaren i nowego przebiegu. Kandydackie poprawki, zgłoszone jawnie jako wynikające z tego przebiegu:
  - karta 01: niezgodność dopuszczalna tylko jako para sąsiednich kostek przy zachowanym Q we wszystkich definicjach;
  - karta 08: okno kończące się przed czasem powrotu L_min/c albo większe pudło, plus zapis położenia e_max;
  - nowy test: deceleracja z dopasowania kwadratowego, identyczne pudło fizyczne ((N−1)/2 · v równe) i próg oparty na zbieżności trzech rozdzielczości.
- **Ograniczenia z §10 protokołu pozostają w mocy:**
  - fizyka znana z lat 1972–74;
  - ładunek magnetyczny (α_W = 1/α, α nie jest wyprowadzone);
  - spin 0 i brak zegara do Etapu 2 (Jackiw–Rebbi);
  - jedna kotwica masy;
  - brak bozonu Z;
  - reszta z 86 punktów nie jest objęta.

## 5. Pliki

- `run/results.json`, `run/RESULTS.md`: werdykty zamrożonego checkera.
- `run/out/*.json`: surowe wyniki (21 plików).
- `run/logs/*.log`, `run/environment.txt`.
- `run/RUN_SHA256.txt`: SHA-256 wszystkich plików wynikowych.
