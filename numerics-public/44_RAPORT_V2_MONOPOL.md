# 44 — Raport: przebieg przedrejestrowanego protokołu v2 (miękki monopol ziarna)

Data: 19 grudnia 2026. Zlecenie 2B, część 1. Protokół: `43_PROTOKOL_V2_MONOPOL.md`, z hashem zamrożenia `43_FREEZE_V2.sha256` = `2ec3bf80ebbd271e86383f4193d37b1fe3b5c7d663d1748f25b0ecaf8b589ae3`.

## 0. Werdykty

| karta | v1 (raport 39) | **v2 (ten przebieg)** |
|---|---|---|
| 01 ładunek całkowity (reguła lokalizacji v2 + suma po torusie, dopisek A) | FAIL (lokalizacja) | **PASS** |
| 08 anihilacja pary (okno przed powrotem fali) | FAIL (R08a, e_max 0,22 przy t ≈ 125) | **PASS** |
| test ruchu: popchnięcie Lorentza, deceleracja z dopasowania kwadratowego, 3 rozdzielczości | FAIL (zbieżność a_phys) | **PASS** |

**Jak to czytać, uczciwie:**
- Werdykty v1 pozostają w mocy. v2 nie jest „powtórką aż wyjdzie”. To nowy pomiar o zmienionej konstrukcji, który zadeklarowałem i zamroziłem przed startem.
- Progi v2 zaprojektowałem, **znając** porażki v1. Protokół 43 mówi to wprost: tolerancje ruchu uzasadniłem liczbami z v1.
- PASS w v2 znaczy więc tyle, że porażki v1 były błędami konstrukcji pomiaru: przeskokiem kostki przy ścianie, powrotem fali torusa w oknie, źle uwarunkowaną statystyką deceleracji i 2% niezgodnością pudeł. Nie znaczy, że v1 „przeszedł”.
- Nowe ziarna (seeds 3001–3003, 4001–4003, 5001–5002) i nowe geometrie gwarantują, że to nie jest ten sam przebieg z innym progiem.

## 1. Integralność przebiegu

- Hash `FREEZE_V2.sha256` policzyłem przed startem; skrypt `run_protocol_v2.sh` przed uruchomieniem sprawdza `shasum -c FREEZE_V2.sha256`. Start nastąpił o 08:25:02 UTC.
- Pliki `43_*` wysłałem na Drive w 08:28–08:33 UTC, czyli po starcie, ale zanim zakończyło się jakiekolwiek zadanie v2 (pierwsze, V01a, skończyło się o 09:09) i zanim jakikolwiek wynik był widoczny.
- Koniec: 10:22:06 UTC. Wszystkie 8 zadań zakończyło się z rc = 0, checker również z rc = 0.
- Po przebiegu ponownie sprawdziłem `shasum -a 256 -c FREEZE_V2.sha256`: wszystkie 5 plików ma status OK. Kod nie zmienił się w trakcie przebiegu.
- Manifest wyników: `44_RUN_V2_SHA256.txt` (sha256 każdego pliku w `run_v2/`; sam manifest ma sha 5dc5a33b…). `results_v2.json` ma sha 693c8551…, `RESULTS_V2.md` sha c1bd35c4….
- Środowisko: MacBook Pro, Intel i7-7920HQ, 8 wątków, macOS 13 (Darwin 22.6), Python 3.9.6, torch 2.2.2, numpy 1.26.4, GG_THREADS = 2 na strumień, 4 strumienie. Maszyny zdalne były niedostępne.
- Równolegle (od 08:40) na tej samej maszynie liczył się eksperyment JR (raport 45). Spowolnił przebieg, ale go nie zmienił. Wyniki są deterministyczne względem ziarna, a czas nie jest kryterium.

## 2. Karta 01: ładunek całkowity (V01a, V01b, V01hot, M1–M3, V08a, V08b)

| przebieg | max odchyłka od liczby całkowitej (wszystkie kostki, 3 definicje) | max abs(Q − Q_oczek.) | abs(ΣQ) na całym torusie (dopisek A) | ładunek kompensujący | lokalizacja: równe / sąsiednie / naruszenia |
|---|---|---|---|---|---|
| V01a | 2,0·10⁻¹⁴ | 4,9·10⁻¹⁵ | 7,1·10⁻¹⁵ | −1 w zamrożonym szwie | 41 / 0 / **0** |
| V01b | 2,0·10⁻¹⁴ | 7,1·10⁻¹⁵ | 6,8·10⁻¹⁵ | −1 | 40 / 1 / **0** |
| V01hot (lokalizacja tylko raportowana) | 2,0·10⁻¹⁴ | 4,8·10⁻¹⁵ | 5,4·10⁻¹⁵ | −1 | 39 / 2 / 0 |
| M1 | 1,2·10⁻¹⁴ | 3,8·10⁻¹⁵ | 3,3·10⁻¹⁵ | −1 | 41 / 0 / **0** |
| M2 | 6,3·10⁻¹⁴ | 6,2·10⁻¹⁵ | 8,3·10⁻¹⁵ | −1 | 41 / 0 / **0** |
| M3 | 2,3·10⁻¹⁴ | 7,8·10⁻¹⁵ | 7,8·10⁻¹⁵ | −1 | 39 / 2 / **0** |
| V08a (para, Q = 0) | 4,4·10⁻¹⁶ | 2,8·10⁻¹⁵ | 2,8·10⁻¹⁵ | (torus okresowy) | 41 / 2 / **0** |
| V08b (para, Q = 0) | 6,7·10⁻¹⁶ | 3,8·10⁻¹⁵ | 3,8·10⁻¹⁵ | (torus okresowy) | 46 / 2 / **0** |

Progi: 10⁻⁹ (odchyłka od liczby całkowitej), 10⁻¹² (Q i ΣQ), 0 naruszeń.

Trzy definicje to:
- nawinięcie n̂ (kąt bryłowy);
- ładunek ziarna, czyli konstrukcja Lean z `38_SeedCharge.lean`: fazy krawędziowe arg⟨u_x, u_y⟩, ściany zredukowane do (−π, π];
- ładunek DeGranda–Toussainta strumienia rzutu abelowego.

**Dopisek A** (raport 41 §5.4, Lean `sum_latticeMonopoleCharge_eq_zero`):
- W każdym przebiegu suma ładunków kostek po całym okresowym torusie wynosi 0 do 10⁻¹⁴, we wszystkich trzech definicjach.
- W pudłach z pojedynczym monopolem ładunek kompensujący −1 siedzi w zamrożonej warstwie zewnętrznej (szwie), poza wnętrzem.
- To jest numeryczna postać twierdzenia Lean: na torusie pojedynczy monopol jest niemożliwy bez partnera.

**Reguła lokalizacji.** Zlecenie mówi „para sąsiednich kostek, gdy centrum przechodzi przez wspólną ścianę”. Zamrożony protokół operacjonalizuje to wyłącznie jako *sąsiedztwo ścianą*: w każdej definicji jest dokładnie jedna kostka danego znaku, a kostki różnych definicji są równe albo dzielą ścianę. Położenia centrum względem ściany zamrożona reguła nie sprawdza (zob. §5.1).

## 3. Karta 08: anihilacja pary (V08a: 40×40×56, D = 20; V08b: 48×48×64, D = 20)

| kryterium | V08a | V08b | próg |
|---|---|---|---|
| n₊ = n₋ w każdej próbce | tak | tak | tak |
| max reszta prawa Gaussa | 2,3·10⁻¹⁵ | 2,3·10⁻¹⁵ | 10⁻¹⁰ |
| max dryf energii abs(H(t) − H(0))/H(0) | 9,7·10⁻⁵ | 7,5·10⁻⁵ | 10⁻³ |
| czas anihilacji (brak naładowanej kostki) | t = 30 | t = 32 | ≤ 120 |
| okno [t_ann + 20, t_ann + L_min) | [50, 70), 10 próbek | [52, 80), 14 próbek | ≥ 5 próbek |
| max e_max / gęstość rdzenia na starcie, w oknie | **0,045** | **0,029** | ≤ 0,15 |
| gdzie leży to maksimum | t = 60, (19,5; 19,5; 2,5), r = 27,7 od punktu zderzenia | t = 66, (23,5; 23,5; 1,5), r = 33,3 | zapisywane |
| min abs(Φ)/v w oknie | 0,890 | 0,901 | ≥ 0,5 |
| frakcja energii poza r = 8 na końcu okna | 0,977 | 0,986 | ≥ 0,85 |
| po oknie (powrót fali możliwy, tylko raport) | 0,024 przy t = 84, r = 39,0 | 0,016 przy t = 90, r = 45,8 | — |

Obserwacje:
- **Brak resztki w punkcie zderzenia.** Maksimum gęstości energii w oknie leży 28–33 komórek od punktu zderzenia, czyli na froncie odchodzącej fali, a nie w punkcie zderzenia. Pole Higgsa wróciło do próżni wszędzie (abs(Φ) ≥ 0,89 v).
- **Okno v2 kończy się przed powrotem fali** (L_min/c = 40 i 48). Przebiegi kończą się przy t = 84 i 94, więc **nie** sięgają t ≈ 125, gdzie w v1 (R08a, mniejszy torus) pojawiło się ponowne skupienie (e_max 0,22).
- v2 pokazuje więc tylko, że do chwili powrotu fali po anihilacji nie zostaje nic zlokalizowanego. Nie pokazuje, co dzieje się po wielokrotnych obiegach fali po torusie. Interpretacja v1 jako „ogniskowanie przez torus” jest zgodna z v2, ale v2 jej nie testuje.

## 4. Test ruchu: popchnięcie 0,2c, h → h/2 (M1: N24, h = 0,4; M2: N36, h = 0,263; M3: N48, h = 0,196)

| kryterium | M1 | M2 | M3 | próg |
|---|---|---|---|---|
| prawo Gaussa (po rzucie i w ewolucji) | 5,3·10⁻¹⁶ | 4,6·10⁻¹⁶ | 4,0·10⁻¹⁶ | 10⁻¹⁰ |
| K: energia kinetyczna popchnięcia / translacja kowariantna | 0,988 | 0,995 | 0,997 | [0,95; 1,05] |
| v₀ (liniowo, pierwsza 1/3), predykcja u = P/E = 0,196 | **0,1928** | **0,1953** | **0,1945** | [0,180; 0,205] |
| max dryf poprzeczny (komórki) | 0,013 | 0,018 | 0,014 | 0,2 |
| integralność: E_c, r_half / statyczne | [1,008; 1,024], [0,987; 1,011] | [1,008; 1,023], [0,988; 1,004] | [1,008; 1,024], [0,986; 1,000] | [0,9; 1,1] |
| dryf energii / energia statyczna | 6,4·10⁻⁸ | 3,8·10⁻⁸ | 2,8·10⁻⁸ | 10⁻³ |
| bariera Peierlsa–Nabarro (lub górne ograniczenie) / E | 0,0088 | 0,0140 | 0,0116 | ≤ 0,02 |
| połowa pudła (N − 1)/2 · v | 4,6 | 4,6 | 4,6 | identyczna |

Zbieżność na trzech rozdzielczościach (najdrobniejsza para M2–M3 i kontrakcja d₂₃ < d₁₂):

| wielkość | h = 0,4 | h = 0,263 | h = 0,196 | d₁₂ | d₂₃ | tolerancja | Richardson |
|---|---|---|---|---|---|---|---|
| v₀ | 0,1928 | 0,1953 | 0,1945 | 0,0026 | 0,0008 | 0,005 | 0,1934 |
| a_phys (dopasowanie kwadratowe, jednostki m_W) | −0,00991 | −0,00867 | −0,00872 | 0,0012 | 0,00005 | 0,002 | −0,00879 |
| średnie E_c / statyczne | 1,016 | 1,017 | 1,018 | 0,0009 | 0,0007 | 0,01 | 1,019 |

Co to znaczy:
- **Prędkość.** Rdzeń rusza z prędkością 0,193–0,195c przy predykcji 0,196 (P/E popchnięcia Lorentza). Odchyłka wynosi 1–2%. Na dwóch drobniejszych sieciach jest zbieżna.
- **Deceleracja** jest zbieżna w h: −0,0087 m_W, d₂₃ = 5·10⁻⁵.
  - Nie jest to wielkość „swobodnej przestrzeni”. Pochodzi z siły obrazowej od zamrożonej ściany w **identycznym fizycznym pudle** (połowa 4,6/m_W). Właśnie dlatego v2 wymusza identyczne pudło.
  - W v1 pudła różniły się o 2%, a statystyka z dopasowania sześciennego była źle uwarunkowana. Obie przyczyny porażki v1 v2 usuwa konstrukcyjnie.
- **Peierls–Nabarro.** Kryterium przechodzi, ale tylko jako *górne ograniczenie*.
  - Wykryta amplituda modulacji to 0,019 / 0,029 / 0,024 komórki. **Nie maleje** z h, a prawdziwa bariera PN powinna maleć wykładniczo.
  - Tak jak w analizie post hoc v1, odczytuję to jako artefakt estymatora (próbkowanie, ziarnistość śledzenia centrum). Nie jest to zmierzona bariera. Kryterium jest sformułowane jako „bariera lub ograniczenie” i to ograniczenie spełnia.

## 5. Diagnostyka post hoc (NIE przedrejestrowana; dopisana po werdyktach, werdyktów nie zmienia)

### 5.1 Gdzie jest centrum przy przypadkach „sąsiednich”? (`posthoc_v2/posthoc_adjacent.py`, `adjacent.json`)

Skrypt używa dosłownie zamrożonego klasyfikatora: wycinka źródła `check_protocol_v2.py`, a nie reimplementacji. Mierzy niezależnie śledzone centrum energii (`track.centre`) względem wspólnej ściany.

| przebieg | t | definicja „odstająca” | centrum − wspólna ściana (komórki, wzdłuż osi przeskoku) |
|---|---|---|---|
| V01b | 22 | nawinięcie w kostce 0; ziarno i DT w kostce −1 | −0,18 (centrum już po stronie kostki −1) |
| V01hot | 30 | ziarno w −1; nawinięcie i DT w 0 | +0,03 |
| V01hot | 76 | ziarno w −1 | +0,29 |
| M3 | 18 | DT o kostkę dalej w kierunku ruchu | −0,25 (przed ścianą) |
| M3 | 29 | DT o kostkę dalej w kierunku ruchu | −0,30 |
| V08a | 22, 28 | DT o kostkę bliżej punktu zderzenia (oba rdzenie) | (pary bez śledzenia centrum) |
| V08b | 26, 28 | jak wyżej | — |

Wnioski:
- We wszystkich 5 przypadkach monopola centrum leży ≤ 0,30 komórki od wspólnej ściany; maksimum możliwe to 0,5.
- To jednak **słabo** odróżnia hipotezę „przejścia przez ścianę”. Przy próbkach „równych” w przebiegach ruchomych mediana odległości od najbliższej ściany wynosi 0,26–0,29. W statycznych V01 jest to 0,07–0,12.
- Wzór jest za to wyraźny w ruchu. W M3, V08a i V08b ładunek DeGranda–Toussainta **wyprzedza** nawinięcie i ładunek ziarna o jedną kostkę w kierunku ruchu, tuż przed przeskokiem. W M3 pozostałe dwie definicje dołączają w następnej próbce (t = 19 i 30). W parach dołączają w następnej próbce albo w tym czasie para już anihiluje.
- Dosłowny warunek ze zlecenia („gdy centrum przechodzi przez wspólną ścianę”) jest zatem spełniony tylko w przybliżeniu. Zamrożona reguła sprawdzała sąsiedztwo ścianą i to sąsiedztwo zachodzi bez wyjątku.

### 5.2 Peierls–Nabarro

Zob. §4: amplituda nie skaluje się z h, więc to górne ograniczenie, a nie zmierzona bariera.

### 5.3 Deceleracja nie jest stała (dopisane po wysłaniu pierwszej wersji raportu; skrypt `posthoc_v2/posthoc_velocity.py`, lokalnie)

- Checker zapisuje w `motion_table` także `u_quadratic`, czyli prędkość początkową z dopasowania kwadratowego na całym oknie. Wynosi ona 0,2171 / 0,2142 / 0,2144, o ok. 9% powyżej predykcji 0,196 i powyżej v₀ z dopasowania liniowego (0,193–0,195). To nie jest kryterium, ale wymaga wyjaśnienia.
- Prędkość z dopasowań liniowych w czterech kolejnych ćwiartkach okna (ta sama trajektoria) wynosi:
  - M1: 0,196 / 0,200 / 0,174 / 0,132;
  - M2: 0,193 / 0,197 / 0,175 / 0,150;
  - M3: 0,195 / 0,196 / 0,171 / 0,144.
- Rdzeń porusza się więc ze stałą prędkością ≈ 0,196 przez pierwszą połowę okna. Hamuje dopiero w drugiej połowie, gdy zbliża się do zamrożonej ściany. Pasuje to do sprężyny obrazowej rosnącej jak 1/R³.
- Parabola nie jest dobrym modelem takiej trajektorii: zawyża u(0) i uśrednia decelerację. a_phys (−0,0087 m_W) jest zbieżne w h, podobnie jak prędkości w ćwiartkach (M2 vs M3 różnią się o ≤ 0,006). Jest to jednak *efektywny* parametr dopasowania w tym pudle i tym oknie, a nie stała deceleracja.
- Werdykt kryterium (zbieżność a_phys) to nie zmienia. Zmienia interpretację: zbieżna jest cała trajektoria x(t) w identycznym pudle, a nie stała „siła hamująca”.

## 6. Ograniczenia

1. Progi v2 są poinformowane porażkami v1 (zadeklarowane w 43). To słabsza forma testu niż ślepa predykcja. Jedyną w pełni ślepą liczbą całej serii pozostaje v₀ = 0,1957 z v1.
2. Karta 08 sprawdza tylko okno przed powrotem fali. Ponownego ogniskowania na torusie (v1) nie testuje.
3. Kryterium PN to górne ograniczenie, a nie pomiar bariery.
3a. a_phys to efektywny parametr paraboli dopasowanej do trajektorii, która w rzeczywistości ma fazę jednostajną i fazę hamowania przy ścianie (§5.3).
4. Lokalizacja: operacjonalizacja „przejścia przez ścianę” jako sąsiedztwa ścianą (§2, §5.1).
5. Wszystko liczyłem na jednej maszynie, jednym przebiegiem na geometrię. Nie badałem rozrzutu po ziarnach poza tym, że V01a i V01b to dwa ziarna tej samej geometrii.
6. Model to Georgi–Glashow z miękkim Higgsem (v = 0,4, λ = 0,5, g = 1) z zamrożonym brzegiem (pojedynczy monopol) albo okresowy (pary). Most do ziarna u ∈ ℂ² to wektor Blocha jako Higgs sprzężony (raporty 38 i 39). Ten przebieg testuje zachowanie tego modelu, a nie sam most.

## 7. Pliki (Drive [folder prywatny], prefiks 44_)

- `44_RAPORT_V2_MONOPOL.md`: ten raport.
- `44_RESULTS_V2.md`, `44_results_v2.json`: wynik zamrożonego checkera, bez zmian.
- `44_RUN_V2_SHA256.txt`: manifest sha256 całego `run_v2/`.
- Surowe wyjścia (`run_v2/out/*.json`, `logs/`, `environment.txt`) zostają lokalnie w `output/ziarno-monopol-4-bramki/protokol_v2/run_v2/`; ich sha256 są w `44_RUN_V2_SHA256.txt`. Archiwum (`44_run_v2.tar.xz`, 80 KB) jest przygotowane, ale nie wysłane.
- `44_posthoc_adjacent.py`, `44_posthoc_adjacent.json`: diagnostyka post hoc z §5.1.
