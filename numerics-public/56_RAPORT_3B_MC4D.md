# 56: Raport Etapu 3B. 4D euklidesowe Monte Carlo SU(2) i SU(3) z działaniem Wilsona, 1-do-1 z Lean (kryteria OpenWave 22 i 23)

Data: 19 grudnia 2026.
- Protokół: `55_PROTOKOL_3B_MC4D.md`, zamrożony przed startem.
- Sumy SHA-256 plików: `55_FREEZE_3B.sha256`, wysłany na Drive o 15:37:12 UTC.
- Przebieg: start 15:37:19 UTC, koniec 16:40:14 UTC.
- Wyniki: `56_results_3b.json` (skrót, zaokrąglony do 6 cyfr) i `56_RUN_3B_SHA256.txt` (sumy wszystkich plików wynikowych).

## 0. Werdykty

| element | werdykt | jednym zdaniem |
|---|---|---|
| bramka L (zgodność z Lean, poprawność numeryczna) | **ZALICZONA** (63/63 warunków) | `S_Lean = 2N·S_std` dokładnie, niezmienniczość cechowania na poziomie 1e-17, konwencja β potwierdzona przy silnym (L5) i słabym (F2) sprzężeniu |
| **K22**: liniowe uwięzienie | **PASS** | χ(2,2) od 82σ do 220σ w 5 punktach; Cornell σ od 59σ do 69σ; F1 i F2 przechodzą |
| **K23**: biegnące sprzężenie | **PASS** (z zastrzeżeniem w §5) | χ(2,2) maleje o 41σ, 49σ i 41σ na krok. Dla SU(2) stosunek σa² zgadza się z 2-pętlowym AS (−0,7σ). Dla SU(3) jest bliżej AS niż SC, ale przekracza AS o 3,9σ |
| F1: kontrola zerowa (β = 0) | PASS | W zgodne z 0 (max abs(z) = 1,5 i 2,7); bezpieczny iloraz Creutza **odmawia** obliczenia |
| F2: słabe sprzężenie (β_Lean = 5, 10) | PASS | χ(2,2)·β_Lean stałe (1,036 i 1,077); χ wynosi 2,7% i 3,9% wartości z obszaru uwięzienia |
| test D (eksploracyjny, raport 45) | **przypisane symetrii odbicia** | przy noise = 0 odchylenie ze skręceniem 1,5e-15, a `abs(E₊+E₋)` = 1,7e-16 m_W |

**Co to znaczy.** Sieciowa teoria Wilsona SU(2) i SU(3) jest zdefiniowana dokładnie tak jak w Lean: `wilsonAction4`, `wilsonLoopObs4`, `creutzRatio`, `sampleAvg`. W tej postaci pokazuje znane sygnały uwięzienia i asymptotycznej swobody, a przy słabym sprzężeniu poprawnie przechodzi w zachowanie perturbacyjne.

**Czego to nie znaczy.**
- To **nie** jest wyprowadzenie Yanga–Millsa SU(3) z ziarna u ∈ ℂ². Związek ziarno → SU(N) z działaniem Wilsona leży po stronie Lean i teorii. Ta numeryka go nie testuje.
- To **nie** jest pomiar napięcia struny w kontinuum ani biegnącego sprzężenia w schemacie ciągłym.
- Fizyka sieciowa w tym przebiegu jest standardowa. Wynik reprodukuje literaturę kodem, który z definicjami Lean zgadza się 1-do-1.

## 1. Przebieg i zgodność z protokołem

- `run_3b.sh` sprawdził sumy SHA-256 na starcie i na końcu: 9/9 OK za każdym razem. Lista obejmuje kod, protokół, `jr3d.py`, `gg.py` i tło `pair_..._s11.npz`.
- 18 zadań zakończyło się z rc = 0, analiza też (rc = 0). Nie było awarii, ponownych uruchomień ani zmian w kodzie i progach po zamrożeniu.
- **Odstępstwa od protokołu: brak.**
- Po przebiegu, poza protokołem, dodałem dwie rzeczy. Obie są jawnie oznaczone i żadna nie zmienia werdyktu:
  - (i) `report/make_summary.py`, który robi skrót JSON z zaokrągleniem;
  - (ii) `report/gi_sym.py`, diagnostykę post hoc do testu D (§7.3).
- Czas: SU(2) 10⁴ to ok. 26 min na 2500 pomiarów, SU(3) 8⁴ ok. 19 min na 2000 pomiarów. Całość trwała 63 min, 3 procesy na lokalnym Macu.

## 2. Bramka L (selftest ziarno 30301 + kontrole w każdym przebiegu)

| test | wynik | próg |
|---|---|---|
| L1 `S_Lean/(2N S_std) − 1` na 2⁴ | SU(2): 0,0 (float64), −5,6e-17 (rozszerzona); SU(3): 0,0 i 8,8e-17. `S_Lean` = 349,8736 = 4 · 87,4684 dla SU(2) oraz 588,0282 = 6 · 98,0047 dla SU(3) | < 1e-13 |
| L2 abs(ΔS) po losowym cechowaniu, rozszerzona precyzja | SU(2) 5,6e-17, SU(3) 0,0 (float64, tylko raportowane: 0,0 i 0,0) | < 1e-13 |
| L2 max abs(ΔW(R,T,x,μ,ν)) | float64: 2,7e-15 i 5,3e-15; rozszerzona: 2,5e-18 i 2,2e-18 | < 1e-13 |
| L2b orientacja `W_{νμ}(T,R) = W_{μν}(R,T)` | 0,0 i 0,0 | < 1e-13 |
| L3 unitarność / det / `abs(Re Tr W)/N` we wszystkich pomiarach | ≤ 4,4e-15 / ≤ 3,6e-15 / ≤ 0,99999998 | 1e-12 / 1e-12 / ≤ 1 |
| L4 KS dla samplera Kennedy'ego–Pendletona (α = 0,5 / 2 / 8) | p = 0,64 / 0,95 / 0,67 | > 0,001 |
| L4b pojedyncze łącze wobec dokładnej średniej po Haarze | z = 1,01 / −1,00 (SU(2), β_std 2,3 / 0,5); 1,38 / −1,75 (SU(3), 5,7 / 1,0) | abs(z) < 4 |
| L5 silne sprzężenie na 4⁴ | SU(2) β_std = 0,5: P = 0,12383(29) wobec u = 0,123718 (+0,40σ); SU(3) β_std = 1,0: 0,06003(14) wobec 0,060127 (−0,68σ) | ≤ 4σ + 10u⁵ |
| L6 liczba binów | min 23 (gorące repliki); przebiegi główne 95–357 | ≥ 20 |
| L7 stacjonarność (połowy serii) | max abs(z) = 2,12 | < 4 |
| L8 gorący start wobec zimnego (5 punktów) | z = 1,35 / −0,34 / 0,54 / −1,22 / 0,22 | < 4 |

**Konwencja β.** Testy L5 (silne sprzężenie) i F2 (`1 − P` wobec rzędu wiodącego, §6) potwierdzają `β_Lean = β_std/(2N)` niezależnie od siebie. Błąd o czynnik 2N przesunąłby oba wyniki 4- lub 6-krotnie.

## 3. Wyniki główne

`W_lean = ⟨Re Tr W⟩ ∈ [−N, N]` (Lean `wilsonLoopObs4`, bez 1/N). Normalizacja Fala 16: `W/N = W_lean/N`. Iloraz Creutza nie zależy od 1/N. Błędy liczyłem jackknife po binach o rozmiarze B = ⌈4 τ_int,max⌉.

| punkt | L⁴ | β_std | β_Lean = 1/g² | ⟨Re Tr P⟩/N | τ_int (plak.) | biny | χ(1,1) | χ(2,2) | χ(3,3) | Cornell σa² (T = 3) | c | χ²/dof |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| SU2_b2.1 | 10⁴ | 2,1 | 0,525 | 0,534552(76) | 1,52 | 357 | 0,50286(45) | 0,4435(54) | 0,40(15) | 0,379(24) | 0,170(47) | 0,00/1 |
| SU2_b2.3 | 10⁴ | 2,3 | 0,575 | 0,602203(73) | 1,68 | 357 | 0,31825(33) | 0,2139(11) | 0,1701(75) | 0,1623(28) | 0,2024(57) | 1,34/1 |
| SU2_b2.4 | 10⁴ | 2,4 | 0,600 | 0,630009(62) | 1,54 | 357 | 0,25381(26) | 0,14940(68) | 0,1067(30) | 0,0938(14) | 0,2041(28) | 1,60/1 |
| SU3_b5.6 | 8⁴ | 5,6 | 0,93333 | 0,52481(23) | 5,02 | 95 | 0,45056(94) | 0,3416(33) | 0,430(69) | 0,300(13) | 0,187(27) | 2,64/1 |
| SU3_b5.8 | 8⁴ | 5,8 | 0,96667 | 0,56755(13) | 3,14 | 142 | 0,32215(54) | 0,1948(13) | 0,1408(74) | 0,1259(30) | 0,2537(63) | 0,64/1 |
| SU2_wc5 | 8⁴ | 20 | 5 | 0,962111(13) | 0,61 | 200 | 0,011521(21) | 0,004023(26) | 0,001563(34) | 0,000568(31) | 0,013304(63) | 2,45/1 |
| SU2_wc10 | 8⁴ | 40 | 10 | 0,9811531(58) | 0,54 | 150 | 0,005593(10) | 0,001941(13) | 0,000717(14) | 0,000248(13) | 0,006510(28) | 4,67/1 |
| SU3_wc5 | 8⁴ | 30 | 5 | 0,931843(12) | 0,54 | 200 | 0,021414(20) | 0,007577(31) | 0,003189(39) | 0,001327(35) | 0,024395(72) | 4,21/1 |
| SU3_wc10 | 8⁴ | 60 | 10 | 0,9663076(64) | 0,55 | 200 | 0,0101126(98) | 0,003517(12) | 0,001289(16) | 0,000438(15) | 0,011786(30) | 13,5/1 |

`W_lean(R,T)` dla R (wiersze), T (kolumny) = 1…4. Macierz jest symetryczna po symetryzacji (μ,ν,R,T) ↔ (ν,μ,T,R). `W/N` to te liczby podzielone przez 2 albo 3. Wszystkie wartości przechodzą test `W − 3σ_W > 0`.

SU(2), β_std = 2,4 (β_Lean = 0,6):

| R\T | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| 1 | 1,26002(12) | 0,85017(19) | 0,58250(21) | 0,40053(21) |
| 2 | | 0,44505(26) | 0,24734(24) | 0,13984(19) |
| 3 | | | 0,11838(21) | 0,05884(16) |
| 4 | | | | 0,02628(13) |

SU(3), β_std = 5,8 (β_Lean = 0,96667):

| R\T | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| 1 | 1,70265(40) | 1,04681(57) | 0,65529(57) | 0,41204(50) |
| 2 | | 0,46634(63) | 0,22315(51) | 0,10899(36) |
| 3 | | | 0,08788(36) | 0,03623(22) |
| 4 | | | | 0,01297(15) |

Pozostałe macierze W z błędami (2,1 / 2,3 / 5,6, gorące repliki, słabe sprzężenie, Haar) są w `56_results_3b.json`, w polu `runs.*.W_lean_ReTr_R1to4_T1to4`.

## 4. K22: liniowe uwięzienie, PASS

- (a) χ(2,2) przy 3σ-bezpiecznym `CreutzPosArgs` w każdym punkcie: 82σ (SU(2) 2,1), 191σ (2,3), 220σ (2,4), 102σ (SU(3) 5,6), 148σ (5,8).
- (b) Cornell: σa² = 0,1623(28) (59σ) przy β_std = 2,3 i 0,0938(14) (69σ) przy 2,4. Człon kulombowski c ≈ 0,20 jest zbliżony do wartości ok. π/12 ≈ 0,26 z modelu struny Lüschera.
- (c) F1 i F2 przechodzą (§6).

**Uczciwa rama, czyli co faktycznie rozróżnia uwięzienie od jego braku:**

1. **Same warunki (a) i (b) nie rozróżniają.** Przy słabym sprzężeniu (β_Lean = 5) χ(2,2) = 0,004023(26), co daje 156σ > 0. Cornell też daje tam istotne „σ” = 0,000568(31), 18σ. Przyczyny:
   - iloraz Creutza przy małym R zawiera siłę kulombowską;
   - na okresowym torusie przy T = 3 potencjał nie jest czysto kulombowski.

   Rozróżniają dopiero F2 i skala:
   - przy słabym sprzężeniu χ skaluje się jak g² = 1/β_Lean (χ·β stałe z dokładnością do 4% i 8%);
   - jest wtedy 37 i 26 razy mniejsze niż w obszarze uwięzienia;
   - σ z dopasowania Cornella jest 165 razy mniejsze.

   W obszarze uwięzienia χ maleje z β znacznie szybciej niż 1/β. Przykład: z 2,3 na 2,4 wzrost β o 4,3% zmniejsza χ(2,2) 1,43 raza, a χ(3,3) 1,59 raza.
2. **σ z T = 3 to wielkość efektywna.** `V(R,T)` nadal maleje z T, np. SU(2) 2,4: V(4,1) = 1,0523, V(4,2) = 0,8657, V(4,3) = 0,8059. Stany wzbudzone nie są wygaszone, a R ≤ 4. Dlatego σa² z tego przebiegu jest raczej zawyżone względem wartości asymptotycznych z literatury, gdzie stosuje się duże R i T oraz wygładzanie (przy β_std = 2,4 jest to około 0,07). Nie podaję tego jako pomiaru napięcia struny.
3. **χ(R,R) nie osiąga jeszcze plateau dla R ≤ 3.** Przy 2,4 ciąg χ(1,1), χ(2,2), χ(3,3) to 0,254 → 0,149 → 0,107, czyli kolejne ilorazy 1,70 i 1,40. Przy słabym sprzężeniu te ilorazy wynoszą 2,9 i 2,6: spadek typu kulombowskiego, bez członu powierzchniowego. Różnica jest jakościowo wyraźna, ale plateau leży poza zasięgiem siatek 10⁴ i 8⁴.
4. **Pętla Polyakova (diagnostyka, nie kryterium):** `abs(⟨P⟩)/N` ≤ 0,002 w 5 punktach uwięzienia, wobec 0,09–0,81 przy słabym sprzężeniu.

## 5. K23: biegnące sprzężenie, PASS z zastrzeżeniem

**(a) Malenie χ(2,2) ze wzrostem β:**
- SU(2): 2,1 → 2,3: z = 41,7; 2,3 → 2,4: z = 49,3;
- SU(3): 5,6 → 5,8: z = 40,8.

Samo malenie przewiduje też rozwinięcie silnego sprzężenia, więc to jeszcze nie jest dowód asymptotycznej swobody.

**(b) Stosunek ρ = σa²(β₁)/σa²(β₂)**, z proxy χ(3,3), bo jest oznaczalne w obu punktach każdej pary:

| para | ρ zmierzone | błąd ln ρ | 2-pętlowe AS | wiodące SC | zmierzone − AS | zmierzone − SC | wynik |
|---|---|---|---|---|---|---|---|
| SU(2) 2,3 → 2,4 | 1,594 | 0,052 | 1,653 | 1,041 | −0,70σ | +8,1σ | bliżej AS, PASS |
| SU(3) 5,6 → 5,8 | 3,05 | 0,169 | 1,567 | 1,037 | **+3,95σ** | +6,4σ | bliżej AS, PASS |

**Zastrzeżenia:**
1. **SU(2) zgadza się ilościowo z 2-pętlowym AS** w granicy błędu. Opisowo: `√χ(3,3)/(aΛ_L)` = 65,0 / 69,7 / 71,0 przy 2,1 / 2,3 / 2,4, czyli między 2,3 a 2,4 zmienia się tylko o 1,8%. Wygląda to na zbliżanie się do skalowania.
2. **SU(3) przechodzi kryterium, ale nie zgadza się ilościowo z AS.** Zmierzone ρ przekracza AS o 3,95σ. Dwie przyczyny, obie znane:
   - (i) okolice β_std ≈ 5,6–5,8 to obszar silnego łamania asymptotycznego skalowania dla SU(3), czyli „dołek” funkcji β; opisowo `√χ(3,3)/(aΛ_L)` spada tu ze 178 do 128 (−28%);
   - (ii) χ(3,3)(5,6) = 0,430(69) jest większe od χ(2,2)(5,6) = 0,342(3), choć we wszystkich innych punktach χ(R,R) maleje z R. Gorąca replika daje 0,168(95), 2,2σ różnicy. To wskazuje na fluktuację statystyczną najdłuższych pętli przy τ_int ≈ 5.
   - Dla porównania z proxy χ(2,2), nierejestrowanym jako kryterium: SU(3) ρ = 1,754(21), czyli nadal +9,5σ ponad AS, a SU(2) ρ = 1,432(10), czyli −20,7σ pod AS. Przy R = 2 przeważa systematyka kulombowska.
3. **Słabość zamrożonego kryterium (b).** Warunek „bliżej AS niż SC w ln ρ, także na końcach ±2σ” jest w praktyce jednostronny: ln ρ > punkt środkowy + 2σ. Nie karze przestrzelenia AS. Wynik SU(3) przechodzi właśnie dzięki tej konstrukcji. W następnym protokole zaproponuję warunek dwustronny, np. `abs(ln ρ − ln ρ_AS) < k·σ` przy jawnie dopuszczonym błędzie systematycznym skalowania.
4. Jak w protokole: PASS w K23 znaczy tylko, że tempo zmiany skali sieci z β ma rząd wielkości funkcji β teorii asymptotycznie swobodnej, a nie silnego sprzężenia. Analiza opiera się na dwóch punktach β, bez kontinuum i bez schematu ciągłego.

## 6. Falsyfikatory

**F1 (β = 0, 100 niezależnych konfiguracji Haara na 8⁴):**
- wszystkie 16 wartości W(R,T) są zgodne z zerem: max abs(z) = 1,47 (SU(2)) i 2,72 (SU(3));
- `CreutzPosArgs` w wersji 3σ odmawia χ(2,2), więc bezpieczny iloraz Creutza na szumie zwraca „nieoznaczalne”;
- średnie mają mieszane znaki, więc dla żadnej z 9 par (R,T) nie zachodzi nawet `CreutzPosArgs` liczony na samych średnich, jak w Lean.

**F2 (β_Lean = 5 i 10 na 8⁴):**
- SU(2): χ(2,2)·β_L wynosi 0,02011 i 0,01941, stosunek 1,036 (próg 0,2); χ_wc5/χ(2,4) = 0,027 (próg 0,25);
- SU(3): stosunek 1,077; χ_wc5/χ(5,8) = 0,039;
- opisowo, dla porównania z rzędem wiodącym, `1 − P` / `(N²−1)/(4β_std)`:

| punkt | zmierzone | wiodący rząd |
|---|---|---|
| SU(2), β_L = 5 | 0,037889 | 0,0375 |
| SU(2), β_L = 10 | 0,018847 | 0,01875 |
| SU(3), β_L = 5 | 0,068157 | 0,06667 |
| SU(3), β_L = 10 | 0,033692 | 0,03333 |

Różnice to 1–2%, czyli rozmiar poprawki rzędu 1/β².

## 7. Test D (eksploracyjny, do raportu 45)

Tło pary z raportu 45: N = 28, D = 14, v = 0,4, `c = p₊ + p₋ + 1 = (27, 27, 27)`. Wszystkie składowe są nieparzyste, więc ι(x) = c − x nie ma punktów stałych. Zapisane tło ma **seed 11**, a nie 17, jak przyjmował audyt.

### 7.1 Pomiar (zgodnie z protokołem)

| wielkość | noise = 0,001 (tło z raportu 45) | noise = 0 (nowe, ta sama relaksacja) |
|---|---|---|
| dosłowne `max abs(Φ(ιx) − Φ(x))/v` (hΦ z Lean) | 1,968 | 1,968 |
| dosłowne `max abs(U_a(ιx−â) − U_a(x)ᴴ)` (hU z Lean) | 0,517 | 0,516 |
| skręcone (G = σ_z), Φ/v | 2,6e-3 | **1,5e-15** |
| skręcone, łącza | 1,8e-3 | **1,0e-15** |
| nieparzyste `max abs(Φ(ιx) + Φ(x))/v` | 1,999 | 1,999 |
| stany w przerwie E/m_W | −0,1685554425 / +0,1685554419 | −0,16855544210254 / +0,16855544210254 |
| `abs(E₊ + E₋)/m_W` | 6,0e-10 | **1,7e-16** |
| residuum solvera | 2,0e-13 | 5,1e-14 |

Uwaga do pola `E_over_mW` w JSON. Solver zwraca k = 6 stanów o najmniejszym abs(E). Stany 5 i 6 należą do zdegenerowanej czwórki abs(E) = 1,34418 m_W, z której solver bierze dowolne dwa. Dlatego ich znaki (−,− albo +,+) nie świadczą o asymetrii. Test dotyczy wyłącznie dwóch stanów w przerwie.

**Reguła decyzyjna** przy noise = 0: odchylenia ze skręceniem ≤ 1e-10 i `abs(E₊+E₋)` ≤ 1e-10 m_W. **Jest spełniona.** Symetrię ±0,168555 m_W z raportu 45 przypisuję symetrii odbicia punktowego.

### 7.2 Co to znaczy dla twierdzenia Lean

Tło w postaci zapisanej **nie** spełnia dosłownie hipotez `jrDiracH_chiralParity_anticomm`: hΦ i hU są złamane o O(1). Spełnia je dopiero z globalnym skręceniem G = σ_z. Ponieważ G² = 1, a ι nie ma punktów stałych, transformacja cechowania U(2) robi z tego tło dosłownie parzyste. Widmo jest niezmiennicze względem cechowania, więc symetria ±E wynika z twierdzenia.

**Propozycja dla wątku Lean:** dodać wariant twierdzenia z hipotezami „ze skręceniem”:
- `Φ(ιx) = G Φ(x) Gᴴ`;
- `U_a(ιx − â) = G U_a(x)ᴴ Gᴴ`;
- G unitarne, `G² = 1`, komutujące z odpowiednią strukturą Diraca.

Alternatywnie: lemat o transformacji cechowania przy ι bez punktów stałych.

### 7.3 Diagnostyka post hoc (POZA protokołem, `report/gi_sym.py`)

Przy noise = 0,001 skręcone odchylenie wynosi 2,6e-3, a mimo to `abs(E₊+E₋)` jest tylko 6e-10. Sprawdziłem asymetrię wielkości niezmienniczych względem cechowania:

| wielkość | noise = 0,001 | noise = 0 |
|---|---|---|
| `max abs(F(ιx) − F(x))`, F = abs(Φ)/v | 1,9e-7 | 1,1e-15 |
| F = Tr(Φ U Φ Uᴴ)/v² (łącza) | 5,3e-7 | 3,5e-15 |
| F = Re Tr P (plakietki) | 1,1e-8 | 1,3e-15 |

**Interpretacja (hipoteza zgodna z danymi, nie dowód):**
- odchylenie 2,6e-3 przy noise = 0,001 jest prawie w całości czystym cechowaniem, którego relaksacja nie usuwa;
- fizyczna asymetria tła wynosi ok. 1e-7;
- 6e-10 w `E₊+E₋` jest małym skutkiem pierwszego rzędu tej asymetrii.

## 8. Ograniczenia

- To standardowa sieciowa teoria Wilsona. Zgodność 1-do-1 z Lean dotyczy definicji, ale wynik nie testuje, czy ziarno generuje SU(3) z działaniem Wilsona.
- Lean nie pokrywa miary Haara, całki, zbieżności łańcucha, błędów ani τ_int. Te elementy pokrywa numeryka: testy L4, L4b, L5 i L6–L8.
- Małe siatki: 10⁴ i 8⁴, R, T ≤ 4. Nie ma kontinuum, wygładzania ani bazy wariacyjnej. σ jest efektywne przy T = 3.
- K23 opiera się na dwóch punktach β na grupę. SU(3) leży w obszarze dołka funkcji β. Kryterium (b) jest jednostronne (§5.3).
- Progi ustaliłem przy ogólnej znajomości literatury, więc przedrejestracja nie jest ślepa na znaną fizykę. Przed zamrożeniem nie mierzyłem jednak niczego przy docelowych β i siatkach.
- Dla każdego punktu był jeden łańcuch (plus krótka gorąca replika). Błędy liczyłem binowaniem i jackknife; τ_int ≤ 5,1.
- Siatki są okresowe z N_t = L, więc formalnie jest to skończona temperatura. Pętla Polyakova ≈ 0 w punktach uwięzienia jest z tym zgodna.

## 9. Pliki na Drive ([folder prywatny]), każdy sprawdzony przez cmp

| plik | Drive id |
|---|---|
| 55_FREEZE_3B.sha256 | [identyfikator usunięty] |
| 55_PROTOKOL_3B_MC4D.md | [identyfikator usunięty] |
| 55_mc4d.py | [identyfikator usunięty] |
| 55_analyse_3b.py | [identyfikator usunięty] |
| 55_thresholds_3b.json | [identyfikator usunięty] |
| 55_run_3b.sh | [identyfikator usunięty] |
| 55_jr_sym.py | [identyfikator usunięty] |
| 56_RAPORT_3B_MC4D.md, 56_results_3b.json, 56_RUN_3B_SHA256.txt | (ten raport i dwa pliki obok; sumy w manifeście) |

Pliki lokalne (pełne serie czasowe npz, logi, tło noise = 0) zostają na maszynie lokalnej, w `ziarno-monopol-4-bramki/mc4d/`. Ich sumy SHA-256 są w `56_RUN_3B_SHA256.txt`.
