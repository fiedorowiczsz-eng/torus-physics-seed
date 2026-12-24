# 55 — Protokół przedrejestracyjny Etapu 3B: 4D euklidesowe Monte Carlo SU(2) i SU(3) z działaniem Wilsona 1-do-1 z Lean

Data zamrożenia: 19 grudnia 2026 (godzina UTC w `55_FREEZE_3B.sha256` i w czasie wysyłki na Drive). Etap 3B uwzględnia cztery uwagi audytu Lean (raport 53, rozdz. 5.3–5.4).

Kryteria OpenWave: **22** (liniowe uwięzienie / potencjał Cornella) i **23** (biegnące sprzężenie).

**Zasada.** Ten dokument, kod, progi i skrypt uruchomieniowy są zamrożone przed startem przebiegów (`55_FREEZE_3B.sha256`). Skrypt `run_3b.sh` sprawdza sumy SHA-256 na początku i na końcu przebiegu. Po zamrożeniu niczego nie zmieniam. Każde odstępstwo (np. awaria i ponowne uruchomienie) opiszę jawnie w raporcie 56 razem z jego skutkiem.

## 1. Konwencje 1-do-1 z Lean

| obiekt w Lean (moduł) | definicja | w kodzie `mc4d.py` |
|---|---|---|
| `Sites4 n`, `after4` (L5_Euclidean4DWilsonMC) | 4-torus, `x ↦ x + e_μ (mod n_μ)` | `Geometry.fwd`, `Geometry.shift` |
| `transport4 U μ k x` | `U_μ(x) U_μ(x+μ) ⋯ U_μ(x+(k−1)μ)` | `transport` (ścieżka MC), `transport_np` (niezależna ścieżka testowa) |
| `wilsonLoop4 U μ ν R T x` | `T_μ^R(x) · T_ν^T(x+Rμ) · T_μ^R(x+Tν)ᴴ · T_ν^T(x)ᴴ` | `wilson_loop_matrix_field` (dosłownie), `wilson_loop_field` |
| `wilsonLoopObs4` | `Re Tr W` **bez** dzielenia przez N, `abs(W) ≤ N` | pole `W_lean` |
| `wilsonLoopNorm4` (L5_SUNConfinementAndOpticalMetric, Fala 16) | `Re Tr W / N ∈ [−1, 1]` | pole `W_norm` |
| `plaquetteAction4` | `N − Re Tr W(1,1)` | — |
| `wilsonAction4` | `Σ_x Σ_μ Σ_ν plaquetteAction4` (wszystkie 16 par uporządkowanych, w tym μ = ν z wkładem 0) | `action_lean` (dosłownie, 16 par) |
| `wilsonAction4_eq_two_mul_upper`, `wilsonAction4_eq_twoN_mul_std` | `S_Lean = 2·Σ_{μ<ν}(N − Re Tr P) = 2N·S_std`, gdzie `S_std = Σ_x Σ_{μ<ν} (1 − Re Tr P / N)` | `action_std`, test L1 |
| `boltzmannWeight β U` | `exp(−β · wilsonAction4 U)` | łańcuch Markowa próbkuje `exp(−β_Lean S_Lean) = exp(−β_std S_std)` |
| `sampleAvg` = `boltzmannAvg 0` (L5_JR3DSymmetriesAnd4DBeta) | zwykła średnia arytmetyczna po próbie | wszystkie średnie; **bez podwójnego ważenia** |
| `creutzRatio W R T` (L5_WilsonLoopsAndConfinementBase) | `−log(W(R+1,T+1) W(R,T) / (W(R+1,T) W(R,T+1)))` | `analyse_3b.py` |
| `CreutzPosArgs W R T` | wszystkie 4 średnie > 0 | raportowane; **protokół zaostrza**: `W − 3σ_W > 0` dla każdej z 4 średnich |
| `IsSUNMat` (Fala 16), `gaugeTransform4` | unitarność i det = 1; `U'_μ(x) = G(x) U_μ(x) G(x+μ)ᴴ` | próbkowanie w SU(N); test L2 |

**β.** `β_Lean = β_std/(2N) = 1/g²`. W tabelach podaję zawsze obie wartości. Kod przyjmuje `β_std` albo `β_Lean` i zapisuje obie.

**Normalizacja pętli.** Główna normalizacja tabel to Lean: `W_lean = ⟨Re Tr W⟩ ∈ [−N, N]`. Obok podaję `W_norm = W_lean / N`.
- Iloraz Creutza nie zależy od czynnika 1/N (`creutzRatio_scale_invariant`).
- Test `W − 3σ_W > 0` też od niego nie zależy, bo W i σ_W skalują się tym samym czynnikiem.

**Uśrednianie.** `W(R,T)` w danej konfiguracji to średnia po wszystkich węzłach x i 12 parach uporządkowanych (μ, ν), μ ≠ ν.
- Przy translacji i symetrii hiperkubicznej torusa L⁴ wartość oczekiwana jest taka sama dla każdego (x, μ, ν). Średnia po nich to nadal zwykła średnia `sampleAvg` tej samej wielkości.
- Pętla (ν, μ, T, R) to pętla (μ, ν, R, T) przebyta wstecz, więc ma to samo `Re Tr`. Sprawdza to test L2b.

**Zakres Lean (uwaga 2 z raportu 53).** Lean nie pokrywa miary Haara, całki, zbieżności łańcucha Markowa, błędów statystycznych ani τ_int. To odpowiedzialność tej numeryki: testy L4, L4b, L5 i L6–L8 poniżej.

## 2. Algorytm

- **Szachownica.** Łącza `U_μ(x)` na węzłach jednej parzystości są aktualizowane jednocześnie, bo ich zszywki nie zawierają siebie nawzajem.
- **Lokalna waga.** W `wilsonAction4` każda plakietka nieuporządkowana występuje dwa razy, jako (μ, ν) i (ν, μ), z tym samym `Re Tr`. Lokalny czynnik dla łącza to więc `exp(2 β_Lean Re Tr(U V))`, gdzie V to suma 6 zszywek.
- **Aktualizacja w podgrupie SU(2).** Aktualizacja ma postać `U → R U`, a w to rzut SU(2) bloku `(UV)` na tę podgrupę, `w = k v`. Wtedy `x = r v` ma rozkład `√(1 − x₀²) exp(α x₀)` z `α = 4 β_Lean k`.
- **SU(2):** heat-bath Creutza w wersji Kennedy'ego–Pendletona.
- **SU(3):** Cabibbo–Marinari na trzech podgrupach SU(2), (0,1), (1,2), (0,2), tym samym samplerem.
- **Nadrelaksacja:** `r = v†²` w tych samych podgrupach. Jest mikrokanoniczna i jest inwolucją.
- **Iteracja** = 1 przemiatanie heat-bath + 4 przemiatania nadrelaksacji. Po każdej iteracji reunitaryzacja: SU(2) przez normalizację kwaternionu, SU(3) przez Grama–Schmidta i `r₂ = (r₀ × r₁)*`, co daje det = 1.
- **Pomiar** po każdej iteracji (`--every 1`).
- **Generator:** NumPy PCG64 z ziarnem z tabeli 3. Iloczyny małych macierzy liczy `torch.matmul` w jednym wątku. Selftest porównuje tę ścieżkę z niezależną ścieżką `numpy @`.

## 3. Przebiegi (wszystkie ziarna nowe, nieużywane w rozwoju kodu)

| tag | grupa | L⁴ | β_std | β_Lean = 1/g² | start | termalizacja (iter.) | pomiary | ziarno | rola |
|---|---|---|---|---|---|---|---|---|---|
| SU2_b2.1 | SU(2) | 10⁴ | 2,1 | 0,525 | zimny | 500 | 2500 | 30311 | K22, K23 |
| SU2_b2.3 | SU(2) | 10⁴ | 2,3 | 0,575 | zimny | 500 | 2500 | 30312 | K22, K23 |
| SU2_b2.4 | SU(2) | 10⁴ | 2,4 | 0,600 | zimny | 500 | 2500 | 30313 | K22, K23, F2b |
| SU3_b5.6 | SU(3) | 8⁴ | 5,6 | 0,9333 | zimny | 500 | 2000 | 30321 | K22, K23 |
| SU3_b5.8 | SU(3) | 8⁴ | 5,8 | 0,9667 | zimny | 500 | 2000 | 30322 | K22, K23, F2b |
| *_hot (5×) | jak wyżej | jak wyżej | jak wyżej | jak wyżej | gorący (Haar) | 300 | 300 | 30331–30333, 30341–30342 | L8 |
| SU2_wc5 / SU2_wc10 | SU(2) | 8⁴ | 20 / 40 | 5 / 10 | zimny | 300 | 600 | 30351 / 30352 | F2 |
| SU3_wc5 / SU3_wc10 | SU(3) | 8⁴ | 30 / 60 | 5 / 10 | zimny | 300 | 600 | 30361 / 30362 | F2 |
| SU2_haar / SU3_haar | SU(N) | 8⁴ | 0 | 0 | niezależne konfiguracje Haara | — | 100 | 30371 / 30372 | F1 |
| selftest | — | 2⁴, 4⁴ | 0,5 / 1,0 (L5) | 0,125 / 0,1667 | — | 200 | 2000 | 30301 | bramka L |
| testD | JR 3D | 28³ | — | — | — | — | — | (noise = 0, deterministyczny) | §7 |

- R, T = 1…4 we wszystkich przebiegach, czyli R ≤ L/2: żadna mierzona pętla nie owija torusa.
- Uruchomienie: `bash run_3b.sh 3`, czyli 3 procesy równolegle po 1 wątku. Maszyny zdalne są niedostępne, więc liczę lokalnie (Intel i7-7920HQ, 4 rdzenie).

## 4. Estymatory i błędy

- **Średnie:** zwykła średnia po pomiarach (`sampleAvg`).
- **τ_int:** metoda Γ z automatycznym oknem Madrasa–Sokala (W ≥ 6 τ_int(W)), liczona dla plakietki i każdego `W(R,T)`.
- **Binowanie:** rozmiar binu B = ⌈4·max τ_int⌉, ograniczony tak, by binów było ≥ 20.
- **Błędy:** jackknife po binach, dla wszystkich wielkości pochodnych.
- **Iloraz Creutza** `χ(R,T)` dla R, T = 1…3. Liczony tylko wtedy, gdy wszystkie 4 średnie spełniają `W − 3σ_W > 0`. W przeciwnym razie zapisuję „nieoznaczalne”: bezpieczna dziedzina `CreutzPosArgs` w wersji 3σ, uwaga 4 z Zlecenia 3B.
- **Potencjał efektywny** `V(R,T) = ln(W(R,T)/W(R,T+1))`, liczony, gdy obie średnie przechodzą test 3σ.
- **Dopasowanie Cornella** `V(R) = V₀ − c/R + σR` do `V(R, T=3)` dla R = 1…4.
  - Ważona metoda najmniejszych kwadratów z diagonalnymi błędami jackknife.
  - Błędy parametrów z jackknife dopasowania.
  - χ² nieskorelowane podaję tylko opisowo; jest 1 stopień swobody.
- **Diagnostyki** (nie są kryteriami): pętla Polyakova `abs(⟨P⟩)/N`, `1 − ⟨P⟩` wobec rzędu wiodącego `(N²−1)/(4β_std)` przy słabym sprzężeniu, `√χ/(aΛ_L)` z 2-pętlowego skalowania asymptotycznego.

## 5. Bramka L: zgodność z Lean i poprawność numeryczna

Jeśli którykolwiek warunek nie przejdzie, werdykty fizyczne K22 i K23 brzmią **NIEWAŻNY**.

| test | warunek | próg |
|---|---|---|
| L1 | `abs(S_Lean / (2N S_std) − 1)` na 2⁴, losowe SU(2) i SU(3); float64 i rozszerzona precyzja | < 1e-13 |
| L2 | niezmienniczość cechowania na 2⁴, losowe G ∈ SU(N): `abs(ΔS)` w rozszerzonej precyzji (`np.longdouble`, ε = 1,1·10⁻¹⁹), z G reunitaryzowanym w tej precyzji; `abs(ΔW(R,T,x,μ,ν))` dla wszystkich x, μ ≠ ν, R, T ≤ 2, w float64 i w rozszerzonej precyzji | < 1e-13 |
| L2 (uwaga) | `abs(ΔS)` w float64 tylko podaję. Przy S ≈ 400–600 zaokrąglenia dają około S·ε·10 ≈ 1e-13; przy rozwoju kodu wyszło 5,7e-14 dla SU(2) i 1,1e-13 dla SU(3), dlatego próg dotyczy rozszerzonej precyzji | — |
| L2b | `W_{νμ}(T,R)(x) = W_{μν}(R,T)(x)` | < 1e-13 |
| L3 | w każdej zmierzonej konfiguracji: `max abs(U†U − 1)`, `max abs(det U − 1)` i `max abs(Re Tr W) / N` po wszystkich pętlach (granica `wilsonLoopObs4_abs_le` / `sampleAvg_wilsonLoop_abs_le`) | < 1e-12, < 1e-12, ≤ 1 + 1e-12 |
| L4 | sampler KP wobec dokładnej gęstości (test KS, n = 200 000) przy α = 0,5, 2, 8 | p > 0,001 |
| L4b | łańcuch heat-bath + nadrelaksacja dla pojedynczego łącza ze stałą zszywką wobec dokładnej średniej ważonej po Haarze (SU(2): β_std = 2,3 i 0,5; SU(3): 5,7 i 1,0) | abs(z) < 4 |
| L5 | plakietka przy silnym sprzężeniu na 4⁴ wobec `u(β)`: SU(2), β_std = 0,5, `u = I₂(β)/I₁(β)`; SU(3), β_std = 1,0, `u` z całki Weyla. To test konwencji β: błąd o czynnik 2N przesunąłby β 4- lub 6-krotnie | `abs(P − u) ≤ 4σ + 10u⁵` |
| L6 | liczba binów w każdym przebiegu MC | ≥ 20 |
| L7 | stacjonarność: pierwsza i druga połowa serii (plakietka, W(2,2)) | abs(z) < 4 |
| L8 | plakietka z gorącego startu wobec zimnego, dla 5 punktów fizycznych | abs(z) < 4 |

## 6. Kryteria fizyczne

### K22: liniowe uwięzienie

**PASS** wtedy i tylko wtedy, gdy zachodzą wszystkie trzy warunki:
- (a) we wszystkich 5 punktach (SU(2): 2,1 / 2,3 / 2,4; SU(3): 5,6 / 5,8) `CreutzPosArgs` w wersji 3σ zachodzi dla χ(2,2) i `χ(2,2) > 5·err`;
- (b) w punktach SU(2) β_std = 2,3 i 2,4 dopasowanie Cornella istnieje (wszystkie `V(R,3)`, R = 1…4, oznaczalne) i daje `σ > 3·err`;
- (c) falsyfikatory F1 i F2 przechodzą.

Wymaganie, którego nie da się obliczyć, liczy się jako niespełnione.

### K23: biegnące sprzężenie

**PASS** wtedy i tylko wtedy, gdy zachodzą oba warunki:
- (a) χ(2,2) maleje istotnie ze wzrostem β:
  - SU(2): χ(2,2) przy β_std = 2,1 > przy 2,3 > przy 2,4;
  - SU(3): χ(2,2) przy β_std = 5,6 > przy 5,8;
  - każdy krok co najmniej 3σ (łańcuchy są niezależne, więc błędy dodaję w kwadraturze).
- (b) Stosunek `ρ = σa²(β₁)/σa²(β₂)` dla par SU(2) (2,3 → 2,4) i SU(3) (5,6 → 5,8) leży bliżej (w ln ρ) 2-pętlowego skalowania asymptotycznego niż wiodącego rozwinięcia silnego sprzężenia. Warunek ma zachodzić w wartości centralnej i na obu końcach przedziału ±2σ.
  - Jako proxy σa² biorę χ(3,3), jeśli jest oznaczalne w obu punktach pary; w przeciwnym razie χ(2,2).
  - Wartości teoretyczne policzone przed startem: SU(2) `ρ_AS = 1,6528`, `ρ_SC = 1,0414` (próg, średnia geometryczna: 1,3120); SU(3) `ρ_AS = 1,5667`, `ρ_SC = 1,0374` (próg 1,2748).
  - AS: `aΛ_L = (b₀g²)^(−b₁/(2b₀²)) exp(−1/(2b₀g²))`, `g² = 1/β_Lean`.
  - SC: `σa² = −ln u(β)`.

**Uczciwa rama.**
- Samo malenie χ ze wzrostem β (a) przewiduje też rozwinięcie silnego sprzężenia. Od asymptotycznej swobody odróżnia je dopiero (b).
- (b) jest testem ilościowym, ale zgrubnym: dwa punkty β, skalowanie 2-pętlowe, bez ekstrapolacji do kontinuum, ze znanymi naruszeniami skalowania. Dla SU(3) przy β ≈ 5,6–5,7 jest znany „dołek” funkcji β.
- PASS w K23 oznacza tylko: tempo zmiany skali sieci z β ma rząd wielkości przewidziany przez 2-pętlową funkcję β asymptotycznie swobodnej teorii, a nie przez silne sprzężenie. Nie jest to pomiar biegnącego sprzężenia w schemacie ciągłym.

### F1: kontrola zerowa (β = 0, niezależne łącza z miary Haara SU(N))

Dla SU(2) i SU(3) **PASS** wtedy i tylko wtedy, gdy:
- wszystkie `W(R,T)`, R, T ≤ 4, są zgodne z zerem (`abs(z) < 4`);
- `CreutzPosArgs` w wersji 3σ dla χ(2,2) NIE zachodzi, czyli bezpieczny iloraz Creutza odmawia obliczenia na szumie.

### F2: falsyfikator słabego sprzężenia (β_Lean = 5 i 10 na 8⁴)

Dla SU(2) i SU(3) **PASS** wtedy i tylko wtedy, gdy zachodzą oba warunki:
- F2a: `abs(χ(2,2)(β_L = 5)·5 / (χ(2,2)(β_L = 10)·10) − 1) < 0,2`, czyli perturbacyjne skalowanie ∝ g² = 1/β_Lean, bez członu powierzchniowego;
- F2b: `χ(2,2)(β_L = 5) < 0,25·χ(2,2)` w najsłabiej sprzężonym punkcie uwięzienia tej grupy (SU(2): 2,4; SU(3): 5,8).

**Znane ryzyko.** Na skończonym okresowym torusie potencjał Coulomba spłaszcza się przy R → L/2. Na 4⁴ w teście na sucho (§8) dało to nawet χ(2,2) < 0. Na 8⁴ z R ≤ 4 efekt powinien być mniejszy, ale go nie wykluczam. Słabe sprzężenie ma też wolne mody zerowe (torony).

## 7. Test D (eksploracyjny, do raportu 45; regułę decyzyjną zapisuję teraz)

Twierdzenie `jrDiracH_chiralParity_anticomm` (L5_JR3DSymmetriesAnd4DBeta) wymaga inwolucji `ι` z `ι(after a x) = before a (ι x)` oraz tła spełniającego dwa warunki:
- hU: `U_a(ι x − â) = U_a(x)ᴴ`;
- hΦ: `Φ(ι x) = Φ(x)` (pole parzyste).

**Ustawienia.**
- Biorę `ι(x) = c − x (mod 28)`, gdzie `c = p₊ + p₋ + 1` (dolne narożniki kostek +1 i −1). Dla tła pary z raportu 45 (`pair_N28_D14_v0.4`) daje to c = (27, 27, 27). Wszystkie składowe są nieparzyste, więc `ι` nie ma punktów stałych.
- Uwaga: zapisane tło ma seed **11**, a nie 17, jak przyjmował audyt. `cmd_pair` przekazuje `--seed 11`.

**Mierzę dla dwóch teł:** zapisanego z raportu 45 (noise = 0,001, seed 11) i nowego, z identyczną relaksacją przy noise = 0.
1. Warunki dosłowne: `max abs(Φ(ιx) − Φ(x))/v` oraz `max abs(U_a(ιx − â) − U_a(x)ᴴ)`.
2. Warunki ze skręceniem globalnym G = σ_z: `Φ(ιx) = GΦ(x)Gᴴ`, `U_a(ιx − â) = G U_a(x)ᴴ Gᴴ`.
   - Skręcenie wynika stąd, że `pair_init` stawia monopol jako R_z(π) r̂.
   - G² = 1, a `ι` nie ma punktów stałych. Dlatego transformacja cechowania U(2), równa g = 1 na połowie torusa i g(ιx) = g(x) G na drugiej, zamienia tło parzyste ze skręceniem na dosłownie parzyste.
   - Widmo jest niezmiennicze względem cechowania, więc symetria ±E wynika wtedy z twierdzenia Lean.
3. `abs(E₊ + E₋)/m_W` dwóch stanów w przerwie (g_Y = 1,5, r = 0,5, m = 0, brzeg okresowy, solver „sq” z raportu 45).

**Przewidywanie:** przy noise = 0 warunki dosłowne są złamane o O(1), a warunki ze skręceniem spełnione do ≤ 1e-10. Przy noise = 0,001 warunki ze skręceniem są złamane na poziomie O(szumu).

**Reguła decyzyjna.** Obserwację ±0,168555 m_W i ⟨β⟩ = ∓0,983 z raportu 45 przypisuję tej symetrii wtedy i tylko wtedy, gdy przy noise = 0 jednocześnie:
- odchylenia ze skręceniem (Φ/v i łącza) są ≤ 1e-10;
- `abs(E₊ + E₋)` ≤ 1e-10 m_W.

**To nie jest test ślepy:**
- Wartości E dla noise = 0,001 są znane z raportu 45: suma 6,0·10⁻¹⁰ m_W.
- Test dymny kodu na mniejszej parze (N = 16, D = 6, v = 0,8, noise = 0) dał w rozwoju: dosłowne 1,9, skręcone 1,0·10⁻¹⁵, `abs(E₊+E₋)` = 2,2·10⁻¹⁶ m_W.

## 8. Co zrobiłem przed zamrożeniem (pełna jawność)

Uruchomienia w trakcie pisania kodu, wszystkie z innymi ziarnami niż w tabeli 3:
- selftest (ziarna 999, 4242);
- porównanie heat-bath z niezależnym Metropolisem na 4⁴, przy SU(2) β_std = 2,3 (różnica 0,2σ) i SU(3) β_std = 5,7 (różnica 2,4σ);
- dłuższy przebieg silnego sprzężenia SU(3) β_std = 1,0 na 4⁴: odchylenie od u o −2,4σ, a w pierwszym selfteście +2,0σ;
- testy pojedynczego łącza (wszystkie abs(z) < 1), z których wynika, że sampler jest poprawny, a te odchylenia to statystyka;
- pomiary czasu jednej iteracji na 10⁴ i 8⁴ (bez odczytu obserwabli);
- test na sucho analizy na siatkach 4⁴ przy β **innych** niż docelowe (SU(2): 1,6 / 1,8 / 1,9; SU(3): 4,6 / 4,9; β_Lean = 3 / 6) z bardzo małą statystyką;
- test dymny D (§7).

Przy docelowych β na docelowych siatkach niczego nie mierzyłem. Progi ustaliłem przy ogólnej znajomości literatury o sieciowym SU(N), czyli rzędu wielkości σa² przy tych β. Przedrejestracja nie jest ślepa na znaną fizykę. Jej wartość polega na tym, że analiza i progi są ustalone przed zobaczeniem tych danych.

## 9. Pliki zamrożone (sumy w `55_FREEZE_3B.sha256`)

- `code/mc4d.py`: symulacja (selftest, run, haar);
- `code/analyse_3b.py`: analiza i werdykty;
- `code/thresholds_3b.json`: progi;
- `code/run_3b.sh`: zadania, ziarna, kolejność;
- `code/jr_sym.py`: test D;
- `PROTOKOL_3B_MC4D.md`: ten dokument;
- zależności test D: `jr3d/jr3d.py` (z raportu 45), `protokol_v2/code/gg.py`, `jr3d/bg/pair_N28_D14_v0.400000_s11.npz`.

Wyniki trafią do `56_RAPORT_3B_MC4D.md`, `56_results_3b.json` i manifestu SHA-256 wyników na Drive ([folder prywatny]), każdy sprawdzony przez cmp.
