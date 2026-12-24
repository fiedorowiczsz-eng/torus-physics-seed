# 80 — Protokół przedrejestracyjny Etapu 5B: unifikacja monopola (1B/2B) i optyki (4B) w jednym działaniu Einsteina–Yanga–Millsa–Higgsa

Data zamrożenia: 19 grudnia 2026. Godzina UTC jest zapisana w czasie wysyłki `80_FREEZE_5B.sha256` na Drive.

Etap 5B. [Usunięto cytat z prywatnej korespondencji.]

**Cel.** Usunąć dwa elementy wstawione ręcznie w 4B:
- parametr γ w `opticalIndex γ Φ`;
- zewnętrzny potencjał Φ = −GM/r_eff.

Zamiast nich ośrodek optyczny n_opt = ψ²/α powstaje z samouzgodnionego rozwiązania grawitującego monopola 't Hoofta–Polyakova. To ten sam monopol co w 1B/2B, czyli Higgs adjointowy = wektor Blocha ziarna. Wejściami są wyłącznie (v, λ, α_G).

**Zasada.** Przed startem produkcji zamrażam:
- ten dokument;
- kod: `bvp5b.py`, `optics5b.py`, `charge5b.py`, `analyse_5b.py` oraz `derive_einstein_sympy.py` (wyprowadzenie składowych tensora Einsteina; nie należy do przebiegu);
- kopie kodu 4B/v2 bez zmian: `optics4b.py`, `analyse_4b.py`, `gg.py`;
- progi `thresholds_5b.json` i skrypt `run_5b.sh`.

Zamrożenie zapisuje `80_FREEZE_5B.sha256`. Skrypt sprawdza sumy SHA-256 na początku i na końcu przebiegu. Po zamrożeniu niczego nie zmieniam, a każde odstępstwo opiszę jawnie w raporcie 81. Pliki 80_* trafiają na Drive ([folder prywatny]) z weryfikacją `cmp` **przed** uruchomieniem produkcji.

## 0. Uczciwe granice (z góry)

1. **To znana fizyka.** Grawitujący monopol EYMH opisali Breitenlohner, Forgács i Maison (1992); optykę metryki statycznej opisał Plebański (1960). Etap 5B nie odkrywa nowej fizyki. Pokazuje, że ta znana fizyka osadza się w SEED bez ręcznych parametrów optycznych: γ_eff = 1 wychodzi z rozwiązania, a nie jest wpisane.
2. **α_G = 4πGv² jest wejściem.** Wartość stałej G nie jest tu wyprowadzana. Etap 5B nie przewiduje liczbowej wartości G.
3. **Kolor SU(3) z 3B nie wchodzi do tego działania.** Grupa cechowania to SU(2) z Higgsem adjointowym. Połączenie z SU(3) z 3B wymaga osobnego czynnika SU(3)×SU(2), poza zakresem 5B.
4. **Skala kraty w Części II to wybór jednostek.** v_lat = 2 oznacza rdzeń o promieniu 1/(g v_lat) = 0,5 komórki. Wybór uzasadniam w §4.2: dla α_G = 0,15 daje G M_ADM ≈ 0,09, czyli reżim 4B, a poprawka RN przy b₁ wynosi ok. −0,4%. Nie jest to parametr dopasowania; wyniki porównuję z przewidywaniem dla tej samej masy ADM.
5. **Część III-b (przesunięcie ku czerwieni modu Jackiwa–Rebbiego pod α(r)) jest opcjonalna** i w tej rundzie NIE jest wykonywana. Nie ma kryterium ani werdyktu.

## 1. Model, jednostki, ansatz

Działanie (normalizacja potencjału jak w `gg.py`: m_W = g v, m_H² = 2λv²):

S = ∫√(−g) [ R/(16πG) − ¼ F^a_{μν}F^{aμν} − ½ (D_μΦ)^a(D^μΦ)^a − (λ/4)(|Φ|² − v²)² ].

Ansatz statyczny, sferyczny, magnetyczny:
- pole cechowania: A^a_i = ε_aij x̂_j (1 − K)/(g ρ);
- Higgs: Φ^a = v x̂^a H;
- metryka izotropowa: ds² = −α² dt² + ψ⁴(dρ² + ρ² dΩ²).

Jednostki:
- x = g v ρ, przyjmuję g = 1;
- masa w jednostkach 4πv/g; dla BPS przy α_G = 0 dokładnie M = 1;
- α_G = 4πGv², co odpowiada α_BFM² w notacji BFM.

Wartości parametrów:
- λ ∈ {0,5 (wariant „miękki” z `gg.py`, m_H = m_W), 0 (BPS)};
- α_G ∈ {0, 0,001, 0,01, 0,05, 0,15}.

Kryteria obejmują α_G ∈ {0,01, 0,05, 0,15}. α_G = 0 to falsyfikator, a α_G = 0,001 służy wyłącznie do porównania ze wstępną tabelą użytkownika.

## 2. Część I — równania i metoda (`bvp5b.py`)

**Niewiadome.** ψ = 1 + α_G u oraz χ := αψ = 1 − α_G z; stąd α = χ/ψ i n_opt = ψ²/α = ψ³/χ.

**Równania.** Wyprowadzam je z działania zredukowanego (zasada symetrycznej krytyczności). Składowe G^t_t = 4∇²ψ/ψ⁵ i G^ρ_ρ policzyłem w sympy dla ogólnej metryki −A²dt² + B²dρ² + C²dΩ² z podstawieniem izotropowym. Równanie lapsu sprawdziłem z postacią ∇²(αψ) = 2πGαψ⁵(E+2S):
- K″ = ψ⁴KH² − K(1−K²)/x² − (χ′/χ − 3ψ′/ψ)K′;
- H″ = −2H′/x − (χ′/χ + ψ′/ψ)H′ + 2K²H/x² + λψ⁴H(H²−1);
- ∇²u = −½ψ⁵E (więź hamiltonowska), gdzie E = ψ⁻⁸e_B + ψ⁻⁴e_D + V;
- ∇²z = −½χψ⁴(E+2S) (równanie lapsu), gdzie E+2S = 3ψ⁻⁸e_B − ψ⁻⁴e_D − 5V;
- gęstości: e_B = K′²/x² + (1−K²)²/(2x⁴), e_D = H′²/2 + K²H²/x², V = λ(H²−1)²/4.

**Więź kontrolna.** G^ρ_ρ = 8πG p_r, w jednostkach x: G^ρ_ρ = 2α_G p̂_r. Przy rozwiązywaniu jej NIE używam. W granicy α_G → 0 jest równoważna prawu zachowania materii p_r′ + 2(p_r − p_t)/x = 0, więc sprawdza spójność równań materii i Einsteina.

**Warunki brzegowe.**

Przy x₀ = 10⁻² stosuję szeregi do rzędu x⁴: K = 1 − k₂x² + k₄x⁴, H = h₁x + h₃x³, u = u₀ + u₂x², z = z₀ + z₂x², gdzie:
- u₂ = −ψ₀⁵E₀/12, z₂ = −χ₀ψ₀⁴(E+2S)₀/12;
- 10k₄ = ψ₀⁴h₁² + 3k₂² − 4k₂α_G(z₂/χ₀ + 3u₂/ψ₀);
- 10h₃ = −h₁[4k₂ + λψ₀⁴ + 2α_G(u₂/ψ₀ − z₂/χ₀)].

Przy R (warunki Robina z asymptotyki zewnętrznej):
- K = 0;
- H = 1 dla λ > 0, a R H′ + H = 1 dla λ = 0 (bezmasowy ogon H = 1 − c/x, gdzie c to ładunek skalarny);
- u = A/x + B_u/x² + C_u/x³ oraz z = Z/x + B_z/x² + C_z/x³, przy czym B_u = −(1+c²)/8, B_z = −(3−c²)/8, C_u = α_G A(3−c²)/24, C_z = α_G A(15−c²)/24.

Ładunek magnetyczny w tych współczynnikach to Q_m = 1 (w jednostkach 4π/g). Dla λ > 0 mamy c = 0.

**Masy.**
- M_ADM = 2A (ψ → 1 + GM/(2ρ)).
- M_Komar = 2Z (α → 1 − GM/ρ).
- Masa objętościowa: M_vol = ∫x²ψ⁵E dx, z kulą [0, x₀] i ogonem.

**Numeryka.**
- `scipy.integrate.solve_bvp`, tol = 10⁻¹⁰, R = 400, x₀ = 10⁻², siatka startowa geometryczna (3000 węzłów).
- Kontynuacja: łańcuch α_G = 0 → 0,001 → 0,01 → 0,05 → 0,15, każdy krok startuje z poprzedniego rozwiązania. Ten sam łańcuch wykorzystują Części II i III, więc rozwiązania są bitowo te same.
- Poza R używam przedłużenia asymptotycznego klasy C¹ (wzory wyżej).

**Niezależny sprawdzian.** Ten sam monopol rozwiązuję w cechowaniu Schwarzschilda BFM: ds² = −σ²N dt² + dr²/N + r²dΩ², N = 1 − 2α_G μ(x)/x. Następnie dokładnie transformuję do współrzędnych izotropowych: d ln ρ = dr/(r√N), ψ² = r/ρ, α = σ√N. Porównuję M oraz ψ i α w punktach r ∈ {0,5, 1, 2, 5, 10, 30, 60, 100, 150}.

**Asymptotyka i przewidywania** (wyprowadzone przed produkcją; m = α_G M_ADM, ładunek skalarny c mierzony z ogona H):
- γ_eff(x) = (ψ²−1)/(1−α) = 1 + [3m/4 + α_G(1−c²)/(4m)]/x + O(x⁻²);
- D(x) := (n_opt − 1)x/m = 2 + [7m/4 − α_G(3+c²)/(4m)]/x + O(x⁻²).

Człon −α_G(3+c²)/(4m) to jawna poprawka Reissnera–Nordströma O(Q_m²/ρ²), uzupełniona dla BPS o bezmasowy ładunek skalarny c ≈ 1. Dla czystego RN (c = 0) daje (n−1)ρ/(GM) = 2 + [7m/4 − 3Q²α_G/(4m)]/ρ. Wniosek a priori: dla BPS c² ≈ 1 kasuje poprawkę RN w γ_eff (γ_eff − 1 ≈ 3m/(4x)). W wariancie miękkim γ_eff − 1 ≈ [3m/4 + 1/(4M)]/x ≈ 0,2–0,35% przy x ≈ 100.

**Dopasowanie w oknie x ∈ [60, 150]** (181 punktów): D = d₀ + d₁/x + d₂/x² oraz γ_eff = g₀ + g₁/x + g₂/x².

**Ładunek grawitacyjny.** Q_RN² = (7m/4 − d₁)·4M/3 − c²/3, czyli ładunek RN odczytany z samej metryki.

## 3. Część I — kryteria (progi w `thresholds_5b.json`, sekcja `part1`)

| ID | kryterium | próg |
|---|---|---|
| I1 | `solve_bvp` zbieżny (success) we wszystkich przebiegach: referencyjnych, zbieżności i Schwarzschilda | — |
| I2 | BPS, α_G = 0, a rozwiązanie dokładne K = x/sinh x, H = coth x − 1/x, M = 1 | \|ΔM\|, max\|ΔK\|, max\|ΔH\| ≤ 1e-9 |
| I3 | więź G^ρ_ρ = 8πG p_r (nieużyta), max\|res\|/skala na x ∈ [1, 300] | ≤ 1e-8 |
| I4 | M_ADM = M_Komar (twierdzenie wiriałowe/Tolmana) dla α_G > 0 | względnie ≤ 1e-8 |
| I5 | izotropowe a Schwarzschild/BFM: \|ΔM\| i max\|Δψ\|, max\|Δα\| | ≤ 1e-8 |
| I6 | zbieżność: R = 200 a 400 (\|ΔM\| ≤ 1e-8, \|ΔD(100)\| ≤ 1e-7); tol 1e-9 a 1e-10 i x₀ = 3·10⁻³ a 10⁻² (\|ΔM\| ≤ 1e-8). R = 100 i tol = 1e-8 tylko raportuję | jw. |
| P-I1 | defekt wiązania: M_ADM ściśle malejąca w α_G ∈ {0, 0,01, 0,05, 0,15} (oba λ) | — |
| P-I2 | α(0) < 1 dla α_G > 0 | — |
| P-I3 | γ_eff → 1: \|g₀ − 1\| ≤ 1e-4, \|g₁ − g₁^pred\| ≤ 2e-3, max\|γ_eff − 1 − g₁^pred/x\| ≤ 1e-3 w oknie | jw. |
| P-I4 | (n−1)ρ/(G M_ADM) → 2: \|d₀ − 2\| ≤ 1e-4, \|d₁ − d₁^pred\| ≤ 2e-3, max\|D − 2 − d₁^pred/x\| ≤ 1e-3 (D surowe ma odchyłkę rzędu 0,3–1%, raportuję ją) | jw. |
| P-I5 | ładunek RN z metryki: \|Q_RN − 1\| | ≤ 1e-4 |
| F-I | falsyfikator α_G = 0: ψ ≡ α ≡ n ≡ 1 bitowo na x ∈ [x₀, 2R] | bitowo |

## 4. Część II — foton na kracie 4B w ośrodku n_opt(r) (`optics5b.py`)

### 4.1 Krata i kod
Używam DOKŁADNIE kodu 4B: `optics4b.py`, SHA-256 `d27b37ca…afbaa`, identyczne z `66_FREEZE_4B.sha256`; SHA sprawdzam przy każdym starcie. Bez zmian zostają:
- pakiet: sygnał analityczny, poprzeczny rzut kratowy, dokładna propagacja wsteczna;
- krok `opticalYeeStep`, diagnostyka, stałe widmowe (κ, κ_c, λ_S, μ_S);
- konfiguracje b1 (256×208×128, b = 32, σ⊥ = 8) i b2 (320×240×144, b = 48, σ⊥ = 12), λ = 8, σ_x = 12, dt = 0,4, L = 2b.

Podmieniam jedną funkcję: `build_medium` zastępuję `medium_from_func(N, n_opt)`, gdzie:
- ne a x = n_opt(x + e_a/2), np a b x = n_opt(x + (e_a+e_b)/2);
- n_opt(p) = n̂(x = g v_lat |p − s|), odległość minimalnego obrazu, s = źródło 4B.

Przebieg próżniowy idzie ścieżką 4B bez podmiany.

### 4.2 Parametry
λ = 0,5 i v_lat = 2,0, g = 1. Stąd:
- r_core = 0,5 komórki;
- G M_ADM(lat) = α_G M_ADM/(g v_lat): dla α_G = 0,15 około 0,0896, dla α_G = 0,05 około 0,0306;
- stosunek mas ADM 2,929, a „masy gołej” 3.

Poprawka RN do ugięcia przy b₁ to ok. −0,4% (jej względna wielkość ~3π/(16 M g v_lat b) nie zależy od α_G).

Przebiegi `run_5b.sh`, w kolejności: b1_vac, b1_A00, b1_A15, b1_A05, b2_vac, b2_A00, b2_A15, b2_A05.
- vac: ścieżka 4B, GM = 0;
- A00: α_G = 0, pełny potok BVP;
- A15 i A05: α_G = 0,15 i 0,05.

### 4.3 Pomiar i przewidywania
Pomiar wykonuję funkcją `measure` z zamrożonego `analyse_4b.py` (bez zmian):
- θ_k = −Δk_y/κ;
- τ = różnica czasów przejścia x = ±L względem próżni;
- τ_pred = λ_S·τ_Lean − μ_S·2L·δn_s.

Prognozą wzorcową jest Lean z **γ = 1 (OTW) i masą ADM monopola**:
- θ_Lean = 4GM_ADM/b·L/√(L²+b²);
- τ_Lean = 4GM_ADM·ln((L+√(L²+b²))/b), z czynnikiem sec³(k₀/2) zawartym w λ_S.

Pola `gamma = 1` i `GM` w `run_*.json` służą tylko tej prognozie i nie wchodzą do ośrodka.

Informacyjnie (bez bramkowania) liczę też prognozy z pełnym profilem n_opt, liniowymi całkami eikonalnymi po prostej:
- θ_lin = −∫∂_b n ds;
- τ_lin = ∫(n−1) ds.

Z nich wynikają poprawki δ_RN oraz ρ_θ^RN = θ_k/θ_lin i ρ_τ^RN = τ/(λ_S τ_lin − μ_S 2L δn_s).

### 4.4 Kryteria Części II

**Bramka L** (progi 4B bez zmian, ziarno 50501, siatka 24×20×16). Ośrodki 5B:
- M1: λ = 0,5, α_G = 0,15, v = 0,5, n ∈ [1,04, 1,33];
- M2: BPS α_G = 0,15, v = 0,5, n ∈ [1,03, 1,17].

| ID | kryterium |
|---|---|
| L1 | kod wektorowy a dosłowna transkrypcja definicji Lean ≤ 1e-13 |
| L2 | div(opticalCurlB) = 0 oraz całkowanie przez części ≤ 1e-13 |
| L3 | Gauss ≤ 1e-13 (2000 kroków, E dowolne i E₀ = ne⁻¹ curl) |
| L4 | odwracalność jednego kroku ≤ 1e-14 |
| L5 | energia cienia ≤ 1e-12; \|ΔH\| poniżej ograniczenia; stosunek dt² ∈ [3, 5]; CFL 3dt² < min ne·min np |

Kryteria L6–L8 z 4B (dyspersja, testy 1D) są własnościami kraty niezależnymi od ośrodka. Zaliczyła je 4B na bitowo tym samym kodzie, więc ich nie powtarzam.

**Bramki P** (progi 4B):
- P1: Gauss ≤ 1e-13;
- P2: energia cienia ≤ 1e-11;
- P3: brzeg ≤ 1e-5;
- P4: fala wsteczna ≤ 1e-4;
- P5: CFL;
- P6: \|z_c\| ≤ 1e-8;
- P7: konstrukcja próżniowa ≤ 1e-12.

Nowe bramki:
- **P8:** SHA końcowych pól przebiegu próżniowego = SHA przebiegu próżniowego 4B (b1: `723d0ef3…`, b2: `8ae345ff…`); to sprawdzian bitowej odtwarzalności;
- **P9:** 3dt² < n_min² ośrodka 5B.

**Kryteria fizyczne** (`phys2`):

| ID | kryterium | próg |
|---|---|---|
| A5 (b1, b2 × A15, A05) | \|ρ_θ − 1\|, ρ_θ = θ_k/θ_Lean(M_ADM, γ = 1) | ≤ 0,04 |
| B5 (b1, b2 × A15, A05) | \|ρ_τ − 1\|, ρ_τ = τ/τ_pred(M_ADM, γ = 1) | ≤ 0,05 |
| S5 (A15, A05) | skalowanie 1/b: \|ρ_θ(b1)/ρ_θ(b2) − 1\| | ≤ 0,03 |
| M5 (b1, b2) | skalowanie z masą ADM: \|ρ_θ(A15)/ρ_θ(A05) − 1\| ≤ 0,015 oraz \|ρ_τ(A15)/ρ_τ(A05) − 1\| ≤ 0,03 | jw. |
| N5 (b1, b2) | falsyfikator α_G = 0: n ≡ 1 bitowo, przebieg bitowo równy próżni (SHA pól i wszystkie wiersze diagnostyki), τ = 0, θ_k = dno zaokrągleń próżni | bitowo |

Logika werdyktu jak w 4B:
- niezaliczona bramka L oznacza NIEWAŻNY;
- przebieg bez bramek P daje NIEROZSTRZYGNIĘTY;
- poza tym PASS albo FAIL.

Diagnostyka bez bramkowania:
- ρ_θ^RN, ρ_τ^RN, centroid ρ_θ^c, krzywe L (L = 0,5b … 2b);
- stosunek θ(A15)/θ(A05) porównany z 2,929 (ADM) i 3 (masa goła).

Różnica 2,4% między tymi dwoma stosunkami jest porównywalna ze znanym efektem drugiego rzędu, ok. +0,6% (diagnoza ±GM w 4B). Dlatego rozróżnienie ADM i masy gołej podaję tylko jako informację.

## 5. Część III — ładunek magnetyczny na tle grawitującym (`charge5b.py`)

**Tło 3D.** Konwencje `gg.py` z protokołu v2 (kopia bez zmian, SHA `b0781e42…`): N = 64, v = 0,4, g = 1, środek monopola w środku kostki o rogu ci = N/2 − 1.
- Φ = v H(g v r) x̂;
- U_i(x) = `core_links`(x̂, 1 − K(g v r_mid)), czyli ansatz 't Hoofta–Polyakova jak w 1B/2B;
- α(x) i ψ(x) z tego samego rozwiązania BVP.

**Przypadki:**
- miękki α_G = 0 (odniesienie);
- miękki α_G = 0,15;
- BPS α_G = 0,15.

**Ładunki** (kod v2):
- (a) `winding`: kąty bryłowe, niezmiennik Bargmanna;
- (b) `seed_charge`: fazy krawędziowe pary ziarna, konstrukcja `lean/SeedCharge.lean`;
- (c) DeGrand–Toussaint: `abelian_plaquettes` → `cube_flux` oraz strumień przez zamknięte powierzchnie sześcienne o połówce boku L = 1 … ci−1.

| ID | kryterium | próg |
|---|---|---|
| III (każdy przypadek) | dla (a), (b), (c): \|Q_wnętrze − 1\| ≤ 1e-13; suma zaokrąglona = 1; jedna naładowana kostka; max odchyłka od liczby całkowitej (kostki wnętrza) ≤ 1e-13; \|suma po torusie\| ≤ 1e-12 (`sum_latticeMonopoleCharge_eq_zero`); strumień przez każdą powierzchnię = 1 z dokładnością ≤ 1e-13; zero niezgodności kostka po kostce (c) a (a) oraz (b) a (a) | jw. |
| III_gravity_independent | Q identyczne dla α_G = 0 i 0,15 | — |
| III_Q_RN_eq_Q_DT | ładunek RN z metryki (Część I) równy ładunkowi topologicznemu Q_DT z dokładnością 1e-4 | 1e-4 |

## 6. Werdykty
- Część I: PASS, jeśli przechodzą wszystkie kryteria z §3.
- Część II: PASS, jeśli przechodzi bramka L, P1–P9 we wszystkich przebiegach oraz A5, B5, S5, M5, N5.
- Część III: PASS, jeśli przechodzą wszystkie kryteria z §5.
- **Werdykt 5B:** PASS tylko wtedy, gdy przechodzą wszystkie trzy części.

## 7. Przebieg i pliki
`bash run_5b.sh` (z katalogu `code`) wykonuje kolejno:
1. kontrola SHA;
2. `bvp5b.py part1`;
3. `charge5b.py`;
4. `optics5b.py gate`;
5. 8 przebiegów;
6. `analyse_5b.py`;
7. kontrola SHA.

Wątki: OPT_THREADS = GG_THREADS = 4. Wyniki trafiają do `run/`: `part1_5b.json`, `part3_5b.json`, `gate_5b.json`, `run_*.json`, `results_5b.json` i `logs/`. Raport 81 oraz pliki wyników wyślę na Drive z weryfikacją `cmp`.

## 8. Ujawnienie prac eksploracyjnych przed zamrożeniem

Przed zamrożeniem wykonałem przebiegi rozwojowe. Nie są produkcją i wszystkie zostaną powtórzone przez zamrożony skrypt.

1. **Część I, cała pętla (62 s).** W trakcie zmieniłem w kodzie:
   - x₀ z 10⁻⁴ na 10⁻² z szeregami do rzędu x⁴: przy x₀ = 10⁻⁴ zaokrąglenia w (1−K²)/x² nie pozwalały `solve_bvp` osiągnąć tol < 10⁻⁹;
   - dodałem człony O(R⁻³) w warunkach Robina i w ekstrakcji A, Z: bez nich M_ADM ≠ M_Komar na poziomie 10⁻⁶;
   - dodałem masę kuli [0, x₀] w M_vol i w BC Schwarzschilda: bez niej Schwarzschild różnił się o 5·10⁻⁷.

   Wartości rozwojowe: wszystkie kryteria §3 z zapasem ≥ 10×. Przykłady:
   - BPS przy α_G = 0: \|M−1\| ≈ 1e-10;
   - więź ≈ 2e-11;
   - wiriał ≤ 6e-10;
   - Schwarzschild \|ΔM\| ≤ 4e-10;
   - g₁, d₁ zgodne z przewidywaniem do ≤ 1e-4;
   - Q_RN = 1,000001 … 1,000008.
2. **Porównanie ze wstępną tabelą użytkownika** (R_max = 200, tol = 1e-9):
   - M_ADM i α(0) zgadzają się do 6 cyfr dla wszystkich sześciu wierszy (BPS 0,999853 / 0,992669 / 0,978043; miękki 1,237412 / 1,223261 / 1,194472);
   - (n−1)ρ/(GM) zgadza się w granicach ±0,0007 (zależnie od uśredniania w oknie);
   - **γ_eff dla BPS NIE zgadza się:** mam średnią w [60, 150] 1,00001 / 1,00049 / 1,00144, a tabela 1,0026 / 1,0029 / 1,0037. Wyjaśnienie podaje §2: bezmasowy ogon Higgsa BPS niesie ładunek skalarny c ≈ 1, który kasuje człon RN w γ_eff; wartości tabeli odpowiadają c = 0;
   - dla wariantu miękkiego mam 1,00208 / 1,00256 / 1,00351, a tabela 1,0028 / 1,0032 / 1,0040.
3. **Część III (15 s):** Q = 1 z dokładnością ≤ 2e-14 we wszystkich trzech definicjach i trzech przypadkach.
4. **Część II, tylko konfiguracja `smoke` (192×96×64, b = 16, σ⊥ = 4, przebiegi po 52 s)** jako test potoku:
   - A00 bitowo równy próżni;
   - n ∈ [1,0016, 1,253] dla α_G = 0,15;
   - ρ_θ = 0,940 i ρ_τ = 1,018 przy b = 16 (rozdzielczość smoke jest gorsza niż w produkcji).

   Na konfiguracjach b1 i b2 NIE wykonałem żadnego przebiegu przed zamrożeniem.
5. **Bramka L na ośrodkach 5B (96 s):** wszystko PASS (L3 ≤ 1,8e-14, L4 5e-16, L5 ≤ 4,4e-15, stosunek dt² 3,55–3,56).

## 9. Oczekiwania a priori (informacyjne, nie są kryteriami)

Na podstawie 4B (ρ_θ = 0,9906 / 0,9988; część liniowa przy b1 = 0,9805; drugi rząd ok. +1% przy GM = 0,1) oraz poprawki RN:
- ρ_θ(b1, A15) ≈ 0,985, ρ_θ(b1, A05) ≈ 0,980, ρ_θ(b2) ≈ 0,99–1,00;
- ρ_τ ≈ 1,005–1,012;
- S5: Q ≈ 0,99;
- M5: ρ_θ ratio ≈ 1,006.
