# 66 — Protokół przedrejestracyjny Etapu 4B: pakiet fali EM na kracie Maxwella–Yee–Plebańskiego (`opticalYeeStep`) w potencjale Φ = −GM/r, 1-do-1 z Lean `L5_OpticalMaxwellLattice`

Data zamrożenia: 19 grudnia 2026 (godzina UTC w `66_FREEZE_4B.sha256` i w czasie wysyłki na Drive). Etap 4B uwzględnia sześć uwag audytowych Lean (Fala 18).

Kryterium OpenWave: **27** (ugięcie światła i opóźnienie Shapiro).

**Zasada.** Ten dokument, kod (`optics4b.py`, `analyse_4b.py`), progi (`thresholds_4b.json`) i skrypt (`run_4b.sh`) są zamrożone przed startem przebiegów produkcyjnych (`66_FREEZE_4B.sha256`). Skrypt sprawdza sumy SHA-256 na początku i na końcu. Po zamrożeniu niczego nie zmieniam. Każde odstępstwo opiszę jawnie w raporcie 67.

## 1. Konwencje 1-do-1 z Lean

Moduły Lean (tylko do odczytu): `SeedCore/L5_OpticalMaxwellLattice.lean`, `L5_SUNConfinementAndOpticalMetric.lean`, `L5_WeakFieldOpticsIntegrals.lean`, `L4_DiracWilsonWellPosed.lean`, `L4_DiracMaxwellBridge.lean`, `Bridges/Condense_SEEDFields_FourierSpin_Bridge.lean`.

| obiekt w Lean | definicja | w `optics4b.py` |
|---|---|---|
| `Sites n`, `after a x`, `before a x` | torus `Fin N0 × Fin N1 × Fin N2`, `x ± e_a (mod N_a)` | `roll(f, ∓1, a)` |
| `LinkArray n` | `Fin 3 → Sites n → ℝ`; `A a x` to łącze od `x` do `x + e_a` | lista 3 tablic `float64` |
| `flux A a b x` | `A a x + A b (after a x) − A a (after b x) − A b x` | `flux` (dosłownie, ta sama kolejność działań) |
| `opticalCurlB np A a x` | `Σ_b (flux A a b x / np a b x − flux A a b (before b x) / np a b (before b x))` | `optical_curlB` (zob. niżej) |
| `opticalEnergy ne np A E` | `½ Σ_{a,x} ne·E² + ¼ Σ_{a,b,x} flux²/np` | `optical_energy` |
| `opticalGauss ne E` | `divergence (ne·E)`, `divergence F x = Σ_a (F a x − F a (before a x))` | `optical_gauss` |
| `opticalYeeStep dt ne np (A,E)` | `A½ = A − (dt/2)E`; `E' = E + dt·((ne)⁻¹·opticalCurlB np A½)`; `A' = A½ − (dt/2)E'` | `yee_step` (dosłownie) |
| `opticalIndex γ Φ` | `√((1 − 2γΦ)/(1 + 2Φ))` | `optical_index` (dosłownie) |
| `waveK0`, `waveOmega0`, `waveProfile0` | `k·2π/N0`, `2 sin(waveK0/2)`, `Re modePhase = cos(waveK0·x₀)` | bramka L6 |
| `opticalWaveA n₀ k t`, `opticalWaveE n₀ k t` | `maxwellWaveA k (t/n₀)` (składowa a = 1), `n₀⁻¹·maxwellWaveE k (t/n₀)` | bramka L6 (stan początkowy t = 0) |
| `deflectionIntegral_exact` | `∫_{−L}^{L} (1+γ)GM b/(x²+b²)^{3/2} dx = (2(1+γ)GM/b)·L/√(L²+b²)` | `lean_deflection` |
| `shapiroIntegral_exact` | `∫_{−L}^{L} (1+γ)GM/√(x²+b²) dx = 2(1+γ)GM·log((L+√(L²+b²))/b)` | `lean_shapiro` |

**Dopuszczone różnice implementacyjne (bez wpływu w arytmetyce rzeczywistej):**
- Składnik `b = a` w sumie `opticalCurlB` jest tożsamościowo zerem (`flux A a a = 0`), więc go pomijam.
- `flux A b a / np b a = −(flux A a b / np a b)`. Wynika to z antysymetrii `flux` i z symetrii `np`, która jest zagwarantowana konstrukcją: jedna tablica na parę a < b.
- `¼ Σ_{a,b}` liczę jako `½ Σ_{a<b}`.
- Arytmetyka `float64`, a w niej inna jest tylko kolejność sumowania. Test L1 porównuje kod wektorowy z dosłowną, pętlową transkrypcją definicji Lean.

**Ośrodek (Zlecenie 4B, pkt 2).**
- `ne a x = opticalIndex(γ, Φ(x + e_a/2))` (środek łącza).
- `np a b x = opticalIndex(γ, Φ(x + (e_a+e_b)/2))` (środek plakietki; symetryczne w (a,b)).
- `Φ(p) = −GM/√(|p − s|² + r_s²)`, gdzie |·| to odległość minimalnego obrazu na torusie, a r_s = 2 ≪ b (wygładzenie rdzenia).
- `ne ≠ 0` i symetria `np` to dokładnie hipotezy `opticalYeeStep_gauss_exact` i `divergence_opticalCurlB_zero`.
- Przypadek γ = −1: licznik i mianownik `opticalIndex` są bitowo równe, więc `ne ≡ np ≡ 1.0` dokładnie.

**Krok czasowy i CFL (uwaga audytu 5).**
- dt = 0,4 we wszystkich przebiegach.
- Warunek wstępny, sprawdzany w kodzie: `dt < √(min ne · min np)/√3`. Wynika z oszacowania `λ_max(K) ≤ 12/(min ne · min np)` dla `K = ne⁻¹·opticalCurlB(np, ·)` (iloraz Rayleigha w iloczynie skalarnym ważonym `ne`).
- Dla najsilniejszego przypadku produkcyjnego (−GM, γ = 1) `n_min ≈ 0,905`, więc `dt_max ≈ 0,52`.

## 2. Bramka L (poprawność numeryczna; jej niezaliczenie unieważnia etap: NIEWAŻNY)

Bramkę uruchamia zamrożony skrypt w tym samym przebiegu co fizykę. Ziarno 40401. Sieci testowe mają rozmiar 24×20×16, z dwoma ośrodkami niejednorodnymi:
- **M1:** γ = 1, GM = +0,3, r_s = 1,5, n ∈ [1, 1,53];
- **M2:** γ = 0, GM = −0,15, n ∈ [0,82, 1].

| test | co sprawdza (twierdzenie Lean) | próg |
|---|---|---|
| L1 | kod wektorowy = dosłowna pętlowa transkrypcja definicji Lean (`flux` dla wszystkich 9 par, `opticalCurlB`, `opticalGauss`, `opticalEnergy`, jeden `opticalYeeStep`) na sieci 5×4×3, losowe `A, E, ne`, symetryczne `np` (przekątna `np a a` dowolna) | max |różnica| ≤ 1e−13 (energia: względnie) |
| L2 | `divergence_opticalCurlB_zero`; `optical_ibp` (M1, M2, losowe pola) | ≤ 1e−13 względnie |
| L3 | `opticalYeeStep_gauss_exact`: 2000 kroków, (i) dowolne E (G(0) ≠ 0): `max|G(t) − G(0)| / max|ne·E(0)|`; (ii) E₀ = ne⁻¹·opticalCurlB(np, C): `max|G(t)|/max|ne·E|` i `G(0)` | ≤ 1e−13 (względnie do max|ne·E|, uwaga audytu 6) |
| L4 | `opticalYeeStep_time_reversible`: `step(−dt)∘step(dt)`, max różnica / max|pole| | ≤ 1e−14; diagnostycznie 1000 kroków w przód + 1000 wstecz (bez progu) |
| L5 | energia (Lean dowodzi zachowania tylko w czasie ciągłym, więc to wymóg numeryki, uwaga audytu 5) | zob. niżej |
| L6 | dyspersja: świadek Lean `opticalWaveA/E` w ośrodku jednorodnym n₀ ∈ {1; 1,25; 0,85}, mody k ∈ {1, 3, 5} na N0 = 32, dt ∈ {0,4; 0,1}, 1000 kroków; dodatkowo 6 modów ukośnych `A_z = cos(k_x x + k_y y)` | zob. niżej |
| L7 | weryfikacja poprawek kratowych opóźnienia grupowego (1D, N = (4096,1,1), λ = 8) | ≤ 1% |
| L8 | weryfikacja poprawek kratowych ugięcia (2D, N = (1024,512,1), polaryzacja z) | Δ⟨k_y⟩: ≤ 1%; nachylenie: ≤ 3% |

**L5 (energia), na danych gładkich, dt i dt/2, ten sam czas fizyczny (20000 i 40000 kroków):**
- (a) Zachowanie niezmiennika schematu. `opticalYeeStep` jest dla `ẍ = −Kx` schematem Verleta, więc zachowuje dokładnie (w ℝ) formę kwadratową `H̃ = opticalEnergy − (dt²/8)·⟨E, K E⟩_ne`. Tu `⟨E, K E⟩_ne = Σ E·opticalCurlB(np, E) = ½ Σ flux(E)²/np` (`optical_ibp`). Warunek: `max|H̃(t) − H̃(0)|/H̃(0) ≤ 1e−12`. Wyklucza to dryf: różnica `|H − H̃|` jest ograniczona przez O(dt²).
- (b) Ograniczona oscylacja: `max|H(t) − H(0)|/H(0) ≤ ½(ω_b dt)²`, gdzie `ω_b² = 12/(min ne · min np)`.
- (c) Skalowanie O(dt²): `R = max|ΔH|_dt / max|ΔH|_{dt/2} ∈ [3, 5]`.

**L6 (dyspersja; uwaga audytu 1).**
- Dla dyskretnego schematu dokładna prognoza to `ω̃ = (2/dt)·arcsin(dt·waveOmega0/(2n₀))`. Dla modu startującego z `E = 0` zachodzi w ℝ ścisła tożsamość `⟨A_n, P⟩/⟨P, P⟩ = cos(n ω̃ dt)`.
- Mierzę fazę rozwiniętą z projekcji A i E. Warunki:
  - `|ω̃_mier/ω̃_progn − 1| ≤ 1e−12`;
  - `max_n |c_n − cos(n ω̃ dt)| ≤ 1e−12`;
  - kształt `max|A_n − c_n P| ≤ 1e−12`;
  - składowe a ≠ 1 dokładnie 0 (≤ 1e−15);
  - `|opticalGauss| ≤ 1e−13`.
- Literalne brzmienie zlecenia „ω/waveOmega0 = 1/n₀ z dokładnością 1e−12” sprawdzam dla częstości odtworzonej do czasu ciągłego: `Ω_eff = (2/dt)·sin(ω̃_mier dt/2)` i warunek `|Ω_eff·n₀/waveOmega0 − 1| ≤ 1e−12`.
- Raportuję też różnicę `ω̃/(waveOmega0/n₀) − 1 ≈ (ω dt)²/24`, czyli przejście do świadka ciągłego Lean.

**L7 (opóźnienie grupowe, 1D, λ = 8).**
- **L7a:** ośrodek jednorodny `n₀ = 1 + 10⁻³` kontra próżnia. Pakiet od początku w ośrodku, więc stałe jest k. Mierzę `(1/V_med − 1/V_vac)/ε` i porównuję z `λ_hom = ⟨v_x(1 + c_g)⟩/⟨v_x⟩²`.
- **L7b:** płyta `n = 1 + ε·½[tanh((x−1500)/20) − tanh((x−2100)/20)]`. Pakiet startuje i kończy w próżni, więc stała jest ω. Opóźnienie między `x = 1300` a `x = 2300` porównuję z `λ_S·∫(n−1)dx`.

**L8 (ugięcie, 2D).**
- Ośrodek `n = 1 + G·S(x)·d_y` ma stały gradient poprzeczny w obszarze wiązki. G = 10⁻⁵, rampy tanh w x na [300, 700], `d_y` to przesunięcie minimalnego obrazu od osi wiązki.
- Przewężenie wiązki (σ_y = 16) leży w środku płyty.
- `Δ⟨k_y⟩` między stanami w próżni porównuję z `κ·∫∂_y ln n dx`.
- Zmianę nachylenia toru centroidu energii porównuję z `κ_c·∫∂_y ln n dx`.

## 3. Przebiegi produkcyjne

Wspólne parametry:
- długość fali λ = 8 (k₀ = π/4), polaryzacja z, propagacja +x, płaszczyzna ugięcia (x, y);
- obwiednia gaussowska σ_x = 12, GM = 0,1, r_s = 2, dt = 0,4;
- zakres pomiaru L = 2b, start pakietu w x = −(L + 16) względem źródła, koniec ≈ +(L + 12);
- diagnostyka co 10 kroków.

| konfiguracja | sieć N0×N1×N2 | b | σ⊥ (przewężenie w punkcie największego zbliżenia) | L | uwagi |
|---|---|---|---|---|---|
| b1 | 256×208×128 (6,8 M węzłów) | 32 | 8 | 64 | źródło w (128, 88, 64), oś wiązki y = 120 |
| b2 | 320×240×144 (11,1 M węzłów) | 48 | 12 | 96 | źródło w (160, 96, 72), oś wiązki y = 144 |

Przebiegi (`run_4b.sh`, kolejno):
- `b1_vac` (GM = 0);
- `b1_g1` (γ = 1);
- `b1_g0` (γ = 0);
- `b1_gm1` (γ = −1);
- `b1_g3` (γ = 3, fałszywka);
- `b1_g1_negGM` (γ = 1, GM = −0,1, fałszywka);
- `b2_vac`, `b2_g1`, `b2_g0`, `b2_gm1`.

**Pakiet początkowy (konstrukcja w przestrzeni Fouriera, dokładne mody schematu).**
1. `a_z = exp(−d_x²/2σ_x² − (d_y² + d_z²)/2σ⊥²)·cos(k₀ d_x)` w środkach łączy z, wokół punktu ogniska (x_s, y_s + b, z_s).
2. Sygnał analityczny: tylko k_x > 0, ×2.
3. Kratowy rzut poprzeczny `α̂ = Â − g(g†Â)/|g|²`, gdzie `g_a = e^{ik_a} − 1` i `|g|² = Ω_k² = 4Σ sin²(k_a/2)`.
4. Propagacja wstecz o `n_back` kroków dokładną fazą dyskretną `e^{+iω̃_k n_back dt}`, z `ω̃_k = (2/dt)arcsin(Ω_k dt/2)`.
5. `A₀ = Re IFFT(α̂)` i `E_vac = Re IFFT(i r_k α̂)`, gdzie `r_k = Ω_k/√(1−(Ω_k dt/2)²)` to stosunek |E|/|A| modu dyskretnego biegnącego do przodu.
6. `C_vac = Re IFFT(i r_k α̂/Ω_k²)`, tak że `opticalCurlB(1, C_vac) = E_vac`; przebieg sprawdza to jako P7.
7. **W ośrodku: `E₀ = ne⁻¹·opticalCurlB(np, ne ⊙ C_vac)`.**
   - Z `divergence_opticalCurlB_zero` dostaję `div(ne·E₀) = 0` dokładnie (uwaga audytu 6).
   - Daje to też dopasowanie impedancyjne: `E₀ ≈ E_vac/n`.
   - W próżni wynik to `E₀ = E_vac`.
- `n_back = round((L+16)/(⟨v_x⟩ dt))`.
- `n_total = ceil((2L + 16 + 12)/(⟨v_x⟩ dt))`.
- Wszystkie stałe liczę z próżniowego widma, więc są identyczne dla wszystkich przebiegów danej konfiguracji.

**Torus periodyczny a Φ nieperiodyczne (uwaga audytu 2).**
- Φ liczę z odległości minimalnego obrazu: jest ciągłe, załamanie gradientu leży w odległości N_a/2 od źródła.
- Pakiet przez cały przebieg pozostaje we wnętrzu: ogony ≤ 4σ od płaszczyzn zawinięcia; sprawdza to P3.
- Wewnątrz obszaru, który pakiet odwiedza, Φ = −GM/r_eff dokładnie.
- Porównanie robię ze **wzorami Lean dla skończonego L**, nie z asymptotyką L → ∞.

## 4. Obserwable i prognozy

Czasy przecięcia `t_±(L')`: chwile, w których centroid energii `x_c` (gęstość `½ne E²` w środkach łączy i `½flux²/np` w środkach plakietek) przechodzi przez `±L'` względem źródła. Interpolacja splajnem sześciennym próbek co 10 kroków.

**Ugięcie (pomiar główny, ⟨k⟩):**
- `θ_k(L') = −[⟨k_y⟩(t₊) − ⟨k_y⟩(t₋)]/κ`.
- `⟨k_y⟩` to średnia po widmie `Σ_a |Ê_a(k)|²` na półprzestrzeni `k_x ∈ (0, π)`.
- `κ = ⟨Ω_k²/sin k_x⟩`, liczone z widma początkowego.

**Opóźnienie Shapiro (centroid energii, opóźnienie grupowe):**
- `τ(L') = [t₊ − t₋]_run − [t₊ − t₋]_vac`.
- Prognoza: `τ_pred = λ_S·τ_Lean(L') − μ_S·2L'·δn_s`, gdzie `δn_s` to średnia `(n − 1)` ważona początkową gęstością energii.

**Ugięcie z centroidu (drugorzędne, nie bramkuje):**
- `θ_c = −Δ(dy_c/dx_c)/κ_c`, z nachyleniem toru w chwilach `t_±`.

**Poprawki kratowe (uwaga audytu 3).** Wszystkie wynikają z hamiltonianu promieni `ω̃(k, x) = (2/dt)arcsin(ω_lat(k)dt/(2n(x)))`, gdzie `ω_lat² = 4Σ sin²(k_a/2)` (sprawdzone w L6). Stałe są uśredniane po widmie:
- `v_x = g′ sin k_x/Ω`, gdzie `g′ = 1/√(1−(Ω dt/2)²)`;
- `κ = ⟨Ω²/sin k_x⟩`. Na osi daje to `2 tan(k/2)`, czyli czynnik `2tan(k/2)/k` z uwagi 3; czynnik dt się skraca. Sprawdzone w L8 (wstępny przebieg na sucho: 3·10⁻⁶).
- `κ_c = ⟨g′Ω cos k_y/sin k_x⟩/⟨v_x⟩`. Na osi przy dt → 0 daje `1/cos²(k/2)`. Sprawdzone w L8 (3·10⁻⁵).
- `λ_S = ⟨v_x² s_k⟩/⟨v_x⟩²`, gdzie `s_k = (1/g′)(1/w₁ − w₂Ω/w₁³)`, `w₁ = sin k_x/Ω`, `w₂ = cos k_x/Ω − sin²k_x/Ω³`.
  - To reżim stałej częstości (pakiet wchodzący z próżni). Na osi daje `sec³(k/2)/g′`.
  - Sprawdzone w L7b (5·10⁻⁴).
  - **Korekta uwagi 3:** czynnik `1/cos(k/2)` z audytu dotyczy reżimu stałego k, czyli ośrodka jednorodnego. Sprawdza to L7a: `λ_hom = λ_S − μ_S`, zgodność 4·10⁻⁵.
  - Dla wchodzenia z próżni (Shapiro) właściwe jest `1/cos³(k/2)`: +6,0% dla λ = 8 na osi, zamiast +8% wg `sec`.
- `μ_S = ⟨v_x² b_k⟩/⟨v_x⟩²`, gdzie `b_k = s_k − (1+c_g)/v_x` i `c_g = q/(1−q)` przy `q = (Ω dt/2)²`. Poprawka uwzględnia, że pakiet o próżniowym widmie k startuje już w ośrodku (δn_s ≠ 0). Szacunkowo to ≈ 6–7% τ_Lean.
- λ = 8 komórek: audyt dopuszcza „λ ≥ 16–32 albo przedrejestrowana poprawka”. Wybieram poprawkę: jest przedrejestrowana i niezależnie sprawdzona numerycznie (L7, L8). Surowe wartości bez poprawek też raportuję.

**Prognozy Lean przy L = 2b, GM = 0,1** (`deflectionIntegral_exact`, `shapiroIntegral_exact`):

| γ, GM | θ_Lean(b=32, L=64) | θ_Lean(b=48, L=96) | τ_Lean (obie b) | granica L→∞: 2(1+γ)GM/b (b=32 / 48) |
|---|---|---|---|---|
| γ = 1, +0,1 | 0,0111803 | 0,00745356 | 0,577454 | 0,0125 / 0,00833 |
| γ = 0, +0,1 | 0,00559017 | 0,00372678 | 0,288727 | 0,00625 / 0,00417 |
| γ = −1 | 0 | 0 | 0 | 0 |
| γ = 3, +0,1 | 0,0223607 | — | 1,15491 | 0,025 |
| γ = 1, −0,1 | −0,0111803 | — | −0,577454 | −0,0125 |

τ_Lean jest takie samo dla obu b, bo przy L = 2b mamy `log((L+√(L²+b²))/b) = log(2+√5)`.

## 5. Kryteria (progi zamrożone w `thresholds_4b.json`)

Pomiar w pełnym oknie L′ = L = 2b. ρ_θ = θ_k/θ_Lean, ρ_τ = τ/τ_pred.

| kod | warunek | próg |
|---|---|---|
| A (b1,b2 × γ=1,0) | ugięcie absolutne `|ρ_θ − 1|` | ≤ 0,06 |
| R1 (b1, b2) | `|θ_k(γ=1)/θ_k(γ=0) − 2|` | ≤ 0,04 |
| S1 (γ=1, γ=0) | skalowanie 1/b: `Q = ρ_θ(b1)/ρ_θ(b2)`, `|Q − 1|`; raportuję też wykładnik p z `θ(b1)/θ(b2) = (b2/b1)^p` | ≤ 0,04 |
| B (b1,b2 × γ=1,0) | Shapiro absolutnie `|ρ_τ − 1|` | ≤ 0,08 |
| R2 (b1, b2) | `|τ(γ=1)/τ(γ=0) − 2|` | ≤ 0,06 |
| N1 (b1, b2) | γ = −1: stan końcowy (SHA-256 pól A, E) i cała diagnostyka bitowo równe próżni; τ = 0 dokładnie; θ_k(γ=−1) bitowo równe θ_k próżni (to ostatnie jest dnem zaokrągleń zachowania ⟨k_y⟩ w próżni, ~1e−18, raportowane) | dokładnie |
| F1 (b1) | γ = 3: `|θ(3)/θ(0) − 4| ≤ 0,16`, `|ρ_θ(3) − 1| ≤ 0,08`, `|τ(3)/τ(0) − 4| ≤ 0,24` | jak obok |
| F2 (b1) | GM → −GM (γ = 1): `|θ(−GM)/θ(+GM) + 1| ≤ 0,04`, `|τ(−GM)/τ(+GM) + 1| ≤ 0,06` | jak obok |
| drugorzędne | `|θ_c/θ_Lean − 1| ≤ 0,10`; krzywa L′ ∈ {0,5; 1; 1,5; 2}·b; surowe `−Δ⟨k_y⟩/k₀` i `τ/τ_Lean` | raport, bez bramkowania |

**Uzasadnienie tolerancji (budżet systematyki, niezależny od wyniku).** Składniki dla ugięcia absolutnego (6%):
- skończona szerokość wiązki i promienie ukośne: rzędu `1/(kσ⊥)²` ≈ 2,5% (b1), 1,1% (b2);
- długość pakietu względem b: ≲ 1,5%;
- wygładzenie rdzenia `−r_s²/b²`: 0,4% (b1), 0,17% (b2);
- nieliniowość `ln n = −(1+γ)Φ + (1−γ²)Φ² + …` plus zakrzywienie toru: ≲ 1%;
- reszta poprawek kratowych (L8): < 0,1%.

Dla Shapiro (8%) dochodzą jeszcze:
- ważenie gęstości energii współczynnikiem n przy przecięciach ±L: ≈ 0,8%;
- rozmycie wzdłużne pakietu: ≈ 1,5%;
- nieliniowa reszta poprawki startowej μ_S.

W ilorazach R1, R2, F1, F2 i w Q większość składników skraca się, bo przy liniowym rzędzie są proporcjonalne do (1+γ)GM. Zostaje nieliniowość, rzędu `(π/2)(GM/b)` ≈ 0,5% (b1), oraz różnica efektów wiązki b1/b2 w Q, ≈ 1,5%.

## 6. Bramki produkcyjne (każdy przebieg; niezaliczona: kryteria zależne od tego przebiegu = NIEROZSTRZYGNIĘTY)

| kod | warunek | próg |
|---|---|---|
| P1 | Gauss: `max_t max_x |G(t) − G(0)|/max|ne E(0)|` oraz `max|G(0)|/max|ne E(0)|` | ≤ 1e−13 |
| P2 | niezmiennik schematu `max|H̃(t) − H̃(0)|/H̃(0)` | ≤ 1e−11 |
| P3 | udział energii w pasach 8 komórek przy płaszczyznach zawinięcia (min. obraz) | ≤ 1e−5 |
| P4 | udział energii fal biegnących wstecz (rozkład modowy) na starcie i na końcu | ≤ 1e−4 |
| P5 | CFL `dt < √(min ne · min np)/√3` | wymagane |
| P6 | symetria odbicia z: `max|z_c|` | ≤ 1e−8 |
| P7 | konstrukcja próżniowa: `max|opticalCurlB(1, C_vac) − E_vac|/max|E_vac|` | ≤ 1e−12 |

## 7. Werdykt

- Bramka L niezaliczona: cały etap **NIEWAŻNY**.
- K27-ugięcie = A ∧ R1 ∧ S1.
- K27-Shapiro = B ∧ R2.
- Fałszywki = N1 ∧ F1 ∧ F2.
- K27 (numerycznie) = PASS tylko wtedy, gdy wszystkie trzy są PASS.
- Wartości PASS/FAIL/NIEROZSTRZYGNIĘTY liczy zamrożony `analyse_4b.py`.

## 8. Uczciwe granice (pkt 4 zlecenia)

1. **γ i Φ (czyli G·M) to zewnętrzne tło.** Nic tu nie jest wyprowadzone z ziarna u ∈ ℂ²: ani γ = 1, ani G, ani M.
   - γ = 1 (OTW) wstawiam ręcznie, tak samo jak γ = 0 (skalarna), γ = 3 i znak −GM.
   - Test sprawdza, czy krata optyczna Lean (`opticalYeeStep` z wagami `opticalIndex`) odtwarza całki słabego pola Lean dla *dowolnie zadanego* γ. Nie sprawdza, czy przyroda ma γ = 1.
2. **Tylko słabe pole i rząd liniowy.** |Φ| ≤ 0,05 w rdzeniu, ≈ 0,003 na wiązce. Brak silnego pola, sfery fotonowej, efektów zależnych od czasu i przeciągania układu.
3. **Ośrodek Plebańskiego `ε = μ = opticalIndex(γ,Φ)`** odpowiada statycznej, izotropowej metryce typu PPN. Lean wiąże go z całkami ugięcia i opóźnienia tylko w przybliżeniu promieniowym, czyli przez `opticalIndex_hasDerivAt_zero` i całki po prostej. Ta numeryka sprawdza ten łańcuch falowo, na kracie.
4. **Poprawki kratowe są konieczne** (λ = 8 komórek). Są przedrejestrowane, wyprowadzone z dyspersji sprawdzonej w L6 i niezależnie zweryfikowane w L7 i L8. Surowe wartości raportuję obok.
5. **Opóźnienie Shapiro to tu opóźnienie grupowe centroidu energii** (analog echa radarowego). W kontinuum równa się całce `∫(n−1)ds`, a na kracie różni się o przedrejestrowane czynniki λ_S i μ_S.
6. **Skończone pudło i skończone L = 2b.** Porównanie dotyczy wzorów Lean dla skończonego L. Asymptotyka 4GM/b to granica L ≫ b: przy L = 2b θ_Lean = 0,894·4GM/b.
7. **Status kryterium 27:** numeryczne potwierdzenie spójności łańcucha L5 w Lean (krata Maxwella w ośrodku ↔ całki słabego pola). To nie jest niezależne wyprowadzenie OTW ani pomiar γ.

## 9. Ujawnienie prac przed zamrożeniem

- **Przebiegi na sucho bramki L** na tym samym kodzie, przy budowie i debugowaniu. W ich trakcie poprawiłem konstrukcję dwóch testów, nie progi fizyki:
  - **L7:** test jednorodny mierzy reżim stałego k (zgodność z `λ_hom` 4·10⁻⁵). Dodałem test płyty L7b dla reżimu stałej ω (`λ_S`, 5·10⁻⁴) i poprawkę startową μ_S w prognozie Shapiro.
  - **L8:** pierwsza wersja miała przewężenie wiązki w punkcie startu. Wiązka rozeszła się dyfrakcyjnie (σ ≈ 100) aż do skoku profilu `d_y` i wynik był błędny (61%, zły znak nachylenia). Przeniosłem przewężenie do środka płyty i powiększyłem N1 do 512: zgodność 3·10⁻⁶.
- **Benchmark czasu:** 5 kroków konfiguracji b1 z GM = 0,1 w pobliżu ogniska. Służył tylko do pomiaru czasu kroku; wartości nie są wynikiem i nie wpływały na progi.
- **Progi zamrożone przed testem dymnym:** `thresholds_4b.json`, sha256 `5c15f767…`, zapis w `THRESHOLDS_PRECOMMIT_4B.txt`, 2026-12-19T18:21:45Z.
- **Test dymny konwejera** po zamrożeniu progów, na konfiguracji `smoke` (b = 16, N = 192×96×64, GM ∈ {0; 0,1}, γ ∈ {1, 0, −1}). Sprawdzał wyłącznie poprawność wejścia/wyjścia i analizy. Jego liczby nie są dowodem i nie trafiają do raportu jako wynik.
- Test dymny wykrył dwa błędy, które poprawiłem przed zamrożeniem. Progi pozostały bez zmian.
  - (i) W `cmd_run` pętla po parach plakietek nadpisywała zmienną `b`, więc do metadanych i do wartości Lean w JSON trafiało b = 2. Sama symulacja (położenie źródła i ogniska) była poprawna. Analiza czyta teraz `b` z `config` i sprawdza spójność.
  - (ii) Warunek N1 „θ_k = 0 dokładnie” był niewykonalny, bo ⟨k_y⟩ w próżni jest stałe tylko do zaokrągleń (~1e−18). Zastąpiłem go bitową równością z pomiarem próżniowym.
  - Konfiguracja `smoke` zgodnie z oczekiwaniem nie przechodzi P3 (za małe pudło, silna dyfrakcja). To potwierdza działanie bramek P.
- Kontrola wyłącznie próżniowa (bez GM) udziału energii przy płaszczyznach zawinięcia dla b1 i b2, bez ewolucji: stan dokładny z fazy Fouriera, start i koniec. Wynik: 1,9e−6 (b1, start), 3,6e−7 (b1, koniec), 3,2e−6 (b2, start), 6,6e−7 (b2, koniec), wobec progu P3 = 1e−5.
- Żadnego przebiegu produkcyjnego (b1, b2) nie uruchomiłem przed zamrożeniem.

## 10. Pliki

- Zamrożone: `66_PROTOKOL_4B_OPTICAL_EM.md` (ten plik), `66_optics4b.py`, `66_analyse_4b.py`, `66_thresholds_4b.json`, `66_run_4b.sh`, `66_FREEZE_4B.sha256`.
- Wyniki: `67_RAPORT_4B_OPTICAL_EM.md`, `67_results_4b.json`, `67_RUN_4B_SHA256.txt`.
- Wszystko trafia na Drive `[folder prywatny]` z weryfikacją `cmp`.
