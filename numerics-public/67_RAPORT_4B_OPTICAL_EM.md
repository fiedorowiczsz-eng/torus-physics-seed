# 67 — Raport Etapu 4B: pakiet fali EM na kracie Maxwella–Yee–Plebańskiego (`opticalYeeStep`) w potencjale Φ = −GM/r, kryterium OpenWave 27

- Etap 4B. [Usunięto informacje o przekazaniu zlecenia.]
- Protokół: `66_PROTOKOL_4B_OPTICAL_EM.md` (sha256 `06d034d3…`), zamrożony 2026-12-19T18:33:33Z razem z kodem, progami i skryptem (`66_FREEZE_4B.sha256`).
- Przebieg produkcyjny: start 2026-12-19T18:33:51Z, koniec 20:24:45Z (1 h 51 min). Bramka L, 10 przebiegów, analiza; wszystkie rc = 0.
- Sprzęt: lokalny Mac, Intel Core i7-7920HQ (4 rdzenie / 8 wątków), 16 GB RAM, PyTorch 2.2.2 (float64, 4 wątki), NumPy 1.26.4, SciPy 1.13.1, Python 3.9.6. Zdalne maszyny były nieosiągalne, więc liczyłem lokalnie.
- Werdykty liczy wyłącznie zamrożony `analyse_4b.py`. Tabele w tym raporcie składa pomocniczy skrypt post-hoc `make_tables_4b.py`, który tylko formatuje wyniki i nie liczy werdyktów.

## 0. Werdykt

| pozycja | werdykt |
|---|---|
| Bramka L (poprawność numeryczna, 8 testów) | **PASS** |
| Bramki produkcyjne P1–P7 (10 przebiegów × 7) | **70/70 PASS** |
| K27-ugięcie = A ∧ R1 ∧ S1 | **PASS** |
| K27-Shapiro = B ∧ R2 | **PASS** |
| Fałszywki = N1 ∧ F1 ∧ F2 | **PASS** |
| **K27 (numerycznie)** | **PASS** |

**W jednym zdaniu:** krata optyczna z Lean (`opticalYeeStep` z wagami `opticalIndex(γ, Φ)`) odtwarza falowo, na kracie 3D, całki słabego pola z Lean (`deflectionIntegral_exact`, `shapiroIntegral_exact`):
- ugięcie: do 0,9% (b = 32) i 0,1% (b = 48);
- opóźnienie Shapiro: do 1,1%;
- dla γ = 1 i γ = 0 stosunek wynosi 2 z dokładnością 0,1% (ugięcie) i 0,8% (Shapiro);
- skalowanie 1/b zgodne do 0,8%;
- γ = −1 daje bitowo próżnię;
- γ = 3 daje czynnik 4, a zmiana znaku GM odwraca znak efektu.

Diagnostyka post-hoc (§10, nie zmienia werdyktu) rozkłada wynik na części w GM:
- w rzędzie liniowym przy b = 32: ugięcie 0,981 θ_Lean, Shapiro 0,9986 τ_Lean;
- asymetria ±GM (2,0–2,5%) to czysta reszta drugiego rzędu: jej udział względny skaluje się ∝ GM (stosunek 2,000 przy GM/2).

**Co to znaczy, a czego nie znaczy.** Wynik potwierdza numerycznie spójność łańcucha L5 w Lean: krata Maxwella w ośrodku Plebańskiego ↔ całki słabego pola, dla *zadanego z zewnątrz* γ i Φ. Nie jest to wyprowadzenie γ = 1 ani G·M z ziarna u ∈ ℂ² (§12).

## 1. Integralność i kolejność zdarzeń

| czas (UTC) | zdarzenie |
|---|---|
| 18:21:45 | precommit progów: `thresholds_4b.json`, sha256 `5c15f767…` (`66_THRESHOLDS_PRECOMMIT_4B.txt`) |
| 18:33:33 | zamrożenie: `FREEZE_4B.sha256` (kod, analiza, progi, skrypt, protokół, precommit) |
| 18:33:46 | `66_FREEZE_4B.sha256` na Drive (przed startem) |
| 18:33:51 | start `run_4b.sh`: kontrola SHA na starcie OK, bramka L |
| 18:34–18:41 | pozostałe pliki 66 wysłane na Drive w trakcie bramki L / pierwszego przebiegu; ich treść jest przypięta sumami z manifestu wysłanego wcześniej |
| 18:37:28 | bramka L zakończona (rc = 0), start przebiegów produkcyjnych |
| 20:24:45 | analiza (rc = 0); kontrola SHA na końcu: wszystkie 6 plików OK |

- Wszystkie 7 plików 66 pobrałem z Drive i porównałem bajt w bajt (`cmp`) z lokalnymi: identyczne. `shasum -c 66_FREEZE_4B.sha256`: OK.
- Po zamrożeniu nie zmieniłem kodu, progów, skryptu ani protokołu (kontrola SHA na końcu przebiegu i ponownie przed diagnostyką §10).

## 2. Bramka L

Bramkę uruchomił zamrożony skrypt w tym samym przebiegu co fizykę (ziarno 40401, sieci 24×20×16, ośrodki M1: γ = 1, GM = +0,3 i M2: γ = 0, GM = −0,15). Wartości są identyczne z przebiegiem na sucho sprzed zamrożenia (deterministyczne ziarno).

### T1. Bramka L (zamrozony kod, przebieg produkcyjny)

| test | wartosc | prog | PASS |
|---|---|---|---|
| L1 Lean 1:1 (petle vs wektorowo) | 1.78e-15 abs; energia 7.07e-16 | <= 1e-13 | PASS |
| L2 div(curlB)=0, optical_ibp | 3.11e-16 / 4.18e-18 | <= 1e-13 | PASS |
| L3 Gauss (dowolne E / E=ne^-1 curl C), 2000 krokow | 2.07e-14 / 1.03e-14 | <= 1e-13 | PASS |
| L4 odwracalnosc 1 kroku (diag. 1000/1000) | 6.28e-16 (1.18e-12) | <= 1e-14 | PASS |
| L5 niezmiennik cienia H~ (20k/40k krokow) | 4.01e-15 | <= 1e-12 | PASS |
| L5 skalowanie oscylacji H: dt/dt2 | 3.598, 4.037 | [3, 5] | PASS |
| L5 max \|dH\|/H / ograniczenie; dryf (fit) | 0.0051312; 2.81e-05 | < 1; brak dryfu | PASS |
| L6 dyspersja: w_rel (swiadek + ukosne) | 2.49e-14 | <= 1e-12 | PASS |
| L6 cos/sin/ksztalt; skl. poza a=1; Gauss | 7.68e-14; 0; 0 | <= 1e-12; <= 1e-15; <= 1e-13 | PASS |
| L7a jednorodny osrodek vs lam_hom | 3.69e-05 | <= 0.01 | PASS |
| L7b plyta z prozni vs lam_S | 4.60e-04 | <= 0.01 | PASS |
| L8 Delta k_y vs kappa; nachylenie vs kappa_c | 3.15e-06; 3.29e-05 | <= 0.01; <= 0.03 | PASS |

Uwagi:
- **L4:** diagnostyka 1000 kroków w przód + 1000 wstecz daje 1,2·10⁻¹² (bez progu). To oczekiwany wzrost zaokrągleń, nie błąd schematu.
- **L5:** oscylacja H jest ograniczona i skaluje się jak dt² (stosunki 3,60 i 4,04). Niezmiennik cienia H̃ jest stały do 4·10⁻¹⁵ przez 20 000 / 40 000 kroków, więc nie ma dryfu energii.
- **L6:** różnica dyskretnego schematu względem ciągłego świadka Lean, `ω̃/(waveOmega0/n₀) − 1`, wynosi od 0 do 0,84% (≈ (ω dt)²/24, zgodnie z protokołem). Literalny warunek zlecenia „ω/waveOmega0 = 1/n₀ do 1e−12” jest spełniony dla częstości odtworzonej do czasu ciągłego, `Ω_eff`: 2,5·10⁻¹⁴.

## 3. Bramki produkcyjne

### T2. Bramki produkcyjne P (progi: P1 Gauss <= 1e-13, P2 cien <= 1e-11, P3 brzeg <= 1e-05, P4 wstecz <= 0.0001, P5 dt < dt_max, P6 |z_c| <= 1e-08, P7 <= 1e-12)

| przebieg | gamma | GM | N | kroki | P1 Gauss | P2 cien | \|dH\|/H (osc.) | P3 brzeg | P4 wstecz | P6 \|z_c\| | P7 konstr. | dt_max | P | czas [s] |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| b1_vac | 0 | 0 | 256x208x128 | 424 | 2.59e-15 | 1.78e-16 | 1.76e-16 | 1.89e-06 | 1.08e-29 | 6.32e-16 | 2.22e-15 | 0.5774 | PASS | 379.4 |
| b1_g1 | 1 | 0.1 | 256x208x128 | 424 | 3.23e-15 | 1.79e-16 | 7.45e-07 | 1.89e-06 | 1.58e-06 | 6.55e-16 | 2.22e-15 | 0.578 | PASS | 380.1 |
| b1_g0 | 0 | 0.1 | 256x208x128 | 424 | 2.78e-15 | 3.57e-16 | 4.09e-07 | 1.89e-06 | 3.91e-07 | 7.83e-16 | 2.22e-15 | 0.5777 | PASS | 440.8 |
| b1_gm1 | -1 | 0.1 | 256x208x128 | 424 | 2.59e-15 | 1.78e-16 | 1.76e-16 | 1.89e-06 | 1.08e-29 | 6.32e-16 | 2.22e-15 | 0.5774 | PASS | 468.9 |
| b1_g3 | 3 | 0.1 | 256x208x128 | 424 | 3.00e-15 | 3.58e-16 | 1.42e-06 | 1.89e-06 | 6.45e-06 | 6.45e-16 | 2.22e-15 | 0.5787 | PASS | 447.6 |
| b1_g1_negGM | 1 | -0.1 | 256x208x128 | 424 | 3.32e-15 | 3.56e-16 | 9.83e-07 | 1.89e-06 | 1.50e-06 | 5.83e-16 | 2.22e-15 | 0.5245 | PASS | 433.1 |
| b2_vac | 0 | 0 | 320x240x144 | 593 | 2.32e-15 | 3.19e-16 | 3.16e-16 | 3.18e-06 | 1.50e-29 | 1.21e-15 | 2.48e-15 | 0.5774 | PASS | 928.5 |
| b2_g1 | 1 | 0.1 | 320x240x144 | 593 | 2.63e-15 | 4.80e-16 | 5.02e-07 | 3.18e-06 | 7.64e-07 | 1.29e-15 | 2.48e-15 | 0.5779 | PASS | 973.3 |
| b2_g0 | 0 | 0.1 | 320x240x144 | 593 | 2.60e-15 | 1.60e-16 | 2.53e-07 | 3.18e-06 | 1.90e-07 | 1.33e-15 | 2.48e-15 | 0.5776 | PASS | 1007.2 |
| b2_gm1 | -1 | 0.1 | 320x240x144 | 593 | 2.32e-15 | 3.19e-16 | 3.16e-16 | 3.18e-06 | 1.50e-29 | 1.21e-15 | 2.48e-15 | 0.5774 | PASS | 940.1 |

- **γ = −1:** P1–P7 bitowo równe próżni, bo `ne ≡ np ≡ 1.0`.
- **P3 (brzegi):** wartości 1,9·10⁻⁶ (b1) i 3,2·10⁻⁶ (b2) są identyczne dla wszystkich przebiegów danej konfiguracji i równe kontroli próżniowej sprzed zamrożenia. Maksimum przypada na stan początkowy.
- **P5:** najmniejszy margines CFL to dt_max = 0,5245 dla −GM (n_min ≈ 0,905, zgodnie z protokołem).
- **Kolumna |dH|/H:** to oscylacja energii Lean `opticalEnergy` (O(dt²), ograniczona). Bramkuje niezmiennik cienia (P2).

## 4. Stałe widmowe i poprawki kratowe

### T3. Stale widmowe pakietu (z widma prozniowego; identyczne dla wszystkich przebiegow danej konfiguracji)

| cfg | b | L=2b | <v_x> | kappa | kappa_c | lam_S | mu_S | lam_hom | n_back | n_total |
|---|---|---|---|---|---|---|---|---|---|---|
| b1 | 32 | 64 | 0.921338 | 0.861448 | 1.20325 | 1.25362 | 0.140851 | 1.11277 | 217 | 424 |
| b2 | 48 | 96 | 0.927792 | 0.849074 | 1.18874 | 1.25805 | 0.153422 | 1.10463 | 302 | 593 |

Stałe liczę z próżniowego widma pakietu, więc są niezależne od γ i GM. Wszystkie są przedrejestrowane i niezależnie sprawdzone w bramce: κ i κ_c w L8, λ_S w L7b, λ_hom = λ_S − μ_S w L7a.

## 5. Ugięcie (kryteria A, R1, S1)

### T4. Ugiecie na odcinku [-L, L], L = 2b

theta_k = -Delta<k_y>/kappa (obserwabla glowna), theta_c = -Delta(nachylenie)/kappa_c (drugorzedna), surowe = -Delta<k_y>/k0 (bez poprawki kratowej).

| przebieg | gamma | GM | Delta<k_y> | theta_k | theta_Lean | rho_theta | rho surowe | theta_c | rho_c |
|---|---|---|---|---|---|---|---|---|---|
| b1_g1 | 1 | 0.1 | -0.0095411 | 0.0110757 | 0.0111803 | 0.99064 | 1.08656 | 0.0110465 | 0.988027 |
| b1_g0 | 0 | 0.1 | -0.0047726 | 0.00554022 | 0.00559017 | 0.991064 | 1.08703 | 0.00552656 | 0.988621 |
| b1_gm1 | -1 | 0.1 | 3.85e-18 | -4.4658e-18 | 0 | - | - | 8.3495e-12 | - |
| b1_g3 | 3 | 0.1 | -0.019065 | 0.0221315 | 0.0223607 | 0.989749 | 1.08559 | 0.0220669 | 0.986863 |
| b1_g1_negGM | 1 | -0.1 | 0.0093474 | -0.0108508 | -0.0111803 | 0.970527 | 1.0645 | -0.0108305 | 0.968712 |
| b2_g1 | 1 | 0.1 | -0.0063209 | 0.00744448 | 0.00745356 | 0.998781 | 1.07976 | 0.00743594 | 0.997636 |
| b2_g0 | 0 | 0.1 | -0.0031617 | 0.00372367 | 0.00372678 | 0.999165 | 1.08017 | 0.00371974 | 0.998111 |
| b2_gm1 | -1 | 0.1 | 3.15e-18 | -3.7063e-18 | 0 | - | - | 5.9591e-08 | - |

| kryterium | wynik | próg | werdykt |
|---|---|---|---|
| A b1 γ=1 / γ=0 | ρ_θ = 0,99064 / 0,99106 | \|ρ−1\| ≤ 0,06 | PASS |
| A b2 γ=1 / γ=0 | ρ_θ = 0,99878 / 0,99917 | \|ρ−1\| ≤ 0,06 | PASS |
| R1 b1 / b2 | θ(γ=1)/θ(γ=0) = 1,99914 / 1,99923 | \|R−2\| ≤ 0,04 | PASS |
| S1 γ=1 / γ=0 | Q = ρ_θ(b1)/ρ_θ(b2) = 0,99185 / 0,99189 | \|Q−1\| ≤ 0,04 | PASS |
| wykładnik p (θ ∝ b^−p) | 0,9798 / 0,9799 | raport | — |

Interpretacja:
- **Odchyłka p od 1.** Wykładnik p = 0,980 zamiast 1 to ta sama systematyka skończonego pakietu przy b1 (ρ_θ = 0,991). Przy ilorazie b2/b1 = 1,5: `p = 1 + ln Q/ln 1,5`, więc 0,8% w Q daje 2% w p. Wartość Q jest głównym, przedrejestrowanym testem skalowania.
- **Skąd ρ_θ(b1) ≈ 0,991.** Systematyka maleje z b: 0,9% przy b = 32, 0,1% przy b = 48, przy tych samych σ_x = 12 i λ = 8. Krzywa L (§9) pokazuje to samo: przy b1 ρ_θ rośnie z L′ (0,96 → 0,99), przy b2 jest płaska (≈ 1,000). To zgodne z rozmyciem wzdłużnym pakietu (σ_x/b) i wygładzeniem rdzenia (r_s²/b²), z budżetu w protokole §5. Nie przypisuję poszczególnym składnikom dokładnych liczb.
- **Rozkład w GM (§10).** ρ_θ(b1, γ = 1) = 0,991 to suma dwóch części:
  - część liniowa 0,981, czyli systematyka skończonego pakietu −1,9%, mieszcząca się w budżecie 6%;
  - reszta drugiego rzędu +1,0%.
  Dla b2 rozkładu nie mierzyłem (brak przebiegu −GM). Jeśli reszta drugiego rzędu skaluje się jak GM/b, część liniowa przy b2 wynosi ≈ 0,992, a Q w rzędzie liniowym ≈ 0,988. To szacunek, nie pomiar.
- **θ_c dla γ = −1** (8·10⁻¹² dla b1, 6·10⁻⁸ dla b2) to szum numeryczny nachylenia toru centroidu w próżni, 5 rzędów poniżej sygnału. θ_c nie bramkuje.
- **Bez poprawek kratowych.** Surowe ugięcie `−Δ⟨k_y⟩/k₀` wynosi 1,080–1,087 θ_Lean (+8%). Przedrejestrowana poprawka κ = ⟨Ω²/sin k_x⟩, sprawdzona w L8, sprowadza je do 0,991–0,999.

## 6. Opóźnienie Shapiro (kryteria B, R2)

### T5. Opoznienie Shapiro na odcinku [-L, L]

tau = Delta T(run) - Delta T(proznia); tau_pred = lam_S*tau_Lean - mu_S*2L*dn_s; tau_hat = (tau + mu_S*2L*dn_s)/lam_S (estymator tau_Lean).

| przebieg | gamma | GM | dn_s | tau | tau_Lean | mu_S*2L*dn_s | tau_pred | rho_tau | tau/tau_Lean | tau_hat |
|---|---|---|---|---|---|---|---|---|---|---|
| b1_g1 | 1 | 0.1 | 0.0023098 | 0.690083 | 0.577454 | 0.0416429 | 0.682264 | 1.01146 | 1.19504 | 0.583691 |
| b1_g0 | 0 | 0.1 | 0.0011556 | 0.343688 | 0.288727 | 0.0208338 | 0.34112 | 1.00753 | 1.19036 | 0.290776 |
| b1_gm1 | -1 | 0.1 | 0 | 0 | 0 | 0 | 0 | - | - | 0 |
| b1_g3 | 3 | 0.1 | 0.0046141 | 1.39092 | 1.15491 | 0.0831867 | 1.36463 | 1.01927 | 1.20435 | 1.17588 |
| b1_g1_negGM | 1 | -0.1 | -0.0023045 | -0.672593 | -0.577454 | -0.041548 | -0.682359 | 0.985688 | 1.16476 | -0.569664 |
| b2_g1 | 1 | 0.1 | 0.0016344 | 0.684198 | 0.577454 | 0.0481435 | 0.678325 | 1.00866 | 1.18485 | 0.582123 |
| b2_g0 | 0 | 0.1 | 8.18e-04 | 0.341231 | 0.288727 | 0.0240818 | 0.339153 | 1.00613 | 1.18185 | 0.290379 |
| b2_gm1 | -1 | 0.1 | 0 | 0 | 0 | 0 | 0 | - | - | 0 |

| kryterium | wynik | próg | werdykt |
|---|---|---|---|
| B b1 γ=1 / γ=0 | ρ_τ = 1,01146 / 1,00753 | \|ρ−1\| ≤ 0,08 | PASS |
| B b2 γ=1 / γ=0 | ρ_τ = 1,00866 / 1,00613 | \|ρ−1\| ≤ 0,08 | PASS |
| R2 b1 / b2 | τ(γ=1)/τ(γ=0) = 2,00787 / 2,00509 | \|R−2\| ≤ 0,06 | PASS |

Interpretacja:
- **Niezależność od b.** τ_Lean przy L = 2b nie zależy od b (`log(2+√5)`). Zmierzone τ̂ (estymator τ_Lean) wynoszą 0,5837 (b1) i 0,5821 (b2) dla γ = 1 oraz 0,2908 i 0,2904 dla γ = 0, wobec τ_Lean = 0,57745 i 0,28873.
- **Nadwyżka w ρ_τ** (≈ 0,6–1,1%). Dla b1, γ = 1 to niemal w całości reszta drugiego rzędu w GM: część liniowa daje ρ_τ = 0,9986 (§10). Dla γ = 0 i b2 rozkładu nie mierzyłem.

## 7. Fałszywki (N1, F1, F2)

| kryterium | wynik | próg | werdykt |
|---|---|---|---|
| N1 b1 (γ = −1) | SHA-256 stanu końcowego i cała diagnostyka bitowo równe próżni; τ = 0 dokładnie; θ_k = −4,47·10⁻¹⁸ = dno zaokrągleń próżni (bitowo) | dokładnie | PASS |
| N1 b2 (γ = −1) | jw.; θ_k = −3,71·10⁻¹⁸ (bitowo = próżnia) | dokładnie | PASS |
| F1 b1 (γ = 3) | θ(3)/θ(0) = 3,9947; ρ_θ(3) = 0,9897; τ(3)/τ(0) = 4,0470 (ρ_τ = 1,0193) | \|R−4\| ≤ 0,16; \|ρ−1\| ≤ 0,08; \|R_τ−4\| ≤ 0,24 | PASS |
| F2 b1 (GM → −GM, γ = 1) | θ(−GM)/θ(+GM) = −0,97970; τ(−GM)/τ(+GM) = −0,97466 | \|R+1\| ≤ 0,04; \|R_τ+1\| ≤ 0,06 | PASS |

**Ważna uwaga do F2.** Asymetria ±GM wynosi 2,0% (ugięcie) i 2,5% (Shapiro). Mieści się w zamrożonych progach, ale jest 4–5× większa niż szacunek nieliniowości z budżetu protokołu (§5 protokołu: „≈ 0,5% (b1)”). Mój szacunek a priori był więc za niski. Pochodzenie asymetrii badam diagnostyką post-hoc w §10. Nie zmienia ona werdyktu.

## 8. Korekta uwagi audytu 3 (sec³ zamiast sec dla Shapiro)

Uwaga 3 audytu Lean (Fala 18) proponowała dla opóźnienia czynnik kratowy `1/cos(k/2)`. Protokół (§4) przedrejestrował korektę:
- `1/cos(k/2)` dotyczy reżimu stałego k (ośrodek jednorodny);
- dla pakietu wchodzącego z próżni (stała ω, Shapiro) właściwe jest `λ_S` (na osi `sec³(k/2)/g′`) plus poprawka startowa `μ_S`.

Dowody:
- **Bramka:** L7a (ośrodek jednorodny, stałe k) zgadza się z `λ_hom = λ_S − μ_S` do 3,7·10⁻⁵. L7b (płyta wchodzona z próżni, stała ω) zgadza się z `λ_S` do 4,6·10⁻⁴.
- **Produkcja:** wpływ wyboru czynnika na ρ_τ:

| przebieg | τ/(sec(k₀/2)·τ_Lean) | τ/(sec³(k₀/2)·τ_Lean) | τ/(λ_S·τ_Lean) (bez μ_S) | ρ_τ = τ/τ_pred (λ_S, μ_S; protokół) |
|---|---|---|---|---|
| b1 γ=1 | 1,1041 | 0,9424 | 0,9533 | 1,0115 |
| b1 γ=0 | 1,0997 | 0,9387 | 0,9495 | 1,0075 |
| b2 γ=1 | 1,0947 | 0,9344 | 0,9418 | 1,0087 |
| b2 γ=0 | 1,0919 | 0,9320 | 0,9394 | 1,0061 |

- Z samym czynnikiem `sec(k/2)` z audytu wynik byłby o 9,2–10,4% za wysoki. To FAIL kryterium B (próg 8%) we wszystkich czterech przypadkach.
- Sam osiowy `sec³(k₀/2)`, bez uśredniania po widmie i bez μ_S, daje −5,8…−6,8%.
- Przedrejestrowana para (λ_S, μ_S) daje ≤ 1,2%.

## 9. Wyniki drugorzędne (nie bramkują)

**Ugięcie z centroidu energii (θ_c, poprawka κ_c):**
- ρ_c = 0,9880 / 0,9886 (b1, γ = 1/0), 0,9976 / 0,9981 (b2), 0,9869 (γ = 3), 0,9687 (−GM);
- wszystkie w paśmie ±10%;
- zgodne z pomiarem głównym ⟨k⟩ do ≤ 0,3%. To dwie niezależne obserwable: widmo i tor.

### T8. Krzywa L (diagnostyka, nie-bramkujaca): rho_theta / rho_tau / rho_c dla L' = 0.5b, 1b, 1.5b, 2b

| przebieg | L'=0.5b | L'=1b | L'=1.5b | L'=2b |
|---|---|---|---|---|
| b1_g1 | 0.95968 / 0.99868 / 0.94904 | 0.98168 / 1.0063 / 0.97439 | 0.98927 / 1.0101 / 0.98483 | 0.99064 / 1.0115 / 0.98803 |
| b1_g0 | 0.95889 / 0.99583 / 0.94949 | 0.98138 / 1.0031 / 0.97493 | 0.9894 / 1.0066 / 0.98541 | 0.99106 / 1.0075 / 0.98862 |
| b1_g3 | 0.96124 / 1.0043 / 0.94812 | 0.98224 / 1.0125 / 0.97331 | 0.98897 / 1.0171 / 0.9837 | 0.98975 / 1.0193 / 0.98686 |
| b1_g1_negGM | 0.93259 / 0.97488 / 0.92699 | 0.95727 / 0.9821 / 0.95344 | 0.96733 / 0.98525 / 0.96483 | 0.97053 / 0.98569 / 0.96871 |
| b2_g1 | 1 / 1.0082 / 0.9949 | 1.0005 / 1.0087 / 0.99718 | 0.99972 / 1.0088 / 0.99771 | 0.99878 / 1.0087 / 0.99764 |
| b2_g0 | 0.99973 / 1.0064 / 0.9955 | 1.0005 / 1.0067 / 0.99769 | 0.99992 / 1.0066 / 0.99818 | 0.99916 / 1.0061 / 0.99811 |

**Krzywa L′.** Przy b1 ρ_θ rośnie z L′, a przy b2 jest płaska. Przy małym L′ okno pomiaru jest porównywalne z długością pakietu (σ_x = 12, L′ = 0,5b = 16 dla b1). To zgodne z rozmyciem wzdłużnym (§5). ρ_τ jest stabilne w L′ (zmiana ≤ 1,5% między L′ = 0,5b a 2b).

**Wartości surowe (bez poprawek kratowych):** ugięcie `−Δ⟨k_y⟩/k₀` = 1,080–1,087 θ_Lean; Shapiro `τ/τ_Lean` = 1,18–1,20. Poprawki kratowe są konieczne przy λ = 8 komórek i działają zgodnie z przedrejestracją.

## 10. Diagnostyka post-hoc (POZA protokołem 66; nie zmienia werdyktu)

**Cel.** Sprawdzić, czy asymetria ±GM z F2 jest efektem drugiego rzędu w GM. Wzory Lean są liniowe w Φ, więc reszta drugiego rzędu jest dopuszczalna i powinna maleć ∝ GM.

**Metoda:**
- Rozkład na część nieparzystą (rząd liniowy + trzeci) i parzystą (drugi rząd) w GM: `X_odd = (X(+GM) − X(−GM))/2`, `X_even = (X(+GM) + X(−GM))/2`.
- Dla GM = 0,1 wystarczają istniejące przebiegi `b1_g1` i `b1_g1_negGM`.
- Dodatkowo puściłem dwa przebiegi b1, γ = 1, GM = ±0,05: ten sam zamrożony kod, katalog `run_diag/`, skrypt `diag_4b.sh`. SHA plików zamrożonych sprawdziłem przed i po.

| GM | ρ_θ(+GM) / ρ_θ(−GM) | ρ_τ(+GM) / ρ_τ(−GM) | θ(−)/θ(+) | τ(−)/τ(+) | θ_odd/θ_Lean | θ_even/θ_Lean | τ̂_odd/τ_Lean | τ̂_even/τ_Lean |
|---|---|---|---|---|---|---|---|---|
| 0,1 | 0.99064 / 0.97053 | 1.01146 / 0.98569 | -0.97970 | -0.97466 | 0.98058 | +1.006% | 0.99865 | +1.215% |
| 0,05 | 0.98550 / 0.97544 | 1.00487 / 0.99199 | -0.98980 | -0.98725 | 0.98047 | +0.503% | 0.99852 | +0.607% |

Skalowanie części parzystej (oczekiwane 2 dla efektu drugiego rzędu): ugięcie ⟨k⟩ 2.000, centroid 2.001, Shapiro 2.000. Zmiana części nieparzystej między GM = 0,1 a 0,05: ugięcie +1.13e-04, Shapiro +1.35e-04.
Bramki P1–P7 przebiegów diagnostycznych: PASS.

**Wnioski z diagnostyki:**

1. **Asymetria ±GM to czysty efekt drugiego rzędu w GM.** Część parzysta maleje dokładnie o połowę przy GM/2: stosunki 2,000 (ugięcie ⟨k⟩), 2,001 (centroid), 2,000 (Shapiro). Wzory Lean są liniowe w Φ, więc tej części z nimi nie porównuję.
2. **Rząd liniowy (część nieparzysta) jest stabilny w GM** do ≤ 1,4·10⁻⁴. Przy b1 (b = 32) wynosi:
   - ugięcie: θ_odd/θ_Lean = 0,9805 (−1,9%, systematyka skończonego pakietu; w budżecie 6%);
   - Shapiro: τ̂_odd/τ_Lean = 0,9986 (−0,14%).
3. **Część parzysta nie pochodzi z rozwinięcia ośrodka.** Dla γ = 1 współczynnik `opticalIndex` daje ln n nieparzyste w Φ (`(1−γ²)Φ² = 0`). Musi więc pochodzić z dynamiki pakietu. Najprostsze wyjaśnienie, zgodne ze znakiem: przyciąganie (+GM) zbliża tor do źródła, a odpychanie (−GM) go oddala. Ramię dźwigni jest długie, bo start leży w x = −(L+16). To **hipoteza**; nie weryfikowałem jej ilościowo.
4. **Skutek dla werdyktu: żaden.** F2 i wszystkie kryteria liczone są na zamrożonych przebiegach GM = ±0,1. Diagnostyka wyjaśnia tylko, dlaczego asymetria przekroczyła szacunek z budżetu (0,5%): szacunek pominął zakrzywienie toru na długim ramieniu.
5. **Integralność diagnostyki.** Przebiegi `b1_g1_GM005` i `b1_g1_negGM005` przechodzą P1–P7. SHA plików zamrożonych: OK przed i po (`run_diag/logs/freeze_check_*.txt`).

## 11. Odstępstwa i ujawnienia

1. **Brak zmian po zamrożeniu.** Kod, progi, skrypt i protokół są bez zmian (SHA na starcie i na końcu OK).
2. **Szacunek nieliniowości w budżecie (§5 protokołu) był za niski.** Zmierzona asymetria ±GM to 2,0–2,5%, a szacunek wynosił 0,5%. Progi F2 (4% / 6%) wytrzymały. Werdykt jest bez zmian, a diagnoza w §10.
3. **Diagnostyka §10 jest post-hoc** (uruchomiona po poznaniu werdyktu) i nie bramkuje.
4. **Skrypty pomocnicze post-hoc** (poza zamrożeniem):
   - `make_tables_4b.py`, `assemble_67.py`: tylko formatują tabele, zwarty JSON i raport z wyników `analyse_4b.py`;
   - `diag_4b.sh`, `diag_4b_analyse.py`: diagnostyka §10, korzysta z zamrożonej funkcji `measure()`.
   Ich SHA-256 są w `67_RUN_4B_SHA256.txt`, a skrypty diagnostyczne także na Drive.
5. **Pliki 66 poza manifestem** wysłałem na Drive kilka minut po starcie bramki L (manifest wysłałem 5 s przed startem). Ich treść jest przypięta sumami SHA-256 z manifestu i potwierdzona `cmp`.
6. **Literówka „konwejera”** w zamrożonym protokole (§9) zostaje bez zmian (powinno być „potoku”).
7. **Shapiro** mierzę jako opóźnienie grupowe centroidu energii (analog echa radarowego) z przedrejestrowanymi czynnikami kratowymi λ_S, μ_S. Zgodnie z protokołem nie jest to fazowe `∫(n−1)ds`.

## 12. Uczciwe granice (pkt 4 zlecenia)

1. **γ i Φ (G·M) są zewnętrzne.** Nic tu nie jest wyprowadzone z ziarna u ∈ ℂ²: ani γ = 1, ani G, ani M. γ = 1 wstawiam ręcznie, tak jak γ = 0, γ = 3 i znak −GM. Test pokazuje, że krata optyczna Lean odtwarza całki słabego pola Lean dla *dowolnie zadanego* γ (z czynnikiem (1+γ)). Nie pokazuje, że przyroda ma γ = 1.
2. **Tylko słabe pole i rząd liniowy.** |Φ| ≤ 0,05 w rdzeniu, ≈ 0,003 na wiązce. Brak silnego pola, sfery fotonowej, efektów zależnych od czasu i przeciągania układu. Reszta drugiego rzędu (≈ 1% przy GM/b ≈ 0,003) jest widoczna i opisana w §10.
3. **Ośrodek Plebańskiego `ε = μ = opticalIndex(γ,Φ)`** to statyczna, izotropowa metryka typu PPN. Lean łączy ją z całkami tylko w przybliżeniu promieniowym (`opticalIndex_hasDerivAt_zero` + całki po prostej). Ta numeryka sprawdza ten łańcuch falowo, na kracie.
4. **λ = 8 komórek wymaga poprawek kratowych.** Są przedrejestrowane, wyprowadzone z dyspersji (L6) i sprawdzone niezależnie (L7, L8). Surowe wartości odbiegają o 8% (ugięcie) i 19% (Shapiro).
5. **Skończone pudło i skończone L = 2b.** Porównanie dotyczy wzorów Lean dla skończonego L. Klasyczne 4GM/b to granica L ≫ b: przy L = 2b θ_Lean = 0,894·4GM/b.
6. **Status kryterium 27.** To numeryczne potwierdzenie spójności łańcucha L5 w Lean. Nie jest to niezależne wyprowadzenie OTW ani pomiar γ. W rachunku „86 punktów” OpenWave proponuję ten status zapisywać jawnie, a nie jako „wyprowadzone z ziarna”.

## 13. Pliki i odtworzenie

Na Drive `[folder prywatny]` (każdy sprawdzony `cmp`):

| plik | zawartość |
|---|---|
| `66_PROTOKOL_4B_OPTICAL_EM.md` | protokół zamrożony |
| `66_optics4b.py`, `66_analyse_4b.py`, `66_thresholds_4b.json`, `66_run_4b.sh` | kod, analiza, progi, skrypt (zamrożone) |
| `66_FREEZE_4B.sha256`, `66_THRESHOLDS_PRECOMMIT_4B.txt` | manifest zamrożenia, precommit progów |
| `67_RAPORT_4B_OPTICAL_EM.md` | ten raport |
| `67_results_4b.json` | zwarte wyniki (werdykty, kryteria, bramki, pomiary, krzywe L, metadane przebiegów; 6 cyfr znaczących) |
| `67_diag_4b.json`, `67_diag_4b.sh`, `67_diag_4b_analyse.py` | diagnostyka post-hoc §10: wyniki, skrypt uruchomieniowy, analiza |
| `67_RUN_4B_SHA256.txt` | SHA-256 wszystkich surowych plików przebiegu (JSON, logi), plików zamrożonych i plików 67 (oprócz samego manifestu) |

Odtworzenie (z katalogu `optics4b/code`):
```
bash run_4b.sh                      # bramka L + 10 przebiegów + analiza (~1 h 50 min na 4 rdzeniach)
python3 analyse_4b.py ../run thresholds_4b.json
```
Surowe pliki `run_*.json` (z pełnymi szeregami czasowymi) i `gate_4b.json` są lokalnie w `optics4b/run/`. Ich SHA-256 są w `67_RUN_4B_SHA256.txt`.
