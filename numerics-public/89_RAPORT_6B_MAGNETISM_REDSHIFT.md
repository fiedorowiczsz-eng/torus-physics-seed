# 89 — Raport Etapu 6B: magnetyzm (g = 2 na operatorze Lean L4, Zeeman T = 1/2 vs T = 1) i przesunięcie ku czerwieni modu JR na tle EYMH

- Etap 6B. Dwie uwagi z audytu Lean są włączone do protokołu i do tego raportu:
  - (1) czysta kontrola metryki wł./wył. na tym samym tle oraz Hellmann–Feynman z czynnikiem ψ⁻²;
  - (2) jawny ładunek q_ext.
- Protokół: `88_PROTOKOL_6B_MAGNETISM_REDSHIFT.md` (sha256 `4b6c4b7d…f5f9`). Zamrożony 2026-12-20T10:09:25Z razem z kodem, progami i skryptem; manifest `88_FREEZE_6B.sha256` (sha256 `d1b0e3fd…92d9`) obejmuje 12 plików.
- Przebieg produkcyjny:
  - start 2026-12-20T10:19:04Z, koniec 11:23:54Z (1 h 05 min);
  - kolejność: bramka, 9 zadań (4 procesy równolegle), analiza;
  - wszystkie 11 kroków zakończyło się rc = 0, a kontrola SHA dała 12/12 OK na starcie i na końcu.
- Sprzęt i oprogramowanie:
  - lokalny Mac, Intel Core i7-7920HQ (4 rdzenie / 8 wątków), 16 GB RAM;
  - Python 3.9.6, NumPy 1.26.4, SciPy 1.13.1 (bez PyTorch);
  - zdalne maszyny były nieosiągalne, więc liczyłem lokalnie;
  - równolegle działały procesy innych wątków (m.in. `leanchecker`), co wpłynęło tylko na czas.
- Werdykty liczy wyłącznie zamrożony `analyse_6b.py`. Tabele składa skrypt post-hoc `make_tables_6b.py`, który tylko formatuje liczby.

## 0. Werdykt

| pozycja | werdykt |
|---|---|
| Bramka L (G-I1–4 na operatorze Lean L4; G-II1–4, G-III1 na operatorze monopola) | **PASS (34/34)** |
| Część I — g = 2 na dosłownym operatorze `L4_DiracWilsonMaxwell` (Q-I, P-I1–10) | **PASS (33/33)** |
| Część II — techniczny: Zeeman T = 1/2 vs T = 1 (Q-II, P-II1–5) | **PASS (69/69)** |
| Część II — fizyczny: czy μ_eff dubletu T = 1 jest własnością monopola (D-II1, h = 0,5) | **nierozstrzygnięte** (μ_∞/μ(16) = 0,31; progi 0,25 i 0,75). Post-hoc L = 20: μ_eff = 0,047; ta sama reguła dałaby H_chir (§4.4) |
| Część III — przesunięcie ku czerwieni modu JR na tle EYMH (Q-III, P-III1–6) | **PASS (42/42)** |
| **Werdykt 6B** | **PASS** |

**W skrócie:**

- **g = 2 (kryterium 05), Część I.** Liczone na dosłownym operatorze Lean `diracWilsonH` w jednorodnym polu B.
  - g_eff(h → 0) = 2,0000000 (z dokładnością 2·10⁻⁷) w trzech seriach.
  - Przesunięcie sieciowe 2 − g = 2 r m h potwierdzone z dokładnością 2,5·10⁻⁶: nachylenie −1,0000006 przy r = 0,5 i −0,5000008 przy r = 0,25.
  - Pierwszy poziom wzbudzony: E₁, E₂ → √(m² + 2B) z dokładnością 6·10⁻⁸.
  - Najniższy poziom (LLL) ma ⟨Σ_z⟩ → 1 (1 − 10⁻¹⁰ przy h ≤ 0,25) i degenerację N_φ.
  - Falsyfikatory: przy B → −B mamy to samo E_LLL (różnica 0) i ⟨Σ_z⟩ → −1; przy B = 0 są dwa stany przy E = m z Σ_z = ±1.
  - Precesja Larmora z ewolucji czasowej: ω zgadza się z widmem do 1,1·10⁻⁶.
- **Zeeman w rdzeniu monopola, Część II.**
  - Singlet T = 1/2 (jrDiracH, J = 0, faza C4 = 0) nie ma liniowego efektu Zeemana: dE/dB ≤ 1,6·10⁻¹⁴, przesunięcie jest kwadratowe (stosunek 3,999–4,004) i wynosi ≤ 2,8% połowy rozszczepienia T = 1.
  - Dublet T = 1 (J = 1/2) rozszczepia się liniowo (odchyłka ≤ 0,44%) na dwa stany m_J = ±1/2. Fazy C4 wynoszą ∓π/4 z dokładnością 10⁻⁶.
  - μ_eff/q_ext zbiega z h w pudle L = 6: μ₀ = 0,2397 (błąd ekstrapolacji 9·10⁻⁴), czyli g_J = 4 m_F μ₀/q_ext = 1,44.
  - **Jednak μ_eff zależy od pudła.** Przy h = 0,5 maleje z 0,161 (L = 6) do 0,089 (L = 16), a spadek coraz bardziej przyspiesza. Pre-rejestrowana reguła daje werdykt fizyczny „nierozstrzygnięte”.
  - Dodatkowy punkt post-hoc L = 20 daje μ_eff = 0,047. Z nim ta sama reguła wskazałaby H_chir: moment znika z rozmiarem pudła.
- **Przesunięcie ku czerwieni, Część III.** Mod JR na tle grawitującego monopola EYMH z Etapu 5B.
  - Przy (λ = 0,5, α_G = 0,15): R_clean = E₀^wł/E₀^wył = 0,8996 ± 0,0047. To jest **przesunięcie ku czerwieni o 10,04%** (zlecenie przewidywało 8–12%).
  - R_clean jest równe średniej lapse po modzie, ⟨α⟩_mode = 0,8996 (różnica 8·10⁻⁵).
  - Stosunek ze zlecenia E₀(α_G)/E₀(0) wynosi 0,8998, a Hellmann–Feynman 1. rzędu z czynnikiem ψ⁻² daje 0,9024.
  - Dla tła (0,5, 0,05) przesunięcie wynosi 3,35%, dla (0, 0,15) 6,04%.
  - Ochrona topologiczna: przy m_bare = 0 E₀ → 0 (|E₀(0)| ≤ 0,0034) i ⟨S·T⟩ → −3/4 we wszystkich 8 operatorach, z metryką i bez.

**Co to znaczy, a czego nie znaczy.**
- **Część I.** Operator Lean L4 (ten sam obiekt, którego własności są dowiedzione w Lean) daje Diracowskie g = 2 z w pełni kontrolowaną poprawką sieciową 2rmh. To własność równania Diraca na kracie. Nie jest to czynnik g wyprowadzony z ziarna ani solitonu (granica a).
- **Część II.** Kontrola zerowa T = 1/2 zachowuje się dokładnie jak J = 0. Dublet T = 1 ma liniowy efekt Zeemana i przeciwne m_J, tak jak chciało zlecenie.
  - Twierdzenie chiralne (§4.1) mówi jednak, że ścisłe mody zerowe o dokładnej chiralności nie mają liniowego Zeemana. Moment na kracie bierze się więc z łamania chiralności (człon Wilsona, brzeg pudła).
  - Dane z pudła pokazują, że μ_eff nie jest jeszcze ustaloną własnością samego monopola.
  - Pre-rejestrowana reguła nie rozstrzyga, czy μ_eff → 0 (H_chir), czy dąży do stałej (H_ord). Punkt post-hoc L = 20 (§4.4) mocno wskazuje na H_chir. Wtedy liniowy Zeeman dubletu T = 1 jest efektem brzegu pudła, a nie własnością monopola.
- **Część III.** Przesunięcie ku czerwieni modu JR to dokładnie średnia lapse po modzie, zgodnie z przewidywaniem chiralnym E₀ = −m_bare⟨α⟩_mode.
  - To klasyczny efekt grawitacyjny (energia mierzona w czasie obserwatora w nieskończoności), osadzony w tym samym monopolu EYMH, który w 5B dał ładunek i optykę.
  - Fermion jest testowy, bez sprzężenia zwrotnego na metrykę (granica c).

## 1. Integralność i kolejność zdarzeń

| czas (UTC) | zdarzenie |
|---|---|
| 10:09:25 | zamrożenie: `88_FREEZE_6B.sha256` (12 plików: protokół, 8 plików kodu i konfiguracji 6B, 3 kopie bez zmian: `bvp5b.py`, `jr3d.py`, `gg.py`) |
| 10:09:55 | `88_FREEZE_6B.sha256` na Drive, `cmp` IDENTYCZNY |
| 10:11:24 | `88_PROTOKOL_6B_MAGNETISM_REDSHIFT.md` na Drive, `cmp` IDENTYCZNY |
| 10:13:58 – 10:18:25 | 8 plików kodu na Drive jako 88_* (`core6b.py`, `part1_6b.py`, `part2_6b.py`, `part3_6b.py`, `gate_6b.py`, `thresholds_6b.json`, `run_6b.sh`, `analyse_6b.py`), każdy `cmp` IDENTYCZNY. Kopie z Drive `45_jr3d.py`, `43_code_gg_v2.py` i `80_bvp5b.py` pobrałem i porównałem `cmp` z lokalnymi: IDENTYCZNE (bez ponownego wysyłania) |
| 10:19:04 | start `run_6b.sh`; kontrola SHA na starcie: 12/12 OK |
| 10:19:40 | bramka `gate_6b.py` zakończona, rc = 0 |
| 10:47:07 – 11:17:10 | Część III: h25b, h25a, h33, h20, h40 (rc = 0) |
| 11:12:20, 11:16:31, 11:23:54 | Część II: B, CD, A (rc = 0) |
| 11:20:34 | Część I (rc = 0) |
| 11:23:54 | `analyse_6b.py` rc = 0, **WERDYKT 6B: PASS**; kontrola SHA na końcu 12/12 OK |
| po 11:24 | narzędzia post-hoc (`make_tables_6b.py`, `assemble_89.py`, `make_manifest_6b.sh`) oraz diagnostyka post-hoc L = 20 (`posthoc/posthoc_box_6b.py`, §4.4); żadne z nich nie zmienia werdyktów |

W odróżnieniu od Etapu 5B, gdzie kod trafił na Drive po starcie produkcji, tutaj cały zamrożony kod był na Drive i przeszedł `cmp` **przed** startem.

## 2. Bramka L

Bramka Części I (4 geometrie, w tym 3D n = (12, 12, 4) i ładunek q = 1,7) jest częścią `part1_6b.py`. Bramka Części II i III to `gate_6b.py`.

### Tabela G. Bramka L (produkcja)

| geometria (operator Lean L4) | hermitowskość | strumień (wszystkie plakietki) | kowariancja U(1) | macierz vs transkrypcja |
|---|---|---|---|---|
| Część I, n = 16×16×1, N_φ = 1, q = 1 | 0 | 8.9e-16 | 5.8e-16 | 2.7e-15 |
| Część I, n = 24×24×1, N_φ = 2, q = 1 | 0 | 1.8e-15 | 1.3e-15 | 1.8e-15 |
| Część I, n = 12×12×4, N_φ = 1, q = 1 | 0 | 4.4e-16 | 7.4e-16 | 3.6e-15 |
| Część I, n = 10×10×3, N_φ = -2, q = 1,7 | 0 | 1.8e-15 | 2.6e-15 | 2.0e-15 |

| id | test (Części II i III) | max odchyłka | spełnione |
|---|---|---|---|
| G-II1 | mono_H == jr3d.build_H (6 przypadków: BPS N = 8, 10, losowe N = 6; otw./okres.; ścieżka z metryką α = ψ = 1) | 9.9e-16 | 6/6 |
| G-II2 | hermitowskość (T = 1/2, T = 1, z metryką i B_z) | 0 | 6/6 |
| G-II2 | kowariancja SU(2) (G, Ad G) | 3.1e-15 |  |
| G-II2 | [H, C4z] | 2.0e-16 |  |
| G-II2 | kowariancja zewnętrznego U(1), q_ext = 1,3 | 2.9e-15 |  |
| G-II3 | Ad U = exp(−i h a·T); R(Φ·T)Rᵀ = (RΦ)·T; ortogonalność | 8.9e-16 | 1/1 |
| G-II4 | strumień B_z: xy = B h², xz = yz = 0 | 0 | 1/1 |
| G-III1 | jednorodny lapse α₀ = 0,5 (T1/2): macierz / widmo (dim 1728) | 0 / 0 |  |
| G-III1 | jednorodny lapse α₀ = 0,876 (T1/2): macierz / widmo (dim 1728) | 0 / 2.3e-14 |  |
| G-III1 | jednorodny lapse α₀ = 0,5 (T1): macierz / widmo (dim 2592) | 0 / 0 |  |
| G-III1 | jednorodny lapse α₀ = 0,876 (T1): macierz / widmo (dim 2592) | 0 / 2.7e-14 | 4/4 |


- Operator monopola `core6b.mono_H` jest równy oryginałowi z Etapu 2B (`jr3d.build_H` = `jrDiracH`) z dokładnością 9,9·10⁻¹⁶, także na ścieżce z jawnie podaną metryką α = ψ = 1.
- **Jednorodny lapse.** Macierz skaluje się dokładnie: H(α₀) − α₀H(1) = 0.
  - Dla α₀ = 0,5 widmo skaluje się bitowo.
  - Dla α₀ = 0,876 różnica widm wynosi 2,3·10⁻¹⁴ (T = 1/2) i 2,7·10⁻¹⁴ (T = 1). To błąd zaokrągleń gęstej diagonalizacji LAPACK, a nie operatora. Jest poniżej progu 100 ε‖H‖ ≈ 7,9·10⁻¹⁴, który zapowiedziałem w protokole (§5) przed produkcją jako odstępstwo od litery zlecenia (< 1e-14). Zob. §7.

## 3. Część I — g = 2 na dosłownym operatorze `L4_DiracWilsonMaxwell`

**Ustawienia.**
- Operator: H = (1/h) diracWilsonH(m h, r, q = 1, A) na torusie n = (L, L, 1). Kierunek z znika tożsamościowo, więc jest to ścisły wycinek operatora Lean 3D; test P-I8 przy n = (L, L, 4) daje zgodność do 6,7·10⁻¹⁶.
- Parametry: m = 1, L_phys = 16, strumień jednorodny B L_phys² = 2π N_φ, cechowanie Landaua z warunkiem przejścia.
- Wartości własne: shift-invert wokół 0,999 m, residua ≤ 3,5·10⁻¹⁴.

### Tabela I-a. Seria N_φ = 1, r = 0,5 (m = 1, L_phys = 16, B = 0,0245437)

| L | h | E_LLL | g_eff | (2 − g)/h | E₁ | E₂ | ⟨Σ_z⟩ LLL | ⟨Σ_z⟩ E₁ | ⟨Σ_z⟩ E₂ |
|---|---|---|---|---|---|---|---|---|---|
| 16 | 1 | 1,006117234 | 0,9999966 | 1,00000 | 1,02979151 | 1,04198868 | 0,9999999606 | -0,977146 | 0,977146 |
| 24 | 0,66667 | 1,004085057 | 1,3328793 | 1,00068 | 1,02801348 | 1,03617249 | 0,9999999957 | -0,976816 | 0,976816 |
| 32 | 0,5 | 1,003065613 | 1,4996169 | 1,00077 | 1,02709801 | 1,03322455 | 0,9999999991 | -0,976671 | 0,976671 |
| 48 | 0,33333 | 1,002044611 | 1,6664395 | 1,00068 | 1,02616533 | 1,03025316 | 0,9999999999 | -0,976541 | 0,976541 |
| 64 | 0,25 | 1,001533687 | 1,7498562 | 1,00058 | 1,02569263 | 1,02875942 | 1,0000000000 | -0,976481 | 0,976481 |
| 96 | 0,16667 | 1,001022567 | 1,8332623 | 1,00043 | 1,02521576 | 1,02726072 | 1,0000000000 | -0,976425 | 0,976425 |
| 128 | 0,125 | 1,000766954 | 1,8749581 | 1,00034 | 1,02497577 | 1,02650961 | 1,0000000000 | -0,976399 | 0,976399 |

### Tabela I-b. Seria N_φ = 1, r = 0,25 (m = 1, L_phys = 16, B = 0,0245437)

| L | h | E_LLL | g_eff | (2 − g)/h | E₁ | E₂ | ⟨Σ_z⟩ LLL | ⟨Σ_z⟩ E₁ | ⟨Σ_z⟩ E₂ |
|---|---|---|---|---|---|---|---|---|---|
| 16 | 1 | 1,003058629 | 1,5007586 | 0,49924 | 1,02687331 | 1,03297194 | 0,9999999855 | -0,976877 | 0,976877 |
| 24 | 0,66667 | 1,002042530 | 1,6667794 | 0,49983 | 1,02606597 | 1,03014548 | 0,9999999986 | -0,976633 | 0,976633 |
| 32 | 0,5 | 1,001532807 | 1,7499999 | 0,50000 | 1,02563691 | 1,02870018 | 0,9999999997 | -0,976533 | 0,976533 |
| 48 | 0,33333 | 1,001022306 | 1,8333049 | 0,50009 | 1,02519108 | 1,02723499 | 1,0000000000 | -0,976449 | 0,976449 |
| 64 | 0,25 | 1,000766843 | 1,8749760 | 0,50010 | 1,02496191 | 1,02649530 | 1,0000000000 | -0,976412 | 0,976412 |
| 96 | 0,16667 | 1,000511283 | 1,9166525 | 0,50009 | 1,02472861 | 1,02575109 | 1,0000000000 | -0,976379 | 0,976379 |
| 128 | 0,125 | 1,000383477 | 1,9374910 | 0,50007 | 1,02461041 | 1,02537733 | 1,0000000000 | -0,976364 | 0,976364 |

### Tabela I-c. Seria N_φ = 2, r = 0,5 (m = 1, L_phys = 16, B = 0,0490874)

| L | h | E_LLL | g_eff | (2 − g)/h | E₁ | E₂ | ⟨Σ_z⟩ LLL | ⟨Σ_z⟩ E₁ | ⟨Σ_z⟩ E₂ |
|---|---|---|---|---|---|---|---|---|---|
| 16 | 1 | 1,012197639 | 0,9999850 | 1,00001 | 1,05793169 | 1,08217920 | 0,9999996777 | -0,957260 | 0,957259 |
| 24 | 0,66667 | 1,008159078 | 1,3324262 | 1,00136 | 1,05486131 | 1,07113525 | 0,9999999650 | -0,956066 | 0,956065 |
| 32 | 0,5 | 1,006126550 | 1,4992345 | 1,00153 | 1,05322741 | 1,06546179 | 0,9999999930 | -0,955538 | 0,955538 |
| 48 | 0,33333 | 1,004087832 | 1,6662126 | 1,00136 | 1,05152844 | 1,05969854 | 0,9999999993 | -0,955059 | 0,955059 |
| 64 | 0,25 | 1,003066786 | 1,7497126 | 1,00115 | 1,05065477 | 1,05678600 | 0,9999999999 | -0,954838 | 0,954838 |
| 96 | 0,16667 | 1,002044959 | 1,8331913 | 1,00085 | 1,04976512 | 1,05385435 | 1,0000000000 | -0,954630 | 0,954630 |
| 128 | 0,125 | 1,001533834 | 1,8749161 | 1,00067 | 1,04931434 | 1,05238171 | 1,0000000000 | -0,954531 | 0,954531 |


- **Przesunięcie Wilsona.** Kolumna (2 − g)/h wynosi 1,000 przy r = 0,5 i 0,500 przy r = 0,25. Zgodnie z teorią E_LLL² = m² + r m h B + O(h²), czyli g_eff = 2 − 2 r m h + O(h²).
  - Przy h = 1 i r = 0,5: g_eff ≈ 1,000.
  - Przy h = 0,125: g_eff = 1,875 (r = 0,5) i 1,937 (r = 0,25).
  - Granica h → 0 daje 2 z dokładnością 2·10⁻⁷ (Tabela I-d).

### Tabela I-d. Granice h → 0 (wielomian 3. stopnia po h ≤ 0,5)

| seria | g₀ | nachylenie dg/dh | −2 r m | E₁(0) | E₂(0) | √(m² + 2B) | (E₂² − E₁²)/B (0) | ω_L(0) | √(m² + 2B) − m |
|---|---|---|---|---|---|---|---|---|---|
| nphi1_r0.5 | 2,0000000 | -1,00000 | -1,000 | 1,02424966 | 1,02424966 | 1,02424967 | 2.6e-07 | 0,0242497 | 0,0242497 |
| nphi1_r0.25 | 2,0000001 | -0,50000 | -0,500 | 1,02424966 | 1,02424966 | 1,02424967 | -3.4e-08 | 0,0242497 | 0,0242497 |
| nphi2_r0.5 | 2,0000002 | -1,00000 | -1,000 | 1,04793831 | 1,04793828 | 1,04793834 | 8.1e-07 | 0,0479383 | 0,0479383 |


- **Degeneracja pierwszego poziomu wzbudzonego.** W kontinuum poziom E₁ = √(m² + 2B) zawiera stany (n = 0, s = −1) i (n = 1, s = +1), czyli jest to dokładne znoszenie typowe dla g = 2.
  - Na kracie pary (σ·π)² są izospektralne, bo σ·π jest pozadiagonalne w bazie σ_z. Rozszczepienie E₂² − E₁² pochodzi więc wyłącznie od członu Wilsona.
  - (E₂² − E₁²)/B → 0 (od −3·10⁻⁸ do 8·10⁻⁷), a E₁(0) i E₂(0) równają się √(m² + 2B) z dokładnością 6·10⁻⁸.
- **Spin w multiplecie E₁.** Wyprowadzenie wartości ⟨Σ_z⟩ = ∓ m/√(m² + 2B), zapowiedziane w protokole:
  - W bazie Weyla H = [[σ·π, m], [m, −σ·π]]. Dla spinora φ z σ·π φ = λφ stan Ψ = (aφ, bφ) ma energię E = √(m² + λ²), gdy a/b = m/(E − λ).
  - Na poziomie E₁ mamy λ = ±s, s = √(2B), oraz φ± = (|0,↓⟩ ± |1,↑⟩)/√2, przy czym ⟨φ±|σ_z|φ±⟩ = 0 i ⟨φ₊|σ_z|φ₋⟩ = −1.
  - Normując (a, b) ∝ (m, E ∓ s), dostaje się a₊a₋ + b₊b₋ = 2m²/(2E·m) = m/E. Stąd Σ_z obcięte do multipletu ma postać [[0, −m/E], [−m/E, 0]] i wartości własne ∓m/E.
  - Człon Wilsona rozszczepia multiplet właśnie w tej bazie. Zmierzone ∓0,976399 wobec ∓0,976324 przy h = 0,125 (r = 0,5) daje odchyłkę 7·10⁻⁵, która jest rzędu O(h).

### Tabela I-e. Falsyfikatory, test 3D, precesja Larmora

| L | E_LLL (B > 0) | E_LLL (B → −B) | ⟨Σ_z⟩ (+B / −B) | B = 0: stany przy E = m |
|---|---|---|---|---|
| 32 | 1,0030656134 | 1,0030656134 | 0,999999999 / -0,999999999 | 2, E − m ≤ 0, Σ_z = -1,000000000/1,000000000 |
| 64 | 1,0015336868 | 1,0015336868 | 1,000000000 / -1,000000000 | 2, E − m ≤ 0, Σ_z = -1,000000000/1,000000000 |

| L | wymiar 3D (n = (L, L, 4)) | max \|E_3D − E_2D\| (5 poziomów) |
|---|---|---|
| 32 | 16384 | 6.7e-16 |
| 48 | 36864 | 2.2e-16 |

| L | h | ω z ⟨Σ_x(t)⟩ | E(0,−) − E_LLL | względnie | kontinuum √(m²+2B) − m | amplituda | odchyłka normy | próbki |
|---|---|---|---|---|---|---|---|---|
| 32 | 0,5 | 0,024032374 | 0,024032400 | -1.11e-06 | 0,0242497 | 0,988354 | 5.0e-14 | 3139 |
| 64 | 0,25 | 0,024158922 | 0,024158948 | -1.05e-06 | 0,0242497 | 0,988258 | 8.0e-15 | 3122 |
| 128 | 0,125 | 0,024208794 | 0,024208820 | -1.09e-06 | 0,0242497 | 0,988218 | 1.1e-15 | 3116 |


- **Falsyfikatory.**
  - B → −B: E_LLL jest bitowo to samo (różnica 0,0), a ⟨Σ_z⟩ zmienia znak (±0,999999999).
  - B = 0: są dokładnie dwa stany przy E = m (odchyłka 0) z Σ_z = ±1 (do 2·10⁻¹⁵). Zeeman znika bez pola i odwraca się z polem.
- **Precesja Larmora.**
  - Stan Ψ(0) = e^{−iπΣ_y/4}Ψ_LLL (spin wzdłuż +x) ewoluuje dokładnie (`expm_multiply`), a ⟨Σ_x(t)⟩ oscyluje z amplitudą 0,988.
  - Częstość dopasowana do przebiegu czasowego (bez użycia widma) zgadza się z E(0,−) − E_LLL do 1,1·10⁻⁶, a norma jest zachowana do 5·10⁻¹⁴.
  - ω(h) dąży do √(m² + 2B) − m = 0,0242497 (P-I9).

## 4. Część II — Zeeman w rdzeniu monopola: T = 1/2 (kontrola zerowa) vs T = 1 (dublet)

**Ustawienia.**
- Tło: analityczny monopol BPS, pudło otwarte, g_Y = 1,5, m_bare = 0.
- Zewnętrzne U(1) B_z w cechowaniu symetrycznym jako osobny czynnik obok SU(2), z ładunkiem q_ext = 1 (uwaga audytowa 2). Rozszczepienie zależy tylko od iloczynu q_ext B, więc μ_eff podaję w jednostkach q_ext·m_W⁻¹.
- m_J wyznacza faza ścisłej symetrii kraty C4z (spin ⊗ izospin): [H, C4] ≤ 4,4·10⁻¹⁶ w każdym rekordzie.
- Stan JR wybieram warunkiem ⟨S·T⟩ < −0,6. Residua ≤ 6,9·10⁻¹³.

### Tabela II-a. T = 1/2 (jrDiracH, singlet J = 0) — kontrola zerowa

| N | h | L | r | E₀ | ⟨β⟩ | ⟨S·T⟩ | dE/dB (PT) | przesuw E(B) − E(0) | przesuw(2B)/przesuw(B) | przesuw / (½ rozszczep. T=1) | faza C4/(π/4) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 16 | 0,5 | 8 | 0,25 | -0,0503628 | -0,9976 | -0,7488 | 1.7e-15 | 0,01: -5.3e-06 | - | 0.00261 | -0,0/0,0 |
| 24 | 0,25 | 6 | 0,5 | -0,0734963 | -0,9861 | -0,7430 | 1.5e-15 | 0,005: -3.6e-07 / 0,01: -1.4e-06 / 0,02: -5.7e-06 | 4,0036 | 0.0014 | -0,0/0,0/0,0/0,0 |
| 20 | 0,3 | 6 | 0,5 | -0,0817141 | -0,9881 | -0,7440 | 3.2e-15 | 0,005: -6.8e-07 / 0,01: -2.7e-06 / 0,02: -1.1e-05 | 4,0015 | 0.00279 | 0,0/-0,0/0,0/0,0 |
| 16 | 0,375 | 6 | 0,5 | -0,0944314 | -0,9900 | -0,7450 | -7.3e-16 | 0,005: -1.2e-06 / 0,01: -4.6e-06 / 0,02: -1.9e-05 | 4,0005 | 0.00506 | -0,0/-0,0/-0,0/-0,0 |
| 24 | 0,375 | 9 | 0,5 | -0,0736474 | -0,9949 | -0,7475 | -1.6e-14 |  | - | - | 0,0 |
| 32 | 0,375 | 12 | 0,5 | -0,0730789 | -0,9947 | -0,7474 | -4.2e-16 |  | - | - | -0,0 |
| 12 | 0,5 | 6 | 0,5 | -0,1165247 | -0,9909 | -0,7454 | -9.9e-16 | 0,005: -1.9e-06 / 0,01: -7.7e-06 / 0,02: -3.1e-05 | 3,9999 | 0.00954 | 0,0/0,0/-0,0/-0,0 |
| 16 | 0,5 | 8 | 0,5 | -0,0994984 | -0,9913 | -0,7456 | 1.2e-15 | 0,005: -2.7e-06 / 0,01: -1.1e-05 / 0,02: -4.3e-05 | 3,9993 | 0.0134 | 0,0/0,0/-0,0/0,0 |
| 20 | 0,5 | 10 | 0,5 | -0,0978338 | -0,9906 | -0,7453 | 4.1e-16 | 0,005: -2.8e-06 / 0,01: -1.1e-05 / 0,02: -4.5e-05 | 3,999 | 0.0155 | -0,0/-0,0/-0,0/-0,0 |
| 24 | 0,5 | 12 | 0,5 | -0,0976902 | -0,9904 | -0,7452 | 8.3e-16 | 0,005: -2.9e-06 / 0,01: -1.1e-05 / 0,02: -4.6e-05 | 3,999 | 0.0177 | -0,0/-0,0/-0,0/0,0 |
| 32 | 0,5 | 16 | 0,5 | -0,0976778 | -0,9904 | -0,7452 | 3.9e-16 | 0,01: -1.1e-05 | - | 0.0128 | -0,0/0,0 |
| 16 | 0,5 | 8 | 1 | -0,1920439 | -0,9710 | -0,7355 | 1.2e-15 | 0,01: -2.2e-05 | - | 0.0282 | -0,0/0,0 |


- **T = 1/2 (singlet J = 0) jest czystą kontrolą zerową.**
  - Jeden stan z fazą C4 = 0 (m_J = 0 z dokładnością 5·10⁻¹⁶) przy każdym B.
  - Pochodna z rachunku zaburzeń dE/dB ≤ 1,6·10⁻¹⁴.
  - Przesunięcie jest kwadratowe: stosunek przesunięć (2B)/(B) = 3,999–4,004 i nie przekracza 2,8% połowy rozszczepienia T = 1.
  - E₀ singletu przy h = 0,5 i L ≥ 10 wynosi −0,0977, czyli nie zależy od pudła. Rośnie natomiast z r (−0,050, −0,099, −0,192 dla r = 0,25; 0,5; 1,0) i maleje z h. To znany artefakt Wilsona, który znika w kontinuum (Etap 2B).

### Tabela II-b. T = 1 (dolączona) — dublet J = 1/2 (q_ext = 1; μ_eff w jednostkach q_ext·m_W⁻¹)

| N | h | L | r | E_D | ⟨β⟩ | ⟨S·T⟩ | s_PT = dΔE/dB | μ_eff/q_ext | g_J = 4 m_F μ | liniowość (max wzgl.) | waga przy brzegu | waga r < 2 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 16 | 0,5 | 8 | 0,25 | -0,073331 | -0,9210 | -0,8467 | 0,404618 | 0,202309 | 1,2139 | -2.25e-04 | 0,129 | 0,542 |
| 24 | 0,25 | 6 | 0,5 | -0,140867 | -0,8735 | -0,8685 | 0,407080 | 0,203540 | 1,2212 | -5.26e-04 | 0,271 | 0,589 |
| 20 | 0,3 | 6 | 0,5 | -0,144967 | -0,8808 | -0,8729 | 0,391106 | 0,195553 | 1,1733 | -5.36e-04 | 0,349 | 0,578 |
| 16 | 0,375 | 6 | 0,5 | -0,151498 | -0,8910 | -0,8787 | 0,365992 | 0,182996 | 1,0980 | -5.48e-04 | 0,320 | 0,580 |
| 24 | 0,375 | 9 | 0,5 | -0,086876 | -0,9291 | -0,8500 | 0,372553 | 0,186276 | 1,1177 | - | 0,100 | 0,521 |
| 32 | 0,375 | 12 | 0,5 | -0,068161 | -0,9480 | -0,8186 | 0,339318 | 0,169659 | 1,0180 | - | 0,050 | 0,498 |
| 12 | 0,5 | 6 | 0,5 | -0,163250 | -0,9061 | -0,8865 | 0,321670 | 0,160835 | 0,9650 | -5.55e-04 | 0,271 | 0,596 |
| 16 | 0,5 | 8 | 0,5 | -0,113582 | -0,9300 | -0,8645 | 0,319644 | 0,159822 | 0,9589 | -8.15e-04 | 0,119 | 0,550 |
| 20 | 0,5 | 10 | 0,5 | -0,093840 | -0,9442 | -0,8386 | 0,293059 | 0,146529 | 0,8792 | -5.57e-04 | 0,067 | 0,527 |
| 24 | 0,5 | 12 | 0,5 | -0,083439 | -0,9536 | -0,8174 | 0,257627 | 0,128814 | 0,7729 | +1.10e-03 | 0,044 | 0,513 |
| 32 | 0,5 | 16 | 0,5 | -0,072858 | -0,9643 | -0,7879 | 0,177491 | 0,088746 | 0,5325 | +4.42e-03 | 0,024 | 0,494 |
| 16 | 0,5 | 8 | 1 | -0,187375 | -0,9429 | -0,8814 | 0,156495 | 0,078247 | 0,4695 | -6.88e-05 | 0,102 | 0,545 |

| N | h | r | B | E (niższy / wyższy) | faza C4/(π/4) | ⟨S_z + T_z⟩ | residuum max |
|---|---|---|---|---|---|---|---|
| 12 | 0,5 | 0,5 | 0,005 | -0,1640606 / -0,1624523 | -1.000000 / +1.000000 | 0,4675 / -0,4679 | 9.5e-14 |
| 12 | 0,5 | 0,5 | 0,01 | -0,1648837 / -0,1616674 | -1.000000 / +1.000000 | 0,4673 / -0,4681 | 1.2e-13 |
| 12 | 0,5 | 0,5 | 0,02 | -0,1665667 / -0,1601369 | -1.000000 / +1.000000 | 0,4670 / -0,4685 | 6.5e-14 |
| 16 | 0,375 | 0,5 | 0,005 | -0,1524178 / -0,1505879 | -1.000000 / +1.000000 | 0,4731 / -0,4734 | 1.2e-13 |
| 16 | 0,375 | 0,5 | 0,01 | -0,1533485 / -0,1496891 | -1.000000 / +1.000000 | 0,4729 / -0,4735 | 1.2e-13 |
| 16 | 0,375 | 0,5 | 0,02 | -0,1552405 / -0,1479246 | -1.000000 / +1.000000 | 0,4726 / -0,4739 | 1.2e-13 |
| 20 | 0,3 | 0,5 | 0,005 | -0,1459492 / -0,1439937 | -1.000000 / +1.000000 | 0,4765 / -0,4768 | 2.1e-13 |
| 20 | 0,3 | 0,5 | 0,01 | -0,1469407 / -0,1430301 | -1.000000 / +1.000000 | 0,4764 / -0,4770 | 6.9e-13 |
| 20 | 0,3 | 0,5 | 0,02 | -0,1489502 / -0,1411323 | -1.000000 / +1.000000 | 0,4761 / -0,4773 | 2.1e-13 |
| 24 | 0,25 | 0,5 | 0,005 | -0,1418890 / -0,1398536 | -1.000000 / +1.000000 | 0,4789 / -0,4792 | 2.9e-13 |
| 24 | 0,25 | 0,5 | 0,01 | -0,1429190 / -0,1388488 | -1.000000 / +1.000000 | 0,4788 / -0,4794 | 5.6e-13 |
| 24 | 0,25 | 0,5 | 0,02 | -0,1450031 / -0,1368657 | -1.000000 / +1.000000 | 0,4785 / -0,4797 | 3.4e-13 |
| 16 | 0,5 | 0,5 | 0,005 | -0,1143954 / -0,1127972 | -1.000000 / +1.000000 | 0,4324 / -0,4332 | 1.1e-13 |
| 16 | 0,5 | 0,5 | 0,01 | -0,1152371 / -0,1120413 | -1.000000 / +1.000000 | 0,4321 / -0,4336 | 8.6e-14 |
| 16 | 0,5 | 0,5 | 0,02 | -0,1170044 / -0,1106167 | -1.000000 / +1.000000 | 0,4315 / -0,4346 | 1.9e-13 |
| 20 | 0,5 | 0,5 | 0,005 | -0,0945968 / -0,0931316 | -1.000000 / +1.000000 | 0,4087 / -0,4098 | 1.3e-13 |
| 20 | 0,5 | 0,5 | 0,01 | -0,0954009 / -0,0924707 | -1.000000 / +1.000000 | 0,4083 / -0,4105 | 1.2e-13 |
| 20 | 0,5 | 0,5 | 0,02 | -0,0971497 / -0,0912918 | -1.000000 / +1.000000 | 0,4079 / -0,4122 | 1.5e-13 |
| 24 | 0,5 | 0,5 | 0,005 | -0,0841176 / -0,0828294 | -1.000000 / +1.000000 | 0,3923 / -0,3936 | 1.2e-13 |
| 24 | 0,5 | 0,5 | 0,01 | -0,0848667 / -0,0822896 | -1.000000 / +1.000000 | 0,3920 / -0,3946 | 2.0e-13 |
| 24 | 0,5 | 0,5 | 0,02 | -0,0865717 / -0,0814135 | -1.000000 / +1.000000 | 0,3920 / -0,3970 | 1.5e-13 |
| 32 | 0,5 | 0,5 | 0,01 | -0,0739910 / -0,0722082 | -1.000000 / +1.000000 | 0,3713 / -0,3742 | 2.3e-13 |
| 16 | 0,5 | 0,25 | 0,01 | -0,0754130 / -0,0713677 | -1.000000 / +1.000000 | 0,4250 / -0,4268 | 9.4e-14 |
| 16 | 0,5 | 1 | 0,01 | -0,1882202 / -0,1866554 | -1.000000 / +1.000000 | 0,4359 / -0,4378 | 3.0e-13 |


- **T = 1 (dublet J = 1/2).**
  - Przy B = 0 są dwa stany zdegenerowane do 5·10⁻¹⁶.
  - Przy B > 0 rozszczepienie jest liniowe, z odchyłką od nachylenia z rachunku zaburzeń ≤ 0,11% dla L ≤ 12 i 0,44% dla L = 16.
  - Fazy C4 wynoszą dokładnie −π/4 i +π/4, czyli **m_J = +1/2 dla niższego stanu i −1/2 dla wyższego** przy q_ext B > 0. ⟨S_z + T_z⟩ = ±0,37…0,48 nie jest równe ±1/2, bo część m_J niesie moment orbitalny; ścisłą liczbą kwantową jest faza C4.
  - Moment jest równoległy do J, czyli g_J > 0.

### Tabela II-c. Zbieżność μ_eff(h) (seria A, pudło 6), diagnostyka pudła (D-II1) i członu Wilsona (D-II2)

| h | μ_eff/q_ext (L = 6) |
|---|---|
| 0,5 | 0,160835 |
| 0,375 | 0,182996 |
| 0,3 | 0,195553 |
| 0,25 | 0,203540 |

μ₀ (kwadratowa LSQ, 4 punkty) = 0,239720; μ₀ (3 najdrobniejsze) = 0,238859; |różnica| = 8.6e-04.

| seria | L | μ_eff(L) | dopasowanie od L | μ_∞ (μ_∞ + c/L) | μ_∞/μ(L_max) | wykładnik potęgowy | klasyfikacja |
|---|---|---|---|---|---|---|---|
| h = 0,5 | 6 / 8 / 10 / 12 / 16 | 0,16083 / 0,15982 / 0,14653 / 0,12881 / 0,08875 | 8 | 0,02746 | 0,309 | -0,854 | nierozstrzygniete |
| h = 0,375 | 6 / 9 / 12 | 0,18300 / 0,18628 / 0,16966 | 6 | 0,16415 | 0,968 | -0,099 | H_ord: moment niezalezny od pudla |

| r (L = 8, h = 0,5) | 0,25 | 0,5 | 1 |
|---|---|---|---|
| μ_eff/q_ext | 0,20231 | 0,15982 | 0,07825 |


### 4.1 Twierdzenie chiralne i interpretacja

- Przy m_bare = 0 i r = 0 operator H₀ = α·π + iβγ⁵ g_Y Φ antykomutuje z β. Potencjał zewnętrzny V = −q_ext α·A_ext również antykomutuje z β.
- Dla ścisłych modów zerowych tej samej chiralności (βψ = ±ψ) mamy ⟨ψ_i|V|ψ_j⟩ = 0. Drugi rząd także znika.
- Wniosek: **ścisły dublet chiralnych modów zerowych nie ma liniowego Zeemana.** Niezerowe μ_eff na kracie musi pochodzić z łamania chiralności.
- Dane są z tym zgodne:
  - ⟨β⟩ dubletu wynosi −0,87…−0,96, a nie −1, i dąży do −1 wraz z pudłem: 1 − |⟨β⟩| = 0,094; 0,070; 0,056; 0,046; 0,036 dla L = 6–16. Jednocześnie μ_eff maleje.
  - **Człon Wilsona w objętości nie jest źródłem momentu.** μ_eff *maleje* z r (0,202; 0,160; 0,078 dla r = 0,25; 0,5; 1,0). Artefakt Wilsona w objętości rósłby proporcjonalnie do r.
  - Pozostaje brzeg pudła. Otwarty brzeg Diraca–Wilsona daje w kontinuum warunek typu „bag”, który łamie chiralność. Przy h → 0 i stałym L = 6 μ_eff rośnie (0,161 → 0,240), a |⟨β⟩| maleje (0,906 → 0,874), co odpowiada zaostrzaniu się brzegu w kontinuum.
  - Energia dubletu skaluje się w przybliżeniu jak 1/L: |E_D|·L = 0,98; 0,91; 0,94; 1,00; 1,17 (przy L = 20 post-hoc: 1,35, §4.4). To oczekiwane zachowanie stanu z bezmasową składową wzdłuż Φ̂ (ogon ~1/r²), a nie stanu związanego o energii niezależnej od pudła. Jest to zgodne z granicą (b) protokołu.

### 4.2 Werdykt fizyczny (pre-rejestrowany)

- **h = 0,5, L = 6–16.** Dopasowanie μ(L) = μ_∞ + c/L na L ≥ 8 daje μ_∞ = 0,0275, czyli μ_∞/μ(16) = 0,309. To leży między progami 0,25 (H_chir) i 0,75 (H_ord), więc klasyfikacja brzmi **„nierozstrzygnięte”**.
- Lokalne wykładniki ln μ/ln L wynoszą −0,02; −0,39; −0,71; −1,30 (L = 6→8→10→12→16). Spadek przyspiesza, więc dopasowanie μ_∞ + c/L przeszacowuje μ_∞. Trend wskazuje na H_chir, ale reguła tego nie przesądza.
- **h = 0,375, L = 6, 9, 12** (raportowane, nie decyzyjne). Ta seria daje μ_∞/μ(12) = 0,97, czyli według reguły „H_ord”. Obejmuje jednak tylko pudła do L = 12, gdzie także seria h = 0,5 jest jeszcze płaska (spadek 0,161 → 0,147 do L = 10). Krok 9 → 12 przy h = 0,375 (−9%) jest podobny do kroku 10 → 12 przy h = 0,5 (−12%). Nie ma tu sprzeczności z trendem, ale brakuje zasięgu.
- **Rozstrzygnięcie wymaga** pudeł L ≥ 20–24 przy h = 0,5 i porównywalnego zakresu przy mniejszym h (N ≥ 48–64; dim 1,3–3·10⁶). Pierwszy taki punkt, L = 20, policzyłem post-hoc (§4.4).

### 4.3 Odpowiedź na pytania zlecenia (Część II)

- Liniowość przy ≥ 3 wartościach B: **tak** (B = 0,005; 0,01; 0,02; odchyłka ≤ 0,11% dla L ≤ 12).
- Przeciwne J_z: **tak**, ściśle m_J = ±1/2 z fazy C4.
- Zbieżność μ_eff(h) przy stałym pudle: **tak**, μ₀ = 0,2397 przy L = 6 (P-II5: |μ₀ − μ₀(3 najdrobniejsze)| = 8,6·10⁻⁴ ≤ 10%).
- Kontrola T = 1/2: **brak** liniowego Zeemana (J = 0).
- **Nie jest natomiast** pokazane, że μ_eff jest własnością samego monopola, niezależną od pudła (§4.2).

### 4.4 Diagnostyka post-hoc: pudło L = 20 (poza FREEZE, nie pre-rejestrowana)

Pudło L = 20 (N = 40, h = 0,5, r = 0,5, wymiar 768 000) liczyłem tylko przy B = 0, z rachunkiem zaburzeń, tym samym zamrożonym kodem (`part2_6b.point`). Jakość: hermitowskość 0, [H, C4] = 2,5·10⁻¹⁶, residua ≤ 2,8·10⁻¹³, czas 7,4 min.

| L (h = 0,5) | 6 | 8 | 10 | 12 | 16 | **20 (post-hoc)** |
|---|---|---|---|---|---|---|
| μ_eff/q_ext | 0,1608 | 0,1598 | 0,1465 | 0,1288 | 0,0887 | **0,0468** |
| E_D | −0,1633 | −0,1136 | −0,0938 | −0,0834 | −0,0729 | **−0,0677** |
| ⟨β⟩ | −0,906 | −0,930 | −0,944 | −0,954 | −0,964 | **−0,969** |

- Dublet JR przy L = 20: ⟨S·T⟩ = −0,768, waga w rdzeniu r < 2 równa 0,48, waga przy brzegu 0,015. Degeneracja wynosi 2·10⁻¹⁶, a fazy C4 wektorów z rachunku zaburzeń to dokładnie ∓π/4.
- **μ_eff/q_ext = 0,0468**, czyli prawie połowa wartości przy L = 16. Lokalny wykładnik 16 → 20 wynosi −2,87, więc spadek dalej przyspiesza (−0,02; −0,39; −0,71; −1,30; −2,87).
- Ta sama reguła D-II1, zastosowana post-hoc z punktem L = 20, daje μ_∞ = −0,009, czyli μ_∞/μ(20) = −0,20 ≤ 0,25 i klasyfikację „H_chir”. To nie zmienia pre-rejestrowanej klasyfikacji „nierozstrzygnięte”.
- W pudle L = 20 widać też stany brzegowe (E = −0,168 i +0,180, ⟨S·T⟩ ≈ −0,03, waga w rdzeniu < 3%). Nie są modami JR i nie przechodzą selekcji ⟨S·T⟩ < −0,6.
- |E_D|·L = 1,35 rośnie od 0,91 przy L = 8, czyli energia dubletu maleje wolniej niż 1/L. To pasuje do wkładu niezależnego od pudła, rzędu r h (jak −0,0977 dla T = 1/2 przy h = 0,5), obok części ∝ 1/L.
- **Wniosek post-hoc.** Dane mocno wskazują na H_chir: liniowy Zeeman dubletu T = 1 to efekt łamania chiralności przez brzeg pudła i zanika, gdy pudło rośnie. Dublet staje się przy tym coraz bardziej chiralny (|⟨β⟩| → 1), zgodnie z twierdzeniem z §4.1. Formalne potwierdzenie wymaga pre-rejestrowanego testu z L ≥ 24 przy h = 0,5 i serii pudeł przy mniejszym h.

## 5. Część III — przesunięcie ku czerwieni modu JR w rdzeniu grawitującego monopola EYMH

**Ustawienia.**
- Profile tła z Etapu 5B (`bvp5b`, kopia bez zmian).
- Operator wg zlecenia: człon lokalny α[iβγ⁵ g_Y Φ + m_bare β]; skoki kinetyczne i Wilsona z wagą w = α/ψ² w punkcie środkowym łącza; spinor kanoniczny Ψ̃ = ψ³Ψ.
- Pudło 8, g_Y = 1,5, r = 0,5.
- Czysta kontrola (uwaga audytowa 1): na **tym samym** tle materii (Φ, K) liczę operator z metryką wyłączoną (α = ψ = 1) i włączoną.

### Tabela III-a. Tła EYMH (bvp5b, R = 400, tol = 1e-10)

| λ | α_G | BVP zbieżny | węzły | M_ADM | α(0) |
|---|---|---|---|---|---|
| 0 | 0 | tak | 3814 | 1,000000 | 1,000000 |
| 0 | 0,15 | tak | 3914 | 0,978043 | 0,925699 |
| 0,5 | 0 | tak | 7090 | 1,237701 | 1,000000 |
| 0,5 | 0,05 | tak | 4654 | 1,223261 | 0,958120 |
| 0,5 | 0,15 | tak | 5770 | 1,194472 | 0,876155 |

### Tabela III-b. E₀(h) modu JR (T = 1/2), pudło 8, g_Y = 1,5, r = 0,5

| λ | α_G | metryka | m_bare | h = 0,4 | h = 0,33333 | h = 0,25 | h = 0,2 | E₀(h → 0) | ⟨S·T⟩(0) | ⟨α⟩_mode(0) |
|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 0 | wył. | 0 | -0,079933 | -0,066993 | -0,050925 |  | -0,00343 ± 7.2e-04 | -0,7486 | 1,00000 |
| 0 | 0 | wył. | 0,5 | -0,577338 | -0,565115 | -0,549696 |  | -0,50250 ± 9.4e-04 | -0,7494 | 1,00000 |
| 0 | 0,15 | wył. | 0 | -0,085632 | -0,071627 | -0,054227 |  | -0,00273 ± 7.1e-04 | -0,7489 | 0,94125 |
| 0 | 0,15 | wył. | 0,5 | -0,582722 | -0,569558 | -0,552942 |  | -0,50201 ± 0.00108 | -0,7496 | 0,94116 |
| 0 | 0,15 | wł. | 0 | -0,081772 | -0,068301 | -0,051558 |  | -0,00196 ± 6.3e-04 | -0,7492 | 0,94054 |
| 0 | 0,15 | wł. | 0,5 | -0,549465 | -0,536793 | -0,520788 |  | -0,47167 ± 0.0011 | -0,7497 | 0,94041 |
| 0,5 | 0 | wył. | 0 | -0,158645 | -0,131826 | -0,098619 | -0,078822 | -0,00083 ± 0.0012 | -0,7495 | 1,00000 |
| 0,5 | 0 | wył. | 0,5 | -0,652018 | -0,627270 | -0,596075 | -0,577193 | -0,50058 ± 0.00108 | -0,7499 | 1,00000 |
| 0,5 | 0,05 | wył. | 0 | -0,165206 | -0,137259 | -0,102669 |  | -0,00120 ± 0.0023 | -0,7492 | 0,96678 |
| 0,5 | 0,05 | wył. | 0,5 | -0,658156 | -0,632416 | -0,599966 |  | -0,50078 ± 0.00184 | -0,7498 | 0,96678 |
| 0,5 | 0,05 | wł. | 0 | -0,162062 | -0,134627 | -0,100684 |  | -0,00119 ± 0.00234 | -0,7491 | 0,96651 |
| 0,5 | 0,05 | wł. | 0,5 | -0,638491 | -0,613228 | -0,581377 |  | -0,48401 ± 0.00181 | -0,7498 | 0,96650 |
| 0,5 | 0,15 | wył. | 0 | -0,179807 | -0,149345 | -0,111676 | -0,089235 | -0,00102 ± 0.00155 | -0,7493 | 0,90203 |
| 0,5 | 0,15 | wył. | 0,5 | -0,671775 | -0,643837 | -0,608606 | -0,587273 | -0,50067 ± 0.00128 | -0,7499 | 0,90204 |
| 0,5 | 0,15 | wł. | 0 | -0,169240 | -0,140501 | -0,105014 | -0,083889 | -0,00103 ± 0.00164 | -0,7491 | 0,89962 |
| 0,5 | 0,15 | wł. | 0,5 | -0,611736 | -0,585404 | -0,552197 | -0,532085 | -0,45042 ± 0.00122 | -0,7498 | 0,89955 |


- **Ochrona topologiczna (m_bare = 0).** We wszystkich 8 operatorach (5 teł bez metryki, 3 z metryką):
  - E₀(h) ∝ h i znika w granicy: |E₀(0)| = 0,0008–0,0034, przy błędzie ekstrapolacji 0,0006–0,0023;
  - ⟨S·T⟩ → −0,7486…−0,7495 (kontinuum −3/4).
  - Metryka nie podnosi modu zerowego: lapse i czynnik ψ zachowują antykomutację operatora z β (poza członem Wilsona), więc chroniony mod zerowy przetrwa.
- **Płaska przestrzeń (m_bare = 0,5, metryka wył.).** E₀(0) = −0,5025; −0,5020; −0,5006; −0,5008; −0,5007, czyli −m_bare z dokładnością ≤ 0,5%.
  - Wynik nie zależy od profilu Φ: |E₀(α_G) − E₀(0)| ≤ 4,9·10⁻⁴ przy tym samym λ.
  - Dlatego stosunek ze zlecenia R_ord i czysty R_clean mają tę samą granicę.

### Tabela III-c. Przesunięcie ku czerwieni (m_bare = 0,5): czysta kontrola, stosunek ze zlecenia, Hellmann–Feynman

| tło | R_clean(0) | R (stosunek ekstrap. wprost) | R_ord(0) | ⟨α⟩_mode(0) | R_HF(0) | ⟨α⟩ (wektor wył.) | 1 − R_clean |
|---|---|---|---|---|---|---|---|
| λ = 0,0, α_G = 0,15 | 0,93956 ± 0.00422 | 0,93963 | 0,93865 | 0,94041 ± 2.7e-05 | 0,94024 | 0,94116 | 6,0436 % |
| λ = 0,5, α_G = 0,05 | 0,96652 ± 0.00717 | 0,96666 | 0,96689 | 0,96650 ± 3.4e-07 | 0,96693 | 0,96678 | 3,3484 % |
| λ = 0,5, α_G = 0,15 | 0,89963 ± 0.00473 | 0,90003 | 0,89978 | 0,89955 ± 6.3e-06 | 0,90242 | 0,90204 | 10,037 % |

| λ | α_G | h | R_clean(h) | ⟨α⟩_mode (wektor wł.) | ⟨α⟩ (wektor wył.) |
|---|---|---|---|---|---|
| 0 | 0,15 | 0,4 | 0,942928 | 0,941130 | 0,941888 |
| 0 | 0,15 | 0,33333 | 0,942473 | 0,941018 | 0,941773 |
| 0 | 0,15 | 0,25 | 0,941850 | 0,940874 | 0,941626 |
| 0,5 | 0,05 | 0,4 | 0,970122 | 0,966937 | 0,967222 |
| 0,5 | 0,05 | 0,33333 | 0,969660 | 0,966865 | 0,967148 |
| 0,5 | 0,05 | 0,25 | 0,969018 | 0,966775 | 0,967057 |
| 0,5 | 0,15 | 0,4 | 0,910626 | 0,900873 | 0,903423 |
| 0,5 | 0,15 | 0,33333 | 0,909243 | 0,900651 | 0,903189 |
| 0,5 | 0,15 | 0,25 | 0,907314 | 0,900377 | 0,902900 |
| 0,5 | 0,15 | 0,2 | 0,906026 | 0,900211 | 0,902726 |


- **Wynik główny.** Przy (λ = 0,5, α_G = 0,15): R_clean(0) = 0,89963 ± 0,0047 wobec ⟨α⟩_mode(0) = 0,89955.
  - Różnica 8·10⁻⁵ to 0,08% samego przesunięcia (próg 10%).
  - Przesunięcie ku czerwieni wynosi **10,04%**, wewnątrz okna 8–12% ze zlecenia.
  - α(0) = 0,876 w środku, ale mod sięga poza rdzeń, więc średnia ⟨α⟩_mode = 0,8996.
- **Pozostałe tła.**
  - (0,5, 0,05): R_clean = 0,9665 wobec ⟨α⟩ = 0,9665, przesunięcie 3,35%.
  - (0, 0,15), tło BPS: R_clean = 0,9396 wobec ⟨α⟩ = 0,9404, przesunięcie 6,04%.
- **Stosunek ze zlecenia** R_ord = E₀^wł(α_G)/E₀^wył(0) wynosi 0,8998; 0,9669; 0,9387 i zgadza się z ⟨α⟩_mode w granicach progu.
- **Hellmann–Feynman 1. rzędu (z czynnikiem ψ⁻²).** R_HF = 1 + ⟨Ψ̃^wył|H_wł − H_wył|Ψ̃^wył⟩/E₀^wył daje 0,9024; 0,9669; 0,9402.
  - R_HF równa się ⟨α⟩ policzonej na wektorze bez metryki (0,9020; 0,9668; 0,9412), jak przewiduje 1. rząd.
  - Różnica do R_clean (0,0028 przy α_G = 0,15) to relaksacja modu, czyli efekt 2. rzędu: z metryką mod skupia się mocniej w rdzeniu, gdzie α jest mniejsze (⟨α⟩_wł = 0,8996 < ⟨α⟩_wył = 0,9020).
- **Zbieżność w h.** R_clean(h) = 0,9106; 0,9092; 0,9073; 0,9060 dla h = 0,4; 1/3; 0,25; 0,2, ekstrapolacja do 0,8996 (bezpośrednia ekstrapolacja stosunku daje 0,9000). ⟨α⟩_mode(h) zmienia się mniej, z 0,9009 do 0,8996.
- **Interpretacja.** Przewidywanie chiralne E₀ = −m_bare⟨Ψ̃₀|α|Ψ̃₀⟩ (1. rząd w m_bare) potwierdza się z dokładnością 10⁻⁴ (λ = 0,5) i 10⁻³ (tło BPS). Masa modu JR, mierzona w czasie obserwatora w nieskończoności, jest przesunięta ku czerwieni dokładnie o średni lapse w miejscu, gdzie mod żyje.

## 5a. Uwagi audytowe wykonawcy Lean: odpowiedzi

- **(1) Czysta kontrola i Hellmann–Feynman z ψ⁻².** Zrealizowane w Tabeli III-c:
  - R_clean (to samo Φ, metryka wł./wył.) = ⟨α⟩_mode z dokładnością 0,08% przesunięcia dla (0,5; 0,15), 0,03% dla (0,5; 0,05) i 1,4% dla (0; 0,15);
  - R_HF z pełnym δH (α w członie lokalnym, α/ψ² w skokach) zgadza się z R_clean do 2,8% przesunięcia, a różnica ma znany znak (relaksacja 2. rzędu).
- **(2) Jawny ładunek q_ext.** q_ext = 1 jest jawnym parametrem operatora (faza e^{−i q_ext θ}, osobny czynnik U(1)). Bramka sprawdza kowariancję U(1) przy q_ext = 1,3. μ_eff podaję w jednostkach q_ext·m_W⁻¹, a ΔE(q_ext, B) = ΔE(1, q_ext B) tożsamościowo.

## 6. Jak części składają się w jedno

- **Ten sam operator.** Część I używa dosłownego operatora Lean L4 (U(1)). Części II i III używają operatora jrDiracH (SU(2), Etap 2B) z tym samym członem Wilsona i tą samą konwencją skoków, rozszerzonego o zewnętrzne U(1) i metrykę. Bramka sprawdza bitową zgodność z oryginałem 2B.
- **Magnetyzm.**
  - Fermion Diraca w polu U(1) ma g = 2 (Część I).
  - Mod JR w monopolu ma zerowy spin całkowity dla T = 1/2, więc brak liniowego Zeemana (Część II, ściśle).
  - Dublet T = 1 ma J = 1/2 i liniowy Zeeman. Jego wielkość jest jednak sterowana łamaniem chiralności i zależy od pudła.
- **Grawitacja.** Ten sam monopol EYMH, który w 5B dał metrykę, optykę i ładunek, daje teraz przesunięcie ku czerwieni stanu fermionowego równe średniej lapse po modzie. Mod zerowy pozostaje chroniony topologicznie także w zakrzywionej przestrzeni.

## 7. Odstępstwa i ujawnienia

1. **Próg widma przy jednorodnym lapse α₀ = 0,876.** Zamiast < 1e-14 przyjąłem 100 ε‖H‖ ≈ 7,9·10⁻¹⁴, co zapowiedziałem w protokole (§5) przed produkcją. Zmierzono 2,3·10⁻¹⁴ i 2,7·10⁻¹⁴. Tożsamość macierzowa H(α₀) = α₀H(1) jest dokładna (0), a dla α₀ = 0,5 widmo skaluje się bitowo.
2. **Punkty nie-ślepe.** Rozpoznanie dev (protokół §0) pokrywało część punktów produkcji. Pre-rejestracja zamroziła analizę, kod, progi, reguły decyzyjne i nowe punkty, a nie niewiedzę o wynikach.
3. **Interpretacje litery zlecenia.**
   - „q ∈ {1, 2}” w Części I to liczba kwantów strumienia N_φ.
   - Seria L jest szersza niż przykład w zleceniu, żeby uzyskać h ≤ 0,5 przy B ≪ m².
   - „Przeciwne J_z” wyznaczam ścisłą fazą C4 (m_J mod 4) i dodatkowo raportuję ⟨S_z + T_z⟩.
4. **Po zamrożeniu nic się nie zmieniło.** Kontrola SHA na końcu dała 12/12 OK. Narzędzia raportowe są post-hoc i tylko formatują liczby.
5. **Diagnostyka post-hoc L = 20 (§4.4).** Dodana po przebiegu, tym samym zamrożonym kodem (`part2_6b.point` bez zmian). Nie zmienia ani werdyktu technicznego, ani pre-rejestrowanej klasyfikacji fizycznej.
6. **Obciążenie maszyny.** Produkcja liczyła się równolegle z procesami innych wątków, co wpływa tylko na czasy.

## 8. Uczciwe granice

- (a) g = 2 w Części I pochodzi z liniowego operatora Diraca–Wilsona `L4` na zadanym tle U(1). Nie jest to czynnik g samopodtrzymującego się solitonu ani wielkość wyprowadzona z ziarna.
- (b) W Części II reprezentacja T = 1 to nowe pole fermionowe w tym samym tle.
  - Stan podstawowy T = 1/2 ma spin 0.
  - Składowa T = 1 wzdłuż Φ̂ jest bezmasowa, więc dublet jest rozciągły: |E_D| maleje z L (w przybliżeniu jak 1/L), a μ_eff zależy od pudła (§4.1–4.2).
  - Tło to analityczny BPS (λ = 0).
- (c) Część III bada fermion testowy na tle EYMH bez sprzężenia zwrotnego. Zgodność operatora z równaniem Diraca w metryce izotropowej (połączenie spinowe pochłonięte przez Ψ̃ = ψ³Ψ) przyjmuję tak, jak sformułowano w zleceniu. Pudło jest otwarte, o boku 8.
- (d) Część punktów produkcji nie jest ślepa (§7.2).
- (e) Wszystkie liczby są kratowe. Granice h → 0 to ekstrapolacje z 3–4 punktów (w Części I z 4 punktów h ≤ 0,5), z podanym szacunkiem błędu. g_Y = 1,5 i r = 0,5 to wybory konwencjonalne (jak w jr3d), niewyprowadzone.
- (f) Werdykt fizyczny Części II jest formalnie „nierozstrzygnięty”. Wartość g_J = 1,44 dotyczy pudła L = 6 i nie należy jej czytać jako własności monopola. Punkt post-hoc L = 20 wskazuje, że μ_eff → 0 z rozmiarem pudła.

## 9. Pliki i odtworzenie

- **Odtworzenie:** `bash code/run_6b.sh`, potem `python3 report/make_tables_6b.py run report`, `python3 report/assemble_89.py report/_template_89.md report/tables_6b.md report/89_RAPORT_6B_MAGNETISM_REDSHIFT.md` i `bash report/make_manifest_6b.sh`.
- **SHA-256 wszystkich plików** (kod, wyniki surowe, logi, narzędzia post-hoc, raport): `89_RUN_6B_SHA256.txt`.

| plik na Drive ([folder prywatny]) | id | rola |
|---|---|---|
| `88_FREEZE_6B.sha256` | [identyfikator usunięty] | manifest zamrożenia (12 plików) |
| `88_PROTOKOL_6B_MAGNETISM_REDSHIFT.md` | [identyfikator usunięty] | protokół |
| `88_core6b.py` | [identyfikator usunięty] | operatory (Lean L4, monopol, C4, metryka, U(1)_ext) |
| `88_part1_6b.py` | [identyfikator usunięty] | Część I + bramka L4 |
| `88_part2_6b.py` | [identyfikator usunięty] | Część II |
| `88_part3_6b.py` | [identyfikator usunięty] | Część III |
| `88_gate_6b.py` | [identyfikator usunięty] | bramka Części II/III |
| `88_analyse_6b.py` | [identyfikator usunięty] | jedyne miejsce stosowania progów |
| `88_thresholds_6b.json` | [identyfikator usunięty] | progi |
| `88_run_6b.sh` | [identyfikator usunięty] | skrypt przebiegu |
| `45_jr3d.py`, `43_code_gg_v2.py`, `80_bvp5b.py` | (Etapy 2B, v2, 5B) | kopie bez zmian, `cmp` IDENTYCZNE |
| `89_RAPORT_6B_MAGNETISM_REDSHIFT.md`, `89_results_6b.json`, `89_RUN_6B_SHA256.txt` | — | ten raport, zwarte wyniki (z `run/results_6b.json`), manifest SHA-256 |
| `89_posthoc_box_6b.py`, `89_posthoc_box_6b.json` | — | diagnostyka post-hoc L = 20 (§4.4), poza FREEZE |
