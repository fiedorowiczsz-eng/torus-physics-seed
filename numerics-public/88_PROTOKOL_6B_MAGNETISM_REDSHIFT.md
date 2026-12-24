# 88 — Protokół 6B: magnetyzm (g = 2, Zeeman w rdzeniu monopola) i przesunięcie ku czerwieni modu JR

Data zamrożenia: 20 grudnia 2026.
Etap 6B. [Usunięto informacje o przekazaniu zlecenia.]
Uwagi z audytu Lean (1: czysta kontrola metryki
i Hellmann–Feynman z czynnikiem ψ⁻², 2: jawny ładunek q_ext) są włączone do tego protokołu.

**Zasada.** Ten dokument, kod w `code/`, progi `code/thresholds_6b.json` i skrypt `code/run_6b.sh` są zamrożone
manifestem `88_FREEZE_6B.sha256` PRZED uruchomieniem produkcji. `run_6b.sh` sprawdza manifest na początku i na końcu
przebiegu. Progi stosuje wyłącznie `analyse_6b.py`. Narzędzia raportowe pisane po przebiegu tylko formatują liczby.
Każde odstępstwo od tego protokołu zostanie opisane w raporcie 89 w osobnej sekcji.

## 0. Co policzono przed zamrożeniem (dev, ujawnienie)

Protokół zamrażam po rozpoznaniu (skrypty w `dev/`, nie należą do manifestu). Część punktów rozpoznania pokrywa się
z punktami produkcji. Te punkty nie są więc „ślepe”: progi ustalałem, znając ich wartości. Pre-rejestracja zamraża
tu analizę, kod, reguły decyzyjne i nowe punkty, a nie niewiedzę o wynikach. Lista:

- **Część I.** L_phys = 16, N_φ ∈ {1, 2}, L ∈ {16, 24, 32, 48, 64, 96, 128}, r = 0,5.
  - Zmierzone: (2 − g_eff)/h = 1,0000–1,0015, ⟨Σ_z⟩_LLL = 1 − 9·10⁻¹⁰, ⟨Σ_z⟩(E₁, E₂) = ∓0,9764.
  - Bramka i Larmor przy L = 32, 64, 128 (test `dev/atest`, L ≤ 96 dla serii).
  - Nowe w produkcji: r = 0,25 i pełna seria z L = 128.
- **Część II.** Tło BPS, g_Y = 1,5.
  - T = 1/2 i T = 1 przy (N, h) = (12, 0,5), (16, 0,375), (20, 0,3) (pudło 6) oraz pudła L = 8, 10, 12 przy h = 0,5.
  - r ∈ {0,25, 1,0} przy L = 6, 8; B ∈ {0, 0,02, 0,04}.
  - Obserwacja: dublet T = 1 rozszczepia się liniowo, μ_eff ≈ 0,16 (L = 6, h = 0,5), a rozszczepienie maleje z r.
    To wykluczyło hipotezę „artefakt Wilsona ∝ r h” i doprowadziło do diagnostyki pudła (§3.6).
  - Nowe w produkcji: h = 0,25 przy L = 6, pudło L = 16 (h = 0,5), seria h = 0,375 (L = 9, 12), małe pola B ∈ {0,005, 0,01, 0,02}.
- **Część III.** λ = 0,5, α_G ∈ {0, 0,15}, N = 16 (h = 0,5) i N = 20 (h = 0,4), pudło 8.
  - Obserwacja: R_clean(h) = 0,9125 / 0,9106 wobec ⟨α⟩_mode = 0,9012 / 0,9009.
  - Nowe w produkcji: h = 1/3, 0,25, 0,2, α_G = 0,05, tło BPS (λ = 0), Hellmann–Feynman.

## 1. Jednostki i wspólne elementy

- Część I: jednostki m = 1 (masa fermionu).
- Części II i III: m_W = g v = 1 (g = 1 jak w gg.py i bvp5b), Higgs |Φ| → 1, fermion m_F = g_Y = 1,5.
- Krok sieci h, wymiar fizyczny pudła L = N h.
- Baza Weyla:
  - α_k = diag(σ_k, −σ_k), β = [[0, I], [I, 0]], γ⁵ = diag(I, −I);
  - spin Σ_k = diag(σ_k, σ_k), S = Σ/2.
- Wartości własne:
  - Część I: shift-invert (sparse LU) wokół 0,999 m;
  - Części II i III: Lanczos dla H² plus Rayleigh–Ritz (jak w jr3d), z zapisanym residuum każdej pary.

## 2. Część I — kryterium 05: g = 2 na dokładnym operatorze `L4_DiracWilsonMaxwell`

### 2.1 Operator (dosłownie Lean, `SeedCore.L4_DiracWilsonMaxwell.diracWilsonH m r q A` na `Sites n`)

- (HΨ)_L = weylKin(+1) ψ_L + M ψ_R oraz (HΨ)_R = weylKin(−1) ψ_R + M ψ_L.
- weylKin s ψ = Σ_a (−s i) σ_a covDiff_a ψ.
- covDiff_a ψ(x) = ½ ( conj(U_a(x)) ψ(x+a) − U_a(x−a) ψ(x−a) ), przy czym U = gridLink q A = e^{iqA}.
- M = m + (r/2) wilsonLap, gdzie wilsonLap ψ = Σ_a (2ψ − conj(U_a(x)) ψ(x+a) − U_a(x−a) ψ(x−a)).
- Jednostki fizyczne: H = (1/h) diracWilsonH(m h, r, q = 1, A).
- Geometria:
  - n = (L, L, 1). Kierunek z znika wtedy tożsamościowo, więc operator 2D jest ścisłym wycinkiem operatora Lean 3D;
  - test 3D: n = (L, L, 4).
- Strumień jednorodny B L_phys² = 2π N_φ (N_φ to „q ∈ {1, 2}” ze zlecenia):
  - kąt plakietki φ = 2π N_φ/L²;
  - cechowanie Landaua: A_y = φ x, a na łączu zawijającym A_x(L−1, y) = −φ L y (warunek przejścia).
- Implementacja: `core6b.lean_dw_matrix`. Niezależna dosłowna transkrypcja wzorów Lean na polach (`lean_dw_apply`)
  służy w bramce do porównania.

### 2.2 Teoria (kontinuum, cel testu)

- H² = (σ·π)² + M², przy (σ·π)² = π² − qBσ_z na każdym bloku Weyla.
- Najniższy poziom (LLL): E = m, degeneracja N_φ, ⟨Σ_z⟩ = +1 dla qB > 0. Przy g = 2 następuje dokładne znoszenie.
- Na kracie: M = m + (r h/2)(−D²), a na LLL π² = B, więc E_LLL² = m² + r m h B + O(h²).
- Stąd g_eff ≡ 2(1 − (E_LLL² − m²)/B) = 2 − 2 r m h + O(h²).
- Pierwszy poziom wzbudzony E₁ = √(m² + 2B) ma degenerację 2N_φ: (n = 0, s = −1) oraz (n = 1, s = +1).
  - Pary (σ·π)² są izospektralne także na kracie, bo σ·π jest pozadiagonalne w bazie σ_z.
  - Rozszczepienie E₂² − E₁² pochodzi więc wyłącznie od członu Wilsona i dąży do 0.
  - W bazie diagonalizującej Σ_z w multiplecie mamy ⟨Σ_z⟩ = ∓ m/√(m² + 2B) (wyprowadzenie w raporcie).
  - Częstość Larmora ω_L = E(0,−) − E(0,+) dąży do √(m² + 2B) − m.

### 2.3 Przebiegi

- m = 1, L_phys = 16, czyli B = 0,0245 (N_φ = 1) i 0,0491 (N_φ = 2), oba ≪ m².
- L ∈ {16, 24, 32, 48, 64, 96, 128}, czyli h = 1 … 0,125. Seria jest szersza niż „np. {12, 16, 20, 24}” ze zlecenia,
  żeby uzyskać h ≤ 0,5 przy B ≪ m².
- Serie: (N_φ = 1, r = 0,5), (N_φ = 1, r = 0,25), (N_φ = 2, r = 0,5).
- Falsyfikatory przy L ∈ {32, 64}: N_φ = −1 (B → −B) oraz N_φ = 0.
- Test 3D przy L ∈ {32, 48}.
- Larmor przy L ∈ {32, 64, 128}:
  - stan początkowy Ψ(0) = e^{−iπ/4 Σ_y} Ψ_LLL;
  - ewolucja dokładna `expm_multiply`, krok dt = 0,25, 3 okresy;
  - ω dopasowane do ⟨Σ_x(t)⟩ (szczyt FFT i minimalizacja) bez użycia widma.

### 2.4 Kryteria (dopasowania wielomianem 3. stopnia w h po punktach h ≤ 0,5)

| id | kryterium | próg |
|---|---|---|
| G-I1–4 | hermitowskość; strumień na wszystkich plakietkach (także na brzegu i w narożniku zawinięcia; w płaszczyznach xz, yz zero); kowariancja U(1) z losowym h(x); macierz == dosłowna transkrypcja Lean (4 geometrie, w tym 3D i q = 1,7) | ≤ 1e-14 |
| P-I1 | LLL: rozrzut multipletu (degeneracja N_φ) i ⟨Σ_z⟩_LLL dla B > 0 | ≤ 1e-12; ≥ 1 − 1e-6 |
| P-I2 | g_eff(h → 0) | abs(g₀ − 2) ≤ 1e-3 |
| P-I3 | nachylenie: g₁/(−2 r m) − 1 (dla r = 0,5 i r = 0,25) | ≤ 1% |
| P-I4 | E₁(0), E₂(0) wobec √(m² + 2B) | ≤ 1e-4 względnie |
| P-I5 | (E₂² − E₁²)/B → 0 (g_split → 2) | abs ≤ 1e-3 |
| P-I6 | ⟨Σ_z⟩(E₁, E₂) = ∓ m/√(m² + 2B) przy najdrobniejszym h | ≤ 1e-3 |
| P-I7 | B → −B: to samo E_LLL (≤ 1e-12), ⟨Σ_z⟩ → −⟨Σ_z⟩; B = 0: dwa stany przy E = m (≤ 1e-12), Σ_z = ±1 (≤ 1e-10) | jak obok |
| P-I8 | 3D n = (L, L, 4): pięć pierwszych poziomów == 2D | ≤ 1e-12 |
| P-I9 | ω_L(h → 0) = √(m² + 2B) − m | ≤ 1% |
| P-I10 | Larmor: ω z ⟨Σ_x(t)⟩ == E(0,−) − E_LLL; norma zachowana | ≤ 1e-3; ≤ 1e-10 |

## 3. Część II — Zeeman w rdzeniu monopola: T = 1/2 (kontrola zerowa) vs T = 1 (dublet JR)

### 3.1 Tło i operator

- Tło: analityczny monopol BPS, Φ^a = H(r) x^a/r i A^a_i = ε_aij x_j (1 − K)/r², gdzie H = coth r − 1/r oraz K = r/sinh r.
  Łącza liczone w punktach środkowych, U = exp(−i h A·σ/2) (konwencja skryptu 40 i jr3d).
- Pudło jest otwarte, środek leży w środku sześcianu (N parzyste), g_Y = 1,5, m_bare = 0.
- Operator `core6b.mono_H` (= `jr3d.build_H` = `jrDiracH` obcięte do pudła; bramka G-II1):
  H = Σ_x [ (iβγ⁵) ⊗ g_Y Φ_R + β ⊗ 3r/h ] + Σ_{x,μ} [ (−(i/2h)α_μ − (r/2h)β) ⊗ V_μ(x) |x⟩⟨x+μ| + h.c. ].
- Reprezentacje izospinu:
  - T = 1/2: Φ_R = Φ^a σ^a, V = U;
  - T = 1: Φ_R = Φ^a T_a, (T_a)_bc = −iε_abc, V = Ad U (= exp(−i h a·T); bramka G-II3).
  - Ta sama Yukawa w obu przypadkach, więc składowe naładowane mają tę samą masę g_Y.
- **Ładunek zewnętrzny (uwaga audytowa 2).** Zewnętrzne U(1) to osobny czynnik obok SU(2):
  V_μ = U_R e^{−i q_ext θ_μ}, θ_μ(x) = ∫A·dx = A_μ(x + h e_μ/2) h (dokładne dla A liniowego).
  - Cechowanie symetryczne A = ½ B × r względem środka, B = B_z ẑ.
  - Ustalam q_ext = 1. Rozszczepienie zależy tylko od iloczynu q_ext B, więc μ_eff podaję w jednostkach
    q_ext·m_W⁻¹, a ΔE(q_ext, B) = ΔE(1, q_ext B) tożsamościowo.

### 3.2 Liczby kwantowe

- Obrót C4 wokół osi z przez środek pudła, złożony ze spinu e^{−iπΣ_z/4} i izospinu (e^{−iπσ_z/4} albo e^{−iπT_z/2}),
  jest ścisłą symetrią kraty z polem B_z (bramka: [H, C4] ≤ 1e-14).
- Wartość własna e^{−iπ m_J/2} wyznacza m_J mod 4, czyli dla dubletu J = 1/2 dokładnie m_J = ±1/2.
  To jest ścisła wersja wymaganego „przeciwnego znaku ⟨J_z⟩”.
- Stan JR wybieram warunkiem ⟨S·T⟩ < −0,6 wśród 6 stanów o najmniejszym |E|.
- Przy B = 0 nachylenie liczę rachunkiem zaburzeń 1. rzędu (zdegenerowanym) z dokładną pochodną ∂H/∂B_z.
  Dla dubletu dE/dB = λ±, a s_PT = λ₊ − λ₋, μ_eff = s_PT/2 oraz g_J = 4 m_F μ_eff/q_ext.

### 3.3 Twierdzenie analityczne (dla interpretacji, wpisane przed produkcją)

- Przy m_bare = 0 i r = 0 operator H₀ = α·π + iβγ⁵ g_Y Φ antykomutuje z β.
- Potencjał zewnętrzny V = −q_ext α·A_ext też antykomutuje z β.
- Jeżeli ψ₁, ψ₂ są ŚCISŁYMI modami zerowymi tej samej chiralności (βψ = ±ψ), to ⟨ψ_i|V|ψ_j⟩ = −⟨ψ_i|V|ψ_j⟩ = 0.
  Także drugi rząd znika (pary ±E_n wzajemnie się znoszą).
- Wniosek: dublet ścisłych modów zerowych z dokładną symetrią chiralną NIE ma liniowego rozszczepienia Zeemana.
  Gęstość prądu ψ†αψ takich stanów znika tożsamościowo.
- Niezerowe μ_eff na kracie musi więc pochodzić z łamania chiralności przez człon Wilsona (∝ r w objętości)
  albo przez brzeg pudła. Otwarty brzeg Diraca–Wilsona daje w granicy kontinuum warunek typu „bag”, który łamie chiralność.
- Dla T = 1 sprawa jest delikatna, bo składowa wzdłuż Φ̂ jest bezmasowa:
  - dublet ma ogon ~1/r², a w pudle jest stanem rozciągłym;
  - ścisłe twierdzenie indeksowe (Callias) nie stosuje się, bo Φ·T ma wartość własną 0 w nieskończoności.
- Dlatego protokół rozróżnia dwie hipotezy:
  - H_ord (zlecenie): μ_eff jest własnością monopola, niezależną od pudła;
  - H_chir: μ_eff znika, gdy pudło rośnie.

### 3.4 Przebiegi (B ∈ {0, 0,005, 0,01, 0,02} m_W², chyba że zaznaczono inaczej; T = 1/2 i T = 1 w każdym punkcie)

| seria | punkty (N, h, r) | cel |
|---|---|---|
| A | (12, 0,5), (16, 0,375), (20, 0,3), (24, 0,25), r = 0,5 (pudło 6) | h → 0 przy stałym pudle (zlecenie) |
| B | (16, 0,5), (20, 0,5), (24, 0,5); (32, 0,5) z B ∈ {0, 0,01}; r = 0,5 (pudła 8, 10, 12, 16) | rozmiar pudła |
| C | (16, 0,5) z r = 0,25 i r = 1,0, B ∈ {0, 0,01} | rola członu Wilsona |
| D | (24, 0,375), (32, 0,375), tylko B = 0 (pudła 9, 12) | rozmiar pudła przy drobniejszym h |

### 3.5 Kryteria techniczne (twierdzenia zlecenia)

| id | kryterium | próg |
|---|---|---|
| Q-II | residua stanów JR; hermitowskość; [H, C4] w każdym rekordzie | ≤ 1e-9; ≤ 1e-14; ≤ 1e-14 |
| P-II1 | T = 1/2: dokładnie jeden stan JR; faza C4 = 0 (m_J = 0, J = 0) przy każdym B; dE/dB (PT) = 0; przesuw abs(E(B) − E(0)) ≤ 5% połowy rozszczepienia T = 1 przy tym samym B; stosunek przesuwów (2B)/(B) w [3,5; 4,5] (O(B²)) | 1e-6; 1e-10; 0,05; [3,5; 4,5] |
| P-II2 | T = 1: dokładnie dwa stany JR, zdegenerowane przy B = 0 | rozrzut ≤ 1e-9 |
| P-II3 | T = 1: liniowość, ΔE(B)/B == s_PT dla każdego B > 0 | ≤ 2% |
| P-II4 | T = 1: dwa poziomy mają fazy C4 = ∓π/4, czyli m_J = ±1/2 (przeciwne) | 1e-6 |
| P-II5 | T = 1: zbieżność μ_eff(h) w serii A: kwadratowa LSQ z 4 punktów daje μ₀; abs(μ₀ − μ₀(3 najdrobniejsze)) ≤ 0,1·abs(μ₀) | 10% |

### 3.6 Diagnostyka fizyczna i reguła decyzyjna (pre-rejestrowana, nie wpływa na PASS/FAIL techniczny)

- **D-II1 (pudło, h = 0,5, L = 6, 8, 10, 12, 16).** Dopasowuję μ(L) = μ_∞ + c/L na L ≥ 8 oraz prawo potęgowe.
  - Jeśli μ_∞ ≤ 0,25 μ(16), klasyfikacja brzmi „H_chir: zanik z rozmiarem pudła”.
  - Jeśli μ_∞ ≥ 0,75 μ(16), klasyfikacja brzmi „H_ord: moment niezależny od pudła”.
  - W pozostałych przypadkach: „nierozstrzygnięte”.
  - Ta sama reguła (raportowana) dla h = 0,375, L = 6, 9, 12.
- **D-II2 (r).** μ(r) przy L = 8, h = 0,5. Wzrost ∝ r oznaczałby artefakt Wilsona w objętości.
- **D-II3.** Dla stanów JR raportuję ⟨β⟩, E_D(L), wagę przy brzegu i w rdzeniu r < 2.
- Klasyfikacja D-II1 przy h = 0,5 jest **werdyktem fizycznym Części II** i podaję ją obok werdyktu technicznego.

## 4. Część III — przesunięcie ku czerwieni modu JR w rdzeniu grawitującego monopola EYMH

### 4.1 Tła

- Profile z Etapu 5B: `bvp5b.solve_iso` (kopia SHA 42e21f04…, łańcuch α_G = 0 → 0,05 → 0,15, R = 400, tol = 1e-10, x₀ = 1e-2).
- (λ, α_G) ∈ {(0,5, 0), (0,5, 0,05), (0,5, 0,15), (0, 0), (0, 0,15)}.
- Jeż: Φ^a = H(ρ) x^a/ρ oraz A^a_i = ε_aij x_j (1 − K(ρ))/ρ², gdzie ρ to promień izotropowy (współrzędne kraty).
  Łącza są jednoformą współrzędnościową, bez czynników metrycznych.
- α(0) = 0,876 dla (0,5, 0,15).

### 4.2 Operator (dokładnie wg zlecenia; spinor kanoniczny Ψ̃ = ψ³Ψ)

- Człon lokalny: α(x)[iβγ⁵ g_Y Φ + m_bare β].
- Skok (x, x+μ) z wagą w = α/ψ² w punkcie środkowym łącza: w·[(−(i/2h)α_μ − (r/2h)β) ⊗ U] + h.c.
- Diagonala Wilsona: (r/2h) Σ_μ [w(x + h e_μ/2) + w(x − h e_μ/2)].
  - Na otwartym brzegu skok jest pominięty, a zewnętrzna połówka łącza zostaje w diagonali.
  - Dzięki temu dla α = ψ = 1 operator jest dokładnie `jr3d.build_H(open)` (bramka G-II1, ścieżka „zakrzywiona”).
- Pudło 8, g_Y = 1,5, r = 0,5, m_bare ∈ {0, 0,5}.
- h ∈ {0,4, 1/3, 0,25} (N = 20, 24, 32) dla wszystkich teł. Dodatkowo h = 0,2 (N = 40) dla (0,5, 0), (0,5, 0,15) wył. i wł.

### 4.3 Czysta kontrola i przewidywania (uwaga audytowa 1)

- Dla α_G > 0 liczę dwa operatory na TYM SAMYM tle materii (Φ, K):
  - metryka wyłączona (α = ψ = 1) daje E₀^off;
  - metryka włączona daje E₀^on.
- R_clean = E₀^on/E₀^off. Stosunek ze zlecenia R_ord = E₀^on(α_G)/E₀^off(α_G = 0) liczę też.
- **Przewidywanie chiralne:**
  - Bez członu Wilsona operator H₀' = (skoki ważone) + α iβγ⁵ g_Y Φ antykomutuje z β.
  - Mod zerowy u (βu = −u dla monopola) daje w 1. rzędzie w m_bare dokładnie E₀ = −m_bare ⟨u|α|u⟩.
  - Stąd: (a) w płaskiej przestrzeni E₀ → −m_bare niezależnie od profilu Φ, więc R_ord i R_clean mają tę samą granicę;
    (b) R → ⟨α⟩_mode = ⟨Ψ̃₀|α|Ψ̃₀⟩ z dokładnym wektorem zakrzywionym, z poprawkami O(m²) i O(r h).
- **Hellmann–Feynman 1. rzędu:** R_HF = 1 + ⟨Ψ̃₀^off|H_on − H_off|Ψ̃₀^off⟩/E₀^off.
  δH zawiera czynnik ψ⁻² w skokach kinetycznych i Wilsona oraz α w członie lokalnym.
- Ekstrapolacja h → 0: kwadratowa LSQ po wszystkich h. Błąd szacuję jako abs(c₀ − c₀(liniowa, dwa najdrobniejsze h)).
- E₀^on i E₀^off ekstrapoluję osobno (wynik główny). Stosunek ekstrapolowany wprost podaję jako kontrolę.

### 4.4 Kryteria

| id | kryterium | próg |
|---|---|---|
| Q-III | residua; hermitowskość | ≤ 1e-9; ≤ 1e-14 |
| P-III1 | m_bare = 0, wszystkie 8 operatorów: abs(E₀(0)) ≤ 0,02; abs(E₀(h)) maleje z h; abs(⟨S·T⟩(0) + 3/4) ≤ 0,005; stan JR (⟨S·T⟩ < −0,6) przy każdym h | jak obok |
| P-III2 | m_bare = 0,5, metryka wył., wszystkie tła: E₀(0)/(−m_bare) − 1 ≤ 2%; niezależność od Φ: abs(E₀(α_G) − E₀(0)) ≤ 0,005 przy tym samym λ | 0,02; 0,005 |
| P-III3 | abs(R_clean(0) − ⟨α⟩_mode(0)) ≤ 0,1·(1 − ⟨α⟩_mode(0)) (10% przesunięcia), dla (0,5, 0,05), (0,5, 0,15), (0, 0,15) | 10% |
| P-III4 | to samo dla R_ord | 10% |
| P-III5 | (0,5, 0,15): 1 − R_clean(0) w [8%, 12%] (przewidywanie zlecenia) | [0,08; 0,12] |
| P-III6 | abs(R_HF(0) − R_clean(0)) ≤ 0,1·(1 − R_clean(0)) | 10% |

## 5. Bramka L dla Części II i III (`gate_6b.py`)

| id | test | próg |
|---|---|---|
| G-II1 | `mono_H` == oryginalny `jr3d.build_H(U, Φσ, g_Y h, r, m h)/h` (Etap 2B; brzeg otwarty i okresowy = `jrDiracH`), tło BPS (N = 8, 10) i losowe (N = 6); ścieżka z metryką α = ψ = 1 | ≤ 1e-14 |
| G-II2 | hermitowskość, kowariancja SU(2) (T = 1/2: G; T = 1: Ad G) z metryką i B_z, kowariancja zewnętrznego U(1) (q_ext = 1,3), [H, C4] | ≤ 1e-14 |
| G-II3 | Ad U == exp(−i h a·T); R(Φ·T)Rᵀ == (RΦ)·T; ortogonalność | ≤ 1e-14 |
| G-II4 | strumień zewnętrzny: plakietki xy = B h², xz = yz = 0 | ≤ 1e-14 |
| G-III1 | jednorodny lapse α₀, ψ = 1: H(α₀) == α₀ H(1) (macierz) ≤ 1e-14; widmo (gęsta diagonalizacja, T = 1/2 i T = 1): α₀ = 0,5 ≤ 1e-14, α₀ = 0,876 ≤ 100 ε‖H‖ | jak obok |

**Odstępstwo od litery zlecenia (jawne, przed produkcją).** Zlecenie żąda ścisłego przeskalowania widma
E(α₀) = α₀E(1) do < 1e-14.
- Dla operatora spełniam to dokładnie: H(α₀) − α₀H(1) = 0.
- Dla α₀ = 0,5 widmo z LAPACK skaluje się bitowo.
- Dla α₀ = 0,876 sam błąd zaokrągleń gęstej diagonalizacji wynosi ~ε‖H‖√dim ≈ 3·10⁻¹⁴ (test dev). Próg
  1e-14 mierzyłby LAPACK, a nie operator, dlatego dla tego przypadku przyjmuję 100 ε‖H‖ ≈ 8·10⁻¹⁴.

## 6. Werdykty

- **Bramka:** PASS, jeśli spełnione są wszystkie G-I i G-II/III.
- **Część I:** PASS, jeśli spełnione są wszystkie Q-I i P-I.
- **Część II (techniczny):** PASS, jeśli spełnione są wszystkie Q-II i P-II1–5.
- **Część II (fizyczny):** klasyfikacja D-II1 przy h = 0,5.
- **Część III:** PASS, jeśli spełnione są wszystkie Q-III i P-III.
- **WERDYKT 6B:** PASS, jeśli wszystkie powyższe techniczne są PASS. Werdykt fizyczny Części II podaję osobno i nie zmienia on PASS/FAIL.

## 7. Uczciwe granice

- (a) g = 2 w Części I pochodzi z liniowego operatora Diraca–Wilsona `L4` na zadanym tle U(1). To nie jest
  czynnik g samopodtrzymującego się solitonu ani wielkość wyprowadzona z ziarna.
- (b) W Części II reprezentacja T = 1 to nowe pole fermionowe w tym samym tle. Stan podstawowy T = 1/2 ma spin 0.
  - Składowa T = 1 wzdłuż Φ̂ jest bezmasowa, więc dublet T = 1 jest rozciągły (ogon ~1/r²).
  - Jego energia i μ_eff w skończonym pudle zależą od brzegu (diagnostyka D-II1).
  - Tło to analityczny BPS (λ = 0), a nie monopol zrelaksowany.
- (c) Część III bada fermion testowy na tle EYMH bez sprzężenia zwrotnego na metrykę. Zgodność operatora z równaniem
  Diraca w metryce izotropowej (połączenie spinowe pochłonięte przez Ψ̃ = ψ³Ψ, konforemność do metryki optycznej)
  przyjmuję tak, jak sformułowano w zleceniu. Pudło jest otwarte i ma bok 8.
- (d) Rozpoznanie dev pokrywa część punktów produkcji (§0), więc te punkty nie są ślepe.
- (e) Wszystkie liczby są kratowe, a granice h → 0 to ekstrapolacje z 3–4 punktów, z podanym szacunkiem błędu.
  g_Y = 1,5 i r = 0,5 to wybory konwencjonalne (jak w jr3d), niewyprowadzone.

## 8. Pliki i plan

- Kod (`code/`): `core6b.py`, `part1_6b.py`, `part2_6b.py`, `part3_6b.py`, `gate_6b.py`, `analyse_6b.py`,
  `thresholds_6b.json`, `run_6b.sh`.
- Kopie bez zmian: `bvp5b.py` (5B), `jr3d.py` (2B, 520a956b…), `gg.py` (protokół v2, b0781e42…).
- Manifest `88_FREEZE_6B.sha256` obejmuje powyższe pliki i ten protokół.
- Przed produkcją wysyłam na Drive ([folder prywatny], każdy plik ze sprawdzeniem `cmp`): manifest, protokół i kod.
- Po produkcji wysyłam `89_RAPORT_6B_MAGNETISM_REDSHIFT.md`, `89_results_6b.json` i `89_RUN_6B_SHA256.txt`.
- Przebieg: `bash code/run_6b.sh`. Kolejność: bramka, potem 9 zadań równolegle (4 procesy), potem analiza.
  Manifest jest sprawdzany na początku i na końcu.
