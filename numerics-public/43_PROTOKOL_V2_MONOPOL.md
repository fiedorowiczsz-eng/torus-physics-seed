# Pre-registration protocol v2: SEED soft monopole — card 01, card 08 and the motion test (h → h/2 on 3 resolutions)

Frozen on 2026-12-19, before the v2 run.
- SHA-256 hashes of every frozen file are in `FREEZE_V2.sha256`; `code/run_protocol_v2.sh` refuses to start on any mismatch.
- Thresholds live in `code/thresholds_v2.json`. Verdicts come only from `code/check_protocol_v2.py`.
- Model, units, variant (soft), core tracking, Lorentz push and Gauss projection are unchanged from protocol v1 (`38_PROTOKOL_PRZEDREJESTRACJA_MONOPOL.md`, §3–§7).
- The simulator `code/gg.py` is the v1 code plus new probes only (diff in §6). The dynamics is byte-for-byte the same code path.

## Streszczenie (PL)

- Werdykty v1 (raport 39: 01 FAIL, 08 FAIL, test ruchu FAIL) **pozostają w mocy**. Protokół v2 to nowa rejestracja: nowe ziarna losowe (3001–5002), nowe geometrie, nowy `FREEZE_V2`.
- Trzy poprawki wynikają z diagnostyki §3 raportu 39. Ich progi są więc **świadomie poinformowane danymi v1**; jest to jawne. Ślepe są tylko względem przebiegu v2.
  1. **Karta 01.** Niezgodność między definicjami ładunku jest dopuszczalna wyłącznie jako para sąsiednich kostek. Ładunek wtedy przechodzi przez ich wspólną ścianę: każda definicja ma dokładnie jedną kostkę danego znaku, a kostki różnych definicji są równe albo dzielą ścianę. Jednocześnie całkowite Q = 1 musi się zgadzać do 1e-12 we wszystkich trzech definicjach: nawinięcie n̂, ładunek ziarna (Lean), ładunek DeGranda–Toussainta.
  2. **Karta 08.** Pudła 40×40×56 i 48×48×64. Okno pomiarowe [t_ann + 20, t_ann + L_min) kończy się przed czasem powrotu fali L_min/c. Rejestrowane jest położenie maksimum gęstości energii.
  3. **Test ruchu.** Deceleracja z dopasowania kwadratowego, identyczne pudło fizyczne (N − 1)/2 · v = 4,6/m_W i zbieżność na 3 rozdzielczościach: h = 0,4; 0,263; 0,196 (w jednostkach 1/m_W).
- **Dopisek A** (z raportu 41, §5.4): test spójności z Lean `sum_latticeMonopoleCharge_eq_zero`. Suma ładunków wszystkich kostek całej okresowej sieci ma być 0 (do 1e-12) dla wszystkich trzech definicji.
  - W przebiegach monopola z zamrożonym brzegiem ładunek kompensujący −1 musi siedzieć poza wnętrzem, w zamrożonym szwie.
  - W przebiegach par (torus okresowy) całkowite Q = 0.
- Rozszerzenie zadeklarowane przed przebiegiem, które **nie** wynika z raportu 39: w przebiegach par dopuszczalny jest też stan „anihilacja w toku”. Jest to sąsiednia para +1/−1 obecna w części definicji i nieobecna w innych.

## 1. What v2 tests and what it does not

- v2 re-tests the three items that failed in v1, with the corrected measurement rules. It does **not** re-test cards 04, 20 and 29; those passed in v1 and their v1 verdicts stand.
- A v2 PASS would mean the v1 failures were measurement-design failures (localization at face crossings, the torus wave return inside the window, an ill-conditioned deceleration statistic and a 2% box mismatch). A v2 FAIL would mean they were not.
- Every v2 threshold except the new torus-sum test was set **after** seeing the v1 results. The motion-test tolerances in particular use v1's h vs h/2 numbers (§4.3). This is a replication-with-corrections design, not a blind test of new physics.
- The limits of v1 §10 apply unchanged:
  - physics of 1972–74;
  - magnetic charge, α not derived;
  - spin 0 and no clock;
  - one mass anchor;
  - no Z boson;
  - the rest of the 86 points not covered.

## 2. Development before this freeze (declared)

1. Code paths were tested on N = 16 dev lattices: a monopole push (40 + 40 steps) and a pair (20 steps), with outputs in a scratch directory.
   - In those tests the full-torus sum was 0 to ~1e-15 for all three definitions.
   - The compensating −1 sat in the frozen seam (3 + 4 charged seam cubes).
   - The pair runs gave total Q = 0.
2. The checker was run on those dev outputs, renamed to protocol names, to exercise every code path. The numbers are meaningless.
3. The localization classifier was unit-tested on synthetic cases: equal, face-adjacent, diagonal, extra cube, missing cube, annihilating pair, separated pair.
4. Every protocol geometry got a 2-step initialization smoke test. All rc = 0; outputs were discarded and nothing was evaluated.

No v2 geometry has been evolved beyond 2 steps.

## 3. Runs (exact commands in `code/run_protocol_v2.sh`)

All runs use v = 0.4 unless stated otherwise, with λ/g² = 0.5, β = 4 and dt = 0.05. There are 4 parallel streams of 2 threads each.

| id | experiment | geometry and parameters | seed |
|---|---|---|---|
| V01a | monopole, smooth kick (no momentum) | N = 32; relax 600, free 1600, probes every 40 | 3001 |
| V01b | as V01a | N = 32 | 3002 |
| V01hot | monopole, noise kick 0.05 | N = 32 (localization rule reported only, as in v1) | 3003 |
| M1 | Lorentz push v = 0.2c | N = 24, v = 0.4 (h = 0.4/m_W); relax 600, free 400, probes every 10 | 4001 |
| M2 | Lorentz push v = 0.2c | N = 36, v = 9.2/35 = 0.262857…; relax 913, free 609, probes every 15 | 4002 |
| M3 | Lorentz push v = 0.2c | N = 48, v = 9.2/47 = 0.195745…; relax 1226, free 817, probes every 20 | 4003 |
| V08a | pair, D = 20 | 40 × 40 × 56 (L_min = 40); pre-relaxation 100, 1700 steps (T = 85), probes every 40 | 5001 |
| V08b | pair, D = 20 | 48 × 48 × 64 (L_min = 48); pre-relaxation 100, 1900 steps (T = 95), probes every 40 | 5002 |

- **M1–M3:** physical half-box (N − 1)/2 · v = 4.6/m_W, identical to 1e-15. Physical time t·v = 8.000, 8.004 and 7.996; the fits use the common window [0, 7.996]. Relaxation has the same physical length in all three.
- **Card 01** uses all eight runs.

## 4. Criteria

A card is FAIL if any criterion fails. Otherwise it is INCONCLUSIVE if any criterion is inconclusive or missing. Otherwise it is PASS.

### 4.1 Card 01 (+ addendum A)

Per run, over all free-evolution probes:

- **Integer:** max deviation from an integer of every cube charge (winding, seed charge, DeGrand–Toussaint), interior and full torus, ≤ 1e-9.
- **Q:** |Q − Q_exp| ≤ 1e-12 for each of the three definitions on the interior cubes. Q_exp = 1 for monopole runs, 0 for pair runs.
- **Torus sum (addendum A):** |Σ over all N³ cubes of the periodic lattice| ≤ 1e-12 for each definition. This is the numerical counterpart of Lean `sum_latticeMonopoleCharge_eq_zero`, with phases reduced to (−π, π] as `toIocMod`. The compensating charge outside the interior is reported (expected −1 in monopole runs).
- **Localization rule (replaces v1 "mismatch = 0").** Each probe must fall into one of these classes:
  - (a) the three sets of charged interior cubes are identical;
  - (b) for every sign, each definition has exactly one cube of that sign, and the cubes of different definitions are equal or share a face (centres differ by exactly 1 in one coordinate);
  - (c) pair runs only: annihilation in progress, i.e. every non-empty set is one face-adjacent +1/−1 pair and at least one definition is already empty.

  Any other probe is a violation; PASS requires 0 violations. The v1 counters (mismatch counts) are still recorded. V01hot: reported only.

### 4.2 Card 08

Per run:
- n₊ = n₋ at every probe; Gauss residual ≤ 1e-10; |ΔH|/H ≤ 1e-3.
- Annihilation (no charged cube from then on) at t_ann ≤ 120.
- **Window** W = [t_ann + 20, t_ann + L_min), which ends before the earliest wave return from the nearest periodic image (c = 1). Fewer than 5 probes in W makes the card INCONCLUSIVE.
  - In W: max e_max / e_max(0) ≤ 0.15 and min |Φ|/v ≥ 0.5. The position of that maximum relative to the collision point is reported.
  - At the last probe of W: fraction of the energy outside r = 8 of the collision point ≥ 0.85.
- After W: the largest e_max ratio and its position are reported without a threshold, to show any wave return.
- Norm balance: declared not applicable.

### 4.3 Motion test (M1, M2, M3)

- **Per run** (as v1 B-criteria, without the Laue check, because the box is small):
  - Gauss ≤ 1e-10; K/K_cov ∈ [0.95, 1.05];
  - v₀ (linear fit, first third) ∈ [0.180, 0.205] around the blind prediction u = P/E = v(1 − v²/2) = 0.196;
  - transverse drift ≤ 0.2 cells;
  - one +1 cube at every probe; E_c and r_half ratios ∈ [0.9, 1.1] (near-wall → INCONCLUSIVE);
  - |ΔH| ≤ 1e-3 E_static;
  - Peierls–Nabarro barrier or upper bound ≤ 0.02 E (v1 estimator).
- **Deceleration:** a_phys from the quadratic fit x_phys = x₀ + u t_phys + a t_phys²/2, with x_phys = v·x and t_phys = v·t, over the common physical window.
- **Box:** identical physical half-box (difference < 1e-9).
- **Convergence** for Q ∈ {v₀, a_phys, mean E_c ratio} with h1 > h2 > h3:
  - |Q(h2) − Q(h3)| ≤ tol, with tol = 0.005, 0.002 and 0.01 respectively;
  - and contraction: |Q(h2) − Q(h3)| ≤ |Q(h1) − Q(h2)|, or |Q(h1) − Q(h2)| ≤ tol/2.
  - A Richardson value assuming O(h²) is reported.
- **Origin of the tolerances (declared):** in v1 the quadratic fit gave a_phys = −0.0105 (h = 0.4) vs −0.0085 (h = 0.2). If the convergence is O(h²), the h2–h3 difference here is expected to be ≈ 0.0005, well inside 0.002. If the convergence is slower or the statistic noisy, the criterion can fail.

## 5. Decision rules

- The run is executed once. A crash makes the affected criteria MISSING, i.e. INCONCLUSIVE.
- Any re-run or change requires a declared v3 with a new FREEZE.
- No threshold or code changes after the start.

## 6. Code changes relative to v1 (probes only)

- **Monopole free-evolution probe, new field `v2`:**
  - sets of charged interior cubes for each definition, as cube centre and charge;
  - interior totals Q_wind, Q_seed, Q_lock;
  - DeGrand–Toussaint max deviation;
  - full-torus summaries for each definition: sum over all cubes, interior sum, outside sum, charged seam cubes.
- **Pair probe:** the same three sets and totals; the DeGrand–Toussaint charge (it was not recorded in v1 pair runs); `e_max_pos` and `e_max_r`, the position of the energy maximum relative to the collision point.
- No change to the initial data, evolution, relaxation, push, projection or tracking.

## 7. Reproduction

```
cd protokol_v2 && shasum -a 256 -c FREEZE_V2.sha256 && bash code/run_protocol_v2.sh
```

Outputs: `run_v2/out/*.json`, `run_v2/logs/*.log`, `run_v2/results_v2.json`, `run_v2/RESULTS_V2.md`.
