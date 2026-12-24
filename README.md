# Torus Physics · SEED v4.0

**Szymon Fiedorowicz · Software version 4.0.0 · Lean 4.37.0-rc1 + Mathlib**

Can a readout return to its starting value while the underlying state has changed? Start with a pair of complex amplitudes `(1, 0)`. Apply the reversible step `Q(π/n)` repeatedly, with `n` a positive integer. After `n` steps the dial has returned, but the pair is `(−1, 0)`. The pair first returns after `2n` steps.

These claims have short proofs in [the sampling module](SeedCore/L1_AxisSamplingAndDimension.lean#L95-L153). Look for `sample_dial_return_iff`, `sample_period_shift` and `sample_pair_return_iff`. For the assumptions that select the family of steps, see [`stronger_E140` and `exchange_iff`](SeedCore/L0_SU2Characterization.lean#L76-L158).

The wider project asks which mathematical structures and laws of physics can be derived from one rule. That question remains open. Lean checks the propositions in these files under their stated hypotheses. A model of a physical system also needs assumptions and empirical tests.

## What this version contains

| Scope | Contents |
| --- | --- |
| [Frozen Lean project](freeze/SEED_v4_0_LeanCore.tar.gz) | 146 files including 141 local Lean modules. All 146 are also present as ordinary files here. |
| [Core](SeedCoreV2.lean) | 100 direct imports. The [L7 certificate](SeedCore/L7_UnifiedArchitectureV4.lean#L171) reaches 99 core modules in L0–L7. [L8](SeedCore/L8_LegacyCompat.lean) is a separate compatibility adapter. |
| [Catalogue](freeze/SEED_v4_0_portal_manifest.json.gz) | 4,593 public results (4,573 theorems and 20 lemmas), 8,112 direct edges between them and 3,609 portal cards. Generated helpers are excluded from this public count. |
| [Axiom check](verify_seedcore_v2.sh) | No local axioms and zero `sorryAx`. The only permitted dependencies on axioms are `propext`, `Classical.choice` and `Quot.sound`. |
| [Numerical records](numerics-public/) | Six protocols, 1B–6B. Each has a protocol, a code checksum list, a run checksum list, a result JSON and a report. Some records are in Polish. |

**Two explicitly open goals** appear in the [v4.0 registry](SeedCoreV2Registry.lean#L6242-L6264).

1. [`NonlinearCoupledContinuumGate 1`](SeedCore/L6_NonlinearCoupledContinuumGate.lean#L88) concerns the nonlinear coupled continuum problem at `q = 1`. The neutral witness at `q = 0` uses different data.
2. [`Nonempty LocalizationCandidate`](SeedCore/L6_LocalizationCriterion.lean#L113) requires a witness for the stronger localization criterion. [`Standing.literal_gate`](SeedCore/L6_StandingModes.lean#L1163) satisfies a weaker condition. The manifest records `physicalBindingProved = false`.

The registry lists two formal targets. Other physical questions, including the universal claim, also remain open.

## Check this copy

Work from the root of a clean checkout or an extracted **full distribution**. Keep extra files outside it. Check the SHA-256 of your download against a separately obtained digest when available. The included checksums test consistency within this copy.

### 1. Check files and observations offline

Use Python 3.9 or newer. The checker uses only the standard library.

```sh
python3 -I -B scripts/check_release.py
```

This checks [SHA256SUMS](SHA256SUMS), the archived sources, the canonical manifest, the import and axiom records, all 30 distributed numerical files and the six recorded observations. It reports separately which original digests can be matched. This step does not run Lean or a simulation.

### 2. Build the Lean project and replay its proofs

Use a Unix-like environment with Bash, Git, Python 3, `grep`, `xargs` and [Elan](https://lean-lang.org/install/). The [toolchain](lean-toolchain) and nine [external revisions](lake-manifest.json) are pinned. The first run needs access to those dependencies or a matching local cache. If needed, prepare the Mathlib cache with `lake exe cache get`. Keep the pinned versions.

```sh
./verify_seedcore_v2.sh
```

The verifier selects the three required targets, treats warnings as errors, checks the local import closure and axiom dependencies, and runs `leanchecker -v` on each of the 141 local modules. The verifier counts generated declarations too. To limit parallel replay on a smaller machine, run `JOBS=2 LEAN_NUM_THREADS=2 ./verify_seedcore_v2.sh`.

The name `verify_seedcore_v2.sh`, the Lake package label `SeedStarter` and some earlier target names are retained from the frozen build. Use the command above. The default `lake build` target references other project files outside this distribution.

### 3. Compare the catalogue with the compiled environment

```sh
python3 -I -B scripts/check_release.py --from-lean
```

This additional check uses the [frozen exporter](scripts/export_seed_portal_manifest.py) to read the existing Lean build. It compares modules, theorem names and types, proof dependencies, symbols, registry references, open claims and cards with the distributed manifest. It uses the original numerical digests as references and the distributed files for the six observations. It does not claim to recover withheld text.

## What the numerical evidence says

The numerical records are linked to proofs by topic. Each protocol has its own assumptions, thresholds and limits. The checksum lists also name underlying simulation inputs and outputs that are outside this distribution. Running the Lean verifier does not rerun those simulations.

- [1B recorded FAIL](numerics-public/39_RAPORT_WYNIKI_PRZEBIEGU_MONOPOL.md#L14-L21). One criterion allowed zero inconsistent probes. Ten of 306 were inconsistent. The report retains the other failures too.
- [6B passed its technical checks](numerics-public/89_RAPORT_6B_MAGNETISM_REDSHIFT.md#L25) while [the physical conclusion in Part II remained INCONCLUSIVE](numerics-public/89_RAPORT_6B_MAGNETISM_REDSHIFT.md#L302-L323).

### Original and distributed bytes

[Freeze list 147](freeze/147_SEED_V4_0_FREEZE.sha256) preserves the 182 original digests and their archival paths. [The copy map](freeze/NUMERICS_PUBLIC.json) gives both SHA-256 values, sizes and changed line numbers for each numerical file. For this distribution, **169 of 182** original digests can be checked directly.

| Original entries | How to check them |
| --- | --- |
| 146 project files | Compare the files here with the original tar archive and the source inventory. |
| 3 archive and manifest entries | Check the two compressed files and the decompressed manifest. |
| 20 numerical originals | Compare their bytes directly. All six result JSON files are unchanged. |
| 10 numerical descriptions | Use the separate distribution hashes. Private storage identifiers, folder and device labels and internal correspondence or attribution were removed. All 62 cited report lines retain their original bytes and positions. |
| 3 working records | Only the original digests are retained for the internal report, patch and build log. |

The full original 182-entry check needs the original records. The frozen exporter's own `--check` mode also needs all 30 original numerical files. Substituting edited Markdown would correctly fail that check. Use the checks above for this distribution.

## Citation and reuse

Cite Szymon Fiedorowicz, *Torus Physics: SEED v4.0*, software version 4.0.0. See [CITATION.cff](CITATION.cff).

The [license map](LICENSE) assigns [Apache-2.0](LICENSE-APACHE) to original software and build configuration, and [CC BY 4.0](LICENSE-CC-BY-4.0) to original documentation and data. A file's license follows its content inside an archive. External dependencies retain their own licenses.

