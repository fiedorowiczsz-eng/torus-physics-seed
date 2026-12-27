# Torus Physics · SEED v5.0

This distribution of the Lean 4 model contains the sources frozen at integration 9.6, separate integration tests and six sets of numerical records. Start with the [architecture theorem](SeedCore/V5/UnifiedArchitectureV5.lean#L43) and its explicit hypotheses. It joins 42 statements. The statements retain their own models and input conditions. The theorem does not supply a single physical trajectory meeting all of them.

| Scope | Lean modules | Named results |
| --- | ---: | ---: |
| Production | 1,850 | 17,496 |
| Integration tests | 60 | 1,005 |
| Combined | 1,910 | 18,501 |

The 17,496 production results consist of 17,476 theorem declarations and 20 lemmas. The [core](SeedCoreV2.lean) imports 1,809 modules directly, including 1,709 additions since v4. The catalogue has 16,512 cards. The tests and compiler-generated declarations are excluded from the production figure. [Wave96Tests.Coverage](tests/Wave96Tests/Coverage.lean) reaches the other 1,909 local modules. The 16,512 cards in the versioned export describe this code independently of which version is live on the website.

## Open questions

The [registry](SeedCoreV2Registry.lean#L6244-L6265) retains two goals.

- `NonlinearCoupledContinuumGate 1` requires a nonlinear coupled continuum limit at charge 1. A neutral example cannot settle it.
- `Nonempty LocalizationCandidate` requires the stronger localization condition. `Standing.literal_gate` uses a weaker one. The catalogue records `physicalBindingProved = false`.

The field equations, metric and atomic model enter under stated hypotheses. Deriving all physics from the primitive rule remains a research aim. The B9 workstream and subsequent detector studies are outside the freeze.

## Verify the files

Use Python 3.11 or later with the standard library. Work from a clean checkout or an extracted distribution. Keep extra files outside the source directory. Verify the archive digest against a separately obtained reference. An internal digest cannot establish authorship.

```sh
python3 -I -B scripts/check_release.py
python3 -I -B scripts/verify_lean.py --plan
```

The first command checks the exact file list, every distributed digest, the mapping into the original freeze, numerical conclusions, source headers and the import graph. The second checks that a build order exists. Neither runs Lean. Counts of source headers are cross-checks for these fixed sources.

The [freeze index](freeze/SEED_V5_0_FREEZE.sha256) has 1,949 entries. This checkout reproduces 1,935 exactly. These comprise 1,855 production files, 60 test files and 20 numerical records. The remaining entries cover ten original descriptions with privacy edits and four transport digests. The [copy map](freeze/NUMERICS_PUBLIC.json) identifies the changed lines and both digests. The six result JSON files are unchanged.

If supplied, keep these three original companion files together outside the checkout. Two are the original source transports. The catalogue has digests for both its compressed and expanded bytes.

- `SEED_v5_0_LeanCore.tar.gz`
- `SEED_v5_0_ExternalTests.tar.gz`
- `SEED_v5_0_portal_manifest.json.gz`

```sh
python3 -I -B scripts/check_release.py --archives ../companions
```

This additionally checks both archive member sets and all four transport digests, giving 1,939/1,949. The ten private originals are excluded.

## Compile and replay

Use Git, the pinned [Lean toolchain](lean-toolchain), and trusted builds of the nine [external packages](lake-manifest.json). With [Elan](https://lean-lang.org/install/) and network access, a standard way to obtain the dependencies is `lake exe cache get` from the source directory. Keep the pinned dependency revisions. You can instead supply a prepared Lake packages directory with `--packages PATH`. The script checks the Git revisions. The standard library and compiled dependencies must come from a trusted source.

```sh
python3 -I -B scripts/verify_lean.py --build ../fresh-seed-v5 --replay
```

The destination must be new and outside the checkout. Allow several hours and space for Mathlib and the project. This single-worker route uses Lean directly with warnings as errors, compiles all 1,910 modules in import order and inspects 54,742 declaration entries including generated helpers via `collectAxioms`. It rejects local axioms, placeholders and dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. With `--replay` it also checks the exact set of modules and exit status of `leanchecker -v`. It does not rebuild or separately replay Mathlib. For a trusted existing project library, `--audit-objects PATH` replaces `--build PATH`. That mode cannot establish that the sources produced those objects.

For a Lake build of the production modules only, the three targets are explicit.

```sh
lake --keep-toolchain --no-cache --wfail build SeedCoreV2 SeedCoreV2Registry SeedCoreV2PortalIndex
```

The default Lake target refers to files outside this release. The archived `verify_seedcore_v2.sh` is an incremental integration tool which needs the preceding 9.5 objects and does not run kernel replay. It is included to preserve the original bytes. Use the commands above for a fresh checkout.

## Numerical evidence and limits

Six protocols (1B–6B) account for [30 files](numerics-public/). They report simulations and record checksums for other inputs and runs. Those underlying data are not all included. Neither the file checker nor a Lean proof reruns a simulation.

- [1B](numerics-public/39_RAPORT_WYNIKI_PRZEBIEGU_MONOPOL.md#L14-L21) recorded FAIL, including ten inconsistent probes among 306 where the allowed number was zero.
- [6B](numerics-public/89_RAPORT_6B_MAGNETISM_REDSHIFT.md#L302-L323) passed its technical checks. The physical result of part II stayed INCONCLUSIVE.

## Attribution and reuse

Cite the software version you checked using [CITATION.cff](CITATION.cff). The [previous public version](https://doi.org/10.5281/zenodo.25612340) is v4.0.0. The [concept record](https://doi.org/10.5281/zenodo.25612339) covers the version series.

[Apache-2.0](LICENSE-APACHE) applies to original code and build configuration. [CC BY 4.0](LICENSE-CC-BY-4.0) applies to original documentation and data. See [LICENSE](LICENSE) for the scope of each. Dependencies retain their own terms.
