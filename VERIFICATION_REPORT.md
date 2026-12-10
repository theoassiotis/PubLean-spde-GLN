# Verification report

The mathematical scope is Theorems 1.4 and 1.6 and Proposition 1.8 of Assiotis–Mirsajjadi, *GL_N(C) Brownian motion and stochastic PDE on entire functions*, arXiv:2605.06429v1, with the formulas and qualifications in this package's correspondence and corrections. Proposition 1.8 retains Assumption 1.7. [Paper](https://arxiv.org/abs/2605.06429v1) · [Correspondence](CORRESPONDENCE.md) · [Corrections](CORRECTIONS.md)

## Historical Comparator and kernel evidence — 6 December 2026

The historical sandboxed `lake comparator` run returned exit 0 for all five declared targets. It checked statement agreement, the permitted-axiom policy and Lean kernel acceptance. The extended `--paranoid` invocation also returned exit 0. Its proof export was accepted by Lean paranoid, lean4lean, nanoda, con-leche, con-ron and the default Lean kernel. lean4lean reported 101,938 declarations, and con-leche and con-ron each reported 101,941 declarations. The five solution axiom probes listed only `propext`, `Classical.choice` and `Quot.sound`. The ordinary solution kernel replay returned exit 0. [Comparator verdict](verification/evidence/comparator.txt) · [Extended verdict](verification/evidence/comparator-paranoid.txt) · [Axiom probes](verification/evidence/solution-axioms.txt)

The ordinary historical project build, including the additional receiving checks, passed 6,677 jobs with exit 0. It used Lean 4.35.0, compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Existing linter diagnostics were replayed. Earlier sandbox launcher attempts failed before a proof verdict. Those unsuccessful setup outcomes are retained alongside the successful runs. [Build evidence](verification/evidence/project-build.txt) · [Sandbox setup outcomes](verification/evidence/sandbox-preflight.txt)

The public evidence files are concise excerpts of the retained historical logs. Source-identifying paths and development metadata are excluded. The source binding records the checksums of the retained historical evidence records and available full logs, the public excerpt checksums, the executable-source correspondence, and the necessary change from Git companion dependencies to bundled local packages. The checked mathematical definitions, theorem types, proofs, challenge statements and Comparator axiom policy are preserved. [Source binding](verification/evidence/source-binding.json) · [Source record](verification/source.json) · [Statement record](verification/statements.json)

## Packaged-source checks — 10 December 2026

Completed lightweight checks cover executable-token preservation for all 3,333 Lean files, including non-comment layout and comment newline positions, local companion paths and import completeness, public dependency pins, the exact five challenge and solution signatures, isolated challenge placeholders, file inventory and hashes, documentation links and prohibited material. The results are recorded in the source-binding evidence. Static dependency checks cover source availability and path consistency. They do not establish successful Lake elaboration or compilation of the bundled configuration.

## Clean Cloud build — 10 December 2026

The tested source commit is `466239f1e8fcc7c531630b15d72a062d21fbd222`. A fresh remote checkout was built on Linux x86_64 with Lean 4.35.0, compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and `LEAN_NUM_THREADS=2`. The toolchain and all dependency revisions are unchanged. Every required companion source came from the distribution. No project or companion compiled artifacts were seeded. Public dependency sources were copied at their exact pins, with standard public caches enforced read-only by the build sandbox.

| Command | Exit status | Seconds |
| --- | ---: | ---: |
| `lake exe cache get GLNSpde.lean GLNSpdeISDE.lean` | 1 | 37.675 |
| `lake --no-cache build` | 0 | 3977.716 |
| `lake --no-cache build CheckpointChecks +Solution` | 0 | 33.843 |
| `lake env lean verification/Check.lean` | 0 | 5.069 |
| `python3 -B verification/check.py` | 0 | 18.2 |

The ordinary build reported: Build completed successfully (6658 jobs). The additional receiving checks and solution module reported: Build completed successfully (6676 jobs). Existing diagnostics were retained. The statement consumer elaborated the recorded examples and printed the transitive axioms of all five solution exports and three main library exports. Each report listed only `propext`, `Classical.choice` and `Quot.sound`. This was ordinary Lean elaboration and axiom inspection, not a standalone kernel replay.

The selective cache-download step failed with HTTP CONNECT 403 responses; it is not recorded as a successful fetch. The successful build used the exact pinned public caches with read-only access. An earlier checkout of `b3babd7b0dfaa1017756b4ce6b1d0c5b0242fb09` stopped before Lean compilation because Lake rejected the JSON spelling of two hyphenated package identifiers. Quoting those identifiers in four manifests resolved the configuration error. An intervening build of the corrected source exhausted its isolated filesystem and returned exit 1; it supplied no successful build verdict. The fresh retry used the read-only cache arrangement above. No Lean source, mathematical statement, proof or dependency revision changed.

The source inventory, five exact statement contracts, isolated challenge placeholders and local companion/import checks passed before and after compilation. Tracked source files were unchanged by the build. Post-build checks also confirmed the declared Lean search paths, the pinned public source revisions, and byte equality of all 3,333 Lean files with the recorded source contracts. [Build record](verification/evidence/cloud-build.json) · [Command results](verification/evidence/cloud-build.txt) · [Statement and axiom output](verification/evidence/cloud-statement-axioms.txt)

Comparator, standalone proof-export replay and independent kernel checkers were not rerun for this build. Their historical results above retain their original source binding and qualifications. No GitHub Actions workflow was used. Compilation checks the implemented statements; the paper correspondence and explicit mathematical premises remain those in CORRESPONDENCE.md and CORRECTIONS.md.
