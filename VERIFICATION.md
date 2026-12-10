# Verification

The source, dependency and statement contracts for this package are in `verification/source.json`, `verification/lean-sources.json` and `verification/statements.json`. The snapshot checksum inventory is `verification/files.sha256`. [Verification report](VERIFICATION_REPORT.md) · [Mathematical scope](CORRESPONDENCE.md)

## Lightweight source checks

```sh
python3 verification/check.py
```

The Python check validates the payload inventory, hashes, source contracts and designated challenge placeholders. It checks the local companion arrangement without requiring access to any development repository. `verification/lean_lex.py` supplies lexical handling of Lean comments and strings for executable-source checks.

## Lean checks

```sh
bash scripts/verify.sh
```

The verification entry point performs the package's Lean checks on the toolchain selected by `lean-toolchain`. The statement consumer `verification/Check.lean` applies the actual library results at their recorded types and reports their transitive axioms. The permitted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. An explicit mathematical premise, such as Assumption 1.7 in Proposition 1.8, remains part of the theorem type and is documented separately in the correspondence.

## Comparator

```sh
bash scripts/verify-comparator.sh
```

The Comparator configuration under `comparators/` names five statements for Theorem 1.4, matrix identification, the two branches of Theorem 1.6, and Proposition 1.8. `Challenge.lean` writes out their quantifiers, hypotheses and conclusions using the definitions in `GLNSpde.Draft.Conditional`, `GLNSpde.Draft.MatrixModel` and `GLNSpde.Draft.Theorem16`. `Solution.lean` proves the same statements from the existing formalisation. Only the challenge has intentional theorem-proof placeholders. It is outside the default production build, and the solution does not import it.

Lean 4.35.0 includes `lake comparator`. Its supported sandbox requires Linux and Bubblewrap with usable user namespaces. The checker builds and exports both modules, compares the statements, enforces the permitted-axiom list and checks the proof export with Lean's kernel. Bundled independent checkers can be selected by the package's extended configuration or script option. Consult the script for the exact invocation supported by this package.

The normal project build, statement/axiom inspection, ordinary kernel replay and Comparator each provide different evidence. The completed historical results and their binding to the packaged sources are recorded in [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md). That report does not claim a new clean build of the packaged dependency arrangement.
