# GL_N(C) Brownian motion and stochastic PDE on entire functions

A Lean formalisation of Theorems 1.4 and 1.6 and the conditional Proposition 1.8 of Assiotis and Mirsajjadi, *GL_N(C) Brownian motion and stochastic PDE on entire functions*, arXiv:2605.06429v1. [Paper](https://arxiv.org/abs/2605.06429v1)

The GL model has a unique Feller diffusion family on an enhanced positive configuration space, obtained as a limit of scaled squared singular values. Its reverse characteristic polynomials converge on continuous entire-function paths to a Markov process solving an SPDE. Strictly positive, strictly ordered initial configurations give the particle ISDE and the Brownian Gibbs property in logarithmic coordinates. Theorem 1.6 gives the Rider–Valkó and dynamical Cauchy entire-function limits and their equilibrium laws. Proposition 1.8 gives the dynamics of reciprocal Cauchy zeros under its explicit simple-zero and nonexplosion assumption.

| Paper result | Main Lean declaration | Scope |
| --- | --- | --- |
| Theorem 1.4 | `GLNSpde.theorem14_proved` | All real drift parameters, enhanced path limit, strict-start ISDE and Gibbs, entire SPDE, and decay to 1 for negative drift. |
| Matrix model | `GLNSpde.finiteGLMatrixIdentification_proved` | Actual squared-singular-value path law with quarter-time and exponential edge scaling. |
| Theorem 1.6 | `GLNSpde.theorem16_proved` | All real Rider–Valkó parameters and all complex Cauchy parameters for dynamics. The equilibrium restrictions are `ν>−1` and real `s>−1/2`. |
| Proposition 1.8 | `GLNSpde.proposition18_proved` | Reciprocal-zero ISDE and first-coefficient equation, conditional on Assumption 1.7. |

The signed Gaussian factor, equilibrium kernels and finite Cauchy formulas use the mathematical corrections recorded in [CORRECTIONS.md](CORRECTIONS.md). [CORRESPONDENCE.md](CORRESPONDENCE.md) gives every numbered result's coverage and the relevant unnumbered claims. The general diffusion-bridge statements are partially formalised. Proposition 3.2 and Conjecture 1.9 are outside the proved results.

## Build

Install Lean using [elan](https://github.com/leanprover/elan). The selected toolchain is Lean 4.35.0. Public dependencies are pinned by `lake-manifest.json`, and the required companion sources are bundled as local Lake packages under `vendor/`.

```sh
lake exe cache get
lake build
```

The root modules are `GLNSpde.lean` and `GLNSpdeISDE.lean`. The mathematical source is under `GLNSpde/`. See [DEPENDENCIES.md](DEPENDENCIES.md) for the package layout.

## Verify

```sh
python3 verification/check.py
bash scripts/verify.sh
bash scripts/verify-comparator.sh
```

The lightweight Python command checks the source inventory and recorded contracts. The shell scripts perform Lean verification and require the pinned toolchain. Comparator runs require Linux and Bubblewrap with user namespaces. The five main-result challenges have intentional theorem-proof placeholders confined to their challenge file. Matching solutions use the proved library declarations.

[VERIFICATION.md](VERIFICATION.md) describes the checks and their requirements. [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md) records the checks completed on this source package and the scope of the historical Comparator, kernel and axiom evidence.

## Licence

This project is licensed under the [Apache License 2.0](LICENSE). Included third-party source retains its applicable licences and notices. See [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).

[Citation](CITATION.cff) · [Mathematical references](REFERENCES.md)
