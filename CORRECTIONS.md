# Corrections, proof formulations and limits

The comparison is with Assiotis–Mirsajjadi, *GL_N(C) Brownian motion and stochastic PDE on entire functions*, arXiv:2605.06429v1. The identifiers below distinguish printed issues, proof formulations and limits of formalised scope. The Lean declarations retain their original names. [Pinned paper](https://arxiv.org/pdf/2605.06429v1) · [Correspondence](CORRESPONDENCE.md)

## C01 — Signed Gaussian factor

**Location.** §1.1, the signed Hadamard factorisation preceding Definition 1.2, and §3.4's alternative enhanced evolution.

**Printed issue.** With `δ` defined as the uncentred square-mass coordinate, the displayed exponent has coefficient 1 on `δ−Σ(xᵢ⁺²+xᵢ⁻²)`.

**Formulation.** The exponent uses `(δ−Σ(xᵢ⁺²+xᵢ⁻²))/2`. For even `N`, scaled finite particles equally split between `+1/√N` and `−1/√N` give `(1−z²/N)^(N/2)→exp(−z²/2)` and enhanced limit `(0,0,0,1)`. Coefficient 1 instead gives `exp(−z²)` at that state. The unparametrised image of the entire class agrees after reparametrising the printed square mass by `(δ+Σxᵢ²)/2`.

**Implementation and effect.** `GLNSpde.Draft.signedProduct (1/2)`, `signedCanonicalHomeomorph` and `signedEmbedding_tendsto_iff_compact_polynomial` preserve finite square-mass convergence. This fixes the enhanced initial-state interpretation in Theorem 1.6 and the logarithmic derivative in Proposition 1.8. The signed entire carrier as a set is equivalent to the printed one. [Definitions](GLNSpde/Draft/States.lean) · [Canonical correspondence](GLNSpde/Entire/SignedCanonical.lean)

## C02 — Physical Rider–Valkó equilibrium scale

**Location.** §1.1, the inverse Bessel kernel preceding Definition 1.5, Theorem 1.6 (19), and §3.1.

**Printed issue.** The displayed inverse Bessel kernel does not identify the equilibrium of the physical dynamics (13) with immigration `1/2` after division by `N`.

**Formulation.** The physical kernel is `4/(xy) K_Bes,ν(4/x,4/y)`, including the removable diagonal. The finite physical inverse-Laguerre weight is `exp(−1/x)`. Taking reciprocals yields the Laguerre weight `exp(−λ)`, whose hard-edge scaling gives `4/(x/N)`.

**Implementation and effect.** `GLNSpde.Draft.inverseBesselKernelPhysical`, `riderValkoISDEEquilibriumKernelBridge_native` and `theorem16RiderValko_nativeScaleFour` identify the actual law. `theorem16RiderValko_scaleEight_false` and `theorem16Proposed_scaleEight_false` record the failure of the historical scale-eight comparison proposition. That scale-eight candidate and the kernel printed in the GLN paper are separate expressions. Dynamics and the equilibrium range `ν>−1` are preserved. [Kernel](GLNSpde/Draft/Theorem16.lean) · [Comparison](GLNSpde/Entire/RiderValkoISDEApprovedNormalization.lean)

## C03 — Hua–Pickrell kernel parity and prefactor

**Location.** §1.1, the real Hua–Pickrell kernel before Definition 1.5 and its use in (20).

**Printed issue.** Both displayed Bessel factors depend only on `1/|x|`. The odd factor lacks its sign, and the common prefactor is half the value from the hypergeometric kernel.

**Formulation.** Multiply the factor of order `s+1/2` by the sign of its own argument and double the common prefactor. At `s=0`, the printed diagonal is negative on the negative half-line. The corrected expression agrees with the hypergeometric kernel of Borodin–Olshanski, Theorem 2.1, and has inverse-sine intensity `1/(πx²)`.

**Implementation and effect.** `GLNSpde.Draft.huaPickrellKernelFromOrbital` and `huaPickrellISDEEnhancedEquilibrium_stateLaw` identify the corrected DPP, including its diagonal. Theorem 1.6 uses this real equilibrium for `s>−1/2`. [Kernel definition](GLNSpde/Draft/Equilibrium.lean) · [Static law](GLNSpde/Entire/HuaPickrellISDEStaticLift.lean)

## C04 — Finite Cauchy drift and bracket

**Location.** Proposition 3.1, (62)–(64).

**Printed issue.** The finite drift has the wrong sign on its `1/N` constant term and omits `z⁴` from the last second-derivative correction. Its finite bracket places the additive correction inside the divided difference.

**Formulation.** The corrected terms are `+z²f/N` and `−z⁴f″/N²`. The additive bracket density is `2zw/N² Σᵢ Pᵢ(z)Pᵢ(w)` outside the divided difference, where `Pᵢ` is the polynomial with factor `i` deleted. It is symmetric and may be nonzero on the diagonal. At rank one the corrected drift preserves degree at most one, as required by the actual reverse polynomial.

**Implementation and effect.** `hp_scaled_polynomial_drift`, `hp_scaled_polynomial_covariation` and `hp_finite_polynomial_covariation_diagonal` prove polynomial identities through all spectral zeros and diagonals. The limiting SPDE coefficients (17)–(18) remain those printed in Theorem 1.6. [Finite polynomial proof](GLNSpde/Finite/HPPolynomial.lean)

## C05 — Finite GL generator, corner size and scalar identity

**Location.** §2.1, proof of Proposition 2.1 after (25), the definition of the adjacent corner link, and the proof of Proposition 2.3.

**Printed issues.** The scalar generator's first-order term omits `x`. The Haar unitary used to conjugate an `(N+1)`-row must have size `N+1`. The upper-tail scalar identity has an incorrect minus sign.

**Formulations.** The scalar drift is `(1+θ/2−N)x∂x`. The adjacent corner comes from the rank-`N+1` unitary orbit. The scalar upper-tail identity has a plus sign, or equivalently uses a minus sign with the lower tail.

**Implementation and effect.** `glFiniteDrift_eq_DoobCorrection`, `glHaarCornerLaw_eq_glClosedOrbitalLink` and `glLognormalDensity_intertwining_scalar` give the corrected calculations. The finite dynamics, Haar consistency and main enhanced path limit have their stated mathematical scope. [Finite link](GLNSpde/Finite/ClosedOrbitalLink.lean)

## C06 — General bridge tangencies and wall separation

**Location.** Assumption 2.9 (28), Lemma 2.14 and Proposition 2.15.

**Printed issue.** Nullity of the intersection of the upper- and lower-wall tangency events does not establish nullity of the boundary of the joint strict-avoidance event. Pair tangencies also enter. Fixed-time strict order alone does not supply strict exterior wall separation on a whole random resampling window.

**Proof formulation.** The Brownian specialisation proves separate wall and pair tangency nullity and positive avoidance. The GL limit obtains simultaneous all-time order first, through Proposition 2.5. `exponentialBrownianGibbs_of_weak` then transfers the resampling identity under enhanced path convergence and those stronger supplied hypotheses.

**Implementation and effect.** `bridges_tangencyFree_ae`, `tendsto_condBridgeStrictAvoidance_integral`, `proposition25_strict` and `proposition216_exponentialBrownianGibbs` prove the actual GL Gibbs conclusion. The general arbitrary-diffusion versions of Propositions 2.13 and 2.15 and Lemma 2.14 remain partial. [Bridge proof](GLNSpde/Finite/LogBridgeAvoidanceIntegrals.lean) · [GL Gibbs](GLNSpde/Entire/PositiveGLGibbsExteriorProposition216.lean)

## C07 — Logarithmic Itô calculation and spectral scaling

**Location.** Proposition 2.17 (46), Proposition 2.19 proof (55), and the finite logarithmic derivative after (56).

**Printed issues.** Equation (46) has a second `dt` inside the common drift bracket. In (55), the diagonal bracket contributes `+z²f″/(2f)`, which must cancel the corresponding negative drift term. Its final line uses `gl` where `ψ=f′/f` is required. The finite sum after (56) must use `xᵢ^(N)/N`.

**Formulation and justification.** The GL drift is integrated once. The normalised logarithmic drift is `θzψ/2−z²ψ²/2`, and its spectral derivative is the Burgers drift in (53). Rank-normalised particles give the logarithmic derivative of the actual finite reverse polynomial.

**Implementation and effect.** `proposition217_proved`, `glLogarithmicDrift_eq_normalized` and `proposition219_proved` give (46) and (53)–(54) at their intended coefficients. Theorem 1.4 is preserved. [Logarithmic proof](GLNSpde/Entire/GLFiniteLogarithmicMartingales.lean)

## C08 — Long-time trace proof

**Location.** §2.5, integrating-factor stochastic integral after (60).

**Printed issue.** The stochastic integrand requires `exp(−sθ/2)`, matching the factor on the left.

**Alternative proof.** The formal proof uses the finite discounted-trace maximal bound and passes to the enhanced path limit. It gives almost-sure boundedness of the discounted trace and decay of the trace for `θ<0`, followed by locally uniform almost-sure convergence of the entire function to 1.

**Implementation and effect.** `glBoundaryDiscountedTrace_ae_bounded`, `glBoundaryTrace_ae_tendsto_zero` and `glBoundaryEntirePath_ae_tendstoUniformlyOn_constantOne` imply the convergence in law of Theorem 1.4. The displayed infinite trace martingale is not a separately exported result. [Long-time proof](GLNSpde/Entire/GLBoundaryLongTime.lean)

## C09 — Signed ranks and contour drift

**Location.** §3.2 (66), the final equilibrium reference in §3.2, and §3.3 before (70).

**Printed issues.** The negative enhancement ranks are nonnegative magnitudes, whereas (21) uses signed negative points. The equilibrium reference is (20). Section 3.3 uses Assumption 1.7. Its first contour drift display needs the exterior `z` on both derivative terms.

**Formulation and justification.** `signedEmbedding` and `signedParticle` convert the negative magnitude row with an explicit minus sign. The residue test integrates `z dψ(z)`, so the drift retains that factor before integration by parts.

**Implementation and effect.** `HuaPickrellContourDrift`, `signedEmbedding` and `proposition18_proved_contours` retain the exact signed reciprocal equation under Assumption 1.7. The SPDE and the conditional proposition keep their stated scope. [Contour drift](GLNSpde/Entire/HuaPickrellContourDrift.lean)

## C10 — Removing signed square-mass excess

**Location.** §3.3, the estimate following (74).

**Printed issue.** The supremum of a sum need not equal the sum of the suprema. The uniform tail estimate also requires an argument.

**Alternative proof.** Pointwise square summability gives the required normalised prefix-sum convergence. The square-mass coordinate dominates the square, so dominated convergence applies to its time integral. Stopped martingale estimates give convergence in probability and an appropriate subsequence.

**Implementation and effect.** `tendsto_timeIntegral_hpPositivePrefixSum_sq_div` and `ae_hpSquareMass_all_timeIntegrals_eq_zero_of_enhanced_dyadic` eliminate the surplus in time. This proves the conditional dynamics of Proposition 1.8 without an added uniform-tail assumption. [Square-mass argument](GLNSpde/Entire/HuaPickrellSquareMassRemoval.lean)

## C11 — Locally uniform product convergence

**Location.** §1.1 immediately before Definition 1.5.

**Printed issue.** Uniform convergence throughout `ℂ` is too strong for general finite polynomial approximants and nonpolynomial entire limits. A globally bounded difference would be constant by Liouville's theorem, and normalisation at zero makes that constant zero.

**Formulation.** Convergence is uniform on every compact subset of `ℂ`. The signed product uses the strict cutoff `|x|>(k+1)⁻²`, a zero-based reindexing of the printed sequence.

**Implementation and effect.** `huaPickrellISDEEntireEquilibrium_cutoffProductGraph` identifies the literal finite point-set products with the entire equilibrium on the same sample. The compact-open topology in Theorem 1.6 is exactly this convergence. [Cutoff proof](GLNSpde/Entire/HuaPickrellPrincipalProduct.lean)

## S01 — Limits of formalised scope

The actual GL Brownian Gibbs result is proved. The arbitrary-diffusion bridge framework remains partial as described in C06. Proposition 3.2, including the all-real Ornstein–Uhlenbeck parameter and deterministic PDE uniqueness, is unformalised here. Its alternate square-mass evolution is consistent with the Gaussian factor in (76) when C01 is used. Conjecture 1.9 remains open. The fixed-time signed principal trace uses the specified cutoff sequence and does not give a simultaneous dynamic principal-value equation. The Ahn process-law comparison, the standalone sine-law identification and general bare-SPDE uniqueness are outside the proved scope. [Full correspondence](CORRESPONDENCE.md)
