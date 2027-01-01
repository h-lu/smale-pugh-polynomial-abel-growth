# Bounds and growth for closed solutions of polynomial Abel equations

[![Lean official verification](https://github.com/h-lu/smale-pugh-polynomial-abel-growth/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/smale-pugh-polynomial-abel-growth/actions/runs/52317592276)

**Formalization scope:** Theorem 1.1, Corollary 1.2, and Theorems 1.3–1.6: six principal targets passed official verification. Corollary 1.2 is conditional on (P); Theorem 1.6 is a local, not global, cubic maximum. [official run](https://github.com/h-lu/smale-pugh-polynomial-abel-growth/actions/runs/52317592276).

**Haibo Lu · Shanghai Institute of Technology · 28 December 2026**

[Read the paper (43 pages)](smale-pugh.pdf) · [Supplement (5 pages)](supplement.pdf) · [Complete reproducibility package](smale-pugh-complete.zip)

**Published preprint:** [Zenodo DOI 10.5281/zenodo.25700145](https://doi.org/10.5281/zenodo.25700145) · [Hexagon 2612.09712v1](https://hexagonmath.org/2612.09712v1).

## The problem and why it matters

The polynomial Smale–Pugh problem asks how many isolated real closed solutions of a scalar nonautonomous Abel equation are possible when the time coefficients have bounded polynomial degree:

$$
x'=A(t)x^3+B(t)x^2,\qquad x(1)=x(0),\qquad \deg A,\deg B\le d.
$$

Let $T(r)$ be the return map for the initial condition $x(0)=r$, defined on the entire open interval of real initial values whose trajectories stay finite on $[0,1]$. Write $H_{\mathbb P}(d)$ for the supremum of the number of **distinct isolated** fixed points of $T$ over all real polynomial pairs of degree at most $d$, including the origin if isolated. A center, on which the return map is the identity, contributes zero. Write $H_+(d)$ for the positive count and $H_{\mathrm{pl}}(D)$ for the planar Hilbert number in degree at most $D$.

Two questions are fundamental: is there a bound for every fixed degree, independent of coefficient sizes and amplitudes, and how quickly can the maximum grow with degree? A finite bound for fixed degree is compatible with growth faster than every fixed power of the degree. This paper connects those questions to planar polynomial dynamics and gives sharp cubic results in a full neighborhood of an explicit center.

## Main results

### 1. Unconditional comparison with planar Hilbert numbers (Theorem 1.1)

For integers $r\ge 2$,

$$
H_{\mathbb P}(d)+r-2\le H_{\mathrm{pl}}(r+3)
\qquad (0\le d\le 2r+1),
$$

$$
H_+(d)+r-1\le H_{\mathrm{pl}}(r+2)
\qquad (0\le d\le 2r-1).
$$

For $d\ge1$, the stronger high-degree compression is

$$
H_{\mathbb P}(d)+1\le H_{\mathrm{pl}}(n+3),
\qquad
n=\left\lceil\frac{\sqrt{8d+65}-3}{2}\right\rceil.
$$

Thus a scalar time degree $d$ is compared with a planar degree of only $\sqrt{2d}+O(1)$. The comparison holds independently of any planar finiteness theorem.

**Conditional uniform finiteness (Corollary 1.2).** Assuming the external planar uniform finiteness statement (P), namely that every fixed $D$ has some finite $B_D$ with $H_{\mathrm{pl}}(D)\le B_D$, each $H_{\mathbb P}(d)$ is finite and attained. This implication does not give a numerical uniform bound without a corresponding planar estimate.

### 2. Superpolynomial growth, even with one coefficient prescribed (Theorem 1.3)

Fix any real polynomial $g$ taking both signs in $(0,1)$. There is an absolute constant $c>0$ such that, for every sufficiently large $d$ depending on $g$, **each** of the families

$$
A=g,\quad\deg B\le d,
\qquad
B=g,\quad\deg A\le d
$$

contains one equation with more than

$$
d^{c\sqrt{\log\log d}}
$$

hyperbolic closed solutions **of each sign**.

The exponent is unbounded as $d$ grows. In particular, the growth is faster than any fixed power $d^k$. Even $g(t)=t-1/2$ is sufficient. In contrast, for a fixed nonzero polynomial of one weak sign the maximum total count is two (Proposition 3.1, once $d\ge\deg g$). The proof uses the separate external arithmetic-formula-size bound cited in the paper, not hypothesis (P).

### 3. Small and large isolated solutions in the same normalized equation (Theorem 1.4)

Normalize coefficient sizes so that

$$
\max\{\sqrt{\|A\|},\|B\|\}=1,
$$

where the norm denotes the largest absolute monomial coefficient. For sufficiently large $d$ and any $0<r<R$, one normalized polynomial pair of degree at most $d$ has on **each** sign at least $2d-C\sqrt d$ hyperbolic closed solutions with $0<|x(t)|<r$ throughout the interval, and more than $d^{c\sqrt{\log\log d}}$ hyperbolic closed solutions with $|x(0)|>R$. The constants $c,C>0$ are absolute.

### 4. Sharp cubic results (Theorems 1.5 and 1.6)

Every split of eight nonzero solutions between the two signs is realized by rational cubic pairs with exactly nine distinct isolated real closed solutions when the isolated origin is included. On the full return interval, in an open neighborhood of the center on $[-1,1]$

$$
A(t)=1-5t-3t^2+11t^3,\qquad B(t)=0,
$$

the possible positive and negative counts are precisely

$$
(i,j)\in\mathbb Z_{\ge0}^2,
\qquad i+j\le8.
$$

All 45 distributions are attained arbitrarily near this center by rational cubic coefficients, with every nonzero solution hyperbolic. The sharp total there is nine. For normalized cubic noncenters the analytic divided displacement

$$
D(r)=\frac{T(r)-r}{r^2}
$$

has at most eight zeros, counting multiplicities, in a common small complex disc; the sharp multiplicity bound for a nonzero real zero in a sufficiently small common disc is seven. The general cubic problem satisfies

$$
9\le H_{\mathbb P}(3)
\le\min\{H_{\mathrm{pl}}(5),2H_{\mathrm{pl}}(4)-1\}.
$$

The equality nine is a sharp whole-return-interval result in the stated neighborhood. The unrestricted cubic maximum remains open. Explicit rational examples also give $H_{\mathbb P}(d)\ge4d-3$ for $3\le d\le12$.

## Proof architecture

- **Planar lifting and degree compression:** reciprocal coordinates and a two-turn planar circuit approximate the scalar return on selected compact sets. Higher-degree graph restrictions realize the scalar coefficient data with lower planar total degree.
- **Growth with a fixed coefficient:** four shooting maps, on both signs of the same equation, simultaneously approximate prescribed compositions in $C^1$. Simple intersections persist as hyperbolic solutions. Alternating contacts, Hermite interpolation and a separate arithmetic formula size bound provide the degree estimate.
- **Separation of amplitudes:** polynomial moments give the small-solution count, while saddle passages in the reciprocal variable give the large-solution count.
- **Sharp cubic classification:** center-adapted analytic division, moment identities, a joint count of positive and negative shooting roots, and Wronskian estimates control both finite and infinite initial-amplitude limits. Exact rational examples establish sharpness.

The paper contains four explanatory figures, detailed proofs, numerical certificates with rigorous error bounds, and source-level verification. The supplement gives two additional cubic examples with exactly nine closed solutions.

## Background and external dependencies

- [Lins Neto, Inventiones Mathematicae (1980)](https://doi.org/10.1007/BF01390315): early constructions of arbitrarily many closed solutions as degree increases.
- [Huang, Tian and Zhao, Nonlinearity (2026)](https://doi.org/10.1088/1361-6544/ae3b8f): a Chebyshev criterion and the exact quadratic count $H_{\mathbb P}(2)=3$.
- [Huang, Tian and Zhao, Canadian Journal of Mathematics (2026)](https://doi.org/10.4153/S0008414X26102867): generalized Abel equations and degree-dependent lower bounds.
- [Batenkov and Binyamini, Journal of Differential Equations (2015)](https://doi.org/10.1016/j.jde.2015.07.009): uniform local cyclicity bounds for the zero solution.
- [OpenAI, Uniform bounds for planar polynomial limit cycles (2026)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/uniform-bounds-for-planar-polynomial-limit-cycles-September-24-2026/uniform-bounds-for-planar-polynomial-limit-cycles-September-24-2026.pdf) and [the associated exposition](https://hexagonmath.org/2612.02523v1): statement (P), the external premise for Corollary 1.2.
- [Superpolynomially many limit cycles in planar polynomial systems (2026)](https://hexagonmath.org/2612.06171v1): its Lemma 2.1 arithmetic formula size bound is the separate external input for the growth result. The present paper develops the Abel-equation realizations.

The exact editions, theorem numbers and dependencies are documented in the source package.

## Reproduction and files

| File | Contents |
| --- | --- |
| [smale-pugh.pdf](smale-pugh.pdf) | Main manuscript, 43 pages |
| [supplement.pdf](supplement.pdf) | Supplement, 5 pages |
| [smale-pugh-complete.zip](smale-pugh-complete.zip) | Both PDFs, LaTeX, proof map, exact data and verification programs |
| [smale-pugh-latex.zip](smale-pugh-latex.zip) | Editable LaTeX and build script |
| [smale-pugh-source-evidence.zip](smale-pugh-source-evidence.zip) | Complete source, proof map, data, certificate programs and outputs |
| [SHA256SUMS](SHA256SUMS) | SHA-256 checksums of the five manuscript artifacts |

Start with the complete archive. Its source README explains the fifteen verification programs, their scope, mathematical dependencies, reproducible environment and independent checking routes. To verify integrity and compile:

```sh
sha256sum -c SHA256SUMS
unzip smale-pugh-complete.zip
cd smale-pugh/source
sha256sum -c SHA256SUMS
python3 -B check.py
bash build.sh build
```

The exact data contain the 47 rational examples in each of two time coordinates; use rational arithmetic, not ordinary floating point, to preserve the small perturbations. The source check defaults to integrity; optional replay groups are documented in its README. The two final PDFs were independently rebuilt byte-for-byte.

## Author and license

Haibo Lu, Shanghai Institute of Technology. The manuscript and supplement include the same AI-use declaration, describing extensive assistance by OpenAI Codex (GPT-6.3 Astra) and the author's responsibility for the manuscript.

The papers, LaTeX and original scholarly figures are available under [CC BY 4.0 International](PAPER-LICENSE). Reproducibility materials are supplied for inspection and verification.

## Lean formalization

[Formal verification source and guide](formalization/README.md) · [Exact target and checker records](formalization/verification/roots.tsv) · [Official CI](https://github.com/h-lu/smale-pugh-polynomial-abel-growth/actions/workflows/lean.yml)

**All six principal statements in the 43-page manuscript are proved locally in Lean**, with exact frozen types and only the three standard axioms. All six exports passed LeanChecker, Con-Ron and NanoDa. The conditional finiteness corollary retains the explicit planar uniformity assumption (P). The sharp maximum nine in Theorem 1.6 is local in coefficient space, and does not claim the global cubic maximum. The separate arithmetic formula construction used in the growth results is proved internally in Lean.

72 of 198 recorded auxiliary interfaces were individually verified; the remaining 126 are not additional proved results. The verification guide explains the scope and a known unused auxiliary-interface elaboration issue. The [official protected comparison workflow](https://github.com/h-lu/smale-pugh-polynomial-abel-growth/actions/runs/52317592276) passed all six configurations at the verified source commit `06a2f20f1bcb9e3dce403fe87eca3f0b1ebe5912`, with zero errors and warnings. Palomar registry listing remains pending. The published 43-page paper and 5-page supplement are unchanged.

Original Lean software is Apache-2.0; the paper retains its original CC BY 4.0 terms and notice in [PAPER-LICENSE](PAPER-LICENSE). See [license scope](LICENSE-SCOPE.md).
