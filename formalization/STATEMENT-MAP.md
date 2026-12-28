# Correspondence with the final article

These are candidate types for independent review. Every principal entry below has an open proof in each of [Challenge](Challenge.lean) and [Solution](Solution.lean). The [support library](SmalePugh.lean) defines propositions and imports neither set of theorem declarations. No support result is an axiom. No proof from the earlier Abel project enters either side.

The source is Haibo Lu, [*Bounds and growth for closed solutions of polynomial Abel equations*](../smale-pugh.pdf), 28 December 2026, pp. 1–43, and [*Two further cubic examples with exactly nine closed solutions*](../supplement.pdf), pp. 1–5. TeX locators are relative to `source/` in the [source and evidence archive](../smale-pugh-source-evidence.zip). The [environment index](evidence/tex-statements.tsv) gives the exact TeX hashes and opening pages. The [numbered correspondence](evidence/correspondence.tsv) covers all 30 theorem, lemma, proposition and corollary environments. [Supporting obligations](PROOF-OBLIGATIONS.md) covers the unnumbered steps, all three appendices and the two supplementary counts.

## Principal declarations

All six TeX ranges below are in `paper/introduction.tex`. The two Lean columns give the declaration starts. Names have namespace `SmalePugh`. The [types printed by Lean](evidence/targets.txt), [definition bodies](evidence/vocabulary.txt), [type dependencies](evidence/type-closure.tsv) and [paired hashes](evidence/paired.tsv) can be read independently of this account.

| Result | Label and lines | Page | Name | Challenge | Solution |
|---|---|---:|---|---:|---:|
| Theorem 1.1 | `thm:upper` 42–56 | 1 | `theorem11` | [233](Challenge.lean#L233) | [20](Solution.lean#L20) |
| Corollary 1.2 | `cor:finite` 72–75 | 2 | `corollary12` | [240](Challenge.lean#L240) | [27](Solution.lean#L27) |
| Theorem 1.3 | `thm:growth` 106–118 | 2 | `theorem13` | [246](Challenge.lean#L246) | [33](Solution.lean#L33) |
| Theorem 1.4 | `thm:scales` 145–155 | 3 | `theorem14` | [259](Challenge.lean#L259) | [46](Solution.lean#L46) |
| Theorem 1.5 | `thm:cubic` 182–199 | 3 | `theorem15` | [269](Challenge.lean#L269) | [56](Solution.lean#L56) |
| Theorem 1.6 | `thm:neighborhood` 237–258 | 4 | `theorem16` | [286](Challenge.lean#L286) | [73](Solution.lean#L73) |

## Solutions and counts

Read [the common vocabulary](SmalePugh/Definitions.lean) alongside lines 1–40, 133–143 and 164–181 of the introduction. The first component of `Pair` is A, multiplying x³. The second is B, multiplying x². Each is an ordinary polynomial over ℝ in the time variable. `DegreeLE` uses both natural degrees, allowing zero even when d = 0. Neither the fields nor the trajectories are restricted by a size bound in `HP` or `Hplus`.

* `Solves p a b r x` requires x(a) = r, continuity and the within derivative equal to the displayed Abel velocity on the whole unordered closed segment with endpoints a and b. A single function into ℝ or ℂ gives finite values throughout. Endpoint derivatives are one-sided. Time is always real. The same predicate permits shots from the right. The representatives outside the segment play no role.
* `domain p a` includes exactly the data for which such a solution exists to time 1. The left endpoint a is 0 in the unit-time count and −1 for symmetric time. An initial value whose solution blows up before or at 1 is excluded even if a formal endpoint expression exists. `path` selects one witnessing solution on this set. `ret` takes its value at 1. The value zero assigned off the domain only totalizes the function for Lean.
* The open-interval assertion is split into actual existence by definition and pending conclusions in [Core](SmalePugh/Support/Core.lean) and [Flows](SmalePugh/Support/Flows.lean). `PathUniqueness` gives agreement on the segment. `AnalyticFlow` gives openness, inclusion of zero, analytic return and the exponential variational formula. `RealOrder` gives order connectedness, strict ordering at each time and a positive multiplier. Thus the real set is the maximal interval of initial data, allowing unbounded ends. `BoundaryEscape` tests the maximum along a trajectory at finite boundaries. `AbelTubes` gives joint analytic representatives about every finite trajectory. None of these facts is an input to a target.
* `closed` tests domain membership and equality of the two endpoints. `isolated` uses separation from every other real fixed point. `count` counts initial values, independently of the number of representatives of the solution. `signed` restricts to σr > 0. Order relative to the zero solution explains the sign on the whole segment. `Center` means identity in a neighborhood of zero. `IdentityDichotomy` is the continuation and isolation obligation. At a center the isolated count is zero. At a noncenter zero contributes once, even when its displacement order is larger. `Hyperbolic` requires an actual derivative distinct from one at a fixed point.
* `Set.encard` and indexed suprema take values in ℕ∞. An infinite isolated set or an unbounded family of finite counts yields ⊤. There is no finiteness premise in a supremum or replacement by a finite list. The only finite selections used for the comparisons occur in the proof obligations.

## Theorem 1.1

`BiPoly` is a real polynomial in two coordinates. `Orbit` requires an entire trajectory with the derivative of the autonomous polynomial field at every real time, some strictly positive period and two unequal values. It identifies the counted object with the range. `LimitCycle` requires an open neighborhood of that range such that any periodic image of the same field wholly contained in it is equal to it. Intersections with the neighborhood alone impose no restriction. Reparametrizations, phases and multiples of the period give no extra objects. `Hpl D` bounds the total degree of each component by D before forming the supremum of the geometric counts.

| Quantifiers | Inequality | Proof obligations |
|---|---|---|
| All naturals r,d with r ≥ 2 and d ≤ 2r+1 | HP(d) + (r−2) ≤ Hpl(r+3) | N selected nonzero graphs of either sign give N+r−1 images. The reciprocal misses at most one isolated origin. |
| All naturals r,d with r ≥ 2 and d ≤ 2r−1 | Hplus(d) + (r−1) ≤ Hpl(r+2) | N positive graphs give N+r−1 images. The height coordinate saves one total degree. |
| All natural d ≥ 1 | HP(d) + 1 ≤ Hpl(n+3) | Appendix A gives two additional images after selecting N nonzero graphs. |

Here `compressionDegree d` is the natural ceiling of (√(8d+65)−3)/2. The subtractions in the first two added integers are exact under r ≥ 2. The third clause excludes d = 0. In all three clauses the realizing field may depend on a selection while its degree bound is fixed independently of the selection. This includes N = 0. No use is made of (P) in these types.

## Corollary 1.2

Lines 58–75 supply the premise `hP : PlanarUniformity`, namely ∀ D ≥ 1, ∃ B ∈ ℕ, Hpl(D) ≤ B. In its field-by-field reading the same B comes before the two polynomials. Its equivalence with the external interface was tested separately in [a local Lean trial](scripts/probe_local.py). There is no declaration proving (P) here.

For each d ∈ ℕ, including zero, the conclusion is `HP d < ⊤` **and** existence of a real polynomial pair of degree at most d whose actual isolated count equals this supremum. The comparison with some r ≥ 2 gives a bound assuming (P). The set of counts is nonempty since zero polynomials are allowed. The order-theoretic obligation `Planar.Attainment` then supplies a maximum. No explicit integer bound is extracted.

## Theorem 1.3

The order is ∃ c > 0, ∀ real g taking a strictly positive and a strictly negative value in (0,1), ∃ d₀, ∀ natural d ≥ d₀. A larger d₀ can accommodate the fixed degree of g. There are two separate existential choices at each d.

1. With A = g choose a single B of degree at most d with integral zero. Both signed counts for this same pair strictly exceed the threshold.
2. With B = g choose a single A of degree at most d. Its negative count strictly exceeds the threshold. There is a further positive hyperbolic solution from z, given by a quotient of real polynomials whose denominator is nonzero on [0,1]. Strictly more than the threshold of positive hyperbolic graphs lie below this graph at **every** time, including the ends. The graph from z cannot count towards that lower bound. Rationality here is a property of the solution as a function of time. No rationality of g is required.

`branch` counts hyperbolic initial values. `growth c d` embeds the natural floor of d^(c√(log log d)) in ℕ∞. Comparing strictly against the floor gives exactly the strict real inequality for an integer count, including when the threshold is an integer. The logarithms are natural. Only sufficiently large d matter. The simultaneous C¹ approximation and the separate rational formula claim `Growth.Many` are open obligations. Neither is a premise. Proposition 3.1 covers weak signs and the zero polynomial separately.

## Theorem 1.4

Two positive absolute constants and a single natural threshold are chosen before d and both radii. For **every** d ≥ d₀ and 0 < r < R a single pair works for both signs and both scales. `coeffNorm` maximizes over all monomial indices from 0 through the natural degree. Higher coefficients vanish. `scale` is max(√‖A‖,‖B‖) in unit time and `Normalized` requires exact equality to one. The obligation `StateChange` relates X = sx to (A/s²,B/s), including the transformed initial value and order.

For each sign the small count is at least ⌈2d−C√d⌉ in natural numbers. The natural ceiling clips a negative lower bound to zero, which is equivalent for nonnegative counts. Each whole graph satisfies 0 < |x(t)| < r for every t ∈ [0,1]. The large count strictly exceeds the same form of growth threshold as in Theorem 1.3 and requires |x(0)| > R. No later lower bound on those amplitudes is imposed. Since r < R, the selected ranges cannot overlap. All four counts refer to hyperbolic returns.

## Divided displacement and analytic multiplicity

The cubic clauses use the same solution machinery with a = −1. `displacement` is T(z)−z. `deflated` is the quotient by z² for z ≠ 0. Its value at zero is the integral of B from a to 1, embedded in the state field. The equation gives T(0) = 0, T′(0) = 1, T″(0) = 2∫B. Analyticity of this continuation and the order shift by two only at zero are proof obligations. `D` and `DC` denote the real and complex versions. At a nonzero fixed point order one is equivalent to hyperbolicity by `SimpleReturn`.

* `zeros f S` sums `analyticOrderAt f z` over the entire subtype of points of S. Its value is in ℕ∞. Nonzeros have order zero on an analytic locus and a zero germ has order ⊤. Summability in this codomain was checked in the [trial](evidence/local-probes.txt). The order, parity and stability requirements are stated in [Multiplicity](SmalePugh/Support/Multiplicity.lean). Mathlib's default order away from the analytic locus cannot justify a count. The targets demand the relevant analytic properties, with the general flow statements as additional obligations.
* `Extension p ρ` requires actual finite complex-state solutions and analyticity of the complex endpoint and DC on a neighborhood of each point of the union. It also requires analyticity of D on the whole real domain, agreement of values and equality of complex and real orders there. These are explicit conclusions in Theorem 1.5. This spells out the analytic interpretation of the paper using complex initial values along real time, including all real values outside the common disc.
* `disc ρ` includes its boundary. `joined p ρ` is its set union with the image of `realDomain p` under the real embedding. In the union every point is counted once with its analytic order. Equivalently one adds to the disc mass only the real mass at |r| > ρ. The latter equality is a clause of `ComplexAgreement`. There is no cutoff at the real escape boundary.
* `mass p` counts the orders of D on all of `realDomain p`. It includes the divided order at zero when D(0) = 0. `nonzeroMass` in the support library omits that point. Distinct counts in `Split` and `Realizes` always use isolation. At a noncenter with all nonzero roots simple, the isolated count equals one plus the nonzero mass regardless of the divided order at zero.

## Theorem 1.5

The first two clauses concern the unit interval. The local and joint clauses use symmetric time.

1. For each natural k ≤ 8, `RationalCubics` requires both actual degrees to be three and **every coefficient** rational. `Realizes p 0 k (8-k)` requires the exact distinct split, an isolated zero, exactly k+(8−k)+1 isolated real solutions over the full domain, and hyperbolicity of every nonzero closed solution. The return values themselves can be irrational. The symmetric examples transfer to unit time by f(t) ↦ 2f(2t−1). `AffineTime` specifies paths, degree and order preservation. The monomial norm is taken anew in the working coordinate when needed.
2. The separate bound HP(d) ≥ 4d−3 holds for each integer 3 through 12 inclusive. The finite-degree moment construction uses degree **at most** d. The rationality and exact counts of the preceding clause are required for the cubic witnesses.
3. Choose one positive ρ before **all** normalized noncenters of degree at most three. For each such pair there is the extension above and the total complex order on |z| ≤ ρ is at most eight. Every nonzero real zero with |r| ≤ ρ has order at most seven. If the disc mass is at least seven, the total mass in `joined p ρ` is at most eight. The trigger counts complex multiplicity, with no reality or simplicity restriction.
4. For each k ≤ 8 and every 0 < ε ≤ ρ there is a normalized noncenter with k positive and 8−k negative simple real zeros in the punctured open ε-disc. These already exhaust the bound of eight. The restriction ε ≤ ρ expresses arbitrary closeness since ρ is positive and fixed. The last conjunct gives an actual nonzero real zero of order seven within every given ε > 0, allowing the pair to vary.
5. The different sharp order eight at the isolated origin concerns T−id before division. It is recorded in `Cubic.OriginOrder`, separately from the bound eight on a *sum* for D. The center set, root cluster condition and restrictions on fixed coefficient lines are in §§7–10 of the [support map](PROOF-OBLIGATIONS.md).

## Theorem 1.6

The coefficient space `Cubics` consists of two independent four-entry vectors with their usual product topology. `pair` uses ascending monomials. `ChartCoverage` states exact recovery of all pairs of degree at most three and identifies the center at `base`, namely (1−5t−3t²+11t³,0). No normalization or restriction to a line is made here.

* First take **any** r₀ > 0. Then choose a single open U containing `base`. Every noncenter in U has D analytic throughout its real domain and either mass at most four or mass equal to six or eight with **every** real zero in |r| < r₀. This is a full interval assertion even as initial values diverge. No parity is imposed in the first branch.
* Some noncenter in the same U has four distinct simple real zeros and mass four. `FourOutside` uses r₀ ≤ |r|, the complement of the open interval in the text. The supporting constructions `PrescribeFour` and `RationalOutside` require the stricter r₀ < |r| and attainment arbitrarily near the base. That extra strength uses the construction in §10.3.
* For every pair i,j ∈ ℕ, existence of that **distinct isolated** sign count somewhere in U is equivalent to i+j ≤ 8. For each such pair and each neighborhood V of the base, a witness in U ∩ V has rational coefficients of actual cubic degree, an isolated zero and all other closed solutions hyperbolic. The (0,0) case therefore has a noncenter witness as well as the count available at a center.
* The same U bounds the total isolated count by nine, and contains a pair achieving equality. The set U is local in coefficient space. There is no claim that HP(3) = 9.

## Reading the strength of the candidate

The displayed principal types have no input standing for the existence of a good return, a bound on a family, a root certificate, a successful approximation, or the truth of any of the six results. The sole external theorem premise is (P) at 1.2. Explicit analytic extensions, exact attainment predicates and arbitrarily close order-seven witnesses include some consequences established in the paper's arguments. Their validity still requires mathematical review and proof. The [audit handoff](AUDIT-HANDOFF.md) identifies places to test those choices. The specialization to polynomial time coefficients remains in force throughout the targets.
