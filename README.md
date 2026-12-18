# Group Product Tracking

[![Lean CI](https://github.com/abenenson/group-tracking/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/group-tracking/actions/workflows/lean.yml)
[![Release](https://img.shields.io/github/v/release/abenenson/group-tracking)](https://github.com/abenenson/group-tracking/releases)

How much can a finite memory retain about a running product? This Lean 4 library
proves that a single random choice of coset sketch approximates the output law
of a finite-state tracker **simultaneously at every final product**. It also
computes sharp long-run tradeoffs for tracking a changing binary word.

Read [*Simulating finite-memory group trackers by coset trackers*](paper/coset-trackers.pdf) ([DOI](https://doi.org/10.5281/zenodo.25389056))
or browse the [LaTeX source](paper/coset-trackers.tex).

## Use the library

For release v1.0.0, add this dependency to `lakefile.toml` near your other requirements.

```toml
[[require]]
name = "group_tracking"
git = "https://github.com/abenenson/group-tracking.git"
rev = "v1.0.0"
```

Then import the library in Lean.

```lean
import GroupTracking

#check GroupTracking.Tracking.coset_tv
#check GroupTracking.Contraction.coset_contamination
```

[Coset examples](Verify/Cosets.lean) apply the simulation to permutations of three symbols.

## Check the proofs

With Elan, Git, Bash and Python 3 installed, run

```sh
bash scripts/check.sh
```

The [toolchain](lean-toolchain) selects Lean 4.36.0. The [Lake manifest](lake-manifest.json)
pins Mathlib and its dependencies. All other Lean sources are included here.
The script builds [GroupTracking](GroupTracking.lean) with warnings
as errors, checks the import graph, and elaborates every file in [Verify](Verify.lean).
It resolves the paper's declaration table in Lean and checks the verification
index and supporting contraction results for dependencies beyond `propext`,
`Classical.choice` and `Quot.sound`.

## Results

### Uniform products in a finite group

Start from a uniform element and multiply on the left by independent uniform
elements. In [`Controlled W k P`](GroupTracking/Contraction/Basic.lean), there
are **k + 1 multipliers**. The tracker updates its W-state memory k times,
then reads the last multiplier together with that memory to produce an output.
It may use time-dependent tables and random coins independent of the inputs.
The row P(t, ·) is the law of the output conditional on final product t.

* [`coset_tv`](GroupTracking/Tracking/Simulation.lean) gives a single
  distribution over decoded left cosets tJ, with subgroup index at most W.
  For W ≥ 1 and k ≥ 1 the total variation error in every row is at most
  $\min\{1,12W\sqrt{(W+1)\ln W/(2k)}\}$. The subgroup can depend on the
  public random choice. It need not be normal.
* [`coset_contamination`](GroupTracking/Contraction/GroupBound.lean) gives
  an entrywise decomposition into a mixture of sketches and a residual channel
  with one common residual weight. The weight is at most $\sqrt W\,\lambda^k$,
  where $\lambda=1-1/(128(6W)^2(W+1)^2)$.
  [`coset_tv_of_contamination`](GroupTracking/Tracking/Variation.lean)
  gives the corresponding row bound, including k = 0.
* [`risk_bounds` and `limiting_risk`](GroupTracking/Contraction/GroupBound.lean)
  show that for loss in [0, 1] the optimal average risk converges to the
  [minimum over individual sketches](GroupTracking/Contraction/Risk.lean).
  [`sketch_attainable`](GroupTracking/Contraction/Attainment.lean)
  implements each such sketch at every horizon.

### Binary vectors

With $2^b$ states, [`linear_tv` and `linear_score`](GroupTracking/Tracking/Linear.lean)
use a random linear map with b output bits followed by decoding. The approximation
holds at every final vector, with a bound independent of the input dimension.
[`linear_mask_threshold`](GroupTracking/Contraction/CubeBound.lean) gives
residual weight at most ε for $0\lt\varepsilon\leq 1$ when
$k\geq 12(b+1)(b+3+\ln(1/\varepsilon))$.

### Transitive actions and a moving pair

[`action_optimum`](GroupTracking/Tracking/Actions.lean) equates the
optimal average risk when the initial observation is a point in a transitive
action with that of the lifted group problem. This equality holds at each
horizon for real losses. The limit theorem `action_limit` uses losses in [0, 1].

For [unordered pairs of five symbols](GroupTracking/Tracking/Witness.lean),
`five_states_run` follows a member through every finite sequence of permutations
using five states. By `quotient_constant` and `no_decoder`, a deterministic
statistic of the **current pair** that updates from its old value and the
permutation needs at least ten values to name a member. A [ten-state
decoder](Verify/Actions.lean) attains this bound. The paper also proves in prose that five
states are necessary with at least one stored update before the free read.

### Named switches

In [each sweep](GroupTracking/Switches/Experiment.lean), n coordinates
are visited in order. A fresh fair bit tells the tracker whether to flip the
current coordinate. The initial word is uniform, memory holds b bits at
every step, and any coordinate query arrives after the last sweep.
A safe answer must be correct on every history. A lookup means abstaining.

For $0\leq b\leq n$, the [limiting optima](GroupTracking/Switches/Result.lean)
as the number of sweeps grows are

| Objective | Limit | Lean theorem |
| --- | --- | --- |
| Minimum mean squared error of the count | $(n-b)/4$ | `squared_tally_limit` |
| Minimum error on a uniform coordinate, n > 0 | $(n-b)/(2n)$ | `named_error_limit` |
| Minimum safe lookup probability on a uniform coordinate, n > 0 | $1-b/n$ | `named_lookup_limit` |
| Maximum safe count coverage | 0 if $2b\lt n$, otherwise $2^{b-n}$ | `tally_coverage_limit` |

At n = 4, b = 2 the last limit is 1/4. [Boundary checks](Verify/Switches.lean)
also cover b = 1 and b = 3. At any finite horizon,
[`full_tally_iff`](GroupTracking/Switches/FullMemory.lean) characterizes
full safe coverage by $n\leq b$.

## Related results and scope

[Zhang and Li](https://arxiv.org/abs/2609.29951) characterize exact sequential
summaries by cosets (Appendix A) and analyze order-blind tracking (Theorem 2).
[Shikder et al.](https://arxiv.org/abs/2611.17162) and
[Shakerinava et al.](https://arxiv.org/abs/2603.01959) study exact
expressivity for linear and diagonal recurrences. The model here allows
arbitrary finite transition tables.

For the binary case, see Kannan, Mossel, Sanyal and Yaroslavtsev
(CCC 2018, Theorem 33) and [Hosseini, Lovett and Yaroslavtsev](https://arxiv.org/abs/1809.09063)
(Theorem 1.2, Lemma 2.3 and Claim 2.4) for streaming reductions and the
spectral argument. The formal statements record the sketch width, the
per-vector guarantee and the number of whole masks. Extensions to nonuniform
increments whose product laws converge to uniform are outside this formalization.

## License

[Apache-2.0](LICENSE). The software archive is at [10.5281/zenodo.25389012](https://doi.org/10.5281/zenodo.25389012) (v1.0.0: [10.5281/zenodo.25389013](https://doi.org/10.5281/zenodo.25389013)); see [CITATION.cff](CITATION.cff) for citation metadata.
