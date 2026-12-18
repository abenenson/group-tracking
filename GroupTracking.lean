module

/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import GroupTracking.Contraction.CubeBound
public import GroupTracking.Contraction.GroupBound
public import GroupTracking.Switches.Bounds
public import GroupTracking.Switches.Exact
public import GroupTracking.Switches.Experiment
public import GroupTracking.Switches.FullMemory
public import GroupTracking.Switches.Pairs
public import GroupTracking.Switches.Readout
public import GroupTracking.Switches.Result
public import GroupTracking.Switches.Squared
public import GroupTracking.Switches.Timing
public import GroupTracking.Switches.Transfer
public import GroupTracking.Tracking.Actions
public import GroupTracking.Tracking.Linear
public import GroupTracking.Tracking.Simulation
public import GroupTracking.Tracking.Variation
public import GroupTracking.Tracking.Witness

/-!
# Information and action

## Group products

* `GroupTracking.Tracking.coset_tv` simulates a finite tracker with a single
  public mixture at every final product. The estimate uses an entropy drop.
* `GroupTracking.Tracking.coset_tv_of_contamination` gives the exponential
  estimate from `GroupTracking.Contraction.coset_contamination`.
* `GroupTracking.Tracking.linear_tv` gives a dimension-free estimate on the
  cube. `GroupTracking.Tracking.linear_score` transfers per-vector guarantees.
* `GroupTracking.Tracking.causal_state_tv` applies the cube bound to a
  causally stored state after individual flips.

## Transitive actions

* `GroupTracking.Tracking.uniform_lift` and `GroupTracking.Tracking.lift_update`
  describe uniform lifts and their evolution under group updates.
* `GroupTracking.Tracking.action_optimum` identifies the two average-risk
  optima at each horizon. `GroupTracking.Tracking.action_limit` gives their limit.
* `GroupTracking.Tracking.five_states_run` tracks a member of a moving pair
  after any finite sequence of permutations.
  `GroupTracking.Tracking.quotient_constant` and
  `GroupTracking.Tracking.no_decoder` show why an autonomously updated
  statistic of the current pair needs at least ten values to name a member.

## Named switches

* `GroupTracking.Switches.causal_state_terminal` realizes a causal state by
  whole-mask tables. `GroupTracking.Switches.sweeps_to_controlled` separates
  the query decoder. `GroupTracking.Switches.linear_to_sweeps` implements
  linear sketches within the same bit budget at every operation.
* `GroupTracking.Switches.squared_tally_limit` gives the limiting squared
  error. `GroupTracking.Switches.named_error_limit` and
  `GroupTracking.Switches.named_lookup_limit` treat late coordinate queries.
* `GroupTracking.Switches.tally_coverage_limit` gives the sharp coverage
  threshold for exact answers. `GroupTracking.Switches.full_tally_iff`
  characterizes full coverage at finite horizons.

As a separate arithmetic observation, `GroupTracking.Switches.anonymous_count_update`
adds an announced change to the current count.
-/
