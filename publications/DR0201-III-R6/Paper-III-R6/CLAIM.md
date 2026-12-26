# Paper III R6 — claim-to-proof index

Use Audit.lean, SearchKernel.lean, Search.lean, PositiveNoise.lean and Review.lean in Nullivance.PaperIII, after the two earlier
supplements. Units: one vector fixed throughout, four coordinates, coordinatewise
closed absolute error, all error combinations, cuts r ≤ y, unbounded exact reals.
A prior here is a set of allowed states, not a probability distribution.

| Paper | Check in Lean | Scope and non-claims |
| --- | --- | --- |
| 10, observation | clip_near, clip_bits, filter_iff, schedule_iff | One report is fixed; clip a candidate to a closed box. A collapsed blocking interval is empty. |
| 10, strategy | finite_trace, online_stage, compile_adaptive, controller_gap, unbounded_depth | Solves only requires termination for feasible reports. Finite at each depth, not a computable enumeration or uniform complexity bound. |
| 10, scheduling | fixed_blocks_iff | Nested finite menus with stage answers, equivalent for existence, not for cost. |
| Main Theorem, domain | tri_label, tri_read, corner_near, tri_rule, linkE, edgeE, edge_reportE, belowE | Both intensities and structures are actual scalar-frame coordinates. E is restricted to the open interval. |
| Main Theorem, local | short_cert, localE | One two-cut pair even if the device cannot locate it. |
| Main Theorem, finite | mandatory, least_menu, finite_iff | Exact inclusion for finite menus only. Both complementary thresholds can coincide. |
| Main Theorem, controller | search_needs, schedule_exists, search_iff, controller_iff | Arbitrary real thresholds, any Type-valued controller memory, pointwise termination on feasible data. |
| Search Criterion | trial_bits, trial_true, trial_false, trial_sound, below_bounds, finds_iff, scan_complete | Membership of every rim point AND meeting every interior interval. Density required for the paired rule only. |
| Path lower bound | path_spec, path_lower, palette_barrier | Actual path, not the union of alternatives. Vocabulary fixed before selecting a singleton prior. |
| Bounded search | first_hit, scan_until, pairs_exact, scan_resume, exported | Cost in pair reads; agreement index and label require the original schedule. Fixed bit stream on resumption. No inference of feasibility from a hit. |
| §9, exact bits | two_bit_local, one_port_fails, two_bit_export | Equality of the selected pair alone; menu Cert checks a potentially larger array. The pivot and port identities must be known. |
| §9, cover size | splice_rim, cross_negative, cover_injection, exact_cover, countable_cover_iff | Injection into every cover index type and a matching family. Boxes are closed under one splice; soundness only on feasible inputs. |
| §9, local protocols | word_closed, local_protocol_lower | Finite accepting transcripts, even allowing divergence on negatives. Reuse paired search for sufficiency on paper. |
| §9, names | metric_iff, slack_name, extend_name, prefix_yes_iff | Relative openness of positives and positive prefix certificates for every valid name; not a Lean model of Turing machines. Rational-cut corollary and negative semidecision on paper. |
| 11 | arm_label, arm_read, fork_real, fork_menu, online_gap, strict_comparator | Exact for two arms. Strict comparator reads branch identity, negating when the clear branch is negative. |
| 11, cost | race_exact, race_cost, driver_sound, driver_solves, driver_hit, driver_budget | For round m=N+1, 2N+3 fuel includes halt. Exact success at those budgets, not minimum fuel and not a lower bound on all schedules. |
| 12 | finer_menu, one_radius, half_limit, possible_radius, readings_range, tuned_below, tuned_gap, tuned_above | Fixed domain versus varying tuned domains. The smaller-radius grid is generally not a single cut. |
| 12, distance | critical_cut | Quantified distance inequalities, expressed by coordinates. Infimum notation and the compact-product corollary are paper deductions. |

For 1–9 and the reset example see §13. The topology comparison, literature
assessment and presentation arithmetic are not certified by the Lean kernel.
Do not identify the internal manuscript revision with the monograph R3.
