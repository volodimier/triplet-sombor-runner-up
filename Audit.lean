module

import Solution
import RunnerUp

/-! Inspect the score, all selected statements and the logical dependencies of
every public theorem in the proof and its supporting modules. -/

#print TripletTuran.index
#print SimpleGraph.turanGraph
#print SimpleGraph.CliqueFree

#check RunnerUp.uniform_gap
#check RunnerUp.strict_gap
#check RunnerUp.larger_gap_fails
#check RunnerUp.three_three_attained
#check RunnerUp.three_two_score
#check RunnerUp.three_two_tie
#check RunnerUp.three_three
#check RunnerUp.larger_four_fails
#check RunnerUp.unrestricted
#check RunnerUp.unrestricted_attained

-- Choice.lean
#print axioms RunnerUp.Choice.coarse_positive
#print axioms RunnerUp.Choice.small_of_seven
#print axioms RunnerUp.Choice.case_42
#print axioms RunnerUp.Choice.case_52
#print axioms RunnerUp.Choice.case_53
#print axioms RunnerUp.Choice.case_62
#print axioms RunnerUp.Choice.case_63
#print axioms RunnerUp.Choice.case_64
#print axioms RunnerUp.Choice.choice

-- Deficit.lean
#print axioms RunnerUp.Deficit.clip_small_pair
#print axioms RunnerUp.Deficit.clip_large_pair
#print axioms RunnerUp.Deficit.bip_even_units
#print axioms RunnerUp.Deficit.bip_odd_units
#print axioms RunnerUp.Deficit.bip_even_deletion
#print axioms RunnerUp.Deficit.bip_odd_deletion
#print axioms RunnerUp.Deficit.bip_even_clip
#print axioms RunnerUp.Deficit.bip_odd_clip

-- Sharp.lean
#print axioms RunnerUp.Sharp.repeated
#print axioms RunnerUp.Sharp.singleton
#print axioms RunnerUp.Sharp.bipartite_odd
#print axioms RunnerUp.Sharp.bipartite_even_scaled
#print axioms RunnerUp.Sharp.bipartite_even

-- Turan/Balance.lean
#print axioms TSO.balanced_sums
#print axioms TSO.balance

-- Turan/Basic.lean
#print axioms TSO.mem_connectedTriples

-- Turan/Counts.lean
#print axioms TSO.counts_le
#print axioms TSO.counts_multi

-- Turan/Deficit.lean
#print axioms TSO.cap_mono
#print axioms TSO.cap_deficit

-- Turan/Domination.lean
#print axioms TSO.dominate

-- Turan/Index.lean
#print axioms TripletTuran.mem_connectedTriples_iff_induce
#print axioms TripletTuran.index_eq
#print axioms TripletTuran.index_iso

-- Turan/Model.lean
#print axioms TSO.multi_degree
#print axioms TSO.sum_part
#print axioms TSO.sum_multi
#print axioms TSO.multi_degree_sum
#print axioms TSO.multi_caps
#print axioms TSO.degrees_balanced
#print axioms TSO.turan_colors
#print axioms TSO.colors_balanced
#print axioms TSO.multi_degree_lower

-- Turan/Transfer.lean
#print axioms TSO.transfer

-- RunnerUp/BalancedLoss.lean
#print axioms RunnerUp.balanced_loss

-- RunnerUp/Candidate.lean
#print axioms RunnerUp.selected_competes

-- RunnerUp/Canonical.lean
#print axioms RunnerUp.balanced_index
#print axioms RunnerUp.exists_loss

-- RunnerUp/Deletion.lean
#print axioms RunnerUp.balanced_edge_count
#print axioms RunnerUp.other_loss

-- RunnerUp/Even.lean
#print axioms RunnerUp.even_count
#print axioms RunnerUp.even_weight_sq
#print axioms RunnerUp.even_variance

-- RunnerUp/EvenGap.lean
#print axioms RunnerUp.even_gap
#print axioms RunnerUp.even_below

-- RunnerUp/EvenResidual.lean
#print axioms RunnerUp.even_count_pair
#print axioms RunnerUp.even_residual

-- RunnerUp/Feasible.lean
#print axioms RunnerUp.multi_free
#print axioms RunnerUp.color_pair
#print axioms RunnerUp.odd_color_pair

-- RunnerUp/Gap.lean
#print axioms RunnerUp.unbalanced_gap
#print axioms RunnerUp.gap_four

-- RunnerUp/Last.lean
#print axioms RunnerUp.step_gain
#print axioms RunnerUp.last_step

-- RunnerUp/Limit.lean
#print axioms RunnerUp.even_upper_estimate
#print axioms RunnerUp.even_upper_exists

-- RunnerUp/Midpoint.lean
#print axioms RunnerUp.midpoint_identity
#print axioms RunnerUp.dev_nonneg
#print axioms RunnerUp.dev_bound
#print axioms RunnerUp.dev_regular
#print axioms RunnerUp.gap_of_margin

-- RunnerUp/Mixed.lean
#print axioms RunnerUp.mixed_margin

-- RunnerUp/Move.lean
#print axioms RunnerUp.recolor_parts
#print axioms RunnerUp.move_sum
#print axioms RunnerUp.move_m
#print axioms RunnerUp.move_Q
#print axioms RunnerUp.move_edges

-- RunnerUp/Odd.lean
#print axioms RunnerUp.odd_gap

-- RunnerUp/Parts.lean
#print axioms RunnerUp.color_part
#print axioms RunnerUp.selected_parts

-- RunnerUp/Penultimate.lean
#print axioms RunnerUp.penultimate
#print axioms RunnerUp.lift_margin
#print axioms RunnerUp.residual_le_transfer

-- RunnerUp/Radius.lean
#print axioms RunnerUp.center

-- RunnerUp/Repeated.lean
#print axioms RunnerUp.equal_margin

-- RunnerUp/Scalar.lean
#print axioms RunnerUp.Scalar.moment_identities
#print axioms RunnerUp.Scalar.input_bounds
#print axioms RunnerUp.Scalar.expansion
#print axioms RunnerUp.Scalar.remainder_bounds
#print axioms RunnerUp.Scalar.weight_expansion

-- RunnerUp/Three.lean
#print axioms RunnerUp.path_index
#print axioms RunnerUp.triangle_index
#print axioms RunnerUp.three_two
#print axioms RunnerUp.three_two_score
#print axioms RunnerUp.three_two_tie
#print axioms RunnerUp.three_three
#print axioms RunnerUp.three_three_attained
#print axioms RunnerUp.larger_gap_fails

-- RunnerUp/Unit.lean
#print axioms RunnerUp.charge_mono
#print axioms RunnerUp.two_singles
#print axioms RunnerUp.double_high

-- RunnerUp/Unrestricted.lean
#print axioms RunnerUp.unrestricted_attained
#print axioms RunnerUp.unrestricted

-- RunnerUp/Witness.lean
#print axioms RunnerUp.larger_four_fails

-- Solution.lean
#print axioms RunnerUp.strict_gap
#print axioms RunnerUp.uniform_gap
