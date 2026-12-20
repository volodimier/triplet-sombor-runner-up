module

import Solution
import RunnerUp

/-! Inspect the score, all selected statements and the logical dependencies of
every public theorem in the proof and its supporting modules. -/

#print TripletTuran.index
#print SimpleGraph.turanGraph
#print SimpleGraph.CliqueFree
#print RunnerUp.selected
#print RunnerUp.recolor
#print TSO.multi
#print TSO.part
#print TSO.Balanced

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
#check RunnerUp.three_two
#check RunnerUp.triangle_free_runner_up
#check RunnerUp.multipartite_runner_up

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

-- RunnerUp/BipCounts.lean
#print axioms RunnerUp.bip_choose_two
#print axioms RunnerUp.m_le_paths
#print axioms RunnerUp.bip_m_le_edges

-- RunnerUp/BipDev.lean
#print axioms RunnerUp.bip_parts
#print axioms RunnerUp.bip_m
#print axioms RunnerUp.bip_dev

-- RunnerUp/BipMargins.lean
#print axioms RunnerUp.bip_caps
#print axioms RunnerUp.bip_ordered
#print axioms RunnerUp.bip_second_count
#print axioms RunnerUp.bip_Q_diff
#print axioms RunnerUp.bip_unit_margin
#print axioms RunnerUp.bip_delete_margin
#print axioms RunnerUp.bip_clip_margin

-- RunnerUp/BipMissing.lean
#print axioms RunnerUp.bip_m_missing
#print axioms RunnerUp.bip_Q_missing

-- RunnerUp/BipStrict.lean
#print axioms RunnerUp.bip_far
#print axioms RunnerUp.bip_many
#print axioms RunnerUp.bip_five

-- RunnerUp/Bipartite.lean
#print axioms RunnerUp.bip_proper
#print axioms RunnerUp.characterize
#print axioms RunnerUp.triangle_free_bound
#print axioms RunnerUp.triangle_free_runner_up

-- RunnerUp/Classification.lean
#print axioms RunnerUp.reduces_to_pair
#print axioms RunnerUp.multipartite_bound
#print axioms RunnerUp.multipartite_runner_up

-- RunnerUp/Clipping.lean
#print axioms RunnerUp.degree_concentration
#print axioms RunnerUp.incidence_loss
#print axioms RunnerUp.clipped_loss

-- RunnerUp/Compare.lean
#print axioms RunnerUp.choice_compare

-- RunnerUp/Cycle.lean
#print axioms RunnerUp.cycle_strict

-- RunnerUp/Dense.lean
#print axioms RunnerUp.dense_compare

-- RunnerUp/Edge.lean
#print axioms RunnerUp.edge_alternative

-- RunnerUp/EdgeDegrees.lean
#print axioms RunnerUp.degree_square_move
#print axioms RunnerUp.degree_square_bound
#print axioms RunnerUp.degree_square_delete

-- RunnerUp/EdgeMargin.lean
#print axioms RunnerUp.edge_margin

-- RunnerUp/EdgePair.lean
#print axioms RunnerUp.edge_pair

-- RunnerUp/Expansion.lean
#print axioms RunnerUp.allScore_expansion

-- RunnerUp/Far.lean
#print axioms RunnerUp.far_pair

-- RunnerUp/LastPair.lean
#print axioms RunnerUp.pair_degrees
#print axioms RunnerUp.last_pair

-- RunnerUp/Moments.lean
#print axioms RunnerUp.sum_powerset_step
#print axioms RunnerUp.pair_first
#print axioms RunnerUp.pair_second
#print axioms RunnerUp.triple_first
#print axioms RunnerUp.triple_second
#print axioms RunnerUp.pair_third
#print axioms RunnerUp.triple_third
#print axioms RunnerUp.triple_cross

-- RunnerUp/MoveIso.lean
#print axioms RunnerUp.part_perm
#print axioms RunnerUp.multi_iso_of_perm
#print axioms RunnerUp.move_iso
#print axioms RunnerUp.two_sizes

-- RunnerUp/Offsets.lean
#print axioms RunnerUp.repeated_size
#print axioms RunnerUp.offsets_small
#print axioms RunnerUp.offsets_large

-- RunnerUp/Omitted.lean
#print axioms RunnerUp.omitted_multi
#print axioms RunnerUp.omitted_move

-- RunnerUp/OmittedCycle.lean
#print axioms RunnerUp.omitted_cycle_bound
#print axioms RunnerUp.omitted_cycle

-- RunnerUp/OmittedEdge.lean
#print axioms RunnerUp.deleted_degrees
#print axioms RunnerUp.triple_mean_le
#print axioms RunnerUp.omitted_edge

-- RunnerUp/Rigid.lean
#print axioms RunnerUp.dominate_rigid
#print axioms RunnerUp.dominate_near

-- RunnerUp/RigidTwo.lean
#print axioms RunnerUp.dominate_two_rigid

-- RunnerUp/Selected.lean
#print axioms RunnerUp.selected_best

-- RunnerUp/Singleton.lean
#print axioms RunnerUp.singleton_delete

-- RunnerUp/Spread.lean
#print axioms RunnerUp.spread_compare
#print axioms RunnerUp.spread_bound

-- RunnerUp/Strict.lean
#print axioms RunnerUp.strict_compare
#print axioms RunnerUp.dominated_moments
#print axioms RunnerUp.rigid_edges
#print axioms RunnerUp.degree_units

-- RunnerUp/TwoMissing.lean
#print axioms RunnerUp.two_missing

-- RunnerUp/Variance.lean
#print axioms RunnerUp.variance_bound
