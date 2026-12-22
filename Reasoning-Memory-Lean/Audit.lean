import ShadeMemory
import Costs
import Index
import Depth
import Branch
import Trace
import Adaptive
import Frontier
import Growth
import Band
import Capacity
import Residency
import Scale
import Fidelity

-- All named theorems in the accompanying modules.

-- ShadeMemory
#print axioms Shade.Memory.conflict_symm
#print axioms Shade.Memory.conflict_irrefl
#print axioms Shade.Memory.proper_of_reader
#print axioms Shade.Memory.center_exists
#print axioms Shade.Memory.reader_iff
#print axioms Shade.Memory.probability_reader_iff

-- Costs
#print axioms Shade.Memory.feasible_iff_colorable
#print axioms Shade.Memory.injective_coloring
#print axioms Shade.Memory.chromatic_spec
#print axioms Shade.Memory.chromatic_le_iff
#print axioms Shade.Memory.symbols_iff
#print axioms Shade.Memory.probability_symbols_iff
#print axioms Shade.Memory.chromatic_le_card
#print axioms Shade.Memory.chromatic_pos
#print axioms Shade.Memory.bits_iff
#print axioms Shade.Memory.clique_lower
#print axioms Shade.Memory.clique_bits_lower
#print axioms Shade.Memory.complete_graph_cost
#print axioms Shade.Memory.subquestions_le
#print axioms Shade.Memory.tolerance_antitone
#print axioms Shade.Memory.transfer
#print axioms Shade.Memory.probability_collapse

-- Index
#print axioms Shade.Memory.statistic_cost
#print axioms Shade.Memory.row_cost
#print axioms Shade.Memory.exact_cost
#print axioms Shade.Memory.binary_conflict
#print axioms Shade.Memory.binary_cost
#print axioms Shade.Memory.independent_bits
#print axioms Shade.Memory.delayed_index
#print axioms Shade.Memory.candidate_indices
#print axioms Shade.Memory.known_index
#print axioms Shade.Memory.repeated_queries

-- Depth
#print axioms Shade.Depth.dropLast_append
#print axioms Shade.Depth.lastDigit_append
#print axioms Shade.Depth.append_split
#print axioms Shade.Depth.slot_append
#print axioms Shade.Depth.reached_iff
#print axioms Shade.Depth.imageSize_congr
#print axioms Shade.Depth.reached_count
#print axioms Shade.Depth.assignment_realized
#print axioms Shade.Depth.profile_count
#print axioms Shade.Depth.fits_iff
#print axioms Shade.Depth.fitsWithin_iff
#print axioms Shade.Depth.half_unit
#print axioms Shade.Depth.depth_profiles
#print axioms Shade.Depth.depth_bits
#print axioms Shade.Depth.depth_bits_within
#print axioms Shade.Depth.before_saturation
#print axioms Shade.Depth.after_saturation

-- Branch
#print axioms Shade.Branch.conflict_iff
#print axioms Shade.Branch.label_cost
#print axioms Shade.Branch.label_reader_iff
#print axioms Shade.Branch.full_cost
#print axioms Shade.Branch.full_reader_iff
#print axioms Shade.Branch.witness_separation
#print axioms Shade.Branch.cube_cost
#print axioms Shade.Branch.cube_bits
#print axioms Shade.Branch.witness_reader_iff
#print axioms Shade.Branch.interval_narrow
#print axioms Shade.Branch.interval_bits
#print axioms Shade.Branch.noisy_separation
#print axioms Shade.Branch.noisy_narrow
#print axioms Shade.Branch.noisy_cost
#print axioms Shade.Branch.clipped_narrow
#print axioms Shade.Branch.clipped_cost
#print axioms Shade.Branch.reached_bits
#print axioms Shade.Branch.projection_bits
#print axioms Shade.Branch.gap_boundary
#print axioms Shade.Branch.same_tree

-- Trace
#print axioms Shade.Trace.reached_succ
#print axioms Shade.Trace.trace_eq_iff
#print axioms Shade.Trace.reached_eq_of_trace_eq

-- Adaptive
#print axioms Shade.Adaptive.fiber_card
#print axioms Shade.Adaptive.fiber_weight
#print axioms Shade.Adaptive.fiber_sum
#print axioms Shade.Adaptive.transcript_count
#print axioms Shade.Adaptive.transcript_bounds
#print axioms Shade.Adaptive.transcript_count_constant
#print axioms Shade.Adaptive.transcript_bits_constant

-- Frontier
#print axioms Shade.Frontier.rows_card
#print axioms Shade.Frontier.fits_iff_rows
#print axioms Shade.Frontier.rows_times_cube
#print axioms Shade.Frontier.rows_eq_mean
#print axioms Shade.Frontier.fits_iff
#print axioms Shade.Frontier.fits_iff_need
#print axioms Shade.Frontier.minimum
#print axioms Shade.Frontier.need_constant
#print axioms Shade.Frontier.scalar_iff_fits
#print axioms Shade.Frontier.scalar_iff
#print axioms Shade.Frontier.scalar_bits

-- Growth
#print axioms Shade.Growth.reached_subset
#print axioms Shade.Growth.trace_prefix
#print axioms Shade.Growth.next_reached_eq
#print axioms Shade.Growth.fresh_eq
#print axioms Shade.Growth.next_card
#print axioms Shade.Growth.fiber_weight
#print axioms Shade.Growth.extensions
#print axioms Shade.Growth.rows_succ
#print axioms Shade.Growth.fits_succ
#print axioms Shade.Growth.rows_bounds
#print axioms Shade.Growth.clog_shift
#print axioms Shade.Growth.need_bounds
#print axioms Shade.Growth.need_increment
#print axioms Shade.Growth.rows_stable_iff
#print axioms Shade.Growth.successor_mem
#print axioms Shade.Growth.reached_sub_closed
#print axioms Shade.Growth.reached_permanent
#print axioms Shade.Growth.growth_requires_space
#print axioms Shade.Growth.saturation_deadline
#print axioms Shade.Growth.rows_permanent
#print axioms Shade.Growth.need_permanent

-- Band
#print axioms Shade.Band.pair_count
#print axioms Shade.Band.fits_iff_need
#print axioms Shade.Band.minimum
#print axioms Shade.Band.fits_within
#print axioms Shade.Band.fits_bytes
#print axioms Shade.Band.one_bit
#print axioms Shade.Band.saturated_iff
#print axioms Shade.Band.below_iff
#print axioms Shade.Band.binary_step
#print axioms Shade.Band.age_of_bracket
#print axioms Shade.Band.ages_of_brackets
#print axioms Shade.Band.ages_1B
#print axioms Shade.Band.ages_2B
#print axioms Shade.Band.ages_4B
#print axioms Shade.Band.ages_7B
#print axioms Shade.Band.ages_8B
#print axioms Shade.Band.ages_70B
#print axioms Shade.Band.ages_100B
#print axioms Shade.Band.ages_405B
#print axioms Shade.Band.ages_1T
#print axioms Shade.Band.ages_10T
#print axioms Shade.Band.through_10T
#print axioms Shade.Band.binary_boundary_10T
#print axioms Shade.Band.packed_10T

-- Capacity
#print axioms Shade.Capacity.cube_card
#print axioms Shade.Capacity.upper
#print axioms Shade.Capacity.realize
#print axioms Shade.Capacity.spectrum
#print axioms Shade.Capacity.ten_trillion

-- Residency
#print axioms Shade.Residency.layout
#print axioms Shade.Residency.full_layout
#print axioms Shade.Residency.one_path
#print axioms Shade.Residency.more_slots
#print axioms Shade.Residency.difference
#print axioms Shade.Residency.one_path_le_tree
#print axioms Shade.Residency.dense_example

-- Scale
#print axioms Shade.Scale.recoverable_iff
#print axioms Shade.Scale.fits_iff
#print axioms Shade.Scale.weights_card
#print axioms Shade.Scale.packed_iff
#print axioms Shade.Scale.fitsBytes_iff
#print axioms Shade.Scale.weights_bits
#print axioms Shade.Scale.weights_iff
#print axioms Shade.Scale.weights_bytes_iff
#print axioms Shade.Scale.independent_bits
#print axioms Shade.Scale.joint_bits
#print axioms Shade.Scale.joint_iff
#print axioms Shade.Scale.joint_bytes_iff
#print axioms Shade.Scale.joint_read_iff
#print axioms Shade.Scale.adaptive_iff
#print axioms Shade.Scale.derived_iff
#print axioms Shade.Scale.tied_bits
#print axioms Shade.Scale.fixed_fits_zero
#print axioms Shade.Scale.tenT_4
#print axioms Shade.Scale.tenT_8
#print axioms Shade.Scale.tenT_16
#print axioms Shade.Scale.tenT_32
#print axioms Shade.Scale.clog_36
#print axioms Shade.Scale.tenT_16_joint_bits
#print axioms Shade.Scale.tenT_16_joint_bytes

-- Fidelity
#print axioms Shade.Fidelity.rows_card
#print axioms Shade.Fidelity.covered_sum
#print axioms Shade.Fidelity.coverage_iff
#print axioms Shade.Fidelity.equal_classes_iff
#print axioms Shade.Fidelity.correct_le_rows
#print axioms Shade.Fidelity.majority_bits
#print axioms Shade.Fidelity.cube_sizes
#print axioms Shade.Fidelity.cube_iff
#print axioms Shade.Fidelity.cube_majority
#print axioms Shade.Fidelity.binary_majority
