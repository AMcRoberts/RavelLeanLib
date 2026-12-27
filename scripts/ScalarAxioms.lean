/- Ravel Project, various models -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar
import Lean.Util.CollectAxioms
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralFormalTowerAbstract

set_option maxRecDepth 4096 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (name, ci) in env.constants do
    if (`Foundations.NumberTheory.AbelianSurfaces.Scalar).isPrefixOf name then
      if ci.isAxiom then throwError "Unexpected axiom {name}"
      if ci.isTheorem && !name.isInternal then names := names.push name
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.scalar_return do
    throwError "Missing return theorem"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison.compare_places do
    throwError "Missing local comparison"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison.dyadic_frame do
    throwError "Missing coefficient-tower comparison"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison.solve_places do
    throwError "Missing executable simultaneous frame"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison.jet_tests do
    throwError "Missing joint Taylor comparison"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison.spherical_identification do
    throwError "Missing spherical identification"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters.integral_spin do
    throwError "Missing integral inertia descent"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters.cell_survives do
    throwError "Missing old-character witness"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters.specialize_residue do
    throwError "Missing integral deck action"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor.integral_taylor_comparison do
    throwError "Missing integral Taylor comparison"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor.projection_primary do
    throwError "Missing generalized chamber projection"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor.strict_from_tables do
    throwError "Missing strict integral deformation comparison"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.betti_constituent do
    throwError "Missing smooth Betti quotient"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.return_to_global do
    throwError "Missing global section return"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Boundary.table_exclusion do
    throwError "Missing boundary exclusion"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.common_spherical do
    throwError "Missing common spherical comparison"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.analytic_return do
    throwError "Missing analytic primary realization"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.isogeny_action do
    throwError "Missing Surface.isogeny_action"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Tate.basis_lift do
    throwError "Missing Tate.basis_lift"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrixAction_apply do
    throwError "Missing Surface.matrixAction_apply"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram.rational_kills do
    throwError "Missing ArithmeticDiagram.rational_kills"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram.global_from_matrices do
    throwError "Missing ArithmeticDiagram.global_from_matrices"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Discrete.occurrence_from_quotient do
    throwError "Missing Discrete.occurrence_from_quotient"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin.descend_character do
    throwError "Missing Spin.descend_character"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.scalar_extension do
    throwError "Missing Surface.scalar_extension"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.descend do
    throwError "Missing Surface.descend"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin.spin_identification do
    throwError "Missing Spin.spin_identification"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.all_periods do
    throwError "Missing Cusp.all_periods"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram.surface_occurrence do
    throwError "Missing ArithmeticDiagram.surface_occurrence"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram.automorphic_abelian_surface do
    throwError "Missing end-to-end automorphic abelian surface"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram.automorphic_abelian_surface_of_uniformFrames do
    throwError "Missing automorphic abelian surface from uniform frames"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram.automorphic_abelian_surface_of_finite_retract_targets do
    throwError "Missing automorphic abelian surface from retract targets"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FirstLevel.finrank do
    throwError "Missing first-level rank derivation"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.constantTerm_invariant do
    throwError "Missing orbit measure comparison"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin.exterior_characters do
    throwError "Missing exterior descent identity"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cyclotomic_value do
    throwError "Missing Surface.cyclotomic_value"
  for name in #[
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stripReturnPhase_recut,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_recut_inputs_from_exit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.recurrentDisplacement_trace_digit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stripAdditiveLift_reduce,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stripAdditiveLift_at_merge,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stripAdditiveLift_merge_carry,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stripAdditiveLift_closed_moment,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.additive_recut_moment,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.recurrentDisplacement_return_lift,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.adjustedDisplacement_probe,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.recurrentReturn_additive_growth,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.additiveCarry_recut,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.inflated_stripAdditiveLift_moment,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrixAutoAt_iff_markedFrame,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_rectangle_marked_orders,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.correctedMarkedDifference_zero,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.firstExit_literal_prefixes,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.firstExit_common_placement,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_rectangle_placed_prefix_residual,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_ordered_rectangle_datum,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orderedPlacedCoefficient_exchange,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.ordered_geometry_balanced_markedFrame,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.rectangle_stationary_return_words,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orderedPlacedCoefficient_refine_exchange,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orderedExchange_periodic_detection,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_stationary_ordered_exchange_data,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_stationary_ordered_exchange,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.scalar_returnSandwich_division,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orderedGeometry_recut_factors,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.scalar_recut_marked_kernel,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_stationary_scalar_recut,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.localized_ordered_prefix,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.localized_ordered_adjacent,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.localized_ordered_shared_tile,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.scalar_localized_ordered_cut,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.localized_ordered_refine,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.literal_descendant_index,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.scalar_local_cut_around_common_tile,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.common_descendant_literal_cuts,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.scalar_localized_rectangle_digit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.localized_ordered_repeat_period,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.localized_stride_conserves,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orderedStrideWords_eq,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.ordered_nested_charged_stride,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.scalar_nested_charge_comparison,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.OrderedCutBlock.read_with_sides,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.OrderedCutBlock.charged_block_card_le_nrm,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_nested_stationary_returns,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.localized_stride_conserves,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orderedStrideWords_eq,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.ordered_nested_charged_stride,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.scalar_nested_charge_comparison,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.OrderedCutBlock.read_with_sides,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.OrderedCutBlock.charged_block_card_le_nrm,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_nested_stationary_returns,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.globalUnit_eq_pullback_origin,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.translate_globalUnit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.baseExtOnSpec_projection,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.origin_eval_baseExtOnSpec,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.translate_baseExtOnSpec,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.translate_multiplication,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.frameRatio_overlap,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.existsUnique_frameRatio,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.translation_commutator_scalar,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_spec,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_self,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_swap,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_add_left,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_add_right,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_lift_independent_left,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_lift_independent,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_zero_left,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.liftablePairing_self,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_pow_eq_one,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_tensorPower,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_pullback,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_galois,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_multiplication,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_changeFrames,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_division_of_bundleIso,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.exists_compatible_primitiveRoots,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.alternating_unitPivot,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pairedComplement_perfect,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FirstLevel.exists_unitPivot,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FirstLevel.exists_pairedBasis,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FirstLevel.gram_change,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FirstLevel.dual_matrix_change,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primal_form_of_bilinear,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.dual_evaluation_of_bilinear,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrixAction_form_of_bilinear,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.frobenius_form_of_bilinear,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.finiteRootLog_pow,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.finiteRootLog_read,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.finiteRootLog_reduce,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.finiteRootLog_galois,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.residueLimit_reduce,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.torsionDivision_tateLevel,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateLevel_action,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateCommutatorResidue_zero,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateCommutatorValue_reduce,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateCommutatorForm_reduce,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateCommutatorForm_alternating,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateCommutatorForm_equivariant,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FirstLevel.basis_tateLevel,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FirstLevel.tateCommutator_gram_reduce,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FirstLevel.tateCommutator_isUnit_det,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FirstLevel.tateCommutator_perfect,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_trace_of_stableDigit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.trace_residue_of_equal_tuple,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_trace_tuple,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_trace_stable_residue,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.lossMatrix_onto,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceOnLoss_apply_matrix,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceOnLoss_onto,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceOnLoss_compatible,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.backRead_matrixPoints_drop,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_trace_point_order,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_trace_in_common_loss,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_trace_return_kernel_bound,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_trace_return_multiplier,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.integerTupleMap_matrixPoints,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.backward_return_normalized_matrix,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.normalized_return_trace,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_trace_first_orthogonal,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_trace_unit_entry,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceOnAxis_onto_of_unit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_trace_fixed_axis,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_trace_axis_index,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceOnTorsion_eq_loss,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_trace_loss_fixed_axis,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchCut_torsion,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedCutTrace_torsion,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedTraceDifference_matrix,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedTraceDifference_cyclic,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedTraceDifference_cyclic_unique,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedTrace_affine_cover_lower,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedTrace_primitive_direction,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedTrace_direction_root_order,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedTrace_cyclic_mean_sq,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedTrace_torsion_mean_and_energy,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.translatedOrbitMap_eval,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matched_full_affine_cover,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matched_trace_affine_cover,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matched_full_affine_cover_lower,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedForward_finite,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedForward_torsion_unique,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedForward_matches_iff_torsion,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matched_common_depth_lift,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedForward_branch_count,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedForward_branch_sum,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceForward_ker,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceDomainResidue_cut,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceForward_character_average,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceForward_character_comp,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceCommon_geometric_ker,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceCommon_geometric_fibre_card,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceCommonBranch_projection,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceCorrectedProjection,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceCorrectedPoint_direction,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceBackward_forward,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceForward_backward,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceBackwardDomain_character,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceBackwardDomain_two_gaps,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceDomain_power_order,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceGeometricBackward_average_zero,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceCanonicalBackward_pushforward_zero,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceForward_return_commute_character,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceForward_then_return_transfer_zero,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.correctedTraceTransfer_value,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.correctedTraceTransfer_cut,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.correctedTraceTransfer_direction,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.correctedTraceTransfer_cut_energy,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.correctedTraceTransfer_ratio,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.correctedTraceTransfer_return_pullback,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.correctedTraceTransfer_return_average_zero,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.originTraceDomain_contains,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.originTrace_cyclic_coset,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.originTrace_cyclic_distinct_quotient,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.originTrace_first_cosets_distinct,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.origin_commonForward_fibre,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orbitKernelClosure_translate,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orbitKernelClosure_prime_image,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.row_zero_on_orbit_closure,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.fixed_row_factoring_tower,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orbitClosureScheme_reduced,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orbitClosureBase_smooth,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orbitClosure_mul_reduced_test,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.geometric_clear_finite_kernel,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stableHistoryTrace_carrier,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stableHistoryTrace_matrix,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.trace_product_sandwich,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.corrected_trace_product_sandwich,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.product_matrixUnit_coefficient,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrix_product_gate_sum,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrix_product_gate_subset,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrixTensorCoordinates_unit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrixTensorCoordinates_entry,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrixTensorCoordinates_mul_tprod,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrix_product_seven_blocks,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tensor_trace_product_reconstruction,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_trace_residue_entry,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stableHistoryTrace_product_sandwich,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.trace_backward_correction_residue,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedTraceDifference_residue,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.coherentHistory_product_sandwich,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.no_matrix_product_from_stableDigit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceGrade_shift_eq_iff,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceGrade_normalized_representative,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedTrace_leading_sub_difference,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedTrace_divided_grades,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedTrace_divided_grade_unique,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceGrade_coefficient_reduces,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceGrade_matrixUnit_coefficient,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceGrades_read_shared_terms,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceGrades_merge_third_slot,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.indexedFirstEntry_trace_slots,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceProbe_split_factor,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceProbe_three_leg_factor,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.rectangularTrace_test_entry,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.jointTraceProbe_image,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceProbe_common_kernel,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceProbe_translates_common_kernel,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceProbe_residue_lifts,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.actualTraceProbes_common_kernel,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.normalizedTraceProbe_scalar_mod_two,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.actualTraceGrade_residue_line,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matchedTrace_first_grade_scalar,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.backward_raw_filtered_correction,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.carrier_left_action_carry,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.carrier_carry_balance,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.carrier_product_change_section,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.residue_carrier_dimensions,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.carrier_mixed_block_determines_read,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.backward_carry_filtered,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.prescribed_raw_return,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.prescribed_saturated_return,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.prescribed_saturated_composition,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.scalar_endomorphism_cross_precision,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.towerMatrixMap_endomorphism_iff_raw,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.indexedLivePath_shift_correction,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.indexedHistory_laurent_support,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.traceShiftCorners_eq,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.indexedExit_trace_shifts,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.indexedExit_calibrated_trace,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.transported_shift_has_calibration,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.indexedExit_divided_trace,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_trace_moment_minor,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.prescribed_geometric_moment_minor,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.geometric_paired_history_slices,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transverse_saturation_delay,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transverseOrderRead_kernel,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transverseOrder_equiv,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transverseOrderRead_zero_iff_digit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transverseOrder_square_zero,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transverse_representative_eq_iff,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transverse_product_ambiguity,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.targetOrder_coefficient_unique,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.scaled_geometric_cross_precision,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.absorbed_integer_shift_all_targets,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.absorbed_integer_shift_all_targets_iff,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.positive_transverse_lift_ambiguity,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transverse_geometric_triple_descent,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transverse_shallow_scale_excluded,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transverse_three_absorbed_shifts,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrixAutoAt_iff_raw,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrixAuto_lift_iff,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrixAuto_depth_criterion,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.squareZeroShear_commutator,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transverse_shear_first_failure,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.geometric_shear_commutator_depth,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.geometric_shear_commutator_first_digit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.geometric_commutator_rectangle,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.scalar_geometric_conjugation_two_digits,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitive_geometric_lift_comparison,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stableHistoryTrace_projected,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.coherentTrace_exit_on_cut,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitiveTrace_history_return_unit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.primitiveTrace_history_return_signal,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.positive_carrier_primitive_history_gap,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.rank_pos_trace_fast_witness,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.towerMatrixMap_read,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.towerMatrixMap_ordered,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.towerMatrixMap_descends,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.backward_return_factors_at_target,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.backward_fixed_precision_annihilator,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.backward_fixed_precision_composition,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tower_forward_backward_multiplication,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.common_depth_component_correction,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.common_depth_correction_fixed_target,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.backward_division_of_absorbed_frame,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.backward_division_iff_full_torsion,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.canonical_backward_p_summand_test,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.backward_kernel_count_factor,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.backward_minimum_kernel_factor,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.forward_kernel_count_carrierRank,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stable_tate_one_step_inverse,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stable_tower_rectangle_points,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stable_forward_zero_branch,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariantFactor_primitive_directions,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariantFactorKernel_killed,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariantFactorKernel_mono,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariantFactor_paired_kernel_bounds,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariantFactorKernel_scalar_iff,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariantFactorLift_left,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariantFactor_paired_diagonal_bound,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariantFactor_paired_cokernel_bound,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariantFactor_map_integer,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariantFactor_map_coefficient,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariantFactor_descend_integer,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariantFactor_reverse,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariantFactor_quotient_map,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariantFactor_realize_coefficient,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.scalar_quasi_projection,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.orbitSystemKernel_stabilizes,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.orbitSystemKernel_closure,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.fixed_system_zero_of_dense_kernel,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.fixed_invariant_open_of_dense_kernel,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.fixed_system_no_late_separator,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.movingCosetOpen_compl,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.movingCosetOpen_separates_first,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.movingCosetOpen_eventually_distinct,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.originAffineBranch_matches_cut,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateGraphOperator_read,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateGraphDivision_commutes,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateGraphDivision_fibre_card,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateGraphScheme_reduced,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateGraphSchemeParam_read,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateGraphScheme_card,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.exists_tateGraphSchemeDivision,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateGraphSchemeDivision_read,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateGraphSchemeDivision_fibre_card,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateGraphSchemeDivision_finite,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrixTraceAnnihilator_left,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrixTraceAnnihilator_right,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrixTraceAnnihilator_adjoint,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceWitness_graph_frame,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceWitness_not_scalar,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateGraphOperator_comp,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateGraphGroup_mono,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pairedGraphShift_signed,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pairedGraphSkew_relation,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.positivePairedGraphShift_preserves,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pairedGraphAnti_selfOrthogonal,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.finitePairedGraph,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.exists_compatibleTatePairBlock,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.compatibleTatePairBlock_read,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.compatibleTatePairBlock_reduce,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceTorsionCharacter_surjective,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceTorsionCharacter_order,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceDirection_detects,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cyclicTraceAverage_character,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cyclicTraceEnergy_character,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.rank_pos_trace_fast,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.backward_pullback_trace_energy_zero,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.trace_character_ne_backward_pullback,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.traceSurfaceTorsion_card,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.trace_multiplication_fibre_card,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.finite_of_proper_closed_on_curve,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.BundleSection.translationCross_eval,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.BundleSection.translationCross_vanishes,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.traceAxisRoot_eq_loss,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.traceAxis_cross_vanishes,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.multiplication_cut_finite_on_curves,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.traceAxisEigenSection_translate,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.traceAxisEigenSection_exists,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.traceAxisEigenSection_represents,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.rank_pos_primitive_paired_trace,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.normalized_return_avoids_trace_class,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.multiplication_surjective,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.multiplication_closed_fibre_iff,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.multiplication_smooth,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.multiplicationChart_stable,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.multiplicationOnChart_surjective,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.multiplicationOnChart_etale,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.multiplicationOnChart_reducedPair,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.multiplicationChart_geometricPair,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.multiplicationChart_equalizes,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.multiplicationOnChart_descendSection,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.multiplicationOnChart_descendUnit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.multiplicationPull_descendUnit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.multiplicationPull_injective,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.multiplicationDeckLift_unit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.multiplicationDeckCharacter_read,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.multiplicationDeckCharacter_independent,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.Cocycle.multiplication_pull_difference,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.multiplicationDeckCharacter_of_comparison,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.multiplicationDeckCharacter_levelOne,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.downstairs_difference_of_trivial_commutators,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.contractionPair_table,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.contractionTensor_mul,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.contraction_threefold,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.directedContraction_tensor,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.directedContraction_weight_unit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.directedContraction_span,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.directedContractionBasis_apply,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.carrierRank_zero_of_contractionDigits,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.carrierRank_zero_of_paired_contractionDigits,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.correctedTransfer_liveExtension,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.signed_at_indexed_exit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.indexedFirstEntry_exact,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.indexedFirstEntry_split,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.aligned_contraction_cancels,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.splitIndexedFirstEntry_zero,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.split_displacement_step,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.split_displacement_exit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pairedTensor_zero_left,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pairedTensor_zero_right,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pairedTensor_add_left,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pairedTensor_add_right,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pairedTensor_sub_left,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pairedTensor_sub_right,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.quadraticTensor_split,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.mixedTensor_step,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.quadraticTensor_live_step,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.splitTensor_source_balance,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.splitTensor_sum,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.splitTriple_expand,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.mixedTensor_at_exit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.mixedTensor_initial,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.mixedTriple_at_exit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.mixedTriple_initial,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.quadraticTensor_square_zero,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.mixedTriple_same_coordinates,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orientedMixedTriple_at_exit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orientedMixedTriple_initial,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orientedMixedTriple_of_zero_total,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pairedTensor_map,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orientedMixedTriple_map,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.read_mixedTensor_step,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.read_splitTensor_exit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.indexedLivePath_total,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.indexedLivePath_tensor_total,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.indexedLivePath_mixedTriple,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.indexedLivePath_oriented_residue,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.liveSweep_pos_iff_indexed,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.liveSweep_le_survival,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.indexedLivePath_mass_lower,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.weighted_mixedTensor_swap,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.read_mixedTensor_swap_indexed,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.indexedWeight_sum,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.indexed_mixedTensor_variance,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pairedTensorAtPrecision_reduce,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stableDigit_eq_history_levelOne,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stableDigit_threefold_signed,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.indexedLivePath_detects_contractionDigit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.indexedLivePath_rank_detected,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.mixedTripleSignal_initial,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.mixedTripleSignal_firstEntry_zero,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.mixedTripleSignal_live_iff,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.mixedTripleSignal_native_bound,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.exists_section_with_fibreValues,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_reindex,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_refine,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_commonRefinement,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_tensor,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_of_divisible_right,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_division_of_discrepancy,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorRoot_division_of_discrepancy,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.mem_invariantCore,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.invariantCore_le,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.invariantCore_stable,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.invariantCore_galois,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.invariantCore_cover,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.exists_affine_torsionOrbit,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.Cocycle.rationalDescent,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorScalar_rationalDescent,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commutatorRoot_rationalDescent,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.commute_of_commutatorRoot_eq_one,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.eq_zero_of_coprime_killed,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.Cocycle.translationDifference_add,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames.Cocycle.translationDifference_pow] do
    unless names.contains name do
      throwError "Missing polarized Tate theorem {name}"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithmetic_exists do
    throwError "Missing Surface.arithmetic_exists"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.unramified_polynomial do
    throwError "Missing Surface.unramified_polynomial"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.coefficient_equiv_exists do
    throwError "Missing Surface.coefficient_equiv_exists"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.division_surjective do
    throwError "Missing Surface.division_surjective"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.finite_periods do
    throwError "Missing Cusp.finite_periods"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.period_balance do
    throwError "Missing Cusp.period_balance"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.continuous_rational do
    throwError "Missing Surface.continuous_rational"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matrix_local do
    throwError "Missing Surface.matrix_local"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.finite_descent do
    throwError "Missing Surface.finite_descent"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram.period_model do
    throwError "Missing ArithmeticDiagram.period_model"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram.discrete_surface do
    throwError "Missing ArithmeticDiagram.discrete_surface"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.critical_period do
    throwError "Missing Cusp.critical_period"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.frame_scale do
    throwError "Missing Cusp.frame_scale"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.cover_dilated do
    throwError "Missing Cusp.cover_dilated"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.centers_bound do
    throwError "Missing Cusp.centers_bound"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.period_of_frame do
    throwError "Missing Cusp.period_of_frame"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.window_zero do
    throwError "Missing Cusp.window_zero"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.horizontal_character do
    throwError "Missing Cusp.horizontal_character"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.dilation_character do
    throwError "Missing Cusp.dilation_character"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.spin_from_orbit do
    throwError "Missing Surface.spin_from_orbit"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.realize_orbit do
    throwError "Missing Surface.realize_orbit"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithmetic_words do
    throwError "Missing Surface.arithmetic_words"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.finite_twist do
    throwError "Missing Surface.finite_twist"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram.all_tables do
    throwError "Missing ArithmeticDiagram.all_tables"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.analytic_cuspidal do
    throwError "Missing Cusp.analytic_cuspidal"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.analytic_scale do
    throwError "Missing Cusp.analytic_scale"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.chart_interior do
    throwError "Missing Cusp.chart_interior"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp.adelic_volume do
    throwError "Missing Cusp.adelic_volume"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Places.global_compact do
    throwError "Missing Places.global_compact"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Places.global_countable do
    throwError "Missing Places.global_countable"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram.cuspidal_surface do
    throwError "Missing ArithmeticDiagram.cuspidal_surface"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cofinal_return do
    throwError "Missing Surface.cofinal_return"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orbit_return do
    throwError "Missing Surface.orbit_return"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orbitReading_exists do
    throwError "Missing Surface.orbitReading_exists"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.below_all do
    throwError "Missing Surface.below_all"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.simultaneous_spin do
    throwError "Missing Surface.simultaneous_spin"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck.orbit_betti do
    throwError "Missing Deck.orbit_betti"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck.symplectic_return do
    throwError "Missing Deck.symplectic_return"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck.orbit_hecke do
    throwError "Missing Deck.orbit_hecke"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck.every_class_marked do
    throwError "Missing Deck.every_class_marked"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck.survives_iff do
    throwError "Missing Deck.survives_iff"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck.average_descends do
    throwError "Missing Deck.average_descends"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck.frob_restriction do
    throwError "Missing Deck.frob_restriction"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.hecke_component do
    throwError "Missing Betti.hecke_component"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.twist_left do
    throwError "Missing Betti.twist_left"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.readings_recovered do
    throwError "Missing Surface.readings_recovered"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.spectral_return do
    throwError "Missing Surface.spectral_return"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.spectrum_unique do
    throwError "Missing Surface.spectrum_unique"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.spectrum_finite do
    throwError "Missing Surface.spectrum_finite"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Radial.simultaneous do
    throwError "Missing Radial.simultaneous"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram.cuspidal_spectrum do
    throwError "Missing ArithmeticDiagram.cuspidal_spectrum"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Radial.determine do
    throwError "Missing Radial.determine"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.spin_determined do
    throwError "Missing Surface.spin_determined"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin.dense_of_scalar do
    throwError "Missing Spin.dense_of_scalar"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin.tests_of_gram do
    throwError "Missing Spin.tests_of_gram"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin.absolute_tests do
    throwError "Missing Spin.absolute_tests"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin.open_mismatch do
    throwError "Missing Spin.open_mismatch"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.split_packet_trace do
    throwError "Missing Surface.split_packet_trace"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.CyclicDetector.mass_pos do
    throwError "Missing CyclicDetector.mass_pos"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.CyclicDetector.degree_cancel do
    throwError "Missing CyclicDetector.degree_cancel"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.CyclicDetector.detects_prime do
    throwError "Missing CyclicDetector.detects_prime"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries.euler_product do
    throwError "Missing IdealSeries.euler_product"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries.fixed_count do
    throwError "Missing IdealSeries.fixed_count"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.DetectorFields.power_hit do
    throwError "Missing DetectorFields.power_hit"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.no_omission do
    throwError "Missing Surface.no_omission"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.good_power_density do
    throwError "Missing Surface.good_power_density"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.trace_from_good do
    throwError "Missing Surface.trace_from_good"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.split_good_prime do
    throwError "Missing Surface.split_good_prime"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.good_correction do
    throwError "Missing Surface.good_correction"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.descent_alternatives do
    throwError "Missing Surface.descent_alternatives"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.square_from_good do
    throwError "Missing Surface.square_from_good"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.twist_alternatives do
    throwError "Missing Surface.twist_alternatives"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Boundary.good_exclusion do
    throwError "Missing Boundary.good_exclusion"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Boundary.residual_alternatives do
    throwError "Missing Boundary.residual_alternatives"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin.three_gram do
    throwError "Missing Spin.three_gram"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.split_or_missing do
    throwError "Missing Surface.split_or_missing"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.character_of_three do
    throwError "Missing Surface.character_of_three"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.twist_of_four do
    throwError "Missing Surface.twist_of_four"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.deep_power do
    throwError "Missing Surface.deep_power"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.read_unipotent do
    throwError "Missing Surface.read_unipotent"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.deep_gram do
    throwError "Missing Surface.deep_gram"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.ground_split do
    throwError "Missing Surface.ground_split"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.ground_twist do
    throwError "Missing Surface.ground_twist"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.ground_descent do
    throwError "Missing Surface.ground_descent"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.frame_words do
    throwError "Missing Surface.frame_words"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.frame_degree do
    throwError "Missing Surface.frame_degree"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.ground_of_degree do
    throwError "Missing Surface.ground_of_degree"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.point_witness do
    throwError "Missing Surface.point_witness"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orbit_degree do
    throwError "Missing Surface.orbit_degree"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.occurs_iff do
    throwError "Missing Surface.occurs_iff"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.returns_iff do
    throwError "Missing Surface.returns_iff"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.frame_comparison do
    throwError "Missing Surface.frame_comparison"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.frame_field_trivial do
    throwError "Missing Surface.frame_field_trivial"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.kernel_finite do
    throwError "Missing Surface.kernel_finite"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orbit_stable do
    throwError "Missing Surface.orbit_stable"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orbit_killed do
    throwError "Missing Surface.orbit_killed"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.compatible_limit do
    throwError "Missing Surface.compatible_limit"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.scalar_kill do
    throwError "Missing Surface.scalar_kill"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.return_at_depth do
    throwError "Missing Surface.return_at_depth"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.span_of_returns do
    throwError "Missing Surface.span_of_returns"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.separated_depths do
    throwError "Missing Surface.separated_depths"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.finite_targets do
    throwError "Missing Surface.finite_targets"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.failure_sequence do
    throwError "Missing Surface.failure_sequence"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.failure_separates_sections do
    throwError "Missing Surface.failure_separates_sections"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.preserves_multiply do
    throwError "Missing Surface.preserves_multiply"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.scalar_on_points do
    throwError "Missing Surface.scalar_on_points"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithmetic_sequence do
    throwError "Missing Surface.arithmetic_sequence"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.compare_of_isogeny_finiteness do
    throwError "Missing Surface.compare_of_isogeny_finiteness"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariant_space do
    throwError "Missing Surface.invariant_space"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.proper_subspace_escape do
    throwError "Missing Surface.proper_subspace_escape"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithmetic_alternative do
    throwError "Missing Surface.arithmetic_alternative"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.multiplication_finite do
    throwError "Missing Surface.multiplication_finite"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stable_chart do
    throwError "Missing Surface.stable_chart"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.patch_cover do
    throwError "Missing Surface.patch_cover"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.onFour_add do
    throwError "Missing Surface.onFour_add"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.local_spectrum do
    throwError "Missing Surface.local_spectrum"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.projection_fixed do
    throwError "Missing Surface.projection_fixed"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.descend_affine do
    throwError "Missing Surface.descend_affine"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.local_reverse do
    throwError "Missing Surface.local_reverse"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.quotient_cocycle do
    throwError "Missing Surface.quotient_cocycle"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.reverse_square do
    throwError "Missing Surface.reverse_square"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariant_localization do
    throwError "Missing Surface.invariant_localization"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.fixed_open do
    throwError "Missing Surface.fixed_open"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.quotient_range_inf do
    throwError "Missing Surface.quotient_range_inf"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.global_multiplication do
    throwError "Missing Surface.global_multiplication"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.global_fibre do
    throwError "Missing Surface.global_fibre"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.geometric_reverse do
    throwError "Missing Surface.geometric_reverse"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.global_finite do
    throwError "Missing Surface.global_finite"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.free_projective do
    throwError "Missing Surface.free_projective"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.global_flat do
    throwError "Missing Surface.global_flat"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.global_translates do
    throwError "Missing Surface.global_translates"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.descend_sum do
    throwError "Missing Surface.descend_sum"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.target_assoc do
    throwError "Missing Surface.target_assoc"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.point_add do
    throwError "Missing Surface.point_add"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orbit_presented do
    throwError "Missing Surface.orbit_presented"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orbit_proper do
    throwError "Missing Surface.orbit_proper"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.orbit_integral do
    throwError "Missing Surface.orbit_integral"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.integral_sequence do
    throwError "Missing Surface.integral_sequence"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.exact_kernel do
    throwError "Missing Surface.exact_kernel"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.realized_isogeny do
    throwError "Missing Surface.realized_isogeny"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotAction.pisot_generates do
    throwError "Missing PisotAction.pisot_generates"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.recover_power do
    throwError "Missing Surface.recover_power"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.least_span do
    throwError "Missing Surface.least_span"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.uniform_iff_principal do
    throwError "Missing Surface.uniform_iff_principal"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.absolute_from_frame do
    throwError "Missing Surface.absolute_from_frame"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.uniform_of_absolute do
    throwError "Missing Surface.uniform_of_absolute"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.one_return_full do
    throwError "Missing Surface.one_return_full"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pisot_tate_transfer do
    throwError "Missing Surface.pisot_tate_transfer"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.persistent_iff do
    throwError "Missing Surface.persistent_iff"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.surviving_thread do
    throwError "Missing Surface.surviving_thread"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tate_dichotomy do
    throwError "Missing Surface.tate_dichotomy"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.motion_point do
    throwError "Missing Surface.motion_point"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.fixed_pushout do
    throwError "Missing Surface.fixed_pushout"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.chart_conjugacy do
    throwError "Missing Surface.chart_conjugacy"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.all_prime_transfer do
    throwError "Missing Surface.all_prime_transfer"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.source_fixed_span do
    throwError "Missing Surface.source_fixed_span"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.trace_span do
    throwError "Missing Surface.trace_span"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.effective_chart do
    throwError "Missing Surface.effective_chart"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.field_square do
    throwError "Missing Surface.field_square"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.field_invariant do
    throwError "Missing Surface.field_invariant"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.descend_field_map do
    throwError "Missing Surface.descend_field_map"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.turn_mul do
    throwError "Missing Surface.turn_mul"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithmetic_model do
    throwError "Missing Surface.arithmetic_model"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.field_proper do
    throwError "Missing Surface.field_proper"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.field_integral do
    throwError "Missing Surface.field_integral"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.isogeny_basechange do
    throwError "Missing Surface.isogeny_basechange"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.actual_descent do
    throwError "Missing Surface.actual_descent"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.principal_collision do
    throwError "Missing Surface.principal_collision"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithmetic_tate_alternative do
    throwError "Missing Surface.arithmetic_tate_alternative"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.principal_descent do
    throwError "Missing Surface.principal_descent"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.return_annihilates do
    throwError "Missing Surface.return_annihilates"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.exact_loss do
    throwError "Missing Surface.exact_loss"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.common_loss do
    throwError "Missing Surface.common_loss"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.loss_step do
    throwError "Missing Surface.loss_step"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.largest_absorbed do
    throwError "Missing Surface.largest_absorbed"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.exact_growth do
    throwError "Missing Surface.exact_growth"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.exact_common_count do
    throwError "Missing Surface.exact_common_count"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithmetic_back do
    throwError "Missing Surface.arithmetic_back"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithmetic_minimum do
    throwError "Missing Surface.arithmetic_minimum"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithmetic_growth do
    throwError "Missing Surface.arithmetic_growth"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.small_kernel_iff do
    throwError "Missing Surface.small_kernel_iff"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.enter_all do
    throwError "Missing Surface.enter_all"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stable_card do
    throwError "Missing Surface.stable_card"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stable_growth do
    throwError "Missing Surface.stable_growth"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.finite_width_iff do
    throwError "Missing Surface.finite_width_iff"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.trace_repeat do
    throwError "Missing Surface.trace_repeat"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.trace_alternative do
    throwError "Missing Surface.trace_alternative"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.trace_finite_iff do
    throwError "Missing Surface.trace_finite_iff"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.all_prime_growth do
    throwError "Missing Surface.all_prime_growth"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.column_action do
    throwError "Missing Surface.column_action"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cross_onto do
    throwError "Missing Surface.cross_onto"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.column_separation do
    throwError "Missing Surface.column_separation"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.readable_full do
    throwError "Missing Surface.readable_full"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.digit_difference do
    throwError "Missing Surface.digit_difference"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.three_floor do
    throwError "Missing Surface.three_floor"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.three_or_zero do
    throwError "Missing Surface.three_or_zero"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stable_onto do
    throwError "Missing Surface.stable_onto"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stable_kernel do
    throwError "Missing Surface.stable_kernel"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stable_balance do
    throwError "Missing Surface.stable_balance"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.exponent_balance do
    throwError "Missing Surface.exponent_balance"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithmetic_exponent do
    throwError "Missing Surface.arithmetic_exponent"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cubic_kernel_iff do
    throwError "Missing Surface.cubic_kernel_iff"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.all_prime_balance do
    throwError "Missing Surface.all_prime_balance"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.full_cut_rep do
    throwError "Missing Surface.full_cut_rep"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pull_inside do
    throwError "Missing Surface.pull_inside"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cut_separates do
    throwError "Missing Surface.cut_separates"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cut_agree do
    throwError "Missing Surface.cut_agree"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cut_total do
    throwError "Missing Surface.cut_total"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cut_onto do
    throwError "Missing Surface.cut_onto"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cut_unique do
    throwError "Missing Surface.cut_unique"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.match_formula do
    throwError "Missing Surface.match_formula"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.match_galois do
    throwError "Missing Surface.match_galois"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cut_rigidity do
    throwError "Missing Surface.cut_rigidity"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cut_lower do
    throwError "Missing Surface.cut_lower"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cut_upper do
    throwError "Missing Surface.cut_upper"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.match_nested do
    throwError "Missing Surface.match_nested"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.match_compose do
    throwError "Missing Surface.match_compose"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matched_count do
    throwError "Missing Surface.matched_count"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.minimum_cut do
    throwError "Missing Surface.minimum_cut"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.matched_windows do
    throwError "Missing Surface.matched_windows"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transport_value do
    throwError "Missing Surface.transport_value"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transport_add do
    throwError "Missing Surface.transport_add"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transport_projection do
    throwError "Missing Surface.transport_projection"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transport_split do
    throwError "Missing Surface.transport_split"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transport_kernel do
    throwError "Missing Surface.transport_kernel"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.endpoint_sum do
    throwError "Missing Surface.endpoint_sum"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.moment_tel do
    throwError "Missing Surface.moment_tel"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.endpoint_cap do
    throwError "Missing Surface.endpoint_cap"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.moment_area do
    throwError "Missing Surface.moment_area"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.longest_cut do
    throwError "Missing Surface.longest_cut"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.returning_cut do
    throwError "Missing Surface.returning_cut"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.axial_zero do
    throwError "Missing Surface.axial_zero"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.axial_area do
    throwError "Missing Surface.axial_area"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.axial_attained do
    throwError "Missing Surface.axial_attained"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.axial_collar do
    throwError "Missing Surface.axial_collar"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.square_closed do
    throwError "Missing Surface.square_closed"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.square_read do
    throwError "Missing Surface.square_read"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.strip_closed do
    throwError "Missing Surface.strip_closed"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.strip_read do
    throwError "Missing Surface.strip_read"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.strip_slow do
    throwError "Missing Surface.strip_slow"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.transverse_not_annihilator do
    throwError "Missing Surface.transverse_not_annihilator"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.inflation_moment do
    throwError "Missing Surface.inflation_moment"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.inflation_reflects do
    throwError "Missing Surface.inflation_reflects"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.moment_factors do
    throwError "Missing Surface.moment_factors"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cut_strip do
    throwError "Missing Surface.cut_strip"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.projected_moment do
    throwError "Missing Surface.projected_moment"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.detection_or_transport do
    throwError "Missing Surface.detection_or_transport"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.strip_step_failure do
    throwError "Missing Surface.strip_step_failure"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.moving_back do
    throwError "Missing Surface.moving_back"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.moving_read do
    throwError "Missing Surface.moving_read"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.moving_sum do
    throwError "Missing Surface.moving_sum"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.moving_step do
    throwError "Missing Surface.moving_step"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.moving_full do
    throwError "Missing Surface.moving_full"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.moving_witness do
    throwError "Missing Surface.moving_witness"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.reciprocal_excluded do
    throwError "Missing Surface.reciprocal_excluded"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.drift_injective do
    throwError "Missing Surface.drift_injective"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.reflect_quiet do
    throwError "Missing Surface.reflect_quiet"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.width_drift do
    throwError "Missing Surface.width_drift"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.shift_slope do
    throwError "Missing Surface.shift_slope"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.sublinear_drift do
    throwError "Missing Surface.sublinear_drift"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.slow_width_slope do
    throwError "Missing Surface.slow_width_slope"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.square_constant do
    throwError "Missing Surface.square_constant"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.strip_vector do
    throwError "Missing Surface.strip_vector"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.growing_vector do
    throwError "Missing Surface.growing_vector"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.changing_discrepancy do
    throwError "Missing Surface.changing_discrepancy"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.changing_width_comparison do
    throwError "Missing Surface.changing_width_comparison"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.length_drift do
    throwError "Missing Surface.length_drift"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pisot_dual do
    throwError "Missing Surface.pisot_dual"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.error_annihilator do
    throwError "Missing Surface.error_annihilator"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.length_subtraction do
    throwError "Missing Surface.length_subtraction"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.anchored_square do
    throwError "Missing Surface.anchored_square"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.anchored_span do
    throwError "Missing Surface.anchored_span"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.anchored_annihilator do
    throwError "Missing Surface.anchored_annihilator"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.adjusted_pairing do
    throwError "Missing Surface.adjusted_pairing"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.collar_linear do
    throwError "Missing Surface.collar_linear"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.adjusted_error do
    throwError "Missing Surface.adjusted_error"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.paired_formula do
    throwError "Missing Surface.paired_formula"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithmetic_cancellation do
    throwError "Missing Surface.arithmetic_cancellation"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.prefix_stationary do
    throwError "Missing Surface.prefix_stationary"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.finite_cyclic_kill do
    throwError "Missing Surface.finite_cyclic_kill"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.iterated_moment do
    throwError "Missing Surface.iterated_moment"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.inflated_pairing_eval do
    throwError "Missing Surface.inflated_pairing_eval"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cyclic_strip_alternative do
    throwError "Missing Surface.cyclic_strip_alternative"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.side_le_count do
    throwError "Missing Surface.side_le_count"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.strip_count do
    throwError "Missing Surface.strip_count"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithmetic_count do
    throwError "Missing Surface.arithmetic_count"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.fixed_chain_comparison do
    throwError "Missing Surface.fixed_chain_comparison"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.return_segment do
    throwError "Missing Surface.return_segment"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pair_closed do
    throwError "Missing Surface.pair_closed"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pair_slow do
    throwError "Missing Surface.pair_slow"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.pair_expand do
    throwError "Missing Surface.pair_expand"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.paired_evaluation do
    throwError "Missing Surface.paired_evaluation"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.phase_selects do
    throwError "Missing Surface.phase_selects"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.strand_order do
    throwError "Missing Surface.strand_order"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.phase_lift do
    throwError "Missing Surface.phase_lift"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.expansion_parent do
    throwError "Missing Surface.expansion_parent"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.child_term do
    throwError "Missing Surface.child_term"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.expansion_child do
    throwError "Missing Surface.expansion_child"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.child_cap do
    throwError "Missing Surface.child_cap"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.collision_of_gap do
    throwError "Missing Surface.collision_of_gap"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.phase_gap do
    throwError "Missing Surface.phase_gap"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithmetic_collision do
    throwError "Missing Surface.arithmetic_collision"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.fixed_chain_tower do
    throwError "Missing Surface.fixed_chain_tower"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.contribution_index do
    throwError "Missing Surface.contribution_index"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.prefix_recovery do
    throwError "Missing Surface.prefix_recovery"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.signed_prefix_collision do
    throwError "Missing Surface.signed_prefix_collision"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.placed_chain do
    throwError "Missing Surface.placed_chain"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.placed_co do
    throwError "Missing Surface.placed_co"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.source_sum do
    throwError "Missing Surface.source_sum"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.occupied_one do
    throwError "Missing Surface.occupied_one"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.signed_parent_one do
    throwError "Missing Surface.signed_parent_one"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.collision_coefficient do
    throwError "Missing Surface.collision_coefficient"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.frame_absorbed do
    throwError "Missing Surface.frame_absorbed"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.frame_first_live do
    throwError "Missing Surface.frame_first_live"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.frame_diagonal_order do
    throwError "Missing Surface.frame_diagonal_order"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.frame_diagonal_back do
    throwError "Missing Surface.frame_diagonal_back"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.phase_eq_of_order do
    throwError "Missing Surface.phase_eq_of_order"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.all_phase_equality do
    throwError "Missing Surface.all_phase_equality"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.original_exclusion do
    throwError "Missing Surface.original_exclusion"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.history_projection do
    throwError "Missing Surface.history_projection"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.history_kernel do
    throwError "Missing Surface.history_kernel"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.witnessed_history_carrier do
    throwError "Missing Surface.witnessed_history_carrier"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.unique_projection do
    throwError "Missing Surface.unique_projection"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.original_trap_exclusion do
    throwError "Missing Surface.original_trap_exclusion"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.clear_multiplier do
    throwError "Missing Surface.clear_multiplier"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.digit_step do
    throwError "Missing Surface.digit_step"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.phase_zero do
    throwError "Missing Surface.phase_zero"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.phase_step do
    throwError "Missing Surface.phase_step"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.phase_iter do
    throwError "Missing Surface.phase_iter"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.phase_back do
    throwError "Missing Surface.phase_back"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.phase_balance do
    throwError "Missing Surface.phase_balance"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.history_of_split do
    throwError "Missing Surface.history_of_split"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.carrier_collision_law do
    throwError "Missing Surface.carrier_collision_law"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.divisible_integral_zero do
    throwError "Missing Surface.divisible_integral_zero"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.adic_integral_zero do
    throwError "Missing Surface.adic_integral_zero"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.thread_integral_zero do
    throwError "Missing Surface.thread_integral_zero"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.adelic_tate_detection do
    throwError "Missing Surface.adelic_tate_detection"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.persistent_residue do
    throwError "Missing Surface.persistent_residue"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.residue_transport do
    throwError "Missing Surface.residue_transport"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.finite_read_absorbed do
    throwError "Missing Surface.finite_read_absorbed"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.adelic_persistence_iff do
    throwError "Missing Surface.adelic_persistence_iff"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.place_residue do
    throwError "Missing Surface.place_residue"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cylinder_matches do
    throwError "Missing Surface.cylinder_matches"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.persistent_prefix_read do
    throwError "Missing Surface.persistent_prefix_read"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.loss_lifts do
    throwError "Missing Surface.loss_lifts"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.prefix_separation do
    throwError "Missing Surface.prefix_separation"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.prefix_growth do
    throwError "Missing Surface.prefix_growth"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.short_generators do
    throwError "Missing Surface.short_generators"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.least_prime_gcd do
    throwError "Missing Surface.least_prime_gcd"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.one_entry_decoder do
    throwError "Missing Surface.one_entry_decoder"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.decode_scalar do
    throwError "Missing Surface.decode_scalar"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.fixed_matches do
    throwError "Missing Surface.fixed_matches"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.fixed_prefix_decoder do
    throwError "Missing Surface.fixed_prefix_decoder"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cofinal_color do
    throwError "Missing Surface.cofinal_color"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stationary_decoder do
    throwError "Missing Surface.stationary_decoder"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.strand_image do
    throwError "Missing Surface.strand_image"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stationary_kernel do
    throwError "Missing Surface.stationary_kernel"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.phase_integer do
    throwError "Missing Surface.phase_integer"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.placed_zero do
    throwError "Missing Surface.placed_zero"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.placed_blind do
    throwError "Missing Surface.placed_blind"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.necessary_precision do
    throwError "Missing Surface.necessary_precision"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.lattice_pool do
    throwError "Missing Surface.lattice_pool"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.access do
    throwError "Missing Surface.LatticePool.access"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.positive_mass do
    throwError "Missing Surface.LatticePool.positive_mass"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.coercive do
    throwError "Missing Surface.LatticePool.coercive"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.common_price do
    throwError "Missing Surface.LatticePool.common_price"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.reading_cost do
    throwError "Missing Surface.reading_cost"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.total_reading_cost do
    throwError "Missing Surface.total_reading_cost"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stationary_mass_cost do
    throwError "Missing Surface.stationary_mass_cost"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.prefixRow_transport do
    throwError "Missing Surface.prefixRow_transport"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.fixed_signal_iff_zero do
    throwError "Missing Surface.fixed_signal_iff_zero"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.live_reading_not_fixed do
    throwError "Missing Surface.live_reading_not_fixed"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.one_entry_complete do
    throwError "Missing Surface.one_entry_complete"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stationary_factorization do
    throwError "Missing Surface.stationary_factorization"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.loss_order_count do
    throwError "Missing Surface.loss_order_count"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.exact_energy_sum do
    throwError "Missing Surface.exact_energy_sum"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.joint_survival do
    throwError "Missing Surface.joint_survival"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.joint_prefix_gap do
    throwError "Missing Surface.joint_prefix_gap"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.indexed_offset do
    throwError "Missing Surface.LatticePool.indexed_offset"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.pullback_sweep do
    throwError "Missing Surface.LatticePool.pullback_sweep"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.at_exit do
    throwError "Missing Surface.LatticePool.at_exit"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.arithmetic_sweep do
    throwError "Missing Surface.LatticePool.arithmetic_sweep"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.first_entry_split do
    throwError "Missing Surface.LatticePool.first_entry_split"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.lifted_summability do
    throwError "Missing Surface.LatticePool.lifted_summability"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.exit_space_exact do
    throwError "Missing Surface.exit_space_exact"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.exit_identity do
    throwError "Missing Surface.LatticePool.exit_identity"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LatticePool.exit_carrier do
    throwError "Missing Surface.LatticePool.exit_carrier"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.split_history do
    throwError "Missing Surface.split_history"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.lifted_LCP do
    throwError "Missing Surface.lifted_LCP"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.coherent_exit_LCP do
    throwError "Missing Surface.coherent_exit_LCP"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.limit_persistence_iff do
    throwError "Missing Surface.limit_persistence_iff"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.carrier_kernel do
    throwError "Missing Surface.carrier_kernel"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.carrier_onto do
    throwError "Missing Surface.carrier_onto"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.carrier_rank do
    throwError "Missing Surface.carrier_rank"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.projected_range do
    throwError "Missing Surface.projected_range"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.exit_equivariant do
    throwError "Missing Surface.exit_equivariant"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.paired_history_iff do
    throwError "Missing Surface.paired_history_iff"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.rank_lifted_LCP do
    throwError "Missing Surface.rank_lifted_LCP"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.quotient_integral_zero do
    throwError "Missing Surface.quotient_integral_zero"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count.card_square do
    throwError "Missing Curve249Count.card_square"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count.card_line do
    throwError "Missing Curve249Count.card_line"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count.frobenius_word_23 do
    throwError "Missing Curve249Count.frobenius_word_23"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count.no_ratio_eleven do
    throwError "Missing Curve249Count.no_ratio_eleven"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count.witness_31_mod_5 do
    throwError "Missing Curve249Count.witness_31_mod_5"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count.P11_factor do
    throwError "Missing Curve249Count.P11_factor"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count.frob_11 do
    throwError "Missing Curve249Count.frob_11"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.no_frame_iff_carrier do
    throwError "Missing Surface.no_frame_iff_carrier"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.frames_of_carrier do
    throwError "Missing Surface.frames_of_carrier"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison.span_iff_orbit do
    throwError "Missing TraceComparison.span_iff_orbit"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.positive_branch do
    throwError "Missing Surface.positive_branch"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.frame_trichotomy do
    throwError "Missing Surface.frame_trichotomy"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.shear_iff do
    throwError "Missing Surface.shear_iff"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.residual_range do
    throwError "Missing Surface.residual_range"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.residual_bounded do
    throwError "Missing Surface.residual_bounded"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.geometric_block do
    throwError "Missing Surface.geometric_block"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.signed_trace do
    throwError "Missing Surface.signed_trace"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.chain_block do
    throwError "Missing Surface.chain_block"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison.orbit_carriers_full do
    throwError "Missing TraceComparison.orbit_carriers_full"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.frames_iff_absolute do
    throwError "Missing Surface.frames_iff_absolute"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.positive_absolute do
    throwError "Missing Surface.positive_absolute"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tangent_bijective do
    throwError "Missing Surface.tangent_bijective"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.differential_scale do
    throwError "Missing Surface.differential_scale"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tower_volume do
    throwError "Missing Surface.tower_volume"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tower_balance do
    throwError "Missing Surface.tower_balance"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.isogenyDifferential_bijective do
    throwError "Missing Surface.isogenyDifferential_bijective"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithIsogeny_back_pair do
    throwError "Missing Surface.arithIsogeny_back_pair"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.lattice_sandwich do
    throwError "Missing Surface.lattice_sandwich"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.quotient_card_pow_p do
    throwError "Missing Surface.quotient_card_pow_p"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tower_height_law do
    throwError "Missing Surface.tower_height_law"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tangentDeriv_map do
    throwError "Missing Surface.tangentDeriv_map"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.chartLattice_tower_sandwich do
    throwError "Missing Surface.chartLattice_tower_sandwich"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.unconditional_tower_sandwich do
    throwError "Missing Surface.unconditional_tower_sandwich"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.bounded_exponent_lattices_finite do
    throwError "Missing Surface.bounded_exponent_lattices_finite"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.step_back_pair do
    throwError "Missing Surface.step_back_pair"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariant_step_mono do
    throwError "Missing Surface.invariant_step_mono"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariant_step_p_bound do
    throwError "Missing Surface.invariant_step_p_bound"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stepMulP_injective_iff do
    throwError "Missing Surface.stepMulP_injective_iff"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.towerHeight_bounded_of_balanced do
    throwError "Missing Surface.towerHeight_bounded_of_balanced"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.kernel_saturated do
    throwError "Missing Surface.kernel_saturated"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tower_back_square do
    throwError "Missing Surface.tower_back_square"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.back_square_pullback_points do
    throwError "Missing Surface.back_square_pullback_points"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.torsion_direct_sum do
    throwError "Missing Surface.torsion_direct_sum"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.backStepKer_trivial_iff_uniform do
    throwError "Missing Surface.backStepKer_trivial_iff_uniform"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.kernel_saturated_pow do
    throwError "Missing Surface.kernel_saturated_pow"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.torsion_pow_direct_sum do
    throwError "Missing Surface.torsion_pow_direct_sum"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stableKer_inter_torsion do
    throwError "Missing Surface.stableKer_inter_torsion"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tateBack_ker_bijective do
    throwError "Missing Surface.tateBack_ker_bijective"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tate_exact_splits do
    throwError "Missing Surface.tate_exact_splits"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tangent_finite_of_locallyOfFiniteType do
    throwError "Missing Surface.tangent_finite_of_locallyOfFiniteType"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.chartLattice_quotient_finite do
    throwError "Missing Surface.chartLattice_quotient_finite"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.northcott_ringOfIntegers do
    throwError "Missing Surface.northcott_ringOfIntegers"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.northcott_tuple do
    throwError "Missing Surface.northcott_tuple"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.finiteType_of_field_pushout do
    throwError "Missing Surface.finiteType_of_field_pushout"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithBase_locallyOfFiniteType do
    throwError "Missing Surface.arithBase_locallyOfFiniteType"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.arithObject_locallyOfFiniteType do
    throwError "Missing Surface.arithObject_locallyOfFiniteType"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.isogenyTangent_finite do
    throwError "Missing Surface.isogenyTangent_finite"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.isogenyTangent_finrank_eq do
    throwError "Missing Surface.isogenyTangent_finrank_eq"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.step_dual_card_product do
    throwError "Missing Surface.step_dual_card_product"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.mod_p_card_eq do
    throwError "Missing Surface.mod_p_card_eq"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.chain_step_exp_balance do
    throwError "Missing Surface.chain_step_exp_balance"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.exists_tower_generating_chart do
    throwError "Missing Surface.exists_tower_generating_chart"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stalkDeriv_germ do
    throwError "Missing Surface.stalkDeriv_germ"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stalkDeriv_map do
    throwError "Missing Surface.stalkDeriv_map"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.generic_stalkTower do
    throwError "Missing Surface.generic_stalkTower"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stalkTower_unconditional do
    throwError "Missing Surface.stalkTower_unconditional"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stalkDeriv_mul do
    throwError "Missing Surface.stalkDeriv_mul"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.integralStalkSubring_p_stable do
    throwError "Missing Surface.integralStalkSubring_p_stable"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.integralStalkSubring_lattice_eq do
    throwError "Missing Surface.integralStalkSubring_lattice_eq"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.invariantStalkSubring_tower do
    throwError "Missing Surface.invariantStalkSubring_tower"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.exists_nat_smul_mem_integralClosure do
    throwError "Missing Surface.exists_nat_smul_mem_integralClosure"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.fullRank_lattice_mod_p_card do
    throwError "Missing Surface.fullRank_lattice_mod_p_card"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.fullRank_invariantStalkSubring_tower do
    throwError "Missing Surface.fullRank_invariantStalkSubring_tower"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cumulative_index_card do
    throwError "Missing Surface.cumulative_index_card"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.cumulative_scaled_index_card do
    throwError "Missing Surface.cumulative_scaled_index_card"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.covolume_product_balance do
    throwError "Missing Surface.covolume_product_balance"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.stepHeightDefect_dual_neg do
    throwError "Missing Surface.stepHeightDefect_dual_neg"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tower_covolume_law do
    throwError "Missing Surface.tower_covolume_law"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.quad_one_card do
    throwError "Missing Surface.quad_one_card"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.tower_exponent_spec do
    throwError "Missing Surface.tower_exponent_spec"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.mem_arithTowerLattice do
    throwError "Missing Surface.mem_arithTowerLattice"
  for nm in [`stableHull_smul_mem, `stableTrace_mem, `stableNorm_mem, `stableTrace_of_fixed, `relTrace_mem, `relTrace_of_fixed, `fixedSub_sup, `levelSubgroup_index, `towerFixedRing_anti, `towerFixedRing_top, `tower_relTrace_index, `one_base, `power_origin, `nil_coord, `nil_mem_originChart, `identity_mem_originChart, `originOpen_affine, `identity_mem_originOpen, `originToLevel_injective, `originToLevel_mem, `mem_originLattice, `stableTrace_eq_relTrace, `compareMap_proj, `forward_stepIsogeny, `forward_stepBack, `chartMap_step, `chartMap_self, `originToLevel_eq_appLE, `chartMap_fixed, `chartPull_fixed, `chartMap_step_le, `chartPull_step, `power_coord, `power_maps_chart, `pChart_enter, `chartMap_back, `pChart_pull, `originLattice_eq_stalkLattice, `exists_origin_generators, `originTowerLattice_zero, `origin_tower_spec, `origin_exponent_spec, `kernel_p_mem, `deckP_level, `shift_power, `totalMove_power, `relTrace_transport, `deck_pChart, `pChartHom_smul, `pChartHom_fixed, `pChartHom_relTrace_of, `canRing_smul, `originGens_mem_canFixed, `pChart_canFixed, `tower_relTrace_index_of, `kernel_saturated_of, `canonical_trace_spec, `chartMap_back_le, `pChart_origin, `canLattice_eq_stalkLattice, `canLattice_zero_le, `origin_p_bound, `origin_stepMulP_spec, `mem_setTower, `setTower_mono, `setTower_p, `identityStalkMap_germ, `originGens_germ_mem, `canGerms_step, `canGerms_back, `canMap_zero, `canMap_step, `canFilter_step, `canFilter_back, `canTower_mono, `canTower_p, `canTower_zero, `canTower_zero_eq_origin, `canTower_span, `canTower_fg, `canTower_balance, `canTower_exponent_spec, `canTower_stepMulP_spec, `canonical_step_trace, `canonical_back_trace, `chartMap_galois, `chartPull_galois_fixed, `galois_relTrace, `originToLevel_descendedStepTrace, `descendedStepTrace_comp_step, `descendedStepTrace_canFixed, `descendedStepTrace_deriv_comp_step, `nilChart_enter, `nilChart_pChart, `nilChart_fieldChart, `evalZero_pChart, `evalZero_fieldChart, `fieldChart_pChart, `deckStepHom_surjective, `deckStepHom_bijective, `deckStepHom_conj, `iterDeckHom_conj, `iterDeckHom_bijective, `kerEval_pChart, `kerEval_relTrace, `kerEval_galois, `stepFixSubgroup_open, `stepField_number, `equivariant_mem_stepField, `integralKernelSubmodule_mono, `kernel_ring_stabilizes, `integralKernelSubring_mono, `integralKernelSubring_stabilizes, `kernelCotangent_stabilizes, `kernelDualSubmodule_anti, `kernelDual_stabilizes, `kernelTrace_eq_relTrace, `kerCotExp_eventually_const, `kernel_towerHeight_stabilizes, `uniformFrames_of_finite_principal_classes, `principal_collision_of_bounded_integral_invariant, `carrier_rank_zero_of_bounded_integral_invariant, `mem_zDualLattice, `zDualLattice_anti, `zDualLattice_smul, `mem_of_zDual_mem, `zDualLattice_fg_and_span, `zDual_quotient_card, `canTower_fg_all, `canCotangent_tower_spec, `canGerms_traceDeriv_mem, `anti_cumulative_index_card, `canCotangent_cumul_card, `canArakelovHeight_step, `canArakelovHeight_telescoping, `canArakelovHeight_bounded_of_balanced, `stalkDeriv_mul_vanishing, `closedDualScale_fix, `closedDualScale_one, `closedDualScale_mul, `sourceCoords_comp, `principal_collision_of_bounded_poly_presentation, `bounded_iff_partial_sums, `eq_zero_of_linear_bounded, `stepHeightDefect_eq_balanceDefect, `canHeight_balance_iff, `stalkDeriv_add_right, `stalkDeriv_zero_right, `traceDiffFun_apply, `traceDiff_mem, `traceDiff_mul_vanish, `tangent_canMap_step, `traceDiff_step, `vanSq_le, `traceDiff_vanSq, `traceDiff_vanIdeal, `cotMap_mk, `step_canVanish, `step_vanSq, `step_vanIdeal, `cotMap_cotStep, `cotMap_cotStep_mem, `stepCotMap_mk, `stepCotMap_target_card, `unit_germ_top, `stalkEval_germ, `nilChart_chartMap, `unit_point_lift, `forgetTest_point, `zeroPoint_eq, `evalZero_chartPull, `kerEval_one, `iterPull_apply, `iterPull_mem, `kernelToImage_aug, `canRep_fst, `canRep_snd, `repIdeal_fst, `repSq_fst, `repSq_le, `repIdeal_chartVan, `kerEval_chartVanSnd_mem, `repToKer_mul, `kerEval_chartPull_one, `repCotToOmega_mk, `repCotToKer_mk, `subringCotMap_mk, `intEmbed_injective, `iterPull_eq_intEmbed, `intKerImage_le, `iterPull_mem_int, `kernelToInt_injective, `kernelToInt_surjective, `kernelToInt_aug_iff, `kernelCotIntEquiv_apply, `kernelCotToKerCot_factor, `intKerCot_stabilizes, `mem_oDualLattice, `oDualLattice_anti, `oDualLattice_smul, `oDual_quot_ptorsion, `canLDual_anti, `canLDual_p, `canLDual_quot_ptorsion, `traceDual_apply, `traceDual_mem, `ldiffFun_apply, `traceDual_ldiff, `ldiff_mem, `ldiff_mul_vanish, `ldiff_step, `ldiff_vanSq, `ldiff_vanIdeal, `lcotMap_mk, `lcotMap_cotStep_mem, `stepCotMap_factor, `repCotToOmega_factor, `intRepSq_le, `intRep_sub, `intRepIdeal_le, `intRepSq_le_repSq, `intRep_mem_intChartVan, `intRepIdeal_le_intChartVan, `intChartVan_canFixed, `intChartSnd_eq, `intChart_mem_intKerImage, `intChartEval_aug, `intRepToKer_val, `intRepToKer_mul, `intRepCotToInt_mk, `intRepCotToInt_mk_eq_zero_iff, `intRepCotToInt_vanish, `intRepCot_square, `intRepCotToLDual_mk, `codiff_mul, `one_mem_integralClosure, `exists_codiff_coprime, `canTower_smul_mem, `eq_of_trace_mul, `traceDual_surjective, `dinvDual_traceDual, `traceDual_mem_dinv, `traceDinvStep_bijective, `alphaStep_bijective, `canLDual_step_card, `stepOpenA_affine, `stepBox_eq, `chartInclusion_refl, `appLE_section_inv, `boxIncl_inv, `boxIncl_inv', `boxIncl_enter, `boxIncl'_enter, `chartMap_boxIncl, `boxIncl'_deck, `boxIncl'_deck_apply, `boxIncl'_field, `boxChart_le, `boxChart_le_U, `boxSections_hom_inv, `boxToLevel_eq_appLE, `levelSmul_eq, `boxDescend_geo, `boxDescend_arith, `boxToLevel_descend, `chartPull_boxDescend, `identity_eq_zeroPoint, `stepChart_le_origin, `identity_mem_stepOpen, `chartPull_stepDescend, `stepDescend_germ_mem, `stepDescend_eval, `stalkEval_cenGerm, `stalkDeriv_const_mul_cen, `canVanishO_eval, `ldiff_canVanishO, `vanSqO_le, `diffSpan_smul, `mem_canTower_iff_diffSpan, `vanIdealO_map_ldiff, `diffSpan_le, `ldiff_vanIdealO, `ldiff_vanSqO, `lcotMapO_mk, `lcotMapO_range, `step_canVanishO, `step_vanIdealO, `step_vanSqO, `lcotMapO_cotStepO_mem, `stepLCotMapO_range, `stepLCotMapO_target_card, `exists_int_mul_integral, `codiff_partition, `codiff_of_mul, `tangent_finiteQ, `traceDual_injective, `diffSpan_traceDual_finite, `diffSpan_traceDual_span, `diffSpan_eq_canLDual, `lcotMapO_surjective, `stepLCotMapO_surjective, `stepLCotMapO_range_card, `mem_subringIntClosure, `le_subringIntClosure, `subringIntClosure_map, `fieldChart_pChartHom, `canRing_le_fixed, `canFixed_eq_canRing, `kerEvalFun_canFixed, `intKerImage_aug_zero, `subringCotangent_subsingleton, `intKerCot_subsingleton, `iterDeckHom_surjective, `kernelCotangent_subsingleton, `canRing_le_intCanRing, `canFixed_le_intCanFixed, `intCanRing_smul, `intCanRing_galois, `pChart_canRing, `pChart_intCanRing, `pChart_intCanFixed, `intCanKernelSubring_mono, `intCanKernelSubring_stabilizes, `intCanKernelCot_stabilizes, `intCanKerEval_one, `iterPull_mem_intCan, `intCanKernelToInt_injective, `intCanKernelToInt_surjective, `intCanKernelToInt_aug_iff, `intCanChartVan_fixed, `intCanChartSnd_eq, `intCanChart_mem, `intCanChartEval_aug, `intDescRep_eval, `intDescRep_mem_van, `intDescIdeal_le_van, `intDescToKer_val, `intDescRep_snd_mem, `intDescToKer_mul, `intDescCotToInt_mk, `intDescCotToInt_surjective, `intDescCot_kernel_surjective, `ldiff_intDescSq, `intDescLdiff_mk, `exists_int_mul_mem_closure, `mem_of_isIntegral_intClosure, `exists_int_mul_intClosure, `closure_int_mul_integral, `exists_int_mul_mem_intCanRing, `exists_int_mul_mem_intCanFixed, `canGerms_le_intCanGerms, `intCanGerms_step, `intCanGerms_back, `intCanTower_mono, `intCanTower_p, `intCanTower_le_canTower, `intCanTower_zero, `intCanTower_span, `intCanTower_fg, `intCanTower_balance, `intCanTower_exponent_spec, `chartMap_base, `originToLevel_base, `levelRing_zero_closure, `isIntegralElem_map_mem, `pChart_base, `pChartHom_coeffMap, `pChartHom_canConst, `rationalPower_pow_zero, `pChartPow_coord, `pChartPow_canConst, `levelRing_mem_intClosure, `exists_int_mul_intCan, `exists_int_mul_intCanFixed, `kerEvalFun_intCan_multiple, `smul_prod_univ, `orbit_separating, `evalZero_smul, `deckPoint_enter, `deckPoint_injective, `evalZero_deck_sep, `evalZero_coeffMap, `smul_coeffMap, `evalZero_smul_coeffMap, `invariant_sep, `invariant_separating, `invariant_separating_one, `kerEvalFun_intCast_mul, `intCanFixed_separates, `intCanFixed_aug_separates, `exists_intCanKernel_of, `intCanKernelSubring_zero_le, `intCanKernelSubring_separates, `intCanKernelSubring_aug_ne, `intCanKernel_augIdeal_ne_bot, `exists_int_poly_root, `subringCotangent_torsion, `subringCotangent_finite, `intCanKernelCot_finite, `intCanLDual_anti, `intCanTower_smul_mem, `intCanTower_p_bound, `intCanTower_fg_all, `intLdiff_mem, `intCanVanishO_eval, `intVanSqO_le, `intDiffSpan_smul, `mem_intCanTower_iff_diffSpan, `intVanIdealO_map_ldiff, `intDiffSpan_le, `ldiff_intVanIdealO, `ldiff_intVanSqO, `intLcotMapO_mk, `intLcotMapO_range, `step_intCanVanishO, `step_intVanIdealO, `step_intVanSqO, `intLcotMapO_cotStepO_mem, `intCanZDual_step_card, `intCanLDual_step_card, `intDiffSpan_traceDual_finite, `intDiffSpan_traceDual_span, `intDiffSpan_eq_intCanLDual, `intLcotMapO_surjective, `intStepLCotMapO_surjective, `intStepLCotMapO_range_card, `stepDescend_intGerm_mem, `intDescRep_germ_mem, `intGermTower_mono, `intGermTower_p, `intGermTower_le_intCanTower, `intGermTower_fg, `intGermLDual_anti, `intCanLDual_le_intGermLDual, `ldiff_intDescRep_mem, `ldiff_intDescIdeal_mem, `intDescLdiff_mem, `intDescCotToGermLDual_mk, `intDescCotToGermStep_mk, `canIntegral_le_intClosureStalk, `intClosureStalk_closed, `intClosureStalk_p_stable, `intClosureStalk_pow_stable, `chartMap_canMap, `exists_int_poly_root_of_isIntegral, `exists_int_poly_root_closure, `basis_constr_leibniz, `basis_constr_eq, `intCanFixed_delta_one, `stepOpen_chart_point, `stepOpen_le_stepOriginPreimage, `appLE_comp_injective, `boxToLevel_injective, `boxChartPull_injective, `stepChartPull_injective, `stepDescend_germ_eq_step, `chartPull_stepBaseMap, `stepDescend_coeff, `stepDescend_add, `stepDescend_mul, `germ_chartBaseMap, `relTrace_deriv, `intConormal_mul, `intConormal_of_coprime, `stalk_generic_injective, `map_genericPoint, `genericPoint_mem_range, `generic_stalk_injective, `germ_appLE_generic, `mem_intClosure_of_injective, `intClosure_transfer, `forward_power, `chartMap_pow, `chartMap_pChartPow, `originOpen_chart_point, `chart_generic, `canRing_zero_mem, `canRing_succ_mem, `canRing_mem_pow, `chartMap_pow_le, `pChartPow_originToLevel, `germ_originGens_mem, `intCanGerms_canMap_mem, `exists_origin_generators_centred, `originGens_adjoin_top, `originGens_eval_zero, `intClosureStalk_lattice_le, `uniformizer_dvd_of_map_residue, `uniformizer_prime, `isUnit_of_dvd_distinguished, `prime_of_irreducible_map_ne, `powerSeries_irreducible_prime, `powerSeries_ufd, `powerSeries_isIntegrallyClosed, `powerSeries_descend, `adicInt_mem_pow_iff, `adicInt_topRing, `adicInt_unifGroup, `adicInt_uniformizer_lt_one, `adicInt_isAdic, `adicCompletionIntegers_isAdicComplete, `coeff_mem_of_powerSeries_integral, `mem_intSeries, `coeff_rescale_const, `C_mem_intSeries, `rescale_mem_intSeries, `rescale_mem_intSeries_of_mul, `inv_rescale_mem_intSeries, `constantCoeff_geom_sum₂, `intSeries_of_root, `constantCoeff_rescale_const, `rescale_const_natCast, `rescale_const_rescale_const, `GeomBound.mono, `mem_geomSeries, `intSeries_le_geomSeries, `exists_common_geomBound, `C_mem_geomSeries, `inv_mem_intSeries, `inv_mem_geomSeries, `eval_mem_of_coeff_mem, `constantCoeff_eval, `geom_of_root, `geom_sum₂_mul_eval_sub, `root_mvPowerSeries_unique, `exists_root_mvPowerSeries, `standardEtaleBaseMap_X, `standardEtaleBaseMap_constantCoeff, `standardEtaleBaseMap_mem_geomSeries, `standardEtaleTaylor_algebraMap, `standardEtaleTaylor_x_constantCoeff, `standardEtaleTaylor_constantCoeff, `standardEtale_hom_unique, `standardEtaleTaylor_mem_geomSeries, `standardEtale_dualHom_eq_of_vars, `lineRestrict_coeff, `lineRestrict_constantCoeff, `lineRestrict_intSeries, `subst_mem_intSeries, `rescale_subst_comm, `exists_rescale_intSeries_and_subst, `truncDual_fst, `truncDual_snd, `truncDual_C, `exists_int_mul_mem_integers, `exists_common_nat_mul_mem_integers, `exists_monic_lift_powerSeries, `exists_nat_mul_germ_mem_canIntegral, `stalk_intClosure_lattice_span_abstract, `intClosureStalk_lattice_span, `intGermTower_span, `intGermTower_smul_mem, `intGermTower_balance, `intGermTower_exponent_spec, `intGermZDual_step_card, `intGermLDual_step_card, `chain_cumulative_card, `chainHeight_step, `chainHeight_telescoping, `stepHeightDefect_eq_mul, `chainHeight_bounded_iff, `intGermLDual_cumul_card, `intGermStepExp_le, `orbitKernel_card_step, `germArakelovHeight_step, `germArakelovHeight_telescoping, `germHeight_balance_iff, `oSpan_smul, `subset_oSpan, `mem_oPredual_iff_oSpan, `oSpan_le, `oSpan_traceDual_finite, `oSpan_traceDual_span, `oSpan_eq_oDualLattice, `intGermTower_eq_oPredual, `intGermDiffSpan_eq_intGermLDual, `intGermVanishO_eval, `intGermVanSqO_le, `intGermVanIdealO_map_ldiff, `ldiff_intGermVanIdealO, `ldiff_intGermVanSqO, `intGermLcotMapO_mk, `intGermLcotMapO_surjective, `intGermStepLMap_surjective, `intGermStepLMap_range_card, `exists_distinguished_mod, `ev_coe_poly, `kernel_division, `coeff_one_mul_of_coeff_zero, `coeff_one_mem_of_kernel_vanish, `mem_span_sup_sq_iff, `mem_map_sup_sq_iff, `mem_map_of_smul_mem_map_of_flat, `flat_kernel_cotangent, `smulRegular_quot_of_isWeaklyRegular_cons, `kernel_torsionFree_of_isWeaklyRegular, `exists_smul_not_mem_of_regular, `ringKrullDim_quotient_succ_le_of_lt, `length_le_ringKrullDim_of_isAssociatedPrime, `isSMulRegular_of_sop, `top_ne_smul_top_of_le_maximalIdeal, `nontrivial_quotSMulTop, `exists_isWeaklyRegular_quotSMulTop, `isWeaklyRegular_of_subsingleton, `isWeaklyRegular_of_sop, `isWeaklyRegular_map_ringEquiv, `ofList_map_ringEquiv, `mem_maximalIdeal_ringEquiv, `map_maximalIdeal_ringEquiv, `isSMulRegular_powerSeries_X, `quotXAddEquiv_apply, `isWeaklyRegular_powerSeries_cons, `maximalIdeal_powerSeries_eq, `exists_isWeaklyRegular_mvPowerSeries, `sop_of_isArtinianRing, `isWeaklyRegular_mvPowerSeries_of_isArtinianRing, `isWeaklyRegular_pi_cons_of_isArtinianRing, `free_of_isWeaklyRegular_generators, `free_of_finite_of_isArtinianRing, `flat_of_finite_of_isArtinianRing, `free_mvPowerSeries_of_finite, `rename_mem_intSeries, `rescale_rename, `rename_mem_geomSeries, `tensorTaylor_tmul, `tensorTaylor_mem_geomSeries, `exists_rescale_inv_intSeries, `standardEtale_hom_unique', `exists_stalkTaylor, `killCompl_inl_rename_inr, `killCompl_inr_rename_inl, `constantCoeff_killCompl, `tensorEval_tmul, `tensorEval_surjective, `constantCoeff_tensorTaylor, `tensorTaylorLoc_algebraMap, `tensorTaylorLoc_algebraMap_base, `tensorEvalLoc_algebraMap, `constantCoeff_tensorTaylorLoc, `tensorEvalLoc_surjective, `ker_tensorEvalLoc, `tensorTaylorLoc_mem_geomSeries, `specMap_chartBaseMap, `specPoint_congr, `specPoint_injective, `specMapOver_specPoint, `one_left_eq_fromSpec, `one_eq_specPoint, `exists_specPoint_eq, `exists_comulTaylor, `rescale_subst_comm', `killCompl_rescale, `rescale_X_const, `exists_integral_formalGroupLaw, `arith_integral_formalGroupLaw, `FGLData.point_base, `FGLData.F_subst_cc, `FGLData.elim_cc, `FGLData.point_mul, `FGLData.point_inj, `FGLData.assoc, `FGLData.comm, `rescale_C_const, `exists_integral_formalGroupLaw_axioms, `arith_integral_formalGroupLaw_axioms, `hasEval_of_finite, `isTopologicallyNilpotent_of_constantCoeff_zero', `aeval_mem_of_constantCoeff_zero, `aeval_eq_subst, `hasEval_of_hasSubst, `aeval_subst, `aeval_congr, `aeval_X', `aeval_C_comp, `aeval_subst', `continuous_killCompl, `IntFGL.hasEval_pt, `IntFGL.elim_mem, `IntFGL.add_mem, `IntFGL.hasEval_transPt, `IntFGL.constantCoeff_transSeries, `IntFGL.hasEval_transSeries, `IntFGL.continuous_trans, `IntFGL.trans_X, `IntFGL.trans_C, `IntFGL.trans_congr, `IntFGL.trans_zero, `IntFGL.assoc_eval, `IntFGL.trans_comp, `IntFGL.add_comm', `IntFGL.trans_nsmulPt_succ, `IntFGL.transEquiv_apply, `mem_coeffIdeal, `C_mem_coeffIdeal, `isClosed_coeffIdeal, `IntFGL.transSeries_sub_X_mem, `IntFGL.trans_sub_mem, `IntFGL.norm_invariant, `IntFGL.norm_sub_pow_mem, `IntFGL.aeval_zero_left, `IntFGL.constantCoeff_transSeries_eq, `IntFGL.trans_sub_mem_span, `IntFGL.C_mul_delta, `IntFGL.delta_eq_of_mul, `IntFGL.delta_add, `IntFGL.delta_C, `IntFGL.delta_mul, `IntFGL.delta_mul_sub_mem, `IntFGL.constantCoeff_delta_X, `TopNilIdeal.not_isUnit, `IntFGL.delta_smul, `IntFGL.deltaLin_apply, `IntFGL.trans_toLinearMap, `IntFGL.trans_toLinearMap_pow, `IntFGL.trans_toLinearMap_pow_eq_one, `IntFGL.delta_pow_identity, `IntFGL.pow_dvd_prime, `IntFGL.delta_pClosed, `IntFGL.delta_redTrace, `IntFGL.trans_redTrace, `IntFGL.redTrace_apply_eq, `mem_ordIdeal, `ordIdeal_zero, `ordIdeal_anti, `mul_mem_ordIdeal, `mem_ordIdeal_one, `X_mem_ordIdeal_one, `X_pow_mem_ordIdeal, `exists_eq_sum_X_mul, `coeffIdeal_span_eq, `factorial_add_one_mem, `IntFGL.delta_mem_coeffIdeal, `IntFGL.delta_mem_sup_ord_of_ord, `IntFGL.delta_mem_sup_ord, `IntFGL.deltaPow_mem_sup_ord, `IntFGL.delta_X_pow_sub_mem, `IntFGL.delta_X_pow_mul_X_sub_mem, `IntFGL.deltaPow_X_pow_mul_X, `IntFGL.exists_invariant_coord, `CTorsionFree.pow, `bijective_of_bijective_modC, `cSep_mvPowerSeries, `cPrec_mvPowerSeries, `cTorsionFree_mvPowerSeries, `cSep_pi, `cPrec_pi, `mem_coeffIdeal_iff_map, `subst_sub_subst_mem, `eq_zero_of_forall_mem_ordIdeal, `bijective_of_X_sub_mem_ord, `hasSubst_powPt, `scl_apply_self, `scl_apply_ne, `scl_add, `prod_powPt, `scl_update, `scl_injective, `coeff_subst_powPt, `coeff_subst_powPt_mul_X_pow, `cond_iff_mod, `modelMap_apply, `coeff_modelMap, `modelMap_modelInv, `modelInv_modelMap, `modelMap_bijective, `hasSubst_triPt, `subst_triPt_X_self, `subst_triPt_neg, `subst_triPt_bijective, `decompMap_apply, `modelMap_eq_decompMap, `decompMap_congr, `decompMap_sub_mem, `subst_decompMap, `constantCoeff_subst_of_zero, `subst_bijective_of_tri, `decomp_bijective, `decompMap_single0, `mem_of_natCast_mul_mem, `IntFGL.trans_subst_of_invariant, `IntFGL.constantCoeff_norm_X, `IntFGL.delta_eq_zero_of_invariant, `IntFGL.delta_invariant_mul, `IntFGL.descent_step, `IntFGL.cyclicQuotient, `C_mul_adelta, `adelta_eq_of_mul, `adelta_add, `adelta_smul, `adelta_mul, `adelta_one, `adeltaLin_apply, `adelta_eq_zero_of_invariant, `adelta_invariant_mul, `adelta_X_pow_sub_mem, `adescent_step, `invariant_mem_range, `subst_injective_of_decomp, `rename_mem_coeffIdeal, `rename_mem_ordIdeal, `aeval_aeval, `continuous_rename, `aeval_rename, `rename_aeval, `aeval_X_self, `rename_mem_sup, `sub_mem_of_continuous, `blockPt_apply, `blockPt_apply_of_notMem, `constantCoeff_blockPt, `hasSubst_blockPt, `subst_blockPt_rename, `blockDecomp_bijective, `subst_blockPt_injective, `IntFGL.hasEval_of_cc, `IntFGL.constantCoeff_aeval_mem, `IntFGL.hasEval_blockTransPt, `IntFGL.continuous_blockTrans, `IntFGL.blockTrans_X, `IntFGL.blockTrans_rename, `IntFGL.blockTrans_sub_mem, `IntFGL.constantCoeff_blockTrans_X_sub, `IntFGL.cc_elim, `IntFGL.assoc_aeval, `IntFGL.comm_aeval, `IntFGL.hasEval_FC, `IntFGL.hasEval_F, `IntFGL.rename_transSeries, `IntFGL.blockTrans_inl_F, `IntFGL.blockTrans_inr_F, `subst_rename_pt, `constantCoeff_subst_cc0, `subst_blockPt_rename_of_disjoint, `constantCoeff_twoPt, `constantCoeff_threePt, `subst_twoPt_eq, `subst_threePt_eq, `hom_subst, `killCompl_inl_eq_subst, `killCompl_inr_eq_subst, `IntFGL.quotient_F0, `IntFGL.quotient_unitL, `IntFGL.quotient_unitR, `IntFGL.quotient_comm, `IntFGL.quotient_assoc, `rename_eq_aeval_X, `IntFGL.blockTrans_subst_of_fixed, `IntFGL.blockTrans_blockPt_self, `IntFGL.blockTrans_rename_of_disjoint, `IntFGL.blockTrans_subst_blockPt_comm, `IntFGL.blockTrans_aeval_F, `IntFGL.exists_cyclicCoords, `IntFGL.exists_quotientLaw, `IntFGL.injective_twoPt, `IntFGL.injective_threePt, `IntFGL.exists_quotientFGL, `exists_dvd_all, `IntFGL.aeval_mem_span_pow, `IntFGL.aeval_pt_trans, `IntFGL.aeval_pt_zero, `IntFGL.add_congr, `IntFGL.add_zero_pt, `IntFGL.zero_add_pt, `IntFGL.add_assoc_pt, `IntFGL.nsmulPt_add, `IntFGL.trans_nsmul_of_invariant, `IntFGL.kernel_cyclic, `cSep_cPrec_of_dvr, `IntFGL.hom_aeval, `IntFGL.aeval_mem_pt, `IntFGL.add_hom_pt, `IntFGL.F_sub_mem_ord2, `IntFGL.exists_inv, `IntFGL.trans_indep, `IntFGL.add_indep, `IntFGL.nsmulPt_indep, `IntFGL.norm_indep, `IntFGL.constantCoeff_inv, `IntFGL.add_neg_pt, `IntFGL.Pt.ext, `IntFGL.add_val, `IntFGL.zero_val, `IntFGL.nsmul_val, `IntFGL.ptHom_val, `IntFGL.trans_subst_ptHom, `tower_bijective, `twoPt_subst, `IntFGL.hstar_comp, `IntFGL.ptHom_comp, `IntFGL.quotient_subgroup, `isOpen_of_adic, `isTopologicallyNilpotent_of_adic, `adicTopNil_I, `maxTopNil_I, `exists_topNil_span, `IntFGL.quotient_subgroup_dvr, `linPart_apply, `linPart_X, `linPart_C, `linPart_eq_zero_of_ord2, `linPart_C_mul, `linPart_mul, `linPart_linSeries, `linSeries_mem_ord1, `mem_ord2_of_linPart, `sub_linSeries_mem_ord2, `jacMap_apply, `jacMap_single, `linPart_mem_range_of_mem_span, `mem_sup_of_linPart_mem_range, `span_le_ord1, `cotangentMap_surjective, `cotangentMap_ker, `cotangentEquiv_mk, `subst_mem_ord1, `subst_mem_ord2, `linPart_subst, `jacMap_comp, `subst_sub_C_mem_span, `stepQuotMap_apply, `stepQuotMap_bijective, `stepKernelEquiv_symm_apply, `eq_zero_of_mul_eq_diagonal, `IntFGL.aeval_subst_of_vanish, `IntFGL.aeval_eq_zero_of_mem_span, `IntFGL.evalB_mk, `IntFGL.mem_span_iff_eval, `IntFGL.evalB_injective, `constantCoeff_subst_comp, `IntFGL.quotient_step, `eq_zero_of_vecMul_eq_zero, `jacMap_eq_vecMul, `IntFGL.nsmulPt_sub_mem, `IntFGL.nsmulPt_coord_ne_zero, `IntFGL.linPart_norm, `IntFGL.jacMap_injective_cyclic, `constantCoeff_map_eq_zero, `map_assocL, `map_assocR, `map_swap, `IntFGL.map_F, `map_liftSeries, `map_subtype_injective, `IntFGL.map_ofSubring_F, `exists_arith_intFGL, `adicMaxTopNil_I, `IntFGL.quotient_subgroup_adicInt, `IntFGL.quotient_step_adicInt, `exists_arith_intFGL_adicInt, `ordIdeal_two_eq_sq, `lattice_step_card_eq_of_eval_equiv, `subst_blockPt_inl_injective, `subst_blockPt_inr_injective, `subst_twoPt_injective, `IntFGL.nsmulSeries_hom, `IntFGL.jacMap_nsmulSeries, `IntFGL.ptHom_nsmulSeries, `IntFGL.trans_nsmulSeries_of_torsion, `IntFGL.exists_dualStep, `antitone_nat_stabilizes, `pow_le_of_le_addSubgroup, `formal_step_dual_card_mul, `formal_tower_stabilizes_abstract, `formal_tower_stabilizes, `adicInt_quot_pow_equiv_mk, `adicInt_quot_pow_card, `adicInt_span_nat_eq_pow, `pi_quot_smul_p_card, `nat_log_add_of_mul_eq_pow, `global_formal_tower_height_stabilizes, `orbitKernel_le_succ, `orbitKernel_step_p, `orbitKernel_card_pow, `orbitKernel_eventually_saturated, `comap_p_subgroup_card_pow, `constantCoeff_eval_ring, `geom_sum₂_mul_eval_sub_ring, `root_mvPowerSeries_unique_ring, `exists_root_mvPowerSeries_ring, `standardEtaleBaseMapRing_X, `standardEtaleBaseMapRing_constantCoeff, `standardEtaleTaylorRing_algebraMap, `standardEtaleTaylorRing_X, `standardEtaleTaylorRing_constantCoeff, `standardEtale_hom_unique_ring, `smoothAt_exists_unrescaledTaylor, `IntFGL.map_reindex, `IntFGL.map_pi, `IntFGL.map_prod4, `specMap_openBaseHom, `specOpenPoint_congr, `specOpenPoint_injective, `specAlgMap_specOpenPoint, `exists_specOpenPoint_eq, `one_eq_specOpenPoint, `SmoothChartData.point_base, `SmoothChartData.F_subst_cc, `SmoothChartData.elim_cc, `SmoothChartData.point_mul, `SmoothChartData.point_inj, `SmoothChartData.point_zero, `SmoothChartData.unitL, `SmoothChartData.unitR, `SmoothChartData.assoc, `SmoothChartData.comm, `SmoothChartData.formalPointHom_injective, `SmoothChartData.prod4FormalPointHom_injective, `tensorEvalRing_tmul, `tensorTaylorRing_tmul, `constantCoeff_tensorTaylorRing, `tensorTaylorLocRing_algebraMap, `tensorTaylorLocRing_algebraMap_base, `tensorEvalLocRing_algebraMap, `constantCoeff_tensorTaylorLocRing, `comap_maximalIdeal_tensorEvalLocRing, `exists_comul_of_section, `exists_smoothChartData_of_smoothAt, `piBasisEquiv_vecMul, `vecMul_baseChange_quot_card, `linPart_map, `jacMap_map_quot_card, `normJacExp_baseChange_eq, `tensorAugMap_tmul, `tensorBasisEquiv_tmul, `tensorBasisEquiv_symm_apply, `mem_algAugIdeal_tensor_iff, `mem_algAugIdeal_sq_tensor_iff, `algAugCot_baseChange_card, `jacMap_quot_card_of_descended_evalRing, `galois_linearIndependent_equivariant, `dvr_span_singleton_isOpen, `dvr_ideal_isClosed, `dvr_fin_submodule_isClosed, `dvr_pi_submodule_isClosed, `evalAAugMap_spec, `galois_restrict_dvr, `exists_evalA_baseChange_equiv_evalB, `galois_descent_jacMap_card, `varying_field_formal_tower_stabilizes, `tateMap_injective_of_ker, `quadTate_finrank, `tateProject_injective, `tateReverse_injective, `tateQuotient_finrank, `tateQuotient_basis, `tateKernel_basis, `stableProjection_galois_zero, `tateKernel_galois_stable, `kernelGaloisAction_apply, `detCharKernel_val, `detCharKernel_indep_basis, `detCharKernel_basis_eq, `tateKernel_rank_detChar, `charpoly_restrict_dvd, `norm_sq_multiset_prod, `det_restrict_norm_sq_eq_pow, `diagEnd_charpoly, `diagEnd_apply, `det_restrict_pi4_norm_sq_eq_pow, `pdiv_dim_step_exp, `prod_prime_absNorm_pow_eq, `weil_balance_of_prod, `raynaud_weil_balance_eq, `raynaud_weil_balance_eq_int, `raynaud_weil_balance_frobenius, `raynaud_weil_balance_tower, `global_formal_tower_height_bounded_of_weil_reciprocity, `kernel_towerHeight_bounded_of_weil_reciprocity, `carrier_rank_unique, `carrier_rank_eq_of_tower_volume, `carrierRank_spec, `eq_carrierRank_of_loss, `unified_tower_tate_rank, `tateKernel_basis_carrierRank, `fourVec_injective, `integralPrimal_eq_toMatrix, `fourVec_action, `tatePi_diagonal, `tateQuotientToFourVec_injective, `tateQuotientToFourVec_equivariant, `tateKernelToFourVec_injective, `tateKernelToFourVec_equivariant, `kernelSpan_stable, `kernelImage_linearIndependent, `kernelSpan_eq_span_basis, `kernelSpanBasis_apply, `kernelSpan_finrank, `restrict_eq_toLin_kernelMatrix, `detCharKernel_eq_det_restrict, `frobLin_charpoly, `detCharKernel_norm_sq_of_weil_purity, `detCharKernel_inv_norm_sq_of_weil_purity, `kernel_towerHeight_bounded_of_matrixAction_weil_reciprocity, `idem_isCompl, `int_idempotent_conj_diag, `exists_nsmul_of_map_eq, `idem_equiv_of_reductions, `finite_idempotent_classes_int_order, `orderLatticeMap_apply, `single_mem_orderLattice, `mulVec_mem_orderLattice, `orderLattice_finite, `orderLattice_free, `orderLattice_finrank, `orderLatticeBasis_linearIndependent, `orderLatticeBasis_span, `orderConjMatrix_apply, `orderConjUnit_val, `orderConj_mul_int, `orderIntMatrix_spec, `castMap_injective, `intConjEquiv_spec, `intConjOrder_conductor, `finite_idempotent_classes_matrix_order, `retract_iso_of_idem_equiv, `finite_retracts_of_matrix_order, `uniformFrames_of_finite_retract_targets] do
    unless names.contains (`Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface ++ nm) do
      throwError m!"Missing Surface.{nm}"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.bounded_kernels do
    throwError "Missing Surface.bounded_kernels"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.kernel_iso do
    throwError "Missing Surface.kernel_iso"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.match_back do
    throwError "Missing Surface.match_back"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.leftover_thread do
    throwError "Missing Surface.leftover_thread"
  unless names.contains `Foundations.NumberTheory.AbelianSurfaces.Scalar.FourInertia.word_expansion do
    throwError "Missing FourInertia.word_expansion"
  for nm in [`formalInvariantLattice_eq_range, `formalDualCard_eq,
      `formal_tower_indices_stabilize, `mem_formalPrimesOver,
      `prod_formalPrimesOver_quot_card] do
    unless names.contains (`Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface ++ nm) do
      throwError m!"Missing Surface.{nm}"
  for nm in [`FirstLevel.dividePower_right, `FirstLevel.deckWindow_divisions,
      `FirstLevel.deckWindow_deck_preimage, `LineBundleFrames.Cocycle.translationDifference_tensor_dual,
      `LineBundleFrames.Cocycle.translationDifference_multiplicationDiscrepancy,
      `LineBundleFrames.multiplicationChart_cover, `LineBundleFrames.multiplicationChart_stable,
      `LineBundleFrames.downstairs_difference_on_deckWindow, `fourPair_retraction,
      `LineBundleFrames.deckWindowLevel_scalar, `LineBundleFrames.deckWindowLevel_radical,
      `LineBundleFrames.deckWindowLevel_radical_of_degreeZeroFrames,
      `exists_fourPair_kernel_matrix, `exists_fourPair_kernel_antiisometry,
      `exists_fourPair_selfOrthogonal_graph,
      `principalModel_fourPair_retract, `principalModel_fourPair_proper,
      `FramedTorsionLevel.root_lift_independent, `LineBundleFrames.rationalWindowChart_le,
      `LineBundleFrames.rationalWindowChart_stable, `LineBundleFrames.rationalWindowChart_cover,
      `LineBundleFrames.rationalWindowChart_galois, `LineBundleFrames.rationalWindow_root_galois,
      `LineBundleFrames.adjacent_root_on_comparison_charts, `LineBundleFrames.polarization_kernel_card_kills,
      `LineBundleFrames.adjacentWindowChart_cover, `LineBundleFrames.adjacentWindowChart_stable,
      `LineBundleFrames.rationalWindowChart_succ_le, `LineBundleFrames.adjacentWindowLower_cover,
      `LineBundleFrames.adjacentWindowLower_stable, `LineBundleFrames.adjacentWindow_preimage,
      `LineBundleFrames.adjacentWindow_root_of_difference, `LineBundleFrames.rationalWindow_division,
      `LineBundleFrames.Cocycle.normalizedCube_face,
      `multiplication_etale, `LineBundleFrames.pullUnit_comp_eq,
      `LineBundleFrames.Cocycle.commonFrames_refl, `LineBundleFrames.Cocycle.commonFrames_symm,
      `LineBundleFrames.Cocycle.commonFrames_trans, `LineBundleFrames.Cocycle.commonFrames_precomp,
      `LineBundleFrames.Cocycle.translationStabilizer_eq_of_commonFrames,
      `LineBundleFrames.Cocycle.mem_translationStabilizer_of_trivializedDifference,
      `LineBundleFrames.rationalAtlas_cover_of_window, `LineBundleFrames.finiteEtale_geometric_card,
      `LineBundleFrames.Cocycle.coprime_stabilizer_of_etaleFibre,
      `LineBundleFrames.cubeRefinement_le, `LineBundleFrames.cubeRefinement_cover,
      `LineBundleFrames.cubeTripleRefinement_cover,
      `LineBundleFrames.Cocycle.transition_self, `LineBundleFrames.FrameIso.eq_of_rigidified,
      `LineBundleFrames.mem_fibreContainedOpen, `LineBundleFrames.preimage_fibreContainedOpen_le,
      `LineBundleFrames.exists_affine_fibre_shrink, `LineBundleFrames.finite_rationalWindow_fibres,
      `LineBundleFrames.exists_stable_rational_fibre_shrink, `LineBundleFrames.deckRefinementChart_cover,
      `LineBundleFrames.rationalWindow_radical,
      `LineBundleFrames.BundleSection.exists_nonvanishing, `LineBundleFrames.BundleSection.nonvanishing_inf,
      `LineBundleFrames.LocalFrame.transition_on, `LineBundleFrames.Cocycle.allFrames_reindex,
      `LineBundleFrames.Cocycle.exists_frame_containing_finite, `LineBundleFrames.Cocycle.commonFrames_allFrames,
      `LineBundleFrames.Cocycle.allFrames_cover, `LineBundleFrames.Cocycle.allFrames_translationStabilizer,
      `LineBundleFrames.Cocycle.allFrames_windowCover, `LineBundleFrames.Cocycle.exists_framed_affine_window,
      `LineBundleFrames.affine_rigidity_at_point, `LineBundleFrames.finite_points_of_proper_affine_mono,
      `LineBundleFrames.Cocycle.finite_translationStabilizer_of_affine_action,
      `LineBundleFrames.Cocycle.exists_prime_away_translationStabilizer,
      `LineBundleFrames.projectiveMatrixDet_homogeneous, `LineBundleFrames.projectiveMatrixOpen_affine,
      `LineBundleFrames.Cocycle.finite_translationStabilizer_of_projective_matrix_action,
      `LineBundleFrames.cubeVertex_precomp, `LineBundleFrames.cubeRefinement_precomp,
      `LineBundleFrames.Cocycle.normalizedCube_pullback,
      `LineBundleFrames.geometricTranslation_cubeVertex, `LineBundleFrames.geometricPower_cubeVertex,
      `LineBundleFrames.Cocycle.translationInvariant_fromCube,
      `LineBundleFrames.exists_constant_slices_near_fibre, `LineBundleFrames.factor_of_constant_fibre,
      `LineBundleFrames.exists_normalized_differential_split,
      `LineBundleFrames.product_degreeOne_axes_exact, `LineBundleFrames.product_degreeOne_axes_zero,
      `LineBundleFrames.product_degreeOne_coefficients_axes_zero,
      `LineBundleFrames.coverDifferential_ker, `LineBundleFrames.coverProduct_coefficients_axes_zero,
      `LineBundleFrames.rectangle_row_read, `LineBundleFrames.rectangle_column_read,
      `LineBundleFrames.rectangleOpen_cover, `LineBundleFrames.rectangleOpen_affine,
      `LineBundleFrames.affineProductSections_natural, `LineBundleFrames.exists_finite_affine_cover_at,
      `LineBundleFrames.Cocycle.frameError_cocycle, `LineBundleFrames.Cocycle.frameErrorOn_rectangle,
      `LineBundleFrames.Cocycle.correctFrame_unit_reduction,
      `LineBundleFrames.adicStep_kernel_mul, `LineBundleFrames.liftUnit_of_squareZero,
      `LineBundleFrames.lift_free_rankOne_squareZero, `LineBundleFrames.cubeStageCharts_cover,
      `LineBundleFrames.Cocycle.cubeOnOriginStage_reduction, `LineBundleFrames.Cocycle.cubeOnOriginAxis_restrict,
      `LineBundleFrames.Cocycle.originStage_lift_error_mem_ker,
      `LineBundleFrames.localCubeTileReduction_squareZero, `LineBundleFrames.localCubeTileReduction_liftUnit,
      `LineBundleFrames.faithfullyFlat_originCompletion, `LineBundleFrames.descend_unit_of_equal_tensor,
      `LineBundleFrames.Cocycle.trivial_of_basePullback,
      `fourCopyMap_proj, `fourCopyMatrix_proj, `polarizationGraphMap_fiber,
      `fourCopy_graph_cover, `fourCopy_graph_descend, `principalModel_effective_graphQuotient,
      `principalModel_pairedGraphQuotient_cover] do
    unless names.contains (`Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface ++ nm) do
      throwError m!"Missing Surface.{nm}"
  let mut used : Array Name := #[]
  let callers := #[`Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FirstLevel.frobeniusDeckOfDegreeZeroFrames,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FirstLevel.frobeniusDeckOfGeneratingSections,
    `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.FirstLevel.frobeniusDeckOfGeneratingSectionsFromCube]
  let cubeConstructions := #[
    `LineBundleFrames.Cocycle.cubeOnOriginStage_zeroFrame,
    `LineBundleFrames.Cocycle.cubeOnOriginAxis_frame,
    `LineBundleFrames.Cocycle.correctRectangularFrame,
    `LineBundleFrames.affineReductionLayer, `LineBundleFrames.completedFiniteKernel].map
      (`Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface ++ ·)
  for name in callers ++ cubeConstructions do
    unless env.contains name do
      throwError m!"Missing {name}"
  for name in names ++ callers ++ cubeConstructions do
    for ax in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"
      unless used.contains ax do used := used.push ax
  logInfo m!"Audited {names.size} scalar theorems. Dependencies: {used}"
