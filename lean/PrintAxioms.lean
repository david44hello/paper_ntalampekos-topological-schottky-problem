/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
import RegistrySolution
import Schottky.CapComponents
import Schottky.TreePaths
import Schottky.TreeExamples
#print axioms Schottky.ContactChainFrom.edist_le_sum_ediam
#print axioms Schottky.IsTreeSimpleRay.outward
#print axioms Schottky.OpenConnectedFamily.component_eq
#print axioms Schottky.TreeChild.depth
#print axioms Schottky.TreeChild.parent_unique
#print axioms Schottky.binary_tree_modulus
#print axioms Schottky.chainVertexModulus_le_sixteen_div_sq
#print axioms Schottky.chains_necessity
#print axioms Schottky.chains_sufficiency
#print axioms Schottky.chains_threshold
#print axioms Schottky.closure_box
#print axioms Schottky.closure_ellipse_inter_succ
#print axioms Schottky.closure_lifted_ellipse
#print axioms Schottky.closure_lifted_ellipse_inter_succ
#print axioms Schottky.column_in_box
#print axioms Schottky.compact_chain_obstruction
#print axioms Schottky.compact_chain_obstruction_of_compl
#print axioms Schottky.compact_chart
#print axioms Schottky.componentContactGraphIso
#print axioms Schottky.component_bijection
#print axioms Schottky.component_images_are_caps
#print axioms Schottky.diam_ellipse_le
#print axioms Schottky.dyadic_subdivision_parabolic
#print axioms Schottky.ellipseChart
#print axioms Schottky.ellipse_diam_finite
#print axioms Schottky.ellipse_eq_image_ball
#print axioms Schottky.ellipse_image_diam_finite
#print axioms Schottky.exists_knot_orderIso
#print axioms Schottky.frontier_ellipse_eq_image_sphere
#print axioms Schottky.image_iInter_closures
#print axioms Schottky.isConnected_ellipse
#print axioms Schottky.isConnected_rowRegion
#print axioms Schottky.isOpen_ellipse
#print axioms Schottky.isOpen_rowRegion
#print axioms Schottky.mem_closure_ellipse_iff
#print axioms Schottky.pi_mul_sq_diam_cap_le_four_mul_area
#print axioms Schottky.plane_packing_energy
#print axioms Schottky.problem_315_negative
#print axioms Schottky.quadratic_rows_roundable
#print axioms Schottky.round_open_connected
#print axioms Schottky.round_subset_ball
#print axioms Schottky.rowPoint_last
#print axioms Schottky.rowPoint_mem_closure_left
#print axioms Schottky.rowPoint_mem_closure_right
#print axioms Schottky.rowPoint_zero
#print axioms Schottky.rowRegion_closure_subsingleton
#print axioms Schottky.rowRegion_contact_iff
#print axioms Schottky.rowRegion_disjoint
#print axioms Schottky.rowRegion_frontier_ne
#print axioms Schottky.rowRegion_image_diam_finite
#print axioms Schottky.rowRegion_jordan
#print axioms Schottky.rowRegion_no_triple
#print axioms Schottky.row_conditions
#print axioms Schottky.row_strips_separated
#print axioms Schottky.rows_energy_threshold
#print axioms Schottky.segment_separation
#print axioms Schottky.sphericalCap_open_connected
#print axioms Schottky.start_add_le
#print axioms Schottky.subdividedTreeGraph
#print axioms Schottky.sum_sq_diam_caps_le
#print axioms Schottky.summable_sq_diam_caps
#print axioms Schottky.topologicallySchottky_compl_iff
#print axioms Schottky.topologicallySchottky_row_iff
#print axioms Schottky.treeAdmissible_iff_simpleRay
#print axioms Schottky.treeBranchRayEquiv
#print axioms Schottky.treeBranchWalk_isSimpleRay
#print axioms Schottky.treeBranchWalk_length
#print axioms Schottky.treeBranchWalk_range
#print axioms Schottky.treeModulus_eq
#print axioms Schottky.treeSimpleRayModulus_eq
#print axioms Schottky.treeSimpleRayModulus_exact
#print axioms Schottky.treeSimpleRayModulus_zero_iff
#print axioms Schottky.treeSimpleRay_existsUnique_branchRange
#print axioms Schottky.treeVELParabolic_iff
#print axioms Schottky.tsum_sq_diam_caps_le
