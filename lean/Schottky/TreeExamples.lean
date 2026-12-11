/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Schottky.Tree
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace Schottky
open scoped ENNReal

/-- The unmodified binary tree has rooted vertex modulus exactly one half. -/
theorem binary_tree_modulus : treeModulus (fun _ => 1) = (2 : ℝ≥0∞)⁻¹ := by
  rw [treeModulus_eq _ (fun _ => Nat.zero_lt_one)]
  have h : treeSeries (fun _ => 1) = 1 := by
    simp only [treeSeries,Nat.cast_one,one_div,ENNReal.inv_pow,ENNReal.tsum_geometric_add_one,
      ENNReal.one_sub_inv_two,inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [h,one_add_one_eq_two]

/-- Doubling the subdivision lengths at each depth gives zero modulus. -/
theorem dyadic_subdivision_parabolic : TreeVELParabolic (fun k => 2^(k+1)) := by
  apply (treeVELParabolic_iff _ (fun _ => by positivity)).mpr
  unfold treeSeries
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  have h (k : ℕ) : (2 : ℝ≥0∞)^(k+1) / 2^(k+1) = 1 :=
    ENNReal.div_self (by positivity) (by finiteness)
  simp_rw [h]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
end Schottky
