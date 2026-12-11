/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Schottky.Definitions
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace Schottky

/-- The point between columns `j - 1` and `j`, including the two outer endpoints. -/
def rowPoint (N : ℕ → ℕ) (k j : ℕ) : ℂ :=
  ⟨(j : ℝ) / (N k : ℝ), levelY k⟩

private theorem width_pos {N : ℕ → ℕ} {k : ℕ} (hN : 0 < N k) : 0 < halfWidth N k := by
  unfold halfWidth
  positivity

private theorem height_pos (k : ℕ) : 0 < halfHeight k := by
  unfold halfHeight
  positivity

/-- The real-affine homeomorphism from unit disk coordinates to the ellipse coordinates. -/
def ellipseChart (N : ℕ → ℕ) (k j : ℕ) (hN : 0 < N k) : ℂ ≃ₜ ℂ where
  toFun z := ⟨centerX N k j + z.re * halfWidth N k, levelY k + z.im * halfHeight k⟩
  invFun z := ⟨(z.re - centerX N k j) / halfWidth N k, (z.im - levelY k) / halfHeight k⟩
  left_inv z := by
    apply Complex.ext <;> simp [(width_pos hN).ne', (height_pos k).ne']
  right_inv z := by
    apply Complex.ext <;> simp [(width_pos hN).ne', (height_pos k).ne']
  continuous_toFun := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
  continuous_invFun := by simp only [Complex.mk_eq_add_mul_I]; fun_prop

private theorem chart_norm_sq {N : ℕ → ℕ} {k j : ℕ} (hN : 0 < N k) (z : ℂ) :
    ‖(ellipseChart N k j hN).symm z‖^2 =
    ((z.re - centerX N k j) / halfWidth N k)^2 + ((z.im - levelY k) / halfHeight k)^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [ellipseChart, pow_two]

theorem ellipse_eq_image_ball {N : ℕ → ℕ} {k j : ℕ} (hN : 0 < N k) :
    ellipse N k j = ellipseChart N k j hN '' ball 0 1 := by
  ext z
  rw [← (ellipseChart N k j hN).preimage_symm]
  change _ ↔ dist ((ellipseChart N k j hN).symm z) 0 < 1
  rw [dist_zero_right]
  change _ + _ < 1 ↔ _
  rw [← chart_norm_sq hN z]
  exact sq_lt_one_iff₀ (norm_nonneg _)

private theorem closure_eq_image_closedBall {N : ℕ → ℕ} {k j : ℕ} (hN : 0 < N k) :
    closure (ellipse N k j) = ellipseChart N k j hN '' closedBall 0 1 := by
  rw [ellipse_eq_image_ball hN, ← Homeomorph.image_closure, closure_ball _ one_ne_zero]

theorem mem_closure_ellipse_iff {N : ℕ → ℕ} {k j : ℕ} {z : ℂ} (hN : 0 < N k) :
    z ∈ closure (ellipse N k j) ↔
      ((z.re - centerX N k j) / halfWidth N k)^2 +
      ((z.im - levelY k) / halfHeight k)^2 ≤ 1 := by
  rw [closure_eq_image_closedBall hN, ← Homeomorph.preimage_symm, ← chart_norm_sq hN z]
  change dist _ 0 ≤ 1 ↔ _
  rw [dist_zero_right]
  exact (sq_le_one_iff₀ (norm_nonneg _)).symm

theorem closure_lifted_ellipse {N : ℕ → ℕ} {k j : ℕ} (hN : 0 < N k) :
    closure (lifted (ellipse N k j)) = lifted (closure (ellipse N k j)) := by
  have hc : IsCompact (closure (ellipse N k j)) := by
    rw [closure_eq_image_closedBall hN]
    exact (isCompact_closedBall _ _).image (ellipseChart N k j hN).continuous
  exact (image_closure_of_isCompact hc OnePoint.continuous_coe.continuousOn).symm

private theorem left_coord {N : ℕ → ℕ} {k : ℕ} (j : ℕ) :
    (rowPoint N k j).re = centerX N k j - halfWidth N k := by
  simp [rowPoint, centerX, halfWidth, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem right_coord {N : ℕ → ℕ} {k : ℕ} (j : ℕ) :
    (rowPoint N k (j + 1)).re = centerX N k j + halfWidth N k := by
  simp [rowPoint, centerX, halfWidth, div_eq_mul_inv, mul_inv_rev]
  ring

theorem rowPoint_mem_closure_left {N : ℕ → ℕ} {k : ℕ} (hN : 0 < N k) (j : ℕ) :
    rowPoint N k j ∈ closure (ellipse N k j) := by
  rw [mem_closure_ellipse_iff hN, left_coord j]
  simp [rowPoint, sub_sub_cancel_left, (width_pos hN).ne']

theorem rowPoint_mem_closure_right {N : ℕ → ℕ} {k : ℕ} (hN : 0 < N k) (j : ℕ) :
    rowPoint N k (j + 1) ∈ closure (ellipse N k j) := by
  rw [mem_closure_ellipse_iff hN, right_coord j]
  simp [rowPoint, (width_pos hN).ne']

private theorem coord_bounds {x c r : ℝ} (hr : 0 < r) (h : ((x-c)/r)^2 ≤ 1) :
    c - r ≤ x ∧ x ≤ c + r := by
  obtain ⟨hl, hu⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp h)
  constructor
  · linarith [(le_div_iff₀ hr).mp hl]
  · linarith [(div_le_iff₀ hr).mp hu]

theorem closure_box {N : ℕ → ℕ} {k j : ℕ} {z : ℂ} (hN : 0 < N k)
    (hz : z ∈ closure (ellipse N k j)) :
    ((rowPoint N k j).re ≤ z.re ∧ z.re ≤ (rowPoint N k (j+1)).re) ∧
    (levelY k - halfHeight k ≤ z.im ∧ z.im ≤ levelY k + halfHeight k) := by
  have h := (mem_closure_ellipse_iff hN).mp hz
  rw [left_coord, right_coord]
  exact ⟨coord_bounds (width_pos hN) (by linarith [sq_nonneg ((z.im-levelY k)/halfHeight k)]),
    coord_bounds (height_pos k) (by linarith [sq_nonneg ((z.re-centerX N k j)/halfWidth N k)])⟩

theorem closure_ellipse_inter_succ {N : ℕ → ℕ} {k : ℕ} (hN : 0 < N k) (j : ℕ) :
    closure (ellipse N k j) ∩ closure (ellipse N k (j + 1)) = {rowPoint N k (j + 1)} := by
  apply Subset.antisymm
  · rintro z ⟨hz, hz'⟩
    have hx := ((closure_box hN hz).1.2).antisymm (closure_box hN hz').1.1
    apply Complex.ext hx
    have h := (mem_closure_ellipse_iff hN).mp hz
    rw [hx, right_coord, add_sub_cancel_left, div_self (width_pos hN).ne'] at h
    have hy : (z.im - levelY k) / halfHeight k = 0 := by nlinarith [sq_nonneg ((z.im-levelY k)/halfHeight k)]
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hy).resolve_right (height_pos k).ne')
  · exact singleton_subset_iff.mpr ⟨rowPoint_mem_closure_right hN j, rowPoint_mem_closure_left hN _⟩

theorem closure_lifted_ellipse_inter_succ {N : ℕ → ℕ} {k : ℕ} (hN : 0 < N k) (j : ℕ) :
    closure (lifted (ellipse N k j)) ∩ closure (lifted (ellipse N k (j + 1))) =
      {(rowPoint N k (j + 1) : Sphere)} := by
  rw [closure_lifted_ellipse hN, closure_lifted_ellipse hN]
  unfold lifted
  rw [← image_inter OnePoint.coe_injective, closure_ellipse_inter_succ hN, image_singleton]

theorem row_strips_separated {k l : ℕ} (hkl : k < l) :
    levelY l + halfHeight l < levelY k - halfHeight k := by
  have step (n : ℕ) : levelY (n+1) + halfHeight (n+1) < levelY n - halfHeight n := by
    unfold levelY halfHeight
    push_cast
    field_simp
    ring_nf
    nlinarith [sq_nonneg (n : ℝ)]
  have dec : StrictAnti (fun n => levelY n + halfHeight n) :=
    strictAnti_nat_of_succ_lt fun n => (step n).trans (by linarith [height_pos n])
  exact (dec.antitone (show k+1 ≤ l from hkl)).trans_lt (step k)

private theorem rowPoint_strictMono {N : ℕ → ℕ} {k : ℕ} (hN : 0 < N k) :
    StrictMono (fun j => (rowPoint N k j).re) := by
  intro i j hij
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by exact_mod_cast hN)

/-- All columns actually present in the family, with the row number shifted by two in `levelY`. -/
abbrev RowIndex (N : ℕ → ℕ) := (k : ℕ) × Fin (N k)

def rowRegion (N : ℕ → ℕ) (a : RowIndex N) : Set Sphere :=
  lifted (ellipse N a.1 a.2.val)

def rowAdjacent {N : ℕ → ℕ} (a b : RowIndex N) : Prop :=
  a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)

private theorem row_pos {N : ℕ → ℕ} (a : RowIndex N) : 0 < N a.1 := a.2.pos

private theorem closure_region_inter {N : ℕ → ℕ} (a b : RowIndex N) :
    closure (rowRegion N a) ∩ closure (rowRegion N b) =
      lifted (closure (ellipse N a.1 a.2) ∩ closure (ellipse N b.1 b.2)) := by
  unfold rowRegion
  rw [closure_lifted_ellipse (row_pos a), closure_lifted_ellipse (row_pos b)]
  exact (image_inter OnePoint.coe_injective).symm

theorem rowRegion_contact_iff {N : ℕ → ℕ} {a b : RowIndex N} (hab : a ≠ b) :
    (closure (rowRegion N a) ∩ closure (rowRegion N b)).Nonempty ↔ rowAdjacent a b := by
  rw [closure_region_inter, lifted, image_nonempty]
  obtain ⟨k,i⟩ := a
  obtain ⟨l,j⟩ := b
  change (closure (ellipse N k i) ∩ closure (ellipse N l j)).Nonempty ↔
    k = l ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  constructor
  · rintro ⟨z, hi, hj⟩
    have bi := closure_box i.pos hi
    have bj := closure_box j.pos hj
    have hkl : k = l := by
      rcases lt_trichotomy k l with hh | hh | hh
      · linarith [row_strips_separated hh, bi.2.1, bj.2.2]
      · exact hh
      · linarith [row_strips_separated hh, bj.2.1, bi.2.2]
    subst l
    refine ⟨rfl, ?_⟩
    have ij : i.val ≠ j.val := fun h => hab (by rw [Fin.ext h])
    have h₁ := (rowPoint_strictMono i.pos).le_iff_le.mp (bi.1.1.trans bj.1.2)
    have h₂ := (rowPoint_strictMono i.pos).le_iff_le.mp (bj.1.1.trans bi.1.2)
    omega
  · rintro ⟨rfl, hij | hji⟩
    · rw [← hij, closure_ellipse_inter_succ i.pos]
      exact singleton_nonempty _
    · rw [← hji, inter_comm, closure_ellipse_inter_succ j.pos]
      exact singleton_nonempty _

theorem rowRegion_closure_subsingleton {N : ℕ → ℕ} :
    Pairwise fun a b : RowIndex N =>
      (closure (rowRegion N a) ∩ closure (rowRegion N b)).Subsingleton := by
  intro a b hab
  rcases (closure (rowRegion N a) ∩ closure (rowRegion N b)).eq_empty_or_nonempty with he | hn
  · rw [he]; exact subsingleton_empty
  have hadj := (rowRegion_contact_iff hab).mp hn
  rw [closure_region_inter]
  obtain ⟨k,i⟩ := a
  obtain ⟨l,j⟩ := b
  obtain ⟨rfl, hij | hji⟩ := hadj
  · change (lifted (closure (ellipse N k i) ∩ closure (ellipse N k j))).Subsingleton
    rw [← hij, closure_ellipse_inter_succ i.pos]
    simp [lifted]
  · change (lifted (closure (ellipse N k i) ∩ closure (ellipse N k j))).Subsingleton
    rw [← hji, inter_comm, closure_ellipse_inter_succ j.pos]
    simp [lifted]

theorem rowRegion_no_triple {N : ℕ → ℕ} {a b c : RowIndex N}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    closure (rowRegion N a) ∩ closure (rowRegion N b) ∩ closure (rowRegion N c) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨ha, hb⟩, hc⟩
  have h₁ := ((rowRegion_contact_iff hab).mp ⟨x, ha, hb⟩).2
  have h₂ := ((rowRegion_contact_iff hbc).mp ⟨x, hb, hc⟩).2
  have h₃ := ((rowRegion_contact_iff hac).mp ⟨x, ha, hc⟩).2
  omega

theorem isOpen_ellipse {N : ℕ → ℕ} {k j : ℕ} (hN : 0 < N k) : IsOpen (ellipse N k j) := by
  rw [ellipse_eq_image_ball hN]
  exact (ellipseChart N k j hN).isOpenMap _ isOpen_ball

theorem isConnected_ellipse {N : ℕ → ℕ} {k j : ℕ} (hN : 0 < N k) :
    IsConnected (ellipse N k j) := by
  rw [ellipse_eq_image_ball hN]
  exact (isConnected_ball (by norm_num : (0 : ℝ) < 1)).image _ (ellipseChart N k j hN).continuous.continuousOn

theorem isOpen_rowRegion {N : ℕ → ℕ} (a : RowIndex N) : IsOpen (rowRegion N a) :=
  OnePoint.isOpenMap_coe _ (isOpen_ellipse (row_pos a))

theorem isConnected_rowRegion {N : ℕ → ℕ} (a : RowIndex N) : IsConnected (rowRegion N a) :=
  (isConnected_ellipse (row_pos a)).image _ OnePoint.continuous_coe.continuousOn

theorem frontier_ellipse_eq_image_sphere {N : ℕ → ℕ} {k j : ℕ} (hN : 0 < N k) :
    frontier (ellipse N k j) = ellipseChart N k j hN '' sphere 0 1 := by
  rw [ellipse_eq_image_ball hN, ← Homeomorph.image_frontier, frontier_ball _ one_ne_zero]

theorem rowRegion_jordan {N : ℕ → ℕ} (a : RowIndex N) :
    ∃ e : Circle → Sphere, Topology.IsEmbedding e ∧ range e = frontier (rowRegion N a) := by
  let H := ellipseChart N a.1 a.2 (row_pos a)
  let ι : ℂ → Sphere := (↑)
  let c : Circle → ℂ := (↑)
  refine ⟨ι ∘ H ∘ c,
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp (H.isEmbedding.comp Topology.IsEmbedding.subtypeVal), ?_⟩
  have hr : range c = sphere 0 1 := Subtype.range_coe
  have hf : frontier (ellipse N a.1 a.2) = H '' sphere 0 1 :=
    frontier_ellipse_eq_image_sphere (row_pos a)
  rw [range_comp ι (H ∘ c), range_comp H c, hr, ← hf, frontier, frontier,
    (isOpen_ellipse (row_pos a)).interior_eq, (isOpen_rowRegion a).interior_eq,
    image_sdiff OnePoint.coe_injective]
  unfold rowRegion
  rw [closure_lifted_ellipse (row_pos a)]
  rfl

theorem rowRegion_frontier_ne {N : ℕ → ℕ} :
    Pairwise fun a b : RowIndex N => frontier (rowRegion N a) ≠ frontier (rowRegion N b) := by
  intro a b hab he
  obtain ⟨e, hemb, hr⟩ := rowRegion_jordan a
  have hmem (t : Circle) : e t ∈ closure (rowRegion N a) ∩ closure (rowRegion N b) := by
    have ht : e t ∈ frontier (rowRegion N a) := hr ▸ mem_range_self t
    exact ⟨frontier_subset_closure ht, frontier_subset_closure (he ▸ ht)⟩
  have hh := hemb.injective (rowRegion_closure_subsingleton hab (hmem 1) (hmem (-1)))
  exact Circle.neg_ne_self (1 : Circle) hh.symm

private theorem disjoint_ellipse_succ {N : ℕ → ℕ} {k : ℕ} (hN : 0 < N k) (j : ℕ) :
    Disjoint (ellipse N k j) (ellipse N k (j+1)) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hh : z ∈ closure (ellipse N k j) ∩ closure (ellipse N k (j+1)) :=
    ⟨subset_closure hz, subset_closure hz'⟩
  rw [closure_ellipse_inter_succ hN, mem_singleton_iff] at hh
  subst z
  change _ + _ < 1 at hz
  rw [right_coord, add_sub_cancel_left, div_self (width_pos hN).ne'] at hz
  simp [rowPoint] at hz

theorem rowRegion_disjoint {N : ℕ → ℕ} :
    Pairwise fun a b : RowIndex N => Disjoint (rowRegion N a) (rowRegion N b) := by
  intro a b hab
  by_cases h : rowAdjacent a b
  · apply disjoint_image_of_injective OnePoint.coe_injective
    obtain ⟨k,i⟩ := a
    obtain ⟨l,j⟩ := b
    obtain ⟨rfl, hij | hji⟩ := h
    · change Disjoint (ellipse N k i) (ellipse N k j)
      rw [← hij]
      exact disjoint_ellipse_succ i.pos _
    · change Disjoint (ellipse N k i) (ellipse N k j)
      rw [← hji]
      exact (disjoint_ellipse_succ j.pos _).symm
  · exact Set.disjoint_left.mpr fun z ha hb =>
      h ((rowRegion_contact_iff hab).mp ⟨z, subset_closure ha, subset_closure hb⟩)

@[simp] theorem rowPoint_zero (N : ℕ → ℕ) (k : ℕ) :
    rowPoint N k 0 = ⟨0, levelY k⟩ := by simp [rowPoint]

@[simp] theorem rowPoint_last {N : ℕ → ℕ} {k : ℕ} (hN : 0 < N k) :
    rowPoint N k (N k) = ⟨1, levelY k⟩ := by
  simp [rowPoint, (Nat.cast_pos.mpr hN : (0 : ℝ) < N k).ne']

private theorem height_le_level (k : ℕ) : halfHeight k ≤ levelY k := by
  unfold halfHeight levelY
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]

private theorem ellipse_dist_bound {N : ℕ → ℕ} {k j : ℕ} (hN : 0 < N k)
    {z w : ℂ} (hz : z ∈ closure (ellipse N k j)) (hw : w ∈ closure (ellipse N k j)) :
    dist z w ≤ 1 / (N k : ℝ) + 2 * levelY k := by
  obtain ⟨⟨zl, zr⟩, ⟨zb, zt⟩⟩ := closure_box hN hz
  obtain ⟨⟨wl, wr⟩, ⟨wb, wt⟩⟩ := closure_box hN hw
  have span : (rowPoint N k (j+1)).re = (rowPoint N k j).re + 1 / (N k : ℝ) := by
    simp [rowPoint, add_div]
  rw [span] at zr wr
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · rw [Complex.sub_re]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [Complex.sub_im]
    exact abs_le.mpr ⟨by linarith [height_le_level k], by linarith [height_le_level k]⟩

theorem diam_ellipse_le {N : ℕ → ℕ} {k j : ℕ} (hN : 0 < N k) :
    diam (ellipse N k j) ≤ 1 / (N k : ℝ) + 2 * levelY k := by
  apply diam_le_of_forall_dist_le
  · unfold levelY
    positivity
  · exact fun _ hz _ hw => ellipse_dist_bound hN (subset_closure hz) (subset_closure hw)

private theorem tendsto_row_bound {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun k => 1 / (N k : ℝ) + 2 * levelY k) atTop (𝓝 0) := by
  have hy : Tendsto levelY atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0)
    simpa using
      (tendsto_add_atTop_iff_nat 2).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa using (tendsto_one_div_atTop_nhds_zero_nat.comp hN).add (hy.const_mul 2)

private theorem ellipse_subset_ball {N : ℕ → ℕ} (a : RowIndex N) :
    ellipse N a.1 a.2 ⊆ closedBall 0 3 := by
  intro z hz
  obtain ⟨⟨hl, hr⟩, ⟨hb, ht⟩⟩ := closure_box (row_pos a) (subset_closure hz)
  have mx := (rowPoint_strictMono (row_pos a)).monotone (show a.2.val+1 ≤ N a.1 from a.2.isLt)
  have mn := (rowPoint_strictMono (row_pos a)).monotone (Nat.zero_le a.2.val)
  change (rowPoint N a.1 (a.2.val+1)).re ≤ (rowPoint N a.1 (N a.1)).re at mx
  change (rowPoint N a.1 0).re ≤ (rowPoint N a.1 a.2.val).re at mn
  rw [rowPoint_last (row_pos a)] at mx
  rw [rowPoint_zero] at mn
  have hy : levelY a.1 ≤ 1 := by
    unfold levelY
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) a.1])
  have h0 : 0 ≤ z.im := by linarith [height_le_level a.1]
  apply mem_closedBall_zero_iff.mpr
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg (mn.trans hl), abs_of_nonneg h0]
  linarith [hr.trans mx, height_le_level a.1]

/-- Nullity in every continuous metric image of the planar chart. -/
theorem ellipse_image_diam_finite {X : Type*} [PseudoMetricSpace X] {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {f : ℂ → X} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    {a : RowIndex N | ε < diam (f '' ellipse N a.1 a.2)}.Finite := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 3).uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_row_bound hN).eventually_lt_const hδ)
  let idx (p : (k : Fin K) × Fin (N k)) : RowIndex N := ⟨p.1.val, p.2⟩
  refine (finite_range idx).subset ?_
  intro a ha
  have hk : a.1 < K := by
    by_contra! h
    refine (not_lt_of_ge (diam_le_of_forall_dist_le hε.le ?_)) ha
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    exact (hu z (ellipse_subset_ball a hz) w (ellipse_subset_ball a hw)
      ((ellipse_dist_bound (row_pos a) (subset_closure hz) (subset_closure hw)).trans_lt
        (hK a.1 h))).le
  exact ⟨⟨⟨a.1, hk⟩, a.2⟩, rfl⟩

theorem ellipse_diam_finite {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    {a : RowIndex N | ε < diam (ellipse N a.1 a.2)}.Finite := by
  simpa using ellipse_image_diam_finite hN (f := id) continuous_id hε

/-- In particular, one can use any continuous metric realization of the compactified sphere. -/
theorem rowRegion_image_diam_finite {X : Type*} [PseudoMetricSpace X] {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {f : Sphere → X} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    {a : RowIndex N | ε < diam (f '' rowRegion N a)}.Finite := by
  simpa only [rowRegion, lifted, image_image, Function.comp_def] using
    ellipse_image_diam_finite hN (hf.comp OnePoint.continuous_coe) hε

end Schottky
