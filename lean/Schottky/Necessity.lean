/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Schottky.SideRows
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace Schottky
open Set Metric Filter
open scoped Topology

private theorem localized_disks {ι : Type*} (D : ι → Set Sphere) (R : ℝ)
    (hD : ∀ i, Round (D i)) (hd : Pairwise fun i j => Disjoint (D i) (D j)) :
    ∃ (c : ι → ℂ) (r : ι → ℝ), (∀ i, 0 ≤ r i) ∧ (∀ i, ball (c i) (r i) ⊆ ball 0 R) ∧
    (Pairwise fun i j => Disjoint (ball (c i) (r i)) (ball (c j) (r j))) ∧
    ∀ i, D i ⊆ lifted (ball 0 R) → D i = lifted (ball (c i) (r i)) := by
  classical
  have chooseDisk (i : ι) : ∃ (c : ℂ) (r : ℝ), 0 ≤ r ∧ ball c r ⊆ ball 0 R ∧
      lifted (ball c r) ⊆ D i ∧ (D i ⊆ lifted (ball 0 R) → D i = lifted (ball c r)) := by
    by_cases h : D i ⊆ lifted (ball 0 R)
    · obtain ⟨c,r,hr,eq⟩ := round_subset_ball (hD i) h
      refine ⟨c,r,hr.le,?_,eq.ge,fun _ => eq⟩
      rw [eq] at h
      intro z hz
      obtain ⟨w,hw,eq⟩ := h ⟨z,hz,rfl⟩
      exact (OnePoint.coe_injective eq) ▸ hw
    · exact ⟨0,0,le_rfl,by simp,by simp [lifted],fun hc => (h hc).elim⟩
  choose c r hr hb hsub he using chooseDisk
  refine ⟨c,r,hr,hb,?_,he⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  exact (Set.disjoint_left.mp (hd hij)) (hsub i ⟨z,hi,rfl⟩) (hsub j ⟨z,hj,rfl⟩)

private theorem endpoint_image {N : ℕ → ℕ} {k j : ℕ} (f : Sphere ≃ₜ Sphere)
    (z : ℂ) (hz : z ∈ closure (ellipse N k j)) (g : ℂ → ℂ)
    (he : f (z:Sphere) = (g z:Sphere)) {c : ℂ} {r : ℝ}
    (hball : f '' lifted (ellipse N k j) = lifted (ball c r)) :
    g z ∈ closedBall c r := by
  have h : f (z:Sphere) ∈ closure ((f ∘ OnePoint.some) '' ellipse N k j) :=
    image_closure_subset_closure_image (f.continuous.comp OnePoint.continuous_coe) ⟨z,hz,rfl⟩
  rw [Set.image_comp,show f '' (OnePoint.some '' ellipse N k j) = _ from hball,he] at h
  have hcl : IsClosed (lifted (closedBall c r)) :=
    ((isCompact_closedBall c r).image OnePoint.continuous_coe).isClosed
  obtain ⟨w,hw,eq⟩ := (closure_minimal (Set.image_mono ball_subset_closedBall) hcl) h
  exact (OnePoint.coe_injective eq) ▸ hw

theorem chains_necessity {N : ℕ → ℕ} (hN : ∀ k, 0 < N k)
    (hlim : Tendsto N atTop atTop) (hround : RowRoundable N) :
    Summable (fun k => 1 / (N k : ℝ)) := by
  classical
  obtain ⟨f,hf⟩ := hround
  obtain ⟨b,g,R,d,hR,hd,hg,hrg,hsep⟩ := compact_chart f
  let D := fun i : RowIndex N => f '' rowRegion N i
  have dr (i : RowIndex N) : Round (D i) := hf i.1 i.2
  have dd : Pairwise (fun i j => Disjoint (D i) (D j)) :=
    fun _ _ h => (disjoint_image_iff f.injective).mpr (rowRegion_disjoint h)
  obtain ⟨c,r,hr,hb,hdis,ha⟩ := localized_disks D R dr dd
  apply rows_energy_threshold hN (fun k j => r ⟨k,j⟩) (plane_packing_energy c r R hr hR.le hdis hb) (d := d) hd
  filter_upwards [eventually_ge_atTop 16, hlim.eventually (eventually_ge_atTop 16)] with k hk hn
  let n := N k
  let s := startColumn b n
  let m := n/8
  have hm : 0 < m := Nat.div_pos (by omega : 8 ≤ n) (by decide)
  have hsm : s+m ≤ n := start_add_le b n
  let cost (i : ℕ) : ℝ := if h : i < N k then 2*r ⟨k,⟨i,h⟩⟩ else 0
  have sub (i : ℕ) (hi : s ≤ i) (hj : i < s+m) :
      closure (ellipse N k i) ⊆ sideBox b := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact column_in_box hk hn b (by omega)
  have pleft (i : ℕ) := rowPoint_mem_closure_left (hN k) i
  have pright (i : ℕ) := rowPoint_mem_closure_right (hN k) i
  have end_mem : rowPoint N k (s+m) ∈ sideBox b := by
    have eq : s+m = (s+m-1)+1 := by omega
    rw [eq]
    exact sub _ (by omega) (by omega) (pright _)
  have hdrow := hsep _ (sub s le_rfl (by omega) (pleft _)) _ end_mem (segment_separation N k b hn)
  have edge {i : ℕ} (hi : s ≤ i) (hj : i < s+m) :
      dist (g (rowPoint N k i)) (g (rowPoint N k (i+1))) ≤ cost i := by
    have hin : i < N k := hj.trans_le hsm
    let a : RowIndex N := ⟨k,⟨i,hin⟩⟩
    have hball : D a = lifted (ball (c a) (r a)) := ha a (by
      rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      have hz' := sub i hi hj (subset_closure hz)
      exact ⟨g z,hrg z hz',(hg z hz').symm⟩)
    have bound (z : ℂ) (hz : z ∈ closure (ellipse N k i)) :
        dist (g z) (c a) ≤ r a := endpoint_image f z hz g (hg z (sub i hi hj hz)) hball
    simp only [cost,dite_eq_left hin]
    change _ ≤ 2*r a
    linarith [dist_triangle_right (g (rowPoint N k i)) (g (rowPoint N k (i+1))) (c a),
      bound _ (pleft i), bound _ (pright i)]
  calc
    d ≤ dist (g (rowPoint N k s)) (g (rowPoint N k (s+m))) := hdrow
    _ ≤ ∑ i ∈ Finset.Ico s (s+m), cost i :=
      dist_le_Ico_sum_of_dist_le (f := fun i => g (rowPoint N k i)) (by omega) edge
    _ ≤ ∑ i ∈ Finset.range n, cost i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi; exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le hsm)
      · intro i _ _; dsimp [cost]; split
        · exact mul_nonneg (by norm_num) (hr _)
        · exact le_rfl
    _ = ∑ j : Fin (N k), 2*r ⟨k,j⟩ := by
      rw [Finset.sum_fin_eq_sum_range]
end Schottky
