/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Schottky.ChainModDefs
public import Schottky.Caps

@[expose] public section
noncomputable section
namespace Schottky

open Set Metric
open scoped ENNReal Classical

private theorem ContactChainFrom.start_mem {ι X : Type*} [TopologicalSpace X]
    {U : ι → Set X} {x y : X} {l : List ι} (h : ContactChainFrom U x l y) :
    ∃ j ∈ l, x ∈ closure (U j) := by
  cases h with
  | single hx _ => exact ⟨_, by simp, hx⟩
  | cons hx _ _ => exact ⟨_, by simp, hx⟩

/-- Starting at any point of any visited closure, we can reach the terminal
point within the sum of the distinct diameters. A repeated head can be
skipped by starting directly at its later occurrence in the tail. -/
private theorem ContactChainFrom.span_from_mem {ι X : Type*} [PseudoMetricSpace X]
    {U : ι → Set X} {x y : X} {l : List ι} (h : ContactChainFrom U x l y) :
    ∀ j ∈ l, ∀ a ∈ closure (U j), edist a y ≤ ∑ i ∈ l.toFinset, ediam (U i) := by
  have width {i : ι} {a b : X} (ha : a ∈ closure (U i)) (hb : b ∈ closure (U i)) :
      edist a b ≤ ediam (U i) := by
    simpa only [ediam_closure] using edist_le_ediam_of_mem ha hb
  induction h with
  | single hx hy =>
    intro j hj a ha
    obtain rfl := List.mem_singleton.mp hj
    simpa using width ha hy
  | @cons i x z l y hx hz tail ih =>
    intro j hj a ha
    by_cases hjl : j ∈ l
    · refine (ih j hjl a ha).trans ?_
      apply Finset.sum_le_sum_of_subset
      simp
    · have hji : j = i := (List.mem_cons.mp hj).resolve_right hjl
      subst j
      obtain ⟨k, hk, hzk⟩ := tail.start_mem
      calc
        edist a y ≤ edist a z + edist z y := edist_triangle _ _ _
        _ ≤ ediam (U i) + ∑ k ∈ l.toFinset, ediam (U k) :=
          add_le_add (width ha hz) (ih k hk z hzk)
        _ = _ := by simp [hjl]

/-- The chordal span counts each visited vertex once, for arbitrary finite
contact chains, including chains with repetitions. -/
theorem ContactChainFrom.edist_le_sum_ediam {ι X : Type*} [PseudoMetricSpace X]
    {U : ι → Set X} {x y : X} {l : List ι} (h : ContactChainFrom U x l y) :
    edist x y ≤ ∑ i ∈ l.toFinset, ediam (U i) := by
  obtain ⟨j, hj, hx⟩ := h.start_mem
  exact h.span_from_mem j hj x hx

private theorem ContactChainFrom.image {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : ι → Set X} {x y : X} {l : List ι} (h : ContactChainFrom U x l y) (f : X ≃ₜ Y) :
    ContactChainFrom (fun i => f '' U i) (f x) l (f y) := by
  have him {i : ι} {p : X} (hp : p ∈ closure (U i)) : f p ∈ closure (f '' U i) := by
    rw [← f.image_closure]
    exact mem_image_of_mem f hp
  induction h with
  | single hx hy => exact .single (him hx) (him hy)
  | cons hx hz _ ih => exact .cons (him hx) (him hz) ih

private theorem chainSetEDist_le {X : Type*} [PseudoMetricSpace X] {E F : Set X} {x y : X}
    (hx : x ∈ E) (hy : y ∈ F) : chainSetEDist E F ≤ edist x y :=
  (iInf_le (fun p : E => infEDist (p : X) F) ⟨x, hx⟩).trans (infEDist_le_edist_of_mem hy)

private theorem chainSetEDist_pos {X : Type*} [MetricSpace X] {E F : Set X}
    (hE : IsCompact E) (hF : IsClosed F) (hEF : Disjoint E F) : 0 < chainSetEDist E F := by
  obtain ⟨r, hr, h⟩ := exists_pos_forall_lt_edist hE hF hEF
  exact (ENNReal.coe_pos.mpr hr).trans_le <|
    le_iInf fun x => le_infEDist.mpr fun y hy => (h x x.property y hy).le

/-- Theorem 1.5(a) on the chordal unit sphere, with the paper's constant 16.
The homeomorphism carries the indexed regions to the given disjoint cap packing. -/
theorem chainVertexModulus_le_sixteen_div_sq
    {ι X : Type*} [TopologicalSpace X] (U : ι → Set X)
    (f : X ≃ₜ CapSphere)
    (hcap : ∀ i, IsSphericalCap (f '' U i))
    (hdis : Pairwise fun i j => Disjoint (f '' U i) (f '' U j))
    (E F : Set X) (hE : IsCompact E) (hF : IsCompact F)
    (hneE : E.Nonempty) (hneF : F.Nonempty) (hEF : Disjoint E F) :
    let d := chainSetEDist (f '' E) (f '' F)
    chainVertexModulus (contactChains U E F) ≤ 16 / d ^ 2 ∧
      16 / d ^ 2 < ⊤ := by
  let B := fun i => f '' U i
  let d := chainSetEDist (f '' E) (f '' F)
  let m := fun i => ediam (B i) / d
  have hd : 0 < d := chainSetEDist_pos (hE.image f.continuous) (hF.image f.continuous).isClosed
    (disjoint_image_of_injective f.injective hEF)
  obtain ⟨x, hx⟩ := hneE
  obtain ⟨y, hy⟩ := hneF
  have hd' : d ≠ ⊤ := ne_top_of_le_ne_top (edist_ne_top (f x) (f y))
    (chainSetEDist_le (mem_image_of_mem f hx) (mem_image_of_mem f hy))
  have hadm : ChainAdmissible (contactChains U E F) m := by
    rintro l ⟨a, ha, b, hb, chain⟩
    have hspan : d ≤ ∑ i ∈ l.toFinset, ediam (B i) :=
      (chainSetEDist_le (mem_image_of_mem f ha) (mem_image_of_mem f hb)).trans
        (chain.image f).edist_le_sum_ediam
    calc
      1 = d / d := (ENNReal.div_self hd.ne' hd').symm
      _ ≤ (∑ i ∈ l.toFinset, ediam (B i)) / d := ENNReal.div_le_div hspan le_rfl
      _ = ∑ i ∈ l.toFinset, m i := by simp only [m, div_eq_mul_inv, Finset.sum_mul]
  have hediam (i : ι) : ediam (B i) = ENNReal.ofReal (diam (B i)) :=
    (ENNReal.ofReal_toReal (isBounded_of_compactSpace (s := B i)).ediam_ne_top).symm
  have hpack : (∑' i, ediam (B i) ^ 2) ≤ 16 := by
    simp_rw [hediam, ← ENNReal.ofReal_pow diam_nonneg]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) (summable_sq_diam_caps B hcap hdis)]
    simpa using ENNReal.ofReal_le_ofReal (tsum_sq_diam_caps_le B hcap hdis)
  constructor
  · calc
      chainVertexModulus (contactChains U E F) ≤ ∑' i, m i ^ 2 :=
        iInf_le_of_le m (iInf_le _ hadm)
      _ = (∑' i, ediam (B i) ^ 2) / d ^ 2 := by
        simp only [m, div_eq_mul_inv, mul_pow, ENNReal.inv_pow, ENNReal.tsum_mul_right]
      _ ≤ 16 / d ^ 2 := ENNReal.div_le_div hpack le_rfl
  · exact ENNReal.div_lt_top (by norm_num) (pow_ne_zero _ hd.ne')

private theorem chainVertexModulus_empty {ι : Type*} :
    chainVertexModulus (∅ : Set (List ι)) = 0 := by
  have hadm : ChainAdmissible (∅ : Set (List ι)) (fun _ => 0) := by
    simp [ChainAdmissible]
  apply bot_unique
  calc
    chainVertexModulus (∅ : Set (List ι)) ≤ ∑' _ : ι, (0 : ℝ≥0∞) ^ 2 :=
      iInf_le_of_le (fun _ => 0) (iInf_le _ hadm)
    _ = 0 := by simp

/-- The universal finite contact-chain obstruction for disjoint compact sets
(Theorem 1.5(a)), including empty endpoint sets. -/
theorem compact_chain_obstruction
    {ι X : Type*} [TopologicalSpace X] (U : ι → Set X)
    (f : X ≃ₜ CapSphere)
    (hcap : ∀ i, IsSphericalCap (f '' U i))
    (hdis : Pairwise fun i j => Disjoint (f '' U i) (f '' U j))
    (E F : Set X) (hE : IsCompact E) (hF : IsCompact F)
    (hEF : Disjoint E F) :
    let d := chainSetEDist (f '' E) (f '' F)
    chainVertexModulus (contactChains U E F) ≤ 16 / d ^ 2 ∧
      16 / d ^ 2 < ⊤ := by
  rcases E.eq_empty_or_nonempty with rfl | hneE
  · simp [contactChains, chainVertexModulus_empty, chainSetEDist]
  rcases F.eq_empty_or_nonempty with rfl | hneF
  · simp [contactChains, chainVertexModulus_empty, chainSetEDist]
  exact chainVertexModulus_le_sixteen_div_sq U f hcap hdis E F hE hF hneE hneF hEF

end Schottky
