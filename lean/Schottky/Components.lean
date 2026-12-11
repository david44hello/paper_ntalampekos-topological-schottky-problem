/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Schottky.Definitions
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section
noncomputable section

open Set Metric
open scoped Topology

namespace Schottky

/-- A Schottky set is the complement of disjoint round disks with distinct boundaries. -/
def IsSchottkySet (T : Set Sphere) : Prop :=
  ∃ (J : Type) (B : J → Set Sphere),
    (∀ j, Round (B j)) ∧
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    Pairwise (fun i j => frontier (B i) ≠ frontier (B j)) ∧
    T = (⋃ j, B j)ᶜ

/-- Ambient sphere-homeomorphic equivalence to a Schottky set. -/
def TopologicallySchottky (S : Set Sphere) : Prop :=
  ∃ f : Sphere ≃ₜ Sphere, IsSchottkySet (f '' S)

/-- The topological hypotheses that identify the pieces with the components of their union.
`IsConnected` includes nonemptiness. -/
structure OpenConnectedFamily {I X : Type*} [TopologicalSpace X] (U : I → Set X) : Prop where
  isOpen : ∀ i, IsOpen (U i)
  isConnected : ∀ i, IsConnected (U i)
  disjoint : Pairwise (fun i j => Disjoint (U i) (U j))

section Matching

variable {I J X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every point in a piece has that entire piece as its component in the union. -/
theorem OpenConnectedFamily.component_eq {U : I → Set X} (hU : OpenConnectedFamily U)
    {i : I} {x : X} (hx : x ∈ U i) : connectedComponentIn (⋃ j, U j) x = U i := by
  let V := ⋃ j : {j : I // j ≠ i}, U j
  have hcover : (⋃ j, U j) ⊆ U i ∪ V := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion_of_mem (⟨j, h⟩ : {j : I // j ≠ i}) hj)
  have hsep : Disjoint (U i) V :=
    disjoint_iUnion_right.mpr fun j => hU.disjoint j.property.symm
  refine Subset.antisymm ?_ ((hU.isConnected i).2.subset_connectedComponentIn hx (subset_iUnion U i))
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (hU.isOpen i) (isOpen_iUnion fun j : {j : I // j ≠ i} => hU.isOpen j.val) hsep
    ((connectedComponentIn_subset _ _).trans hcover)
    ⟨x, mem_connectedComponentIn (mem_iUnion_of_mem i hx), hx⟩

private theorem OpenConnectedFamily.injective {U : I → Set X} (hU : OpenConnectedFamily U) :
    Function.Injective U := by
  intro i j hij
  by_contra h
  obtain ⟨x, hx⟩ := (hU.isConnected i).nonempty
  exact Set.disjoint_left.mp (hU.disjoint h) hx (hij ▸ hx)

private theorem OpenConnectedFamily.exists_match {U : I → Set X} {B : J → Set X}
    (hU : OpenConnectedFamily U) (hB : OpenConnectedFamily B)
    (h : (⋃ i, U i) = ⋃ j, B j) (i : I) : ∃ j, U i = B j := by
  obtain ⟨x, hx⟩ := (hU.isConnected i).nonempty
  obtain ⟨j, hj⟩ := mem_iUnion.mp (h ▸ mem_iUnion_of_mem i hx)
  exact ⟨j, (hU.component_eq hx).symm.trans ((congrArg (connectedComponentIn · x) h).trans
    (hB.component_eq hj))⟩

/-- A homeomorphism matching the complements induces a bijection of the component families. -/
theorem component_bijection {U : I → Set X} {B : J → Set Y}
    (hU : OpenConnectedFamily U) (hB : OpenConnectedFamily B)
    (f : X ≃ₜ Y) (hf : f '' (⋃ i, U i)ᶜ = (⋃ j, B j)ᶜ) :
    ∃ e : I ≃ J, ∀ i, f '' U i = B (e i) := by
  let V (i : I) := f '' U i
  have hV : OpenConnectedFamily V :=
    ⟨fun i => f.isOpenMap _ (hU.isOpen i),
     fun i => (hU.isConnected i).image f f.continuous.continuousOn,
     fun _ _ hij => (disjoint_image_iff f.injective).mpr (hU.disjoint hij)⟩
  rw [f.image_compl, image_iUnion, compl_inj_iff] at hf
  choose e he using hV.exists_match hB hf
  have hinj : Function.Injective e := fun i j h =>
    hV.injective ((he i).trans ((congrArg B h).trans (he j).symm))
  have hsurj : Function.Surjective e := by
    intro j
    obtain ⟨i, hi⟩ := hB.exists_match hV hf.symm j
    exact ⟨i, hB.injective ((he i).symm.trans hi.symm)⟩
  exact ⟨Equiv.ofBijective e ⟨hinj, hsurj⟩, he⟩

/-- Transport any indexed intersection of closures, including the empty intersection. -/
theorem image_iInter_closures {U : I → Set X} {B : J → Set Y} (f : X ≃ₜ Y)
    (e : I ≃ J) (he : ∀ i, f '' U i = B (e i)) {K : Type*} (a : K → I) :
    f '' (⋂ k, closure (U (a k))) = ⋂ k, closure (B (e (a k))) := by
  rw [image_iInter f.bijective]
  simp_rw [f.image_closure, he]

/-- The paper's contact relation requires exactly one common closure point. -/
def closureContactGraph (U : I → Set X) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x, closure (U i) ∩ closure (U j) = {x}
  symm.symm i j := by
    rintro ⟨h, x, hx⟩
    exact ⟨h.symm, x, (inter_comm _ _).trans hx⟩
  loopless.irrefl _ h := h.1 rfl

/-- The component matching acts on the paper's contact graph by the same vertex bijection. -/
def componentContactGraphIso {U : I → Set X} {B : J → Set Y} (f : X ≃ₜ Y)
    (e : I ≃ J) (he : ∀ i, f '' U i = B (e i)) :
    closureContactGraph U ≃g closureContactGraph B where
  toEquiv := e
  map_rel_iff' := by
    intro i j
    have him : f '' (closure (U i) ∩ closure (U j)) = closure (B (e i)) ∩ closure (B (e j)) := by
      rw [image_inter f.injective, f.image_closure, f.image_closure, he, he]
    constructor
    · rintro ⟨hne, y, hy⟩
      refine ⟨fun h => hne (congrArg e h), f.symm y, f.injective.image_injective ?_⟩
      rw [him, hy, image_singleton, f.apply_symm_apply]
    · rintro ⟨hne, x, hx⟩
      exact ⟨fun h => hne (e.injective h), f x, by rw [← him, hx, image_singleton]⟩

end Matching

private theorem planarExterior_connected (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (closedBall c r)ᶜ := by
  let p (v : ℝ × ℂ) := c + v.1 • v.2
  have hdir : IsConnected (sphere (0 : ℂ) 1) :=
    isConnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) _ zero_le_one
  have hp : Continuous p := by dsimp [p]; fun_prop
  have h := (isConnected_Ioi (a := r) |>.prod hdir).image p hp.continuousOn
  convert h using 1
  ext z
  constructor
  · intro hz
    have hnorm : r < ‖z - c‖ := by
      simpa only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] using hz
    have hn := (hr.trans hnorm).ne'
    refine ⟨(‖z - c‖, ‖z - c‖⁻¹ • (z - c)), ⟨hnorm, ?_⟩, ?_⟩
    · simp [hn]
    · simp [p, hn]
  · rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    have hw' : ‖w‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hw
    have ht' : r < t := ht
    simpa [p, dist_eq_norm, norm_smul, hw', abs_of_pos (hr.trans ht')] using ht'

private theorem exterior_open_connected (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsOpen (lifted (closedBall c r))ᶜ ∧ IsConnected (lifted (closedBall c r))ᶜ := by
  let D := (lifted (closedBall c r))ᶜ
  let emb : ℂ → Sphere := (↑)
  have ho : IsOpen D := OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
  have hpre : emb ⁻¹' D = (closedBall c r)ᶜ := by
    unfold D lifted emb
    rw [preimage_compl, preimage_image_eq _ OnePoint.coe_injective]
  have hd : IsConnected (D ∩ range emb) := by
    rw [← image_preimage_eq_inter_range, hpre]
    exact (planarExterior_connected c hr).image emb OnePoint.continuous_coe.continuousOn
  exact ⟨ho, hd.subset_closure inter_subset_left fun x hx =>
    ho.inter_closure ⟨hx, OnePoint.denseRange_coe x⟩⟩

/-- All three stereographic disk types are open and connected on the sphere. -/
theorem round_open_connected {D : Set Sphere} (hD : Round D) : IsOpen D ∧ IsConnected D := by
  rcases hD with ⟨c, r, hr, rfl⟩ | ⟨c, r, hr, rfl⟩ | ⟨b, d, hb, rfl⟩
  · exact ⟨OnePoint.isOpen_image_coe.mpr isOpen_ball,
      (isConnected_ball hr).image _ OnePoint.continuous_coe.continuousOn⟩
  · exact exterior_open_connected c hr
  · have hlin : IsLinearMap ℝ (fun z : ℂ => (star b * z).re) :=
      ⟨fun u v => by simp [mul_add], fun a z => by rw [mul_smul_comm, Complex.smul_re]⟩
    have hne : star b ≠ 0 := by simpa using hb
    have hhalf : IsConnected {z : ℂ | d < (star b * z).re} :=
      (convex_halfSpace_gt hlin d).isConnected
        ⟨((d+1 : ℝ) : ℂ) / star b, by
          change d < (star b * (↑(d+1 : ℝ) / star b)).re
          rw [mul_div_cancel₀ _ hne, Complex.ofReal_re]
          exact lt_add_one d⟩
    exact ⟨OnePoint.isOpen_image_coe.mpr (isOpen_lt continuous_const (by fun_prop)),
      hhalf.image _ OnePoint.continuous_coe.continuousOn⟩

/-- Complement-level roundability for an arbitrary small family of complementary regions. -/
theorem topologicallySchottky_compl_iff {I : Type} {U : I → Set Sphere}
    (hU : OpenConnectedFamily U) (hfront : Pairwise (fun i j => frontier (U i) ≠ frontier (U j))) :
    TopologicallySchottky (⋃ i, U i)ᶜ ↔ ∃ f : Sphere ≃ₜ Sphere, ∀ i, Round (f '' U i) := by
  constructor
  · rintro ⟨f, J, B, hround, hdis, _, hf⟩
    have hB : OpenConnectedFamily B :=
      ⟨fun j => (round_open_connected (hround j)).1, fun j => (round_open_connected (hround j)).2, hdis⟩
    obtain ⟨e, he⟩ := component_bijection hU hB f hf
    exact ⟨f, fun i => he i ▸ hround (e i)⟩
  · rintro ⟨f, hround⟩
    refine ⟨f, I, fun i => f '' U i, hround,
      fun _ _ hij => (disjoint_image_iff f.injective).mpr (hU.disjoint hij), ?_, ?_⟩
    · intro i j hij
      rw [← f.image_frontier, ← f.image_frontier]
      exact fun h => hfront hij (f.injective.image_injective h)
    · rw [f.image_compl, image_iUnion]

/-- The lifted ellipses indexed by the row and its finite column type. -/
def rowRegionFamily (N : ℕ → ℕ) (i : Σ k, Fin (N k)) : Set Sphere :=
  lifted (ellipse N i.1 i.2)

theorem topologicallySchottky_row_iff {N : ℕ → ℕ}
    (hU : OpenConnectedFamily (rowRegionFamily N))
    (hfront : Pairwise (fun i j => frontier (rowRegionFamily N i) ≠ frontier (rowRegionFamily N j))) :
    TopologicallySchottky (⋃ i, rowRegionFamily N i)ᶜ ↔ RowRoundable N := by
  rw [topologicallySchottky_compl_iff hU hfront]
  exact ⟨fun ⟨f, hf⟩ => ⟨f, fun k j => hf ⟨k, j⟩⟩,
    fun ⟨f, hf⟩ => ⟨f, fun i => hf i.1 i.2⟩⟩

end Schottky
