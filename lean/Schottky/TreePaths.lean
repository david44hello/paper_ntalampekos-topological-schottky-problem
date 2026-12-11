/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Schottky.Tree
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Discrete
@[expose] public section
noncomputable section
namespace Schottky

/-- A single outward edge. At phase zero a word has just been chosen. Its last
phase is the branching vertex from which the next bit is chosen. -/
inductive TreeChild (L : ℕ → ℕ) : TreeVertex L → TreeVertex L → Prop where
  | root (w : Fin 1 → Bool) (i : Fin (L 0)) (hi : i.val = 0) :
      TreeChild L none (some ⟨0, w, i⟩)
  | phase (k : ℕ) (w : Fin (k + 1) → Bool) (i j : Fin (L k)) (hj : j.val = i.val + 1) :
      TreeChild L (some ⟨k, w, i⟩) (some ⟨k, w, j⟩)
  | fork (k : ℕ) (w : Fin (k + 2) → Bool) (i : Fin (L k)) (j : Fin (L (k + 1)))
      (hi : i.val + 1 = L k) (hj : j.val = 0) :
      TreeChild L (some ⟨k, (fun t => w t.castSucc), i⟩) (some ⟨k + 1, w, j⟩)

def treeLevelStart (L : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => treeLevelStart L k + L k

/-- Distance in edges from the root. -/
def treeDepth (L : ℕ → ℕ) : TreeVertex L → ℕ
  | none => 0
  | some ⟨k, _, i⟩ => treeLevelStart L k + i.val + 1

theorem TreeChild.depth {L : ℕ → ℕ} {u v : TreeVertex L} (h : TreeChild L u v) :
    treeDepth L v = treeDepth L u + 1 := by
  cases h <;> simp_all [treeDepth, treeLevelStart] <;> omega

/-- Undirected adjacency is the symmetric closure of single parent-to-child steps. -/
def subdividedTreeGraph (L : ℕ → ℕ) : SimpleGraph (TreeVertex L) where
  Adj u v := TreeChild L u v ∨ TreeChild L v u
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> have := h.depth <;> omega⟩

/-- An ordinary infinite simple walk is an injective sequence starting at the
root whose consecutive entries are adjacent in the undirected graph. -/
def IsTreeSimpleRay (L : ℕ → ℕ) (γ : ℕ → TreeVertex L) : Prop :=
  γ 0 = none ∧ Function.Injective γ ∧ ∀ n, (subdividedTreeGraph L).Adj (γ n) (γ (n + 1))

/-- The root and precisely the phases on the successive prefixes of `b`. -/
def treeBranchRange (L : ℕ → ℕ) (b : ℕ → Bool) : Set (TreeVertex L)
  | none => True
  | some ⟨_, w, _⟩ => ∀ j, w j = b j.val

abbrev TreeSlot (L : ℕ → ℕ) := Σ k, Fin (L k)

private def rank (L : ℕ → ℕ) (p : TreeSlot L) := treeLevelStart L p.1 + p.2.val

private lemma rank_injective (L : ℕ → ℕ) : Function.Injective (rank L) := by
  have hmono : Monotone (treeLevelStart L) := monotone_nat_of_le_succ fun n => by
    simp [treeLevelStart]
  rintro ⟨k, i⟩ ⟨l, j⟩ he
  change treeLevelStart L k + i.val = treeLevelStart L l + j.val at he
  have bound (a b : ℕ) (hab : a < b) : treeLevelStart L a + L a ≤ treeLevelStart L b :=
    hmono (show a + 1 ≤ b from hab)
  have heq : k = l := by
    rcases lt_trichotomy k l with h | h | h
    · have := bound k l h
      have := i.isLt
      omega
    · exact h
    · have := bound l k h
      have := j.isLt
      omega
  subst l
  have hij : i = j := Fin.ext (by omega)
  cases hij
  rfl

def treeSlotAt (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) : ℕ → TreeSlot L
  | 0 => ⟨0, ⟨0, hL 0⟩⟩
  | n + 1 =>
    match treeSlotAt L hL n with
    | ⟨k, i⟩ =>
      if h : i.val + 1 < L k then ⟨k, ⟨i.val + 1, h⟩⟩ else ⟨k + 1, ⟨0, hL _⟩⟩

private lemma rank_slotAt (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) (n : ℕ) :
    rank L (treeSlotAt L hL n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [treeSlotAt]
    generalize he : treeSlotAt L hL n = p at ih ⊢
    rcases p with ⟨k, i⟩
    change treeLevelStart L k + i.val = n at ih
    dsimp only
    split <;> simp only [rank, treeLevelStart, Nat.add_zero] <;> have := i.isLt <;> omega

private lemma slotAt_rank (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) (p : TreeSlot L) :
    treeSlotAt L hL (rank L p) = p :=
  rank_injective L (rank_slotAt L hL _)

def treeBranchVertex {L : ℕ → ℕ} (b : ℕ → Bool) (p : TreeSlot L) : TreeVertex L :=
  some ⟨p.1, (fun j => b j.val), p.2⟩

/-- Enumerate all individual vertices of the branch, in order from the root. -/
def treeBranchWalk (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) (b : ℕ → Bool) : ℕ → TreeVertex L
  | 0 => none
  | n + 1 => treeBranchVertex b (treeSlotAt L hL n)

private lemma walk_depth (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) (b : ℕ → Bool) (n : ℕ) :
    treeDepth L (treeBranchWalk L hL b n) = n := by
  cases n with
  | zero => rfl
  | succ n => exact congrArg Nat.succ (rank_slotAt L hL n)

private lemma walk_child (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) (b : ℕ → Bool) (n : ℕ) :
    TreeChild L (treeBranchWalk L hL b n) (treeBranchWalk L hL b (n + 1)) := by
  cases n with
  | zero => exact .root _ _ rfl
  | succ n =>
    change TreeChild L (treeBranchVertex b (treeSlotAt L hL n)) (treeBranchVertex b (treeSlotAt L hL (n + 1)))
    rw [treeSlotAt]
    generalize treeSlotAt L hL n = p
    rcases p with ⟨k, i⟩
    dsimp only
    split
    · exact .phase k _ _ _ rfl
    · rename_i hlast
      have hi : i.val + 1 = L k := Nat.le_antisymm i.isLt (Nat.le_of_not_gt hlast)
      exact .fork k (fun j => b j.val) i _ hi rfl

theorem treeBranchWalk_isSimpleRay (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) (b : ℕ → Bool) :
    IsTreeSimpleRay L (treeBranchWalk L hL b) :=
  ⟨rfl, Function.LeftInverse.injective (walk_depth L hL b), fun n => Or.inl (walk_child L hL b n)⟩

private lemma walk_mem (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) (b : ℕ → Bool) (n : ℕ) :
    treeBranchWalk L hL b n ∈ treeBranchRange L b := by
  cases n with
  | zero => trivial
  | succ n => exact fun _ => rfl

private lemma walk_at_depth {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) {b : ℕ → Bool} {v : TreeVertex L}
    (hv : v ∈ treeBranchRange L b) : treeBranchWalk L hL b (treeDepth L v) = v := by
  rcases v with _ | ⟨k, w, i⟩
  · rfl
  · change treeBranchVertex b (treeSlotAt L hL (rank L ⟨k, i⟩)) = _
    rw [slotAt_rank]
    have hw : w = fun j => b j.val := funext hv
    subst w
    rfl

theorem treeBranchWalk_range (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) (b : ℕ → Bool) :
    Set.range (treeBranchWalk L hL b) = treeBranchRange L b := by
  ext v
  exact ⟨fun ⟨n, hn⟩ => hn ▸ walk_mem L hL b n, fun hv => ⟨_, walk_at_depth hL hv⟩⟩

private def cylinder {L : ℕ → ℕ} (v : TreeVertex L) : Set (ℕ → Bool) :=
  {b | v ∈ treeBranchRange L b}

private lemma cylinder_nonempty {L : ℕ → ℕ} (v : TreeVertex L) : (cylinder v).Nonempty := by
  rcases v with _ | ⟨k, w, i⟩
  · exact ⟨fun _ => false, trivial⟩
  · refine ⟨fun n => if h : n < k + 1 then w ⟨n, h⟩ else false, ?_⟩
    intro j
    simp [j.isLt]

private lemma cylinder_closed {L : ℕ → ℕ} (v : TreeVertex L) : IsClosed (cylinder v) := by
  rcases v with _ | ⟨k, w, i⟩
  · exact isClosed_univ
  · change IsClosed {b : ℕ → Bool | ∀ j, w j = b j.val}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq continuous_const (continuous_apply j.val)

private lemma child_cylinder {L : ℕ → ℕ} {u v : TreeVertex L} (h : TreeChild L u v) :
    cylinder v ⊆ cylinder u := by
  cases h with
  | root => exact fun _ _ => trivial
  | phase => exact fun _ hb => hb
  | fork => exact fun _ hb j => hb j.castSucc

/-- Each non-root vertex has at most one parent. -/
theorem TreeChild.parent_unique {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) {u v w : TreeVertex L}
    (hu : TreeChild L u w) (hv : TreeChild L v w) : u = v := by
  obtain ⟨b, hb⟩ := cylinder_nonempty w
  have hdepth : treeDepth L u = treeDepth L v := Nat.succ.inj (hu.depth.symm.trans hv.depth)
  calc
    u = treeBranchWalk L hL b (treeDepth L u) := (walk_at_depth hL (child_cylinder hu hb)).symm
    _ = treeBranchWalk L hL b (treeDepth L v) := congrArg _ hdepth
    _ = v := walk_at_depth hL (child_cylinder hv hb)

/-- Injectivity rules out stepping back to the unique parent. -/
theorem IsTreeSimpleRay.outward {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) {γ : ℕ → TreeVertex L}
    (hγ : IsTreeSimpleRay L γ) (n : ℕ) : TreeChild L (γ n) (γ (n + 1)) := by
  rcases hγ with ⟨hr, hinj, hadj⟩
  induction n with
  | zero =>
    rcases hadj 0 with h | h
    · exact h
    · have hd := h.depth
      rw [hr] at hd
      change 0 = _ + 1 at hd
      omega
  | succ n ih =>
    rcases hadj (n + 1) with h | h
    · exact h
    · have := hinj (ih.parent_unique hL h)
      omega

private lemma ray_depth {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) {γ : ℕ → TreeVertex L}
    (hγ : IsTreeSimpleRay L γ) (n : ℕ) : treeDepth L (γ n) = n := by
  induction n with
  | zero => rw [hγ.1]; rfl
  | succ n ih => rw [(hγ.outward hL n).depth, ih]

private lemma ray_eq_branchWalk {L : ℕ → ℕ} (hL : ∀ k, 0 < L k) {γ : ℕ → TreeVertex L}
    (hγ : IsTreeSimpleRay L γ) : ∃ b, treeBranchWalk L hL b = γ := by
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => cylinder (γ n)) (fun n => child_cylinder (hγ.outward hL n))
    (fun n => cylinder_nonempty (γ n)) (cylinder_closed (γ 0)).isCompact
    (fun n => cylinder_closed (γ n))
  refine ⟨b, funext fun n => ?_⟩
  have hv : γ n ∈ treeBranchRange L b := Set.mem_iInter.mp hb n
  simpa only [ray_depth hL hγ n] using walk_at_depth hL hv

private lemma branchRange_injective (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) :
    Function.Injective (treeBranchRange L) := by
  intro a b hab
  funext k
  let i : Fin (L k) := ⟨0, hL k⟩
  have ha : treeBranchVertex a ⟨k, i⟩ ∈ treeBranchRange L a := fun _ => rfl
  rw [hab] at ha
  exact ha (Fin.last k)

/-- Every ordinary infinite simple walk from the root has the range of exactly
one branch, including every phase of every chosen subdivided edge. -/
theorem treeSimpleRay_existsUnique_branchRange {L : ℕ → ℕ} (hL : ∀ k, 0 < L k)
    {γ : ℕ → TreeVertex L} (hγ : IsTreeSimpleRay L γ) :
    ∃! b : ℕ → Bool, Set.range γ = treeBranchRange L b := by
  obtain ⟨b, rfl⟩ := ray_eq_branchWalk hL hγ
  refine ⟨b, treeBranchWalk_range L hL b, fun c hc => ?_⟩
  exact branchRange_injective L hL (hc.symm.trans (treeBranchWalk_range L hL b))

/-- The forward map of the equivalence is the depth-ordered branch walk itself. -/
def treeBranchRayEquiv (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) :
    (ℕ → Bool) ≃ {γ : ℕ → TreeVertex L // IsTreeSimpleRay L γ} :=
  Equiv.ofBijective (fun b => ⟨treeBranchWalk L hL b, treeBranchWalk_isSimpleRay L hL b⟩) (by
    constructor
    · intro a b hab
      apply branchRange_injective L hL
      rw [← treeBranchWalk_range L hL a, ← treeBranchWalk_range L hL b, Subtype.mk.inj hab]
    · rintro ⟨γ, hγ⟩
      obtain ⟨b, hb⟩ := ray_eq_branchWalk hL hγ
      exact ⟨b, Subtype.ext hb⟩)

open scoped ENNReal

/-- Summing an arbitrary metric over walk positions counts the root once and
agrees with the frozen prefix-and-phase sum, including for infinite length. -/
theorem treeBranchWalk_length (L : ℕ → ℕ) (hL : ∀ k, 0 < L k)
    (m : TreeVertex L → ℝ≥0∞) (b : ℕ → Bool) :
    ∑' n, m (treeBranchWalk L hL b n) = treeRayLength L m b := by
  let e : ℕ ≃ TreeSlot L :=
    ⟨treeSlotAt L hL, rank L, rank_slotAt L hL, slotAt_rank L hL⟩
  rw [tsum_eq_zero_add' ENNReal.summable, treeRayLength]
  change m none + ∑' n, m (treeBranchVertex b (e n)) = _
  rw [e.tsum_eq (fun p => m (treeBranchVertex b p)), ENNReal.tsum_sigma']
  simp only [tsum_fintype, treeBranchVertex]

/-- The frozen admissibility constraint quantifies equivalently over ordinary
infinite simple walks on the undirected graph, with weights summed by position. -/
theorem treeAdmissible_iff_simpleRay (L : ℕ → ℕ) (hL : ∀ k, 0 < L k)
    (m : TreeVertex L → ℝ≥0∞) :
    TreeAdmissible L m ↔ ∀ γ, IsTreeSimpleRay L γ → 1 ≤ ∑' n, m (γ n) := by
  constructor
  · intro hm γ hγ
    obtain ⟨b, rfl⟩ := ray_eq_branchWalk hL hγ
    rw [treeBranchWalk_length]
    exact hm b
  · intro hm b
    rw [← treeBranchWalk_length L hL]
    exact hm _ (treeBranchWalk_isSimpleRay L hL b)

/-- Vertex modulus computed using all ordinary simple rays of the graph. -/
def treeSimpleRayModulus (L : ℕ → ℕ) : ℝ≥0∞ :=
  ⨅ (m : TreeVertex L → ℝ≥0∞) (_ : ∀ γ, IsTreeSimpleRay L γ → 1 ≤ ∑' n, m (γ n)),
    treeEnergy L m

theorem treeSimpleRayModulus_eq (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) :
    treeSimpleRayModulus L = treeModulus L := by
  simp only [treeSimpleRayModulus, treeModulus, treeAdmissible_iff_simpleRay L hL]

/-- Exact vertex modulus of the ordinary infinite simple walks from the root. -/
theorem treeSimpleRayModulus_exact (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) :
    treeSimpleRayModulus L = (1 + treeSeries L)⁻¹ :=
  (treeSimpleRayModulus_eq L hL).trans (treeModulus_eq L hL)

/-- The combinatorial parabolicity criterion with rays given by graph adjacency. -/
theorem treeSimpleRayModulus_zero_iff (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) :
    treeSimpleRayModulus L = 0 ↔ treeSeries L = ⊤ := by
  rw [treeSimpleRayModulus_eq L hL]
  exact treeVELParabolic_iff L hL

end Schottky
