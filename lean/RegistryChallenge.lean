/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
@[expose] public section
noncomputable section
namespace Schottky
open Set
open scoped ENNReal
abbrev Sphere := OnePoint ℂ
def levelY (k : ℕ) : ℝ := 1 / ((k : ℝ)+2)
def halfHeight (k : ℕ) : ℝ := 1 / (4*((k : ℝ)+2)*((k : ℝ)+3))
def halfWidth (N : ℕ → ℕ) (k : ℕ) : ℝ := 1 / (2*(N k : ℝ))
def centerX (N : ℕ → ℕ) (k j : ℕ) : ℝ := (2*(j : ℝ)+1)*halfWidth N k
def ellipse (N : ℕ → ℕ) (k j : ℕ) : Set ℂ := {z |
  ((z.re-centerX N k j)/halfWidth N k)^2 + ((z.im-levelY k)/halfHeight k)^2 < 1}
def lifted (u : Set ℂ) : Set Sphere := ((↑) : ℂ → Sphere) '' u
/-- Open generalized disks in the stereographic plane, including the two
types containing or touching infinity. -/
def Round (D : Set Sphere) : Prop :=
  (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ D = lifted (Metric.ball c r)) ∨
  (∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ D = (lifted (Metric.closedBall c r))ᶜ) ∨
  (∃ b : ℂ, ∃ d : ℝ, b ≠ 0 ∧ D = lifted {z | d < (star b*z).re})
def RowRoundable (N : ℕ → ℕ) : Prop :=
  ∃ f : Sphere ≃ₜ Sphere, ∀ k (j : Fin (N k)), Round (f '' lifted (ellipse N k j))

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


/-- The lifted ellipses indexed by the row and its finite column type. -/
def rowRegionFamily (N : ℕ → ℕ) (i : Σ k, Fin (N k)) : Set Sphere :=
  lifted (ellipse N i.1 i.2)


/-- The root is `none`. A non-root vertex specifies a destination word and a
phase on its incoming subdivided edge, including the destination itself. -/
abbrev TreeVertex (L : ℕ → ℕ) :=
  Option (Σ k : ℕ, (Fin (k + 1) → Bool) × Fin (L k))

/-- The root and then every phase of the unique prefix chosen by the branch. -/
def treeRayLength (L : ℕ → ℕ) (m : TreeVertex L → ℝ≥0∞) (b : ℕ → Bool) : ℝ≥0∞ :=
  m none + ∑' k, ∑ i : Fin (L k), m (some ⟨k, (fun j => b j.val), i⟩)

def TreeAdmissible (L : ℕ → ℕ) (m : TreeVertex L → ℝ≥0∞) : Prop :=
  ∀ b : ℕ → Bool, 1 ≤ treeRayLength L m b

def treeEnergy (L : ℕ → ℕ) (m : TreeVertex L → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' v, m v ^ 2

def treeModulus (L : ℕ → ℕ) : ℝ≥0∞ :=
  ⨅ (m : TreeVertex L → ℝ≥0∞) (_ : TreeAdmissible L m), treeEnergy L m

def TreeVELParabolic (L : ℕ → ℕ) : Prop := treeModulus L = 0

def treeSeries (L : ℕ → ℕ) : ℝ≥0∞ :=
  ∑' k, (L k : ℝ≥0∞) / 2 ^ (k + 1)


/-- The unit sphere with the chordal distance induced by Euclidean three-space. -/
abbrev CapSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A nondegenerate open round cap, specified by a unit axis and a latitude. -/
def IsSphericalCap (B : Set CapSphere) : Prop :=
  ∃ n : CapSphere, ∃ t ∈ Set.Ioo (-1 : ℝ) 1,
    B = {x : CapSphere | t < inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (n : EuclideanSpace ℝ (Fin 3))}


section
open scoped Classical
variable {ι X : Type*}

/-- A nonempty finite contact chain with specified endpoint points. Successive vertices
share a contact point in their closures. Points and vertices may repeat. -/
inductive ContactChainFrom [TopologicalSpace X] (U : ι → Set X) : X → List ι → X → Prop
  | single {i x y} (hx : x ∈ closure (U i)) (hy : y ∈ closure (U i)) :
      ContactChainFrom U x [i] y
  | cons {i x z l y} (hx : x ∈ closure (U i)) (hz : z ∈ closure (U i))
      (tail : ContactChainFrom U z l y) : ContactChainFrom U x (i :: l) y

/-- The family Γ_ch(E,F) of finite closure-contact chains joining E to F. -/
def contactChains [TopologicalSpace X] (U : ι → Set X) (E F : Set X) : Set (List ι) :=
  {l | ∃ x ∈ E, ∃ y ∈ F, ContactChainFrom U x l y}

/-- Admissibility counts a vertex once even if a chain visits it repeatedly. -/
def ChainAdmissible (Γ : Set (List ι)) (m : ι → ℝ≥0∞) : Prop :=
  ∀ l ∈ Γ, 1 ≤ ∑ i ∈ l.toFinset, m i

/-- Vertex 2-modulus of a family of finite chains. -/
def chainVertexModulus (Γ : Set (List ι)) : ℝ≥0∞ :=
  ⨅ (m : ι → ℝ≥0∞) (_ : ChainAdmissible Γ m), ∑' i, m i ^ 2

/-- Infimum chordal distance when specialized to the coordinate unit sphere. -/
def chainSetEDist [PseudoMetricSpace X] (E F : Set X) : ℝ≥0∞ :=
  ⨅ x : E, Metric.infEDist (x : X) F


end

set_option linter.unusedVariables false in
/-- The harmonic-series threshold for roundability of the full residual set
of the parallel ellipse family of Theorem 1.1. Row zero represents paper row two. -/
theorem chains_threshold (N : ℕ → ℕ) (hN : ∀ k, 0 < N k)
    (hlim : Filter.Tendsto N Filter.atTop Filter.atTop) :
    TopologicallySchottky (⋃ i, rowRegionFamily N i)ᶜ ↔ Summable (fun k => 1 / (N k : ℝ)) := by
  sorry

set_option linter.unusedVariables false in
/-- The vertex modulus of all root-to-infinity branches, allowing arbitrary
vertex weights on each individual subdivided edge. Level k denotes paper depth k+1. -/
theorem treeModulus_eq (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) :
    treeModulus L = (1 + treeSeries L)⁻¹ := by
  sorry

set_option linter.unusedVariables false in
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
  sorry
end Schottky
