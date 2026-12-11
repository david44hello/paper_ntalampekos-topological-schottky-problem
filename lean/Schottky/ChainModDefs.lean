/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section
noncomputable section
namespace Schottky

open scoped ENNReal Classical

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

end Schottky
