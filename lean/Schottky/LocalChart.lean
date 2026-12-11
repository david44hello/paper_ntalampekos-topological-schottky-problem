/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Schottky.PlanePacking
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace Schottky
open Set Metric
open scoped Topology
def sideCenter (b : Bool) : ℂ := if b then 1 else 0
def sideBox (b : Bool) : Set ℂ := closedBall (sideCenter b) (1/3)
def unlift (p : Sphere) : ℂ := p.elim 0 id

theorem compact_chart (f : Sphere ≃ₜ Sphere) :
    ∃ b : Bool, ∃ g : ℂ → ℂ, ∃ R d : ℝ, 0 < R ∧ 0 < d ∧
      (∀ z ∈ sideBox b, f (z : Sphere) = (g z : Sphere)) ∧
      (∀ z ∈ sideBox b, g z ∈ ball 0 R) ∧
      (∀ x ∈ sideBox b, ∀ y ∈ sideBox b, (1/16:ℝ) ≤ dist x y → d ≤ dist (g x) (g y)) := by
  have pick : ∃ b : Bool, ∀ z ∈ sideBox b, f (z:Sphere) ≠ OnePoint.infty := by
    by_cases h : ∀ z ∈ sideBox false, f (z:Sphere) ≠ OnePoint.infty
    · exact ⟨false,h⟩
    · push Not at h
      obtain ⟨v,hv,he⟩ := h
      refine ⟨true,fun w hw eq => ?_⟩
      have ew : v = w := OnePoint.coe_injective (f.injective (he.trans eq.symm))
      subst w
      change dist v 0 ≤ 1/3 at hv
      change dist v 1 ≤ 1/3 at hw
      have := dist_triangle_left (0:ℂ) 1 v
      rw [dist_zero_right] at hv
      norm_num at this
      linarith
  obtain ⟨b,hb⟩ := pick
  let K := sideBox b
  let g := fun z : ℂ => unlift (f (z:Sphere))
  have eq (z : ℂ) (hz : z ∈ K) : f (z:Sphere) = (g z:Sphere) := by
    have h := hb z hz
    unfold g
    cases e : f (z:Sphere) using OnePoint.rec with
    | infty => exact (h e).elim
    | coe a => rfl
  have cont : ContinuousOn g K := by
    apply OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.mpr
    exact (f.continuous.comp OnePoint.continuous_coe).continuousOn.congr (fun z hz => (eq z hz).symm)
  have inj : InjOn g K := fun x hx y hy e =>
    OnePoint.coe_injective (f.injective ((eq x hx).trans ((congrArg OnePoint.some e).trans (eq y hy).symm)))
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨R,hR,hr⟩ := (hK.image_of_continuousOn cont).isBounded.subset_ball_lt 0 0
  let W : Set (ℂ × ℂ) := (K ×ˢ K) ∩ {p | (1/16:ℝ) ≤ dist p.1 p.2}
  have hw : IsCompact W := (hK.prod hK).inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have c₁ : ContinuousOn (fun p : ℂ × ℂ => g p.1) W :=
    cont.comp continuous_fst.continuousOn (fun _ hp => hp.1.1)
  have c₂ : ContinuousOn (fun p : ℂ × ℂ => g p.2) W :=
    cont.comp continuous_snd.continuousOn (fun _ hp => hp.1.2)
  have cd : ContinuousOn (fun p : ℂ × ℂ => dist (g p.1) (g p.2)) W :=
    continuous_dist.comp_continuousOn (c₁.prodMk c₂)
  obtain ⟨d,hd,hdist⟩ := hw.exists_forall_le' cd (a := (0:ℝ)) (by
    intro p hp
    apply dist_pos.mpr
    intro e
    have hh := inj hp.1.1 hp.1.2 e
    have h := hp.2
    change (1/16:ℝ) ≤ dist p.1 p.2 at h
    rw [hh,dist_self] at h
    norm_num at h)
  exact ⟨b,g,R,d,hR,hd,eq,fun z hz => hr ⟨z,hz,rfl⟩,
    fun x hx y hy h => hdist (x,y) ⟨⟨hx,hy⟩,h⟩⟩
end Schottky
