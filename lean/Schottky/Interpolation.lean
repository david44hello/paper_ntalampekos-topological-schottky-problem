/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Order.Hom.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
namespace Schottky
open Set Filter Topology

/- The half-open convention assigns a knot to the interval just below it. -/
private inductive KnotParam where
  | low (x : Iic (0 : ℝ))
  | seg (n : ℕ) (t : Ioc (0 : ℝ) 1)
  | high (d : Ioi (0 : ℝ))

private def affine (a : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  a (n+1) + t * (a n - a (n+1))

private def coord (a : ℕ → ℝ) : KnotParam → ℝ
  | .low x => x
  | .seg n t => affine a n t
  | .high d => a 0 + d

private theorem affine_bounds {a : ℕ → ℝ} (ha : StrictAnti a)
    (n : ℕ) (t : Ioc (0 : ℝ) 1) :
    a (n+1) < affine a n t ∧ affine a n t ≤ a n := by
  have h := sub_pos.mpr (ha (Nat.lt_succ_self n))
  constructor
  · exact lt_add_of_pos_right _ (mul_pos t.property.1 h)
  · dsimp [affine]
    linarith [mul_le_mul_of_nonneg_right t.property.2 h.le]

private theorem coord_surjective {a : ℕ → ℝ} (ha : StrictAnti a)
    (ha0 : Tendsto a atTop (𝓝 0)) : Function.Surjective (coord a) := by
  classical
  intro x
  by_cases hx : x ≤ 0
  · exact ⟨.low ⟨x, hx⟩, rfl⟩
  by_cases htop : a 0 < x
  · exact ⟨.high ⟨x - a 0, sub_pos.mpr htop⟩, by dsimp [coord]; ring⟩
  have hex : ∃ i, a i < x := (ha0.eventually_lt_const (lt_of_not_ge hx)).exists
  have hmin := Nat.find_spec hex
  cases hi : Nat.find hex with
  | zero => exact False.elim (htop (hi ▸ hmin))
  | succ n =>
    have hlo : a (n+1) < x := hi ▸ hmin
    have hup : x ≤ a n := le_of_not_gt (Nat.find_min hex (by omega : n < Nat.find hex))
    have hd := sub_pos.mpr (ha (Nat.lt_succ_self n))
    let t := (x - a (n+1)) / (a n - a (n+1))
    have ht : t ∈ Ioc (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr hlo) hd, (div_le_one hd).2 (by linarith)⟩
    refine ⟨.seg n ⟨t, ht⟩, ?_⟩
    dsimp [coord, affine, t]
    rw [div_mul_cancel₀ _ hd.ne']
    ring

private theorem coord_transfer {a b : ℕ → ℝ} (ha : StrictAnti a) (hb : StrictAnti b)
    (ha0 : Tendsto a atTop (𝓝 0)) (hb0 : Tendsto b atTop (𝓝 0))
    (p q : KnotParam) (h : coord a p ≤ coord a q) : coord b p ≤ coord b q := by
  have nonnegA := ha.antitone.le_of_tendsto ha0
  have nonnegB := hb.antitone.le_of_tendsto hb0
  cases p <;> cases q
  case low.low => exact h
  case low.seg x n t =>
    exact x.property.trans ((nonnegB _).trans (affine_bounds hb n t).1.le)
  case low.high x d => exact x.property.trans (add_nonneg (nonnegB _) d.property.le)
  case seg.low n t x =>
    exact False.elim ((not_lt_of_ge x.property)
      (((nonnegA _).trans_lt (affine_bounds ha n t).1).trans_le h))
  case seg.seg n t m u =>
    rcases lt_trichotomy n m with hnm | rfl | hmn
    · have hsep := ha.antitone (Nat.succ_le_of_lt hnm)
      exact False.elim ((not_lt_of_ge h)
        (((affine_bounds ha m u).2.trans hsep).trans_lt (affine_bounds ha n t).1))
    · dsimp [coord, affine] at h ⊢
      have ht := (mul_le_mul_iff_left₀ (sub_pos.mpr (ha (Nat.lt_succ_self n)))).mp
        (le_of_add_le_add_left h)
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right ht
        (sub_nonneg.mpr (hb (Nat.lt_succ_self n)).le))
    · exact ((affine_bounds hb n t).2.trans (hb.antitone (Nat.succ_le_of_lt hmn))).trans
        (affine_bounds hb m u).1.le
  case seg.high n t d =>
    exact ((affine_bounds hb n t).2.trans (hb.antitone (Nat.zero_le _))).trans
      (le_add_of_nonneg_right d.property.le)
  case high.low d x =>
    exact False.elim ((not_lt_of_ge x.property)
      ((add_pos_of_nonneg_of_pos (nonnegA _) d.property).trans_le h))
  case high.seg d n t =>
    have htop := ((affine_bounds ha n t).2.trans (ha.antitone (Nat.zero_le _)))
    exact False.elim ((not_lt_of_ge (h.trans htop)) (lt_add_of_pos_right _ d.property))
  case high.high => exact add_le_add (le_refl _) (le_of_add_le_add_left h)

/-- Piecewise affine interpolation at decreasing knots accumulating at zero. -/
theorem exists_knot_orderIso (a b : ℕ → ℝ)
    (ha : StrictAnti a) (hb : StrictAnti b)
    (ha0 : Filter.Tendsto a Filter.atTop (nhds 0))
    (hb0 : Filter.Tendsto b Filter.atTop (nhds 0)) :
    ∃ e : ℝ ≃o ℝ,
      (∀ x ≤ 0, e x = x) ∧
      (∀ x ≥ a 0, e x = x - a 0 + b 0) ∧
      ∀ n (t : ℝ), t ∈ Set.Icc 0 1 →
        e (a (n+1) + t * (a n - a (n+1))) =
          b (n+1) + t * (b n - b (n+1)) := by
  choose pick rep using coord_surjective ha ha0
  let f (x : ℝ) := coord b (pick x)
  have map_coord (p : KnotParam) : f (coord a p) = coord b p := by
    apply le_antisymm
    · exact coord_transfer ha hb ha0 hb0 _ _ (rep _).le
    · exact coord_transfer ha hb ha0 hb0 _ _ (rep _).ge
  have hf : StrictMono f := by
    intro x y hxy
    apply lt_of_not_ge
    intro h
    exact hxy.not_ge (by simpa only [rep] using coord_transfer hb ha hb0 ha0 _ _ h)
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨p, rfl⟩ := coord_surjective hb hb0 y
    exact ⟨coord a p, map_coord p⟩
  refine ⟨hf.orderIsoOfSurjective f onto, ?_, ?_, ?_⟩
  · intro x hx
    exact map_coord (.low ⟨x, hx⟩)
  · intro x hx
    rcases hx.eq_or_lt with he | h
    · subst x
      simpa [coord, affine] using map_coord (.seg 0 ⟨1, by constructor <;> norm_num⟩)
    · simpa [coord, add_comm, add_left_comm, add_assoc] using
        map_coord (.high ⟨x - a 0, sub_pos.mpr h⟩)
  · intro n t ht
    rcases ht.1.eq_or_lt with he | h
    · subst t
      simpa [coord, affine] using map_coord (.seg (n+1) ⟨1, by constructor <;> norm_num⟩)
    · exact map_coord (.seg n ⟨t, h, ht.2⟩)

end Schottky
