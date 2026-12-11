/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Schottky.Definitions
public import Schottky.Interpolation
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
namespace Schottky
open Filter Set Topology

/- Even knots are upper strip edges, odd knots are lower strip edges. -/
private def edges (y h : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then y (n/2) + h (n/2) else y (n/2) - h (n/2)

private theorem edges_even (y h : ℕ → ℝ) (k : ℕ) :
    edges y h (2*k) = y k + h k := by simp [edges]

private theorem edges_odd (y h : ℕ → ℝ) (k : ℕ) :
    edges y h (2*k+1) = y k - h k := by
  simp [edges, show (2*k+1)/2 = k by omega]

private theorem edges_anti {y h : ℕ → ℝ} (hp : ∀ k, 0 < h k)
    (hgap : ∀ k, y (k+1) + h (k+1) < y k - h k) : StrictAnti (edges y h) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [edges_odd, edges_even]
    linarith [hp k]
  · rw [show 2*k+1+1 = 2*(k+1) by omega, edges_even, edges_odd]
    exact hgap k

private theorem edges_limit {y h : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (edges y h) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.2 (fun m => eventually_atTop.2 ⟨2*m, ?_⟩)
    intro n hn
    omega
  exact ((by simpa using hy.add hh : Tendsto (fun k => y k + h k) atTop (𝓝 0)).comp hd).if'
    ((by simpa using hy.sub hh : Tendsto (fun k => y k - h k) atTop (𝓝 0)).comp hd)

private theorem source_step (k : ℕ) :
    levelY k - levelY (k+1) = 4 * halfHeight k := by
  dsimp [levelY, halfHeight]
  push_cast
  ring_nf
  field_simp
  ring

private theorem source_gap (k : ℕ) :
    levelY (k+1) + halfHeight (k+1) < levelY k - halfHeight k := by
  have hh : halfHeight (k+1) ≤ halfHeight k := by
    dsimp [halfHeight]
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hp : 0 < halfHeight k := by dsimp [halfHeight]; positivity
  linarith [source_step k]

private theorem source_limits :
    Tendsto levelY atTop (𝓝 0) ∧ Tendsto halfHeight atTop (𝓝 0) := by
  have hy : Tendsto levelY atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0)
    simpa using (tendsto_add_atTop_iff_nat 2).2
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hnext := (tendsto_add_atTop_iff_nat 1).2 hy
  have hh := (hy.sub hnext).div_const 4
  refine ⟨hy, ?_⟩
  convert hh using 1
  · funext k
    linarith [source_step k]
  · norm_num

/- The target centers are the paper's threefold tails of adjacent half-widths. -/
private def targetY (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  3 * ∑' i : ℕ, (a (i+k) + a (i+k+1))

private theorem target_data {a : ℕ → ℝ} (hp : ∀ k, 0 < a k) (hs : Summable a) :
    (∀ k, targetY a (k+1) + a (k+1) < targetY a k - a k) ∧
    Tendsto (targetY a) atTop (𝓝 0) := by
  let s (k : ℕ) := a k + a (k+1)
  have hsum : Summable s := hs.add ((summable_nat_add_iff 1).2 hs)
  constructor
  · intro k
    have htail := ((summable_nat_add_iff k).2 hsum).tsum_eq_zero_add
    change (∑' i, s (i+k)) = s (0+k) + ∑' i, s (i+1+k) at htail
    simp only [zero_add, show ∀ i : ℕ, i+1+k = i+(k+1) by omega] at htail
    change 3 * (∑' i, s (i+(k+1))) + a (k+1) < 3 * (∑' i, s (i+k)) - a k
    rw [htail]
    dsimp [s]
    linarith [hp k, hp (k+1)]
  · change Tendsto (fun k => 3 * ∑' i, s (i+k)) atTop (𝓝 0)
    simpa only [mul_zero] using (tendsto_sum_nat_add s).const_mul (3 : ℝ)

private theorem vertical_coordinate (N : ℕ → ℕ) (hN : ∀ k, 0 < N k)
    (hs : Summable (fun k => (1 : ℝ) / (N k : ℝ))) :
    ∃ e : ℝ ≃o ℝ, ∀ k (v : ℝ), v ∈ Icc (-1) 1 →
      e (levelY k + v * halfHeight k) = targetY (halfWidth N) k + v * halfWidth N k := by
  let a := halfWidth N
  have ha : ∀ k, 0 < a k := by
    intro k
    have : 0 < (N k : ℝ) := by exact_mod_cast hN k
    dsimp [a, halfWidth]
    positivity
  have hsum : Summable a := by
    convert hs.mul_left (1/2 : ℝ) using 1
    funext k
    dsimp [a, halfWidth]
    ring
  obtain ⟨hgap, hlim⟩ := target_data ha hsum
  have hh : ∀ k, 0 < halfHeight k := by intro k; dsimp [halfHeight]; positivity
  obtain ⟨e, _, _, he⟩ := exists_knot_orderIso _ _
    (edges_anti hh source_gap) (edges_anti ha hgap)
    (edges_limit source_limits.1 source_limits.2) (edges_limit hlim hsum.tendsto_atTop_zero)
  refine ⟨e, ?_⟩
  intro k v hv
  have ht : (v+1)/2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have h := he (2*k) _ ht
  rw [edges_odd, edges_even, edges_odd, edges_even] at h
  have midpoint (c r : ℝ) : c - r + (v+1)/2 * (c+r-(c-r)) = c + v*r := by ring
  simpa only [midpoint] using h

private def verticalPlane (e : ℝ ≃o ℝ) : ℂ ≃ₜ ℂ :=
  let p := Complex.equivRealProdCLM.toHomeomorph
  (p.trans ((Homeomorph.refl ℝ).prodCongr e.toHomeomorph)).trans p.symm

private theorem ball_iff (w : ℂ) (c y a : ℝ) (ha : 0 < a) :
    w ∈ Metric.ball (⟨c, y⟩ : ℂ) a ↔ ((w.re-c)/a)^2 + ((w.im-y)/a)^2 < 1 := by
  rw [Metric.mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' ha, div_pow, div_pow,
    ← add_div, div_lt_one (sq_pos_of_pos ha)]

private theorem unit_strip {u v : ℝ} (h : u^2 + v^2 < 1) : v ∈ Icc (-1) 1 := by
  have hv := abs_lt.mp ((sq_lt_one_iff_abs_lt_one v).mp (by linarith [sq_nonneg u]))
  exact ⟨hv.1.le, hv.2.le⟩

private theorem row_image (N : ℕ → ℕ) (k j : ℕ) {e : ℝ ≃o ℝ}
    (ha : 0 < halfWidth N k) (y : ℝ)
    (he : ∀ v : ℝ, v ∈ Icc (-1) 1 →
      e (levelY k + v * halfHeight k) = y + v * halfWidth N k) :
    verticalPlane e '' ellipse N k j =
      Metric.ball (⟨centerX N k j, y⟩ : ℂ) (halfWidth N k) := by
  have hh : 0 < halfHeight k := by dsimp [halfHeight]; positivity
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    change ((z.re-centerX N k j)/halfWidth N k)^2 + ((z.im-levelY k)/halfHeight k)^2 < 1 at hz
    let v := (z.im-levelY k)/halfHeight k
    have hv := he v (unit_strip hz)
    have hsrc : levelY k + v * halfHeight k = z.im := by
      dsimp [v]
      rw [div_mul_cancel₀ _ hh.ne']
      ring
    have hdst : (e z.im - y)/halfWidth N k = v := by
      rw [← hsrc, hv, add_sub_cancel_left, mul_div_cancel_right₀ _ ha.ne']
    apply (ball_iff _ _ _ _ ha).2
    change ((z.re-centerX N k j)/halfWidth N k)^2 + ((e z.im-y)/halfWidth N k)^2 < 1
    rwa [hdst]
  · intro hw
    have h := (ball_iff _ _ _ _ ha).1 hw
    let v := (w.im-y)/halfWidth N k
    have hv := he v (unit_strip h)
    let z : ℂ := ⟨w.re, levelY k + v * halfHeight k⟩
    refine ⟨z, ?_, Complex.ext rfl ?_⟩
    · change ((w.re-centerX N k j)/halfWidth N k)^2 +
        ((levelY k + v * halfHeight k - levelY k)/halfHeight k)^2 < 1
      rwa [add_sub_cancel_left, mul_div_cancel_right₀ _ hh.ne']
    · change e (levelY k + v * halfHeight k) = w.im
      rw [hv]
      dsimp [v]
      rw [div_mul_cancel₀ _ ha.ne']
      ring

/-- Summable reciprocal chain lengths give a single sphere homeomorphism that rounds every row. -/
theorem chains_sufficiency (N : ℕ → ℕ) (hN : ∀ k, 0 < N k)
    (hs : Summable (fun k => (1 : ℝ) / (N k : ℝ))) :
    RowRoundable N := by
  obtain ⟨e, he⟩ := vertical_coordinate N hN hs
  let f := verticalPlane e
  refine ⟨f.onePointCongr, ?_⟩
  intro k j
  have ha : 0 < halfWidth N k := by
    have : 0 < (N k : ℝ) := by exact_mod_cast hN k
    dsimp [halfWidth]
    positivity
  refine Or.inl ⟨⟨centerX N k j, targetY (halfWidth N) k⟩, halfWidth N k, ha, ?_⟩
  calc
    f.onePointCongr '' lifted (ellipse N k j) = lifted (f '' ellipse N k j) := by
      simp only [lifted, Set.image_image]
      rfl
    _ = lifted _ := congrArg lifted (row_image N k j ha _ (he k))

end Schottky
