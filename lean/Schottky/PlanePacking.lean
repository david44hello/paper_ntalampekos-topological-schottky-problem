/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Schottky.Definitions
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace Schottky
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal

theorem plane_packing_energy {ι : Type*} (c : ι → ℂ) (r : ι → ℝ) (R : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hR : 0 ≤ R)
    (hd : Pairwise (fun i j => Disjoint (ball (c i) (r i)) (ball (c j) (r j))))
    (hb : ∀ i, ball (c i) (r i) ⊆ ball 0 R) :
    Summable (fun i => r i ^ 2) := by
  classical
  have vol (p : ℂ) {s : ℝ} (hs : 0 ≤ s) : volume.real (ball p s) = s^2 * Real.pi := by
    simp [measureReal_def, Complex.volume_ball, ENNReal.toReal_ofReal hs]
  apply summable_of_sum_le (c := R^2) (fun i => sq_nonneg _)
  intro u
  have inc : (⋃ i ∈ u, ball (c i) (r i)) ⊆ ball 0 R := by
    simpa only [iUnion_subset_iff] using fun i (_ : i ∈ u) => hb i
  have h := measureReal_mono (μ := volume) inc (by finiteness)
  rw [measureReal_biUnion_finset (fun _ _ _ _ hij => hd hij) (fun _ _ => measurableSet_ball),
    vol _ hR] at h
  simp_rw [vol _ (hr _)] at h
  rw [← Finset.sum_mul] at h
  exact le_of_mul_le_mul_right h Real.pi_pos

private theorem halfplane_unbounded (b : ℂ) (d R : ℝ) (hb : b ≠ 0) :
    ∃ z : ℂ, d < (star b*z).re ∧ R ≤ ‖z‖ := by
  have hn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  let s : ℝ := max (d / ‖b‖^2) (R / ‖b‖) + 1
  have h₁ : d / ‖b‖^2 < s := (le_max_left ..).trans_lt (lt_add_one _)
  have h₂ : R / ‖b‖ < s := (le_max_right ..).trans_lt (lt_add_one _)
  refine ⟨(s : ℂ)*b, ?_,?_⟩
  · rw [show star b * ((s:ℂ)*b) = (s:ℂ)*(starRingEnd ℂ b*b) by change _ = (s:ℂ)*(star b*b); ring,
      Complex.conj_mul']
    simpa [← Complex.ofReal_pow] using (div_lt_iff₀ (sq_pos_of_pos hn)).mp h₁
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact ((div_lt_iff₀ hn).mp h₂).le.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hn.le)

theorem round_subset_ball {D : Set Sphere} {R : ℝ} (h : Round D)
    (hs : D ⊆ lifted (ball 0 R)) : ∃ c : ℂ, ∃ r > (0 : ℝ), D = lifted (ball c r) := by
  rcases h with h | ⟨c,r,hr,rfl⟩ | ⟨b,d,hb,rfl⟩
  · exact h
  · have hn : OnePoint.infty ∉ lifted (closedBall c r) := OnePoint.infty_notMem_image_coe
    exact (OnePoint.infty_notMem_image_coe (hs hn)).elim
  · obtain ⟨z,hz,hR⟩ := halfplane_unbounded b d R hb
    obtain ⟨y,hy,eq⟩ := hs ⟨z,hz,rfl⟩
    obtain rfl := OnePoint.coe_injective eq
    exact ((not_lt_of_ge hR) (by simpa using hy)).elim

theorem rows_energy_threshold {N : ℕ → ℕ} (hN : ∀ k, 0 < N k)
    (r : (k : ℕ) → Fin (N k) → ℝ)
    (he : Summable (fun i : Σ k, Fin (N k) => r i.1 i.2 ^ 2))
    {d : ℝ} (hd : 0 < d) (hcross : ∀ᶠ k in atTop, d ≤ ∑ j, 2*r k j) :
    Summable (fun k => 1/(N k : ℝ)) := by
  have hs := ((summable_sigma_of_nonneg (f := fun i : Σ k, Fin (N k) => r i.1 i.2 ^ 2)
    (fun i => sq_nonneg _)).mp he).2
  simp only [tsum_fintype] at hs
  apply (hs.mul_left (4/d^2)).of_norm_bounded_eventually_nat
  filter_upwards [hcross] with k h
  have hn : (0:ℝ) < N k := by exact_mod_cast hN k
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (fun _ : Fin (N k) => 1) (r k)
  simp at cs
  rw [← Finset.mul_sum] at h
  rw [Real.norm_of_nonneg (by positivity)]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hn (sq_pos_of_pos hd)]
  nlinarith [sq_le_sq₀ hd.le (hd.le.trans h) |>.2 h]
end Schottky
