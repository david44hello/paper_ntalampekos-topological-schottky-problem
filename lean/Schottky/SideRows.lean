/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Schottky.LocalChart
public import Schottky.RowGeometry
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace Schottky
open Set Metric

/-- Use an eighth of each row on the side of the square mapped away from infinity. -/
def startColumn (b : Bool) (n : ℕ) := if b then n - n/8 else 0

theorem start_add_le (b : Bool) (n : ℕ) : startColumn b n + n/8 ≤ n := by
  cases b <;> simp [startColumn] <;> omega

theorem column_in_box {N : ℕ → ℕ} {k j : ℕ} (hk : 16 ≤ k) (hn : 16 ≤ N k)
    (b : Bool) (hj : j < N k/8) :
    closure (ellipse N k (startColumn b (N k)+j)) ⊆ sideBox b := by
  intro z hz
  have hp : 0 < N k := by omega
  have hn' : (0 : ℝ) < N k := by exact_mod_cast hp
  obtain ⟨⟨hlo,hhi⟩,⟨hyl,hyu⟩⟩ := closure_box hp hz
  change ((startColumn b (N k) + j : ℕ) : ℝ)/(N k : ℝ) ≤ z.re at hlo
  change z.re ≤ ((startColumn b (N k) + j + 1 : ℕ) : ℝ)/(N k : ℝ) at hhi
  have hx : |(z-sideCenter b).re| ≤ 1/8 := by
    have h₁ := (div_le_iff₀ hn').mp hlo
    have h₂ := (le_div_iff₀ hn').mp hhi
    have hdiv : 8 * (N k / 8) ≤ N k := by omega
    have hh : (8:ℝ)*(N k / 8 : ℕ) ≤ (N k : ℝ) := by exact_mod_cast hdiv
    have hj' : (j:ℝ)+1 ≤ (N k/8 : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hj
    have hj0 : (0:ℝ) ≤ j := by positivity
    cases b
    · simp [startColumn] at h₁ h₂
      change |z.re - 0| ≤ _
      rw [sub_zero,abs_le]
      constructor <;> apply (mul_le_mul_iff_of_pos_right hn').mp <;> nlinarith
    · simp only [startColumn,ite_true] at h₁ h₂
      have hd : N k / 8 ≤ N k := Nat.div_le_self _ _
      push_cast [Nat.cast_sub hd] at h₁ h₂
      change |z.re - 1| ≤ _
      rw [abs_le]
      constructor <;> apply (mul_le_mul_iff_of_pos_right hn').mp <;> nlinarith
  have hy : |z.im| ≤ 1/8 := by
    have hk' : (16:ℝ) ≤ k := by exact_mod_cast hk
    have h₁ : 0 < levelY k := by unfold levelY; positivity
    have h₂ : halfHeight k ≤ levelY k := by
      unfold halfHeight levelY
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [sq_nonneg (k:ℝ)]
    have h₃ : levelY k ≤ 1/16 := by
      unfold levelY
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  change dist z (sideCenter b) ≤ 1/3
  rw [dist_eq_norm]
  have := Complex.norm_le_abs_re_add_abs_im (z - sideCenter b)
  have im0 : (sideCenter b).im = 0 := by cases b <;> simp [sideCenter]
  simp only [Complex.sub_im, im0, sub_zero] at this
  linarith

theorem segment_separation (N : ℕ → ℕ) (k : ℕ) (b : Bool) (hn : 16 ≤ N k) :
    (1/16 : ℝ) ≤ dist (rowPoint N k (startColumn b (N k)))
      (rowPoint N k (startColumn b (N k) + N k/8)) := by
  have h : N k ≤ 16 * (N k / 8) := by omega
  have hh : (N k : ℝ) ≤ 16 * (N k/8 : ℕ) := by exact_mod_cast h
  have hn' : 0 < (N k : ℝ) := by exact_mod_cast (show 0 < N k by omega)
  rw [dist_comm,dist_eq_norm]
  apply le_trans _ (Complex.re_le_norm _)
  simp only [Complex.sub_re,rowPoint,Nat.cast_add,add_div,add_sub_cancel_left]
  apply (le_div_iff₀ hn').mpr
  linarith
end Schottky
