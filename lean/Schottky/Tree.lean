/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Schottky.Definitions
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.MeanInequalities
@[expose] public section
noncomputable section
namespace Schottky

open scoped ENNReal
open MeasureTheory ProbabilityTheory

private abbrev Word (k : ℕ) := Fin (k + 1) → Bool

private def share (k : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (k + 1))⁻¹

/-- Split off the root, then enumerate every word and every phase once. -/
private lemma vertex_sum {L : ℕ → ℕ} (f : TreeVertex L → ℝ≥0∞) :
    ∑' v, f v = f none + ∑' k, ∑ w : Word k, ∑ i : Fin (L k), f (some ⟨k, w, i⟩) := by
  classical
  let e := (Equiv.optionEquivSumPUnit.{0} (Σ k : ℕ, Word k × Fin (L k))).symm
  rw [← e.tsum_eq f, ENNReal.summable.tsum_sum ENNReal.summable]
  simp only [e, Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr,
    tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  rw [add_comm, ENNReal.tsum_sigma']
  congr 1
  apply tsum_congr
  intro k
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype]

private def profile {L : ℕ → ℕ} (a : ℕ → ℝ≥0∞) : TreeVertex L → ℝ≥0∞
  | none => 1
  | some ⟨k, _⟩ => a k

private lemma profile_length (L : ℕ → ℕ) (a : ℕ → ℝ≥0∞) (b : ℕ → Bool) :
    treeRayLength L (profile a) b = 1 + ∑' k, (L k : ℝ≥0∞) * a k := by
  simp [treeRayLength, profile, nsmul_eq_mul]

private lemma profile_energy (L : ℕ → ℕ) (a : ℕ → ℝ≥0∞) :
    treeEnergy L (profile a) = 1 + ∑' k, (2 : ℝ≥0∞) ^ (k + 1) * ((L k : ℝ≥0∞) * a k ^ 2) := by
  rw [treeEnergy, vertex_sum]
  simp [Word, profile, nsmul_eq_mul]

private lemma share_energy (k : ℕ) (x : ℝ≥0∞) :
    (2 : ℝ≥0∞) ^ (k + 1) * (x * share k ^ 2) = x * share k := by
  have hz : (2 : ℝ≥0∞) ^ (k + 1) ≠ 0 := by positivity
  have ht : (2 : ℝ≥0∞) ^ (k + 1) ≠ ⊤ := by finiteness
  rw [sq, mul_left_comm, share, ENNReal.mul_inv_cancel_left hz ht]

private lemma scale_length {L : ℕ → ℕ} (c : ℝ≥0∞) (m : TreeVertex L → ℝ≥0∞) (b : ℕ → Bool) :
    treeRayLength L (fun v => c * m v) b = c * treeRayLength L m b := by
  simp only [treeRayLength, ← Finset.mul_sum, ENNReal.tsum_mul_left, mul_add]

private lemma scale_energy {L : ℕ → ℕ} (c : ℝ≥0∞) (m : TreeVertex L → ℝ≥0∞) :
    treeEnergy L (fun v => c * m v) = c ^ 2 * treeEnergy L m := by
  simp only [treeEnergy, mul_pow, ENNReal.tsum_mul_left]

/-- Normalize the visitation probabilities on finitely many complete levels.
The unnormalized energy equals the common ray length, including the root. -/
private lemma truncation_bound (L : ℕ → ℕ) (s : Finset ℕ) :
    treeModulus L ≤ (1 + ∑ k ∈ s, (L k : ℝ≥0∞) / 2 ^ (k + 1))⁻¹ := by
  classical
  let a (k : ℕ) : ℝ≥0∞ := if k ∈ s then share k else 0
  let D : ℝ≥0∞ := 1 + ∑ k ∈ s, (L k : ℝ≥0∞) / 2 ^ (k + 1)
  have hD : D ≠ 0 := by simp [D]
  have hfin : D ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr
    exact ⟨by simp, ENNReal.sum_ne_top.mpr fun k _ => ENNReal.div_ne_top (by simp) (by positivity)⟩
  have hs : (∑' k, (L k : ℝ≥0∞) * a k) = ∑ k ∈ s, (L k : ℝ≥0∞) / 2 ^ (k + 1) := by
    rw [tsum_eq_sum (s := s) (fun k hk => by simp [a, hk])]
    exact Finset.sum_congr rfl fun k hk => by simp [a, hk, share, div_eq_mul_inv]
  have he : treeEnergy L (profile a) = D := by
    rw [profile_energy]
    dsimp only [D]
    rw [← hs]
    congr 1
    apply tsum_congr
    intro k
    by_cases hk : k ∈ s
    · simpa [a, hk] using share_energy k (L k)
    · simp [a, hk]
  let m (v : TreeVertex L) := D⁻¹ * profile a v
  have hm : TreeAdmissible L m := by
    intro b
    change 1 ≤ treeRayLength L (fun v => D⁻¹ * profile a v) b
    rw [scale_length, profile_length, hs]
    exact (ENNReal.inv_mul_cancel hD hfin).ge
  calc
    treeModulus L ≤ treeEnergy L m := iInf₂_le m hm
    _ ≤ D⁻¹ := ?_
  change treeEnergy L (fun v => D⁻¹ * profile a v) ≤ D⁻¹
  rw [scale_energy, he, sq, mul_assoc, ENNReal.inv_mul_cancel hD hfin, mul_one]

private lemma modulus_upper (L : ℕ → ℕ) : treeModulus L ≤ (1 + treeSeries L)⁻¹ := by
  rw [treeSeries, ENNReal.tsum_eq_iSup_sum, ENNReal.add_iSup, ENNReal.inv_iSup]
  exact le_iInf (truncation_bound L)

/-- A fair independent bit at each depth. -/
private abbrev bits (_ : ℕ) : Measure Bool := uniformOn Set.univ
private abbrev branches := Measure.infinitePi bits

private def branchPrefix (k : ℕ) (b : ℕ → Bool) : Word k := fun j => b j.val

private lemma measurable_prefix (k : ℕ) : Measurable (branchPrefix k) :=
  Measurable.of_eval fun j => measurable_pi_apply j.val

private lemma prefix_mean (k : ℕ) (f : Word k → ℝ≥0∞) :
    ∫⁻ b, f (branchPrefix k b) ∂branches = ∑ w, f w * share k := by
  have hm := Measure.map_infinitePi_infinitePi_of_inj (P := bits)
    (f := fun j : Fin (k + 1) => j.val) Fin.val_injective
  rw [← lintegral_map (measurable_of_finite f) (measurable_prefix k)]
  change ∫⁻ w, f w ∂(branches.map (fun b j => b j.val)) = _
  rw [hm, Measure.infinitePi_eq_pi, lintegral_fintype]
  apply Finset.sum_congr rfl
  intro w _
  rw [Measure.pi_singleton]
  have bit_mass (n : ℕ) (t : Bool) : bits n {t} = (2 : ℝ≥0∞)⁻¹ := by
    rw [bits, uniformOn_univ, Measure.count_singleton]
    simp
  simp only [bit_mass, Finset.prod_const, Finset.card_univ, Fintype.card_fin, share, ENNReal.inv_pow]

/-- Every admissible metric has expected length at least one. The expectation
uses the actual weights on each word before averaging over these words. -/
private lemma admissible_mean_ge_one {L : ℕ → ℕ} (m : TreeVertex L → ℝ≥0∞) (hm : TreeAdmissible L m) :
    1 ≤ ∑' v, m v * profile share v := by
  classical
  let f (k : ℕ) (w : Word k) := ∑ i : Fin (L k), m (some ⟨k, w, i⟩)
  have hm' : (∫⁻ _, (1 : ℝ≥0∞) ∂branches) ≤ ∫⁻ b, treeRayLength L m b ∂branches :=
    lintegral_mono hm
  rw [vertex_sum]
  simp only [profile, mul_one]
  calc
    1 = ∫⁻ _, (1 : ℝ≥0∞) ∂branches := by simp
    _ ≤ ∫⁻ b, treeRayLength L m b ∂branches := hm'
    _ = m none + ∑' k, ∑ w : Word k, f k w * share k := by
      change (∫⁻ b, m none + ∑' k, f k (branchPrefix k b) ∂branches) = _
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum (f := fun k b => f k (branchPrefix k b))
          (fun k => ((measurable_of_finite (f k)).comp (measurable_prefix k)).aemeasurable)]
      simp_rw [prefix_mean]
    _ = _ := by simp [f, Finset.sum_mul]

/-- Cauchy–Schwarz for nonnegative extended weights, with counting measure. -/
private lemma squared_pairing_le {V : Type} (m p : V → ℝ≥0∞) :
    (∑' v, m v * p v) ^ 2 ≤ (∑' v, m v ^ 2) * ∑' v, p v ^ 2 := by
  let : MeasurableSpace V := ⊤
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count Real.HolderConjugate.two_two
    (f := m) (g := p) measurable_from_top.aemeasurable measurable_from_top.aemeasurable
  simp only [Pi.mul_apply, lintegral_count, ENNReal.rpow_two] at h
  have h' := pow_le_pow_left' h 2
  simpa only [mul_pow, ← ENNReal.rpow_mul_natCast, Nat.cast_ofNat,
    one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using h'

private lemma modulus_lower (L : ℕ → ℕ) : (1 + treeSeries L)⁻¹ ≤ treeModulus L := by
  classical
  by_cases ht : 1 + treeSeries L = ⊤
  · simp [ht]
  have hz : 1 + treeSeries L ≠ 0 := by simp
  apply le_iInf₂
  intro m hm
  have hp : treeEnergy L (profile share) = 1 + treeSeries L := by
    rw [profile_energy]
    simp only [share_energy]
    rfl
  have hcs := squared_pairing_le m (profile share)
  change _ ≤ treeEnergy L m * treeEnergy L (profile share) at hcs
  rw [hp] at hcs
  rw [← one_div, ENNReal.div_le_iff hz ht]
  exact (show (1 : ℝ≥0∞) ≤ (∑' v, m v * profile share v) ^ 2 by
    simpa using pow_le_pow_left' (admissible_mean_ge_one m hm) 2).trans hcs

-- Positivity specifies the tree in the paper. The sum identities also hold for empty phases.
set_option linter.unusedVariables false in
/-- Exact rooted vertex modulus of the subdivided binary tree. -/
theorem treeModulus_eq (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) :
    treeModulus L = (1 + treeSeries L)⁻¹ :=
  le_antisymm (modulus_upper L) (modulus_lower L)

/-- The combinatorial equivalence in Theorem 1.2, with paper level `k + 1`. -/
theorem treeVELParabolic_iff (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) :
    TreeVELParabolic L ↔ treeSeries L = ⊤ := by
  simp [TreeVELParabolic, treeModulus_eq L hL]

end Schottky
