/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Schottky.Definitions

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Area packing for round caps of the chordal two-sphere

Slice the radial sector perpendicular to its axis. At latitude parameter `t > 0`,
the cone bounds the slice disk below height `t` and the unit ball bounds it above.
Mathlib's sphere measure multiplies the resulting volume by three. For caps wider
than the cap at `t = 1/2`, that fixed subcap already has area at least π and the
whole sphere has diameter two.
-/

@[expose] public section
noncomputable section
namespace Schottky

open Set MeasureTheory Metric Real
open scoped ENNReal Pointwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def cap (n : CapSphere) (t : ℝ) : Set CapSphere :=
  {x | t < inner ℝ (x : E3) (n : E3)}

private theorem cap_open (n : CapSphere) (t : ℝ) : IsOpen (cap n t) :=
  isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)

private theorem diam_cap_sq (n : CapSphere) {t : ℝ} (ht : t < 1) :
    diam (cap n t) ^ 2 ≤ 8 * (1 - max t (1/2)) := by
  by_cases h : t ≤ 1/2
  · rw [max_eq_right h]
    have hd : diam (cap n t) ≤ 2 := by
      refine diam_le_of_forall_dist_le (by norm_num) fun x _ y _ => ?_
      change dist (x : E3) (y : E3) ≤ 2
      rw [dist_eq_norm]
      calc ‖(x : E3) - (y : E3)‖ ≤ ‖(x : E3)‖ + ‖(y : E3)‖ := norm_sub_le _ _
           _ = 2 := by simp; norm_num
    nlinarith [sq_le_sq₀ (diam_nonneg (s := cap n t)) (by norm_num : (0:ℝ) ≤ 2) |>.2 hd]
  · rw [max_eq_left (le_of_not_ge h)]
    have hrad (x : CapSphere) (hx : x ∈ cap n t) : dist x n ≤ √(2 * (1 - t)) := by
      change t < inner ℝ (x : E3) (n : E3) at hx
      change dist (x : E3) (n : E3) ≤ _
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real]
      apply Real.sqrt_le_sqrt
      simp only [norm_eq_of_mem_sphere]
      linarith
    have hd : diam (cap n t) ≤ 2 * √(2 * (1 - t)) := by
      refine diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
      linarith [dist_triangle_right x y n, hrad x hx, hrad y hy]
    have := (sq_le_sq₀ diam_nonneg (by positivity)).2 hd
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 2 * (1-t))]

/-- The squared radius of a horizontal slice through the sector at height z. -/
private def sliceSq (t z : ℝ) : ℝ :=
  min (((1 - t^2) / t^2) * z^2) (1 - z^2)

private theorem slice_nonneg {t z : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hz : z ∈ Ioc (0:ℝ) 1) : 0 ≤ sliceSq t z := by
  obtain ⟨hz, hz'⟩ := hz
  refine le_min (mul_nonneg (div_nonneg ?_ (sq_nonneg t)) (sq_nonneg z)) ?_
  · nlinarith [sq_le_sq₀ ht.le zero_le_one |>.2 ht']
  · nlinarith [sq_le_sq₀ hz.le zero_le_one |>.2 hz']

private theorem integral_sliceSq {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (∫ z in (0:ℝ)..1, sliceSq t z) = 2 * (1 - t) / 3 := by
  have hc : Continuous (sliceSq t) := by unfold sliceSq; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable t 1)]
  have hswitch (z : ℝ) :
      ((1-t^2)/t^2) * z^2 ≤ 1-z^2 ↔ z^2 ≤ t^2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos ht)]
    constructor <;> intro h <;> nlinarith
  have h₁ : (∫ z in (0:ℝ)..t, sliceSq t z) = ∫ z in (0:ℝ)..t, ((1-t^2)/t^2)*z^2 := by
    refine intervalIntegral.integral_congr_Ioo_of_le ht.le fun z hz => min_eq_left ?_
    exact (hswitch z).2 ((sq_le_sq₀ hz.1.le ht.le).2 hz.2.le)
  have h₂ : (∫ z in t..1, sliceSq t z) = ∫ z in t..1, 1-z^2 := by
    refine intervalIntegral.integral_congr_Ioo_of_le ht'.le fun z hz => min_eq_right ?_
    apply le_of_not_ge
    rw [hswitch]
    exact not_le.mpr ((sq_lt_sq₀ ht.le (ht.trans hz.1).le).2 hz.1)
  rw [h₁, h₂, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (by exact continuous_const.intervalIntegrable _ _) (by exact (continuous_id.pow 2).intervalIntegrable _ _),
    integral_pow, integral_pow, intervalIntegral.integral_const]
  simp only [zero_pow (by decide : 2+1 ≠ 0), sub_zero, one_pow, smul_eq_mul, mul_one]
  field_simp
  ring

private abbrev SplitSpace := WithLp 2 (ℝ × E2)

private def pole : SplitSpace := WithLp.toLp 2 (1, 0)

private theorem coordinates (n : CapSphere) :
    ∃ e : SplitSpace ≃ₗᵢ[ℝ] E3, e pole = (n : E3) := by
  have hr : Module.finrank ℝ SplitSpace = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E2)).finrank_eq, Module.finrank_prod]
    norm_num
  let e := ((stdOrthonormalBasis ℝ SplitSpace).reindex (finCongr hr)).repr
  have hp : ‖pole‖ = 1 := by simp [pole]
  let R := (ℝ ∙ (e pole - (n : E3)))ᗮ.reflection
  exact ⟨e.trans R, Submodule.reflection_sub (by simp [hp])⟩

private def sector (n : CapSphere) (t : ℝ) : Set E3 :=
  {x | ‖x‖ < 1 ∧ t * ‖x‖ < inner ℝ x (n : E3)}

private theorem sector_measurable (n : CapSphere) (t : ℝ) : MeasurableSet (sector n t) :=
  ((isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_const.mul continuous_norm) (continuous_id.inner continuous_const))).measurableSet

private theorem slice_subset (n : CapSphere) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (e : SplitSpace ≃ₗᵢ[ℝ] E3) (he : e pole = n) {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) :
    ball (0 : E2) (√(sliceSq t z)) ⊆
      {y : E2 | e (WithLp.toLp 2 (z,y)) ∈ sector n t} := by
  intro y hy
  let v : SplitSpace := WithLp.toLp 2 (z, y)
  have hs := (sq_lt_sq₀ (norm_nonneg y) (Real.sqrt_nonneg _)).2 (mem_ball_zero_iff.1 hy)
  rw [Real.sq_sqrt (slice_nonneg ht ht' hz)] at hs
  have hball := hs.trans_le (min_le_right _ _)
  have hcone := hs.trans_le (min_le_left _ _)
  change ‖y‖ ^ 2 < (1-t^2)/t^2 * z^2 at hcone
  rw [div_mul_eq_mul_div, lt_div_iff₀ (sq_pos_of_pos ht)] at hcone
  have hnorm : ‖v‖ ^ 2 = z^2 + ‖y‖^2 := by
    simp [v, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
  have hinner : inner ℝ (e v) (n : E3) = z := by
    rw [← he, e.inner_map_map]
    simp [v, pole, RCLike.inner_apply]
  change ‖e v‖ < 1 ∧ t * ‖e v‖ < inner ℝ (e v) (n : E3)
  rw [e.norm_map, hinner]
  constructor
  · nlinarith
  · apply (sq_lt_sq₀ (mul_nonneg ht.le (norm_nonneg _)) hz.1.le).1
    nlinarith [congrArg (fun a : ℝ => t^2 * a) hnorm]

private theorem sector_volume_lower (n : CapSphere) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ENNReal.ofReal (π * (2 * (1 - t) / 3)) ≤ volume (sector n t) := by
  obtain ⟨e, he⟩ := coordinates n
  let f : ℝ × E2 → E3 := e ∘ WithLp.toLp 2
  have hf : MeasurePreserving f volume volume :=
    e.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ E2)
  have hm := sector_measurable n t
  rw [← hf.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply (hf.measurable hm)]
  let g := fun z : ℝ => π * sliceSq t z
  have hc : Continuous g := by unfold g sliceSq; fun_prop
  have hi : (∫ z in Ioc (0:ℝ) 1, g z) = π * (2*(1-t)/3) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact (intervalIntegral.integral_const_mul π _).trans (congrArg (π * ·) (integral_sliceSq ht ht'))
  rw [← hi, ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  · refine le_trans (setLIntegral_mono' measurableSet_Ioc (fun z hz => ?_))
      (setLIntegral_le_lintegral _ _)
    calc
      ENNReal.ofReal (g z) = volume (ball (0:E2) (√(sliceSq t z))) := by
        rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt (slice_nonneg ht ht'.le hz), ← ENNReal.ofReal_mul (slice_nonneg ht ht'.le hz)]
        rw [mul_comm]
      _ ≤ _ := measure_mono (slice_subset n ht ht'.le e he hz)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with z hz
    exact mul_nonneg pi_pos.le (slice_nonneg ht ht'.le hz)

private theorem sector_subset_radial (n : CapSphere) {t u : ℝ} (htu : t ≤ u) :
    sector n u ⊆ Ioo (0:ℝ) 1 • (Subtype.val '' cap n t) := by
  intro x hx
  obtain ⟨hr, hi⟩ := hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hi
  have hr0 := norm_pos_iff.mpr hx0
  let p : CapSphere := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), inv_mul_cancel₀ hr0.ne'])⟩
  refine ⟨‖x‖, ⟨hr0, hr⟩, (p : E3), ⟨p, ?_, rfl⟩, ?_⟩
  · change t < inner ℝ (‖x‖⁻¹ • x) (n : E3)
    rw [real_inner_smul_left, ← div_eq_inv_mul, lt_div_iff₀ hr0]
    exact (mul_le_mul_of_nonneg_right htu hr0.le).trans_lt hi
  · change ‖x‖ • ‖x‖⁻¹ • x = x
    rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]

/-- The cap estimate in surface-area form. Mathlib's sphere measure is the radial
projection of ball volume multiplied by the ambient dimension. -/
theorem pi_mul_sq_diam_cap_le_four_mul_area (B : Set CapSphere) (hcap : IsSphericalCap B) :
    π * diam B ^ 2 ≤ 4 * (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real B := by
  obtain ⟨n, t, ht, rfl⟩ := hcap
  change π * diam (cap n t) ^ 2 ≤ 4 * (volume : Measure E3).toSphere.real (cap n t)
  let u := max t (1/2)
  have hu : 0 < u := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_right _ _)
  have hu' : u < 1 := max_lt ht.2 (by norm_num)
  have hvol := (sector_volume_lower n hu hu').trans (measure_mono (sector_subset_radial n (le_max_left t (1/2))))
  have harea : ENNReal.ofReal (3 * (π * (2 * (1-u) / 3))) ≤
      (volume : Measure E3).toSphere (cap n t) := by
    rw [Measure.toSphere_apply' _ (cap_open n t).measurableSet,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
    simpa using mul_le_mul_of_nonneg_left hvol (by norm_num : (0 : ENNReal) ≤ 3)
  have hm := ENNReal.toReal_mono (measure_ne_top _ _) harea
  rw [ENNReal.toReal_ofReal (by positivity)] at hm
  change _ ≤ (volume : Measure E3).toSphere.real (cap n t) at hm
  have hd : diam (cap n t) ^ 2 ≤ 8 * (1-u) := diam_cap_sq n ht.2
  linarith only [mul_le_mul_of_nonneg_left hd pi_pos.le, hm]

/-- Finite disjoint packings of round caps on the chordal unit two-sphere. -/
theorem sum_sq_diam_caps_le {ι : Type*} (B : ι → Set CapSphere)
    (hcap : ∀ i, IsSphericalCap (B i))
    (hdis : Pairwise fun i j => Disjoint (B i) (B j))
    (s : Finset ι) :
    ∑ i ∈ s, Metric.diam (B i) ^ 2 ≤ 16 := by
  let μ := (volume : Measure E3).toSphere
  have hm (i : ι) : MeasurableSet (B i) := by
    obtain ⟨n, t, _, hi⟩ := hcap i
    rw [hi]
    exact (cap_open n t).measurableSet
  have hsum : π * (∑ i ∈ s, diam (B i) ^ 2) ≤ 4 * (∑ i ∈ s, μ.real (B i)) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => pi_mul_sq_diam_cap_le_four_mul_area _ (hcap i)
  rw [← measureReal_biUnion_finset (fun _ _ _ _ hij => hdis hij) (fun i _ => hm i)] at hsum
  have htotal : μ.real univ = 4 * π := by
    rw [Measure.toSphere_real_apply_univ, Measure.real_def, EuclideanSpace.volume_ball_fin_three]
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
    ring
  have hbound := measureReal_mono (μ := μ) (subset_univ (⋃ i ∈ s, B i))
  rw [htotal] at hbound
  apply (mul_le_mul_iff_right₀ pi_pos).1
  linarith

/-- The squared diameters are summable even for an arbitrary index type. -/
theorem summable_sq_diam_caps {ι : Type*} (B : ι → Set CapSphere)
    (hcap : ∀ i, IsSphericalCap (B i))
    (hdis : Pairwise fun i j => Disjoint (B i) (B j)) :
    Summable fun i => Metric.diam (B i) ^ 2 :=
  summable_of_sum_le (fun _ => sq_nonneg _) (sum_sq_diam_caps_le B hcap hdis)

/-- The surface-area packing inequality used in Theorem 1.5(a). -/
theorem tsum_sq_diam_caps_le {ι : Type*} (B : ι → Set CapSphere)
    (hcap : ∀ i, IsSphericalCap (B i))
    (hdis : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∑' i, Metric.diam (B i) ^ 2 ≤ 16 :=
  (summable_sq_diam_caps B hcap hdis).tsum_le_of_sum_le (sum_sq_diam_caps_le B hcap hdis)

end Schottky
