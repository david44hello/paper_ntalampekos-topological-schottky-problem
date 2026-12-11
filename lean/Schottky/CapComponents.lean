/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Schottky.ChainModulus
public import Schottky.Components
import Mathlib.Topology.Connected.PathConnected

@[expose] public section
noncomputable section
namespace Schottky

open Set Metric
open scoped unitInterval ENNReal

private abbrev Ambient := EuclideanSpace ℝ (Fin 3)

/-- Normalizing the chord from a cap point to its axis gives a path in the cap.
The chord has positive inner product with the sum of its endpoints, even for
caps wider than a hemisphere. -/
private theorem joinedIn_cap_axis (n x : CapSphere) {t : ℝ} (ht : -1 < t)
    (hx : t < inner ℝ (x : Ambient) (n : Ambient)) :
    JoinedIn {y : CapSphere | t < inner ℝ (y : Ambient) (n : Ambient)} x n := by
  let q := inner ℝ (x : Ambient) (n : Ambient)
  have hq : -1 < q := ht.trans hx
  have hqabs : |q| ≤ 1 := by simpa [q] using abs_real_inner_le_norm (x : Ambient) (n : Ambient)
  let v (s : I) : Ambient := (1 - (s : ℝ)) • (x : Ambient) + (s : ℝ) • (n : Ambient)
  have hv : Continuous v := by unfold v; fun_prop
  have hv₀ (s : I) : v s ≠ 0 := by
    intro hz
    have hi := congrArg (fun w : Ambient => inner ℝ w ((x : Ambient) + (n : Ambient))) hz
    have heq : inner ℝ (n : Ambient) (x : Ambient) = q := real_inner_comm _ _
    simp only [v, inner_add_left, real_inner_smul_left, inner_add_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, heq, inner_zero_left] at hi
    dsimp only [q] at hi hq
    linarith only [hi, hq]
  let p (s : I) : CapSphere := ⟨‖v s‖⁻¹ • v s, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hv₀ s))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv₀ s))])⟩
  let path : Path x n :=
    { toFun := p
      continuous_toFun := (hv.norm.inv₀ (fun s => norm_ne_zero_iff.mpr (hv₀ s)) |>.smul hv).subtype_mk _
      source' := Subtype.ext (by simp [p, v])
      target' := Subtype.ext (by simp [p, v]) }
  refine ⟨path, fun s => ?_⟩
  change t < inner ℝ (‖v s‖⁻¹ • v s) (n : Ambient)
  rw [real_inner_smul_left, ← div_eq_inv_mul, lt_div_iff₀ (norm_pos_iff.mpr (hv₀ s))]
  have hs := s.property
  have hnorm : |‖v s‖ - (1 - (s : ℝ))| ≤ (s : ℝ) := by
    simpa [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1,
      abs_of_nonneg (sub_nonneg.mpr hs.2)] using
      abs_norm_sub_norm_le (v s) ((1 - (s : ℝ)) • (x : Ambient))
  have hprod : q * (‖v s‖ - (1 - (s : ℝ))) ≤ (s : ℝ) := calc
    _ ≤ |q| * |‖v s‖ - (1 - (s : ℝ))| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ 1 * (s : ℝ) := mul_le_mul hqabs hnorm (abs_nonneg _) zero_le_one
    _ = _ := one_mul _
  have hi : inner ℝ (v s) (n : Ambient) = (1 - (s : ℝ)) * q + (s : ℝ) := by
    simp [v, q, inner_add_left, real_inner_smul_left]
  rw [hi]
  exact (mul_lt_mul_of_pos_right hx (norm_pos_iff.mpr (hv₀ s))).trans_le (by
    change q * ‖v s‖ ≤ (1 - (s : ℝ)) * q + (s : ℝ)
    linarith)

/-- Every open spherical cap is open and connected. The cap axis witnesses nonemptiness. -/
theorem sphericalCap_open_connected {B : Set CapSphere} (hB : IsSphericalCap B) :
    IsOpen B ∧ IsConnected B := by
  obtain ⟨n, t, ht, rfl⟩ := hB
  refine ⟨isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const),
    IsPathConnected.isConnected ?_⟩
  refine ⟨n, ?_, fun x hx => (joinedIn_cap_axis n x ht.1 hx).symm⟩
  change t < inner ℝ (n : Ambient) (n : Ambient)
  simpa [real_inner_self_eq_norm_sq] using ht.2

universe v

/-- A homeomorphism matching the complementary sets carries each source component to a cap. -/
theorem component_images_are_caps {ι X : Type*} [TopologicalSpace X]
    {U : ι → Set X} (hU : OpenConnectedFamily U) (f : X ≃ₜ CapSphere)
    (hcompl : ∃ (J : Type v) (B : J → Set CapSphere),
      (∀ j, IsSphericalCap (B j)) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      f '' (⋃ i, U i)ᶜ = (⋃ j, B j)ᶜ) :
    ∀ i, IsSphericalCap (f '' U i) := by
  obtain ⟨J, B, hcap, hdis, hf⟩ := hcompl
  have hB : OpenConnectedFamily B :=
    ⟨fun j => (sphericalCap_open_connected (hcap j)).1,
     fun j => (sphericalCap_open_connected (hcap j)).2, hdis⟩
  obtain ⟨e, he⟩ := component_bijection hU hB f hf
  intro i
  rw [he i]
  exact hcap (e i)

/-- Theorem 1.5(a) from the complement-level hypothesis for the given homeomorphism.
It applies to all disjoint compact pairs, including empty endpoint sets. -/
theorem compact_chain_obstruction_of_compl {ι X : Type*} [TopologicalSpace X]
    (U : ι → Set X) (hU : OpenConnectedFamily U) (f : X ≃ₜ CapSphere)
    (hcompl : ∃ (J : Type v) (B : J → Set CapSphere),
      (∀ j, IsSphericalCap (B j)) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      f '' (⋃ i, U i)ᶜ = (⋃ j, B j)ᶜ)
    (E F : Set X) (hE : IsCompact E) (hF : IsCompact F) (hEF : Disjoint E F) :
    let d := chainSetEDist (f '' E) (f '' F)
    chainVertexModulus (contactChains U E F) ≤ 16 / d ^ 2 ∧ 16 / d ^ 2 < ⊤ :=
  compact_chain_obstruction U f (component_images_are_caps hU f hcompl)
    (fun _ _ hij => (disjoint_image_iff f.injective).mpr (hU.disjoint hij)) E F hE hF hEF

end Schottky
