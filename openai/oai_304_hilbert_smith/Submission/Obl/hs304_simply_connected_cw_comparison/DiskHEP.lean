import Mathlib
import Submission.Obl.hs304_simply_connected_cw_comparison.Interface

/-!
# The homotopy extension property of `([-1,1]^n, ∂[-1,1]^n)`

The radial formula: at time `t`, the inner cube of radius `1 - t/2` carries the rescaled
initial map, and the collar `1 - t/2 ≤ ‖x‖ ≤ 1` carries the boundary homotopy.
-/

namespace Submission.Obl.hs304_simply_connected_cw_comparison

open scoped unitInterval

/-- The radial projection to the boundary (any value at `0`). -/
noncomputable def sph {n : ℕ} (e : Bdry n) (x : Fin n → ℝ) : Bdry n :=
  if hx : x = 0 then e else ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

theorem sph_coe {n : ℕ} (e : Bdry n) {x : Fin n → ℝ} (hx : x ≠ 0) :
    (sph e x : Fin n → ℝ) = ‖x‖⁻¹ • x := by
  simp [sph, hx]

theorem continuousOn_sph {n : ℕ} (e : Bdry n) :
    ContinuousOn (sph e) {x | x ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : Set.domRestrict {x | x ≠ 0} (sph e) = fun y => ⟨‖y.1‖⁻¹ • y.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)]⟩ := by
    funext y
    apply Subtype.ext
    simp [Set.domRestrict, sph_coe e y.2]
  rw [this]
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.norm.inv₀ (fun y => norm_ne_zero_iff.mpr y.2)).smul
    continuous_subtype_val

theorem sph_of_mem {n : ℕ} (e : Bdry n) (x : Bdry n) : sph e x.1 = x := by
  have hx : x.1 ≠ 0 := by
    intro h; have := x.2; rw [h, mem_sphere_zero_iff_norm, norm_zero] at this
    exact zero_ne_one this
  apply Subtype.ext
  rw [sph_coe e hx, mem_sphere_zero_iff_norm.mp x.2, inv_one, one_smul]

/-- The coordinatewise clamp of `ℝ^n` onto `[-1,1]^n`. -/
noncomputable def clampDisk (n : ℕ) (x : Fin n → ℝ) : Disk n :=
  ⟨fun i => max (-1) (min 1 (x i)), by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_eq_abs, abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_left _ _)⟩

theorem continuous_clampDisk (n : ℕ) : Continuous (clampDisk n) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))

theorem clampDisk_of_mem {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Disk n) : clampDisk n x = ⟨x, hx⟩ := by
  apply Subtype.ext
  funext i
  have h := (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp hx)
  rw [Real.norm_eq_abs, abs_le] at h
  simp only [clampDisk]
  rw [min_eq_right h.2, max_eq_right h.1]

/-- The homotopy extension property of `(Disk n, Bdry n)`. -/
theorem disk_hep {W : Type} [TopologicalSpace W] (n : ℕ) (τ : C(Disk n, W))
    (h : C(Bdry n × I, W)) (h0 : ∀ x, h (x, 0) = τ (toDisk x)) :
    ∃ F : C(Disk n × I, W), (∀ x, F (x, 0) = τ x) ∧ ∀ x t, F (toDisk x, t) = h (x, t) := by
  rcases isEmpty_or_nonempty (Bdry n) with hB | hne
  · refine ⟨τ.comp ContinuousMap.fst, fun x => rfl, fun x => (hB.false x).elim⟩
  obtain ⟨e⟩ := hne
  let r : Disk n × I → ℝ := fun p => ‖(p.1 : Fin n → ℝ)‖
  let q : Disk n × I → ℝ := fun p => 1 - (p.2 : ℝ) / 2
  have hq : ∀ p, 1 / 2 ≤ q p := fun p => by
    simp only [q]; linarith [p.2.2.2]
  let f₁ : Disk n × I → W := fun p => τ (clampDisk n ((q p)⁻¹ • (p.1 : Fin n → ℝ)))
  let f₂ : Disk n × I → W := fun p =>
    h (sph e (p.1 : Fin n → ℝ), Set.projIcc 0 1 zero_le_one (2 * (r p - 1) + p.2))
  have hr : Continuous r := continuous_subtype_val.comp continuous_fst |>.norm
  have hqc : Continuous q := continuous_const.sub
    ((continuous_subtype_val.comp continuous_snd).div_const _)
  have hf₁ : Continuous f₁ := by
    apply τ.continuous.comp
    apply (continuous_clampDisk n).comp
    exact (hqc.inv₀ fun p => by linarith [hq p]).smul
      (continuous_subtype_val.comp continuous_fst)
  have hf₂ : ContinuousOn f₂ {p | q p ≤ r p} := by
    apply h.continuous.comp_continuousOn
    apply ContinuousOn.prodMk
    · apply (continuousOn_sph e).comp (continuous_subtype_val.comp continuous_fst).continuousOn
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp ⊢
      intro h0'
      have : r p = 0 := by
        simp only [Function.comp_apply] at h0'
        simp only [r, h0', norm_zero]
      linarith [hq p]
    · exact (continuous_projIcc.comp ((continuous_const.mul (hr.sub continuous_const)).add
        (continuous_subtype_val.comp continuous_snd))).continuousOn
  refine ⟨⟨fun p => if r p ≤ q p then f₁ p else f₂ p, ?_⟩, ?_, ?_⟩
  · apply continuous_if_le hr hqc hf₁.continuousOn hf₂
    intro p hp
    -- on the interface `‖x‖ = 1 - t/2`, both formulas give `τ (x / ‖x‖)`
    have hx0 : (p.1 : Fin n → ℝ) ≠ 0 := by
      intro h0'
      have : r p = 0 := by simp only [r, h0', norm_zero]
      linarith [hq p]
    simp only [f₁, f₂]
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (r p - 1) + p.2) = 0 := by
      have : 2 * (r p - 1) + (p.2 : ℝ) = 0 := by simp only [q] at hp; linarith
      rw [this]; exact Set.projIcc_left _
    rw [hproj]
    have hpt : (⟨((sph e (p.1 : Fin n → ℝ)) : Fin n → ℝ), bdry_subset_disk n (sph e _).2⟩ :
        Disk n) = toDisk (sph e (p.1 : Fin n → ℝ)) := rfl
    have hconv : (q p)⁻¹ • (p.1 : Fin n → ℝ) = (sph e (p.1 : Fin n → ℝ) : Fin n → ℝ) := by
      rw [sph_coe e hx0]; simp only [r] at hp; rw [hp]
    have h0'' := h0 (sph e (p.1 : Fin n → ℝ))
    erw [h0'']
    congr 1
    rw [hconv, clampDisk_of_mem (bdry_subset_disk n (sph e _).2)]
  · intro x
    have : r (x, 0) ≤ q (x, 0) := by
      simp only [r, q, Set.Icc.coe_zero, zero_div, sub_zero]
      exact mem_closedBall_zero_iff.mp x.2
    show (if r (x, 0) ≤ q (x, 0) then f₁ (x, 0) else f₂ (x, 0)) = τ x
    rw [if_pos this]
    simp only [f₁, q, Set.Icc.coe_zero, zero_div, sub_zero, inv_one, one_smul]
    rw [clampDisk_of_mem x.2]
  · intro x t
    have hx1 : r (toDisk x, t) = 1 := mem_sphere_zero_iff_norm.mp x.2
    simp only [ContinuousMap.coe_mk]
    split_ifs with hle
    · -- only possible at `t = 0`
      have ht : (t : ℝ) = 0 := by
        simp only [hx1, q] at hle; linarith [t.2.1]
      have ht' : t = 0 := Subtype.ext ht
      subst ht'
      rw [h0 x]
      simp only [f₁, q, Set.Icc.coe_zero, zero_div, sub_zero, inv_one, one_smul]
      rw [clampDisk_of_mem (toDisk x).2]
    · simp only [f₂, hx1, sub_self, mul_zero, zero_add, Set.projIcc_val, sph_of_mem]

end Submission.Obl.hs304_simply_connected_cw_comparison
