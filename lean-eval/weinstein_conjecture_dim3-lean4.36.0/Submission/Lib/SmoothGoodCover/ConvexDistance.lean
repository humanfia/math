import Mathlib

-- Adapted from: here:o026

/-! # Convexity of squared distance near a smooth immersed chart -/

open Function Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Submission.Lib.SmoothGoodCover

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Half the second derivative of squared distance along the affine line of direction `v`. -/
private noncomputable def halfHessian (g : E → F) (x : E) (q : F) (v : E) : ℝ :=
  ‖fderiv ℝ g x v‖ ^ 2 + ⟪g x - q, fderiv ℝ (fderiv ℝ g) x v v⟫

private theorem halfHessian_smul (g : E → F) (x : E) (q : F) (v : E) (a : ℝ) :
    halfHessian g x q (a • v) = a ^ 2 * halfHessian g x q v := by
  simp only [halfHessian, map_smul, smul_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_right]
  ring

/-- Positivity on the compact sphere persists as both the chart point and the center vary. -/
private theorem eventually_hessian_nonneg [FiniteDimensional ℝ E] {g : E → F} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (hi : Injective (fderiv ℝ g x)) :
    ∀ᶠ p : E × F in 𝓝 (x, g x), ∀ v, 0 ≤ halfHessian g p.1 p.2 v := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let S := sphere (0 : E) 1
  have hc (v : E) : ContinuousAt (fun p : (E × F) × E => halfHessian g p.1.1 p.1.2 p.2)
      ((x, g x), v) := by
    have hd := hg.continuousAt_fderiv (by decide)
    have hd' := (hg.fderiv_right (m := 1) (by decide)).continuousAt_fderiv (by decide)
    have hx : ContinuousAt (fun p : (E × F) × E => p.1.1) ((x, g x), v) :=
      continuousAt_fst.comp continuousAt_fst
    let p₀ := ((x, g x), v)
    have hv : ContinuousAt (fun p : (E × F) × E => p.2) p₀ := continuousAt_snd
    have hD : ContinuousAt (fun p : (E × F) × E => fderiv ℝ g p.1.1) p₀ := hd.comp hx
    have hD' : ContinuousAt (fun p : (E × F) × E => fderiv ℝ (fderiv ℝ g) p.1.1) p₀ :=
      hd'.comp hx
    have hL := hD.clm_apply hv
    have hLL := (hD'.clm_apply hv).clm_apply hv
    have hq : ContinuousAt (fun p : (E × F) × E => p.1.2) p₀ :=
      continuousAt_snd.comp continuousAt_fst
    have hsub := (hg.continuousAt.comp hx).sub hq
    have hinner := hsub.inner (𝕜 := ℝ) hLL
    exact (hL.norm.pow 2).add hinner
  let P := {p : (E × F) × E | 0 < halfHessian g p.1.1 p.1.2 p.2}
  have hP : P ∈ 𝓝 (x, g x) ×ˢ 𝓝ˢ S := by
    apply (isCompact_sphere (0 : E) 1).mem_prod_nhdsSet_of_forall
    intro v hv
    rw [← nhds_prod_eq]
    have hv' : v ≠ 0 := by
      rintro rfl
      simp at hv
    have hpos : 0 < halfHessian g x (g x) v := by
      simp only [halfHessian, sub_self, inner_zero_left, add_zero]
      exact sq_pos_of_pos (norm_pos_iff.mpr ((map_ne_zero_iff _ hi).mpr hv'))
    exact (hc v).eventually (lt_mem_nhds hpos)
  obtain ⟨T, hT, B, hB, hsub⟩ := Filter.mem_prod_iff.mp hP
  filter_upwards [hT] with p hp
  intro v
  by_cases hn : v = 0
  · simp [hn, halfHessian]
  let u := ‖v‖⁻¹ • v
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hu : u ∈ S := by simp [S, u, norm_smul, hnorm]
  have hpos : 0 < halfHessian g p.1 p.2 u := @hsub (p, u) ⟨hp, subset_of_mem_nhdsSet hB hu⟩
  have hvu : ‖v‖ • u = v := by simp [u, smul_smul, hnorm]
  rw [← hvu, halfHessian_smul]
  exact mul_nonneg (sq_nonneg _) hpos.le

/-- A nonnegative directional Hessian implies convexity on a convex region. -/
private theorem convex_distance_sq {g : E → F} {B : Set E} (hB : Convex ℝ B) (q : F)
    (hg : ∀ x ∈ B, ContDiffAt ℝ 2 g x)
    (hH : ∀ x ∈ B, ∀ v, 0 ≤ halfHessian g x q v) :
    ConvexOn ℝ B (fun x => ‖g x - q‖ ^ 2) := by
  refine ⟨hB, ?_⟩
  intro x hx y hy a b ha hb hab
  let γ := AffineMap.lineMap (k := ℝ) x y
  let v := y - x
  let u (t : ℝ) := g (γ t) - q
  let du (t : ℝ) := fderiv ℝ g (γ t) v
  let ddu (t : ℝ) := fderiv ℝ (fderiv ℝ g) (γ t) v v
  have hm : MapsTo γ (Icc 0 1) B := hB.mapsTo_lineMap hx hy
  have hdu (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt u (du t) t :=
    (((hg _ (hm ht)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      AffineMap.hasDerivAt_lineMap).sub_const q
  have hddu (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt du (ddu t) t := by
    have h := (((hg _ (hm ht)).fderiv_right (m := 1) (by decide)).differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivAt t (AffineMap.hasDerivAt_lineMap (a := x) (b := y))
    simpa [du, ddu, γ, v] using h.clm_apply (hasDerivAt_const t v)
  have hc : ConvexOn ℝ (Icc 0 1) (fun t => ‖u t‖ ^ 2) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun t ht => (hdu t ht).norm_sq.continuousAt.continuousWithinAt)
      (fun t ht => (hdu t (interior_subset ht)).norm_sq.hasDerivWithinAt)
      (fun t ht => (((hdu t (interior_subset ht)).inner ℝ
        (hddu t (interior_subset ht))).const_mul 2).hasDerivWithinAt)
      (fun t ht => by
        have h := hH _ (hm (interior_subset ht)) v
        dsimp only [halfHessian] at h
        dsimp only [u, du, ddu]
        rw [real_inner_self_eq_norm_sq, add_comm]
        exact mul_nonneg (by norm_num) h)
  have hh := hc.2 (show (0 : ℝ) ∈ Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Icc 0 1 by simp) ha hb hab
  have e : b • (y-x) + x = a • x + b • y := by
    rw [← show 1 - b = a by linarith, sub_smul, one_smul, smul_sub]
    abel
  simpa [u, γ, AffineMap.lineMap_apply, e] using hh

/-- Near a point of an immersion into a real inner product space, squared distances to
all sufficiently nearby centers are convex on a common coordinate ball. -/
theorem exists_convex_distance_sq [FiniteDimensional ℝ E] {g : E → F} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (hi : Injective (fderiv ℝ g x)) :
    ∃ r > 0, ∃ s > 0, ∀ q ∈ ball (g x) s,
      ConvexOn ℝ (ball x r) (fun y => ‖g y - q‖ ^ 2) := by
  let P := {p : E × F | ∀ v, 0 ≤ halfHessian g p.1 p.2 v}
  have hP : P ∈ 𝓝 (x, g x) := eventually_hessian_nonneg hg hi
  obtain ⟨U, hU, V, hV, hH⟩ := mem_nhds_prod_iff.mp hP
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (hg.eventually (by decide)))
  obtain ⟨s, hs, hv⟩ := Metric.mem_nhds_iff.mp hV
  exact ⟨r, hr, s, hs, fun q hq => convex_distance_sq (convex_ball x r) q
    (fun _ hy => (hsub hy).2) (fun y hy => @hH (y, q) ⟨(hsub hy).1, hv hq⟩)⟩

end Submission.Lib.SmoothGoodCover
