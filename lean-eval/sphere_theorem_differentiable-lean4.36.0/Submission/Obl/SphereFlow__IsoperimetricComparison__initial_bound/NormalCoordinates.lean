/- Adapted from this workspace's o113/x0269, commit 71317c141f8133f7d9c01c6ca76bb1125fede697. -/
import Mathlib

/-!
# Normalizing the first metric jet by a quadratic coordinate change

The small-disk curvature calculation does not need a geodesic exponential map.
A quadratic coordinate change with the prescribed Christoffel symbol makes the
first derivatives of the metric vanish at the center. The inverse function
theorem makes this change injective on a neighborhood of the center.
-/

open Set Filter
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A metric derivative is symmetric in its two metric arguments. -/
lemma metric_derivative_symmetric
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (hG : HasFDerivAt G D 0)
    (hsym : ∀ᶠ x in 𝓝 (0 : E), ∀ a b, G x a b = G x b a) (v a b : E) :
    D v a b = D v b a := by
  have hab := (hG.clm_apply (hasFDerivAt_const a (0 : E))).clm_apply
    (hasFDerivAt_const b (0 : E))
  have hba := (hG.clm_apply (hasFDerivAt_const b (0 : E))).clm_apply
    (hasFDerivAt_const a (0 : E))
  have heq := hab.unique (hba.congr_of_eventuallyEq (hsym.mono fun x hx => hx a b))
  have hv := DFunLike.congr_fun heq v
  simpa using hv


/-- The quadratic correction in coordinates centered at the origin. -/
noncomputable def normalCoordinateMap (Γ : E →L[ℝ] E →L[ℝ] E) (x : E) : E :=
  x - (1 / 2 : ℝ) • Γ x x

lemma normalCoordinateMap_zero (Γ : E →L[ℝ] E →L[ℝ] E) :
    normalCoordinateMap Γ 0 = 0 := by simp [normalCoordinateMap]

lemma normalCoordinateMap_contDiff (Γ : E →L[ℝ] E →L[ℝ] E) :
    ContDiff ℝ (∞ : ℕ∞ω) (normalCoordinateMap Γ) := by
  unfold normalCoordinateMap
  fun_prop

/-- Symmetry of the Christoffel symbol gives the full derivative of the
quadratic correction. -/
lemma normalCoordinateMap_hasFDerivAt (Γ : E →L[ℝ] E →L[ℝ] E)
    (hΓ : ∀ u v, Γ u v = Γ v u) (x : E) :
    HasFDerivAt (normalCoordinateMap Γ) (ContinuousLinearMap.id ℝ E - Γ x) x := by
  have h := (hasFDerivAt_id x).sub
    ((Γ.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)).const_smul
      (1 / 2 : ℝ))
  refine h.congr_fderiv ?_
  ext v
  change v - (1 / 2 : ℝ) • (Γ x v + Γ v x) = v - Γ x v
  rw [hΓ v x, smul_add]
  module

/-- The derivative is the identity at the center, even before assuming
symmetry of the bilinear coefficient. -/
lemma normalCoordinateMap_hasFDerivAt_zero (Γ : E →L[ℝ] E →L[ℝ] E) :
    HasFDerivAt (normalCoordinateMap Γ) (ContinuousLinearMap.id ℝ E) 0 := by
  have h := (hasFDerivAt_id (0 : E)).sub
    ((Γ.hasFDerivAt_of_bilinear (hasFDerivAt_id 0) (hasFDerivAt_id 0)).const_smul
      (1 / 2 : ℝ))
  refine h.congr_fderiv ?_
  ext v
  change v - (1 / 2 : ℝ) • (Γ 0 v + Γ v 0) = v
  simp

/-- The correction is a local coordinate change, without constructing
geodesics. -/
theorem normalCoordinateMap_injOn_nhds [CompleteSpace E]
    (Γ : E →L[ℝ] E →L[ℝ] E) :
    ∃ U : Set E, IsOpen U ∧ (0 : E) ∈ U ∧ InjOn (normalCoordinateMap Γ) U := by
  have hc := (normalCoordinateMap_contDiff Γ).contDiffAt (x := (0 : E))
  have hd : HasFDerivAt (normalCoordinateMap Γ)
      ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) 0 :=
    normalCoordinateMap_hasFDerivAt_zero Γ
  let e := hc.toOpenPartialHomeomorph (normalCoordinateMap Γ) hd (by simp)
  exact ⟨e.source, e.open_source, hc.mem_toOpenPartialHomeomorph_source hd (by simp),
    e.injOn⟩

/-- Shrink the coordinate neighborhood so that every derivative is injective,
as needed when embedding rescaled closed disks in this chart. -/
theorem normalCoordinateMap_regular_on_nhds [CompleteSpace E]
    (Γ : E →L[ℝ] E →L[ℝ] E) (hΓ : ∀ u v, Γ u v = Γ v u) :
    ∃ U : Set E, IsOpen U ∧ (0 : E) ∈ U ∧ InjOn (normalCoordinateMap Γ) U ∧
      ∀ x ∈ U, Function.Injective (fderiv ℝ (normalCoordinateMap Γ) x) := by
  obtain ⟨V, hVo, hV0, hVi⟩ := normalCoordinateMap_injOn_nhds Γ
  refine ⟨V ∩ {x | ‖Γ x‖ < 1}, hVo.inter (isOpen_lt Γ.continuous.norm continuous_const),
    ⟨hV0, by simp⟩, hVi.mono inter_subset_left, ?_⟩
  intro x hx u v huv
  rw [(normalCoordinateMap_hasFDerivAt Γ hΓ x).fderiv] at huv
  have hzero : (ContinuousLinearMap.id ℝ E - Γ x) (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have heq : u - v = Γ x (u - v) := sub_eq_zero.mp hzero
  have hn := (Γ x).le_opNorm (u - v)
  rw [← heq] at hn
  apply sub_eq_zero.mp
  by_contra hne
  have hlt : ‖Γ x‖ * ‖u - v‖ < 1 * ‖u - v‖ :=
    mul_lt_mul_of_pos_right hx.2 (norm_pos_iff.mpr hne)
  exact (not_lt_of_ge hn) (by simpa only [one_mul] using hlt)

/-- The correction preserves the metric value at its center. -/
lemma normalCoordinateMap_metric_value
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E →L[ℝ] E →L[ℝ] E) (a b : E) :
    G (normalCoordinateMap Γ 0)
      (fderiv ℝ (normalCoordinateMap Γ) 0 a)
      (fderiv ℝ (normalCoordinateMap Γ) 0 b) = G 0 a b := by
  rw [normalCoordinateMap_zero, (normalCoordinateMap_hasFDerivAt_zero Γ).fderiv]
  rfl

/-- In the corrected coordinates the first derivative of every metric
coefficient vanishes. The compatibility identity is the coordinate expression
of metric compatibility at the center. -/
theorem normalCoordinateMap_metric_hasFDerivAt_zero
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {DG : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (hG : HasFDerivAt G DG 0) (Γ : E →L[ℝ] E →L[ℝ] E)
    (hΓ : ∀ u v, Γ u v = Γ v u)
    (hcompat : ∀ v a b, DG v a b = G 0 (Γ v a) b + G 0 a (Γ v b)) (a b : E) :
    HasFDerivAt
      (fun x => G (normalCoordinateMap Γ x)
        (fderiv ℝ (normalCoordinateMap Γ) x a)
        (fderiv ℝ (normalCoordinateMap Γ) x b)) (0 : E →L[ℝ] ℝ) 0 := by
  have hG₀ : HasFDerivAt G DG (normalCoordinateMap Γ 0) := by
    simpa only [normalCoordinateMap_zero] using hG
  have hGc : HasFDerivAt (fun x => G (normalCoordinateMap Γ x)) DG 0 := by
    have hh := HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := E)
      (G := E →L[ℝ] E →L[ℝ] ℝ) (g := G) (g' := DG)
      (f := normalCoordinateMap Γ) (f' := ContinuousLinearMap.id ℝ E)
      (0 : E) hG₀ (normalCoordinateMap_hasFDerivAt_zero Γ)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hh
  have harg (v : E) : HasFDerivAt (fun x => (ContinuousLinearMap.id ℝ E - Γ x) v)
      (-Γ.flip v) 0 := by
    convert (hasFDerivAt_const v (0 : E)).sub ((Γ.flip v).hasFDerivAt) using 1
    · ext x
      simp
    · simp
  have hd := (hGc.clm_apply (harg a)).clm_apply (harg b)
  have hd' : HasFDerivAt
      (fun x => G (normalCoordinateMap Γ x)
        ((ContinuousLinearMap.id ℝ E - Γ x) a)
        ((ContinuousLinearMap.id ℝ E - Γ x) b)) (0 : E →L[ℝ] ℝ) 0 := by
    refine hd.congr_fderiv ?_
    ext v
    simp [normalCoordinateMap_zero, hcompat]
  convert hd' using 1
  ext x
  rw [(normalCoordinateMap_hasFDerivAt Γ hΓ x).fderiv]

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
