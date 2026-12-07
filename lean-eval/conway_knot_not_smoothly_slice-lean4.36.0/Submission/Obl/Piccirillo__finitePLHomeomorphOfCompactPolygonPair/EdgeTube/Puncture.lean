-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/Puncture.lean.
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Subdivision

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter EuclideanGeometry LeanEval.KnotTheory
open scoped Topology ContDiff

theorem inversion_ne_center {c x : R3} {R : ℝ} (hR : R ≠ 0) (hx : x ≠ c) :
    inversion c R x ≠ c := fun he => hx (inversion_injective c hR (he.trans (inversion_self c R).symm))

/-- Inversion exchanges the distinguished point with the end of three-space. -/
theorem inversion_at_infinity (c : R3) (R : ℝ) :
    Tendsto (inversion c R) (cocompact R3) (𝓝 c) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_inversion_center,div_eq_mul_inv]
  simpa using (tendsto_const_nhds (x := R^2)).mul
    (tendsto_inv_atTop_zero.comp (tendsto_dist_right_cocompact_atTop c))

private theorem continuous_inverted (c : R3) {R : ℝ} (hR : R ≠ 0) (T : R3 ≃ₜ R3)
    (hc : T c = c) : Continuous (inversion c R ∘ T ∘ inversion c R) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = c
  · subst x
    rw [continuousAt_iff_punctured_nhds]
    simp only [Function.comp_apply,inversion_self,hc]
    have send : Tendsto (inversion c R) (𝓝[≠] c) (cocompact R3) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inversion_nhdsNE_center_cobounded hR
    exact (inversion_at_infinity c R).comp (T.isClosedEmbedding.tendsto_cocompact.comp send)
  · have hx' : T (inversion c R x) ≠ c := fun he =>
      inversion_ne_center hR hx (T.injective (he.trans hc.symm))
    have hi {y : R3} (hy : y ≠ c) : ContinuousAt (inversion c R) y :=
      (continuousAt_const (y := c)).inversion (continuousAt_const (y := R)) continuousAt_id hy
    have ti : ContinuousAt (⇑T ∘ inversion c R) x :=
      T.continuous.continuousAt.comp (f := inversion c R) (hi hx)
    exact (hi hx').comp (f := ⇑T ∘ inversion c R) ti

/-- Conjugate a homeomorphism fixing the center by the singular inversion.
An identity germ at the distinguished point becomes compact support. -/
theorem invert_fixed_germ {c : R3} {R : ℝ} (hR : R ≠ 0) (T : R3 ≃ₜ R3)
    (hf : ⇑T =ᶠ[𝓝 c] id) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u univ ∧ ∀ x, u x = inversion c R (T (inversion c R x)) := by
  let I := inversion c R
  have II : Function.Involutive I := inversion_involutive c hR
  have tc : T c = c := hf.eq_of_nhds
  let u : R3 ≃ₜ R3 :=
    { toFun := I ∘ T ∘ I
      invFun := I ∘ T.symm ∘ I
      left_inv := fun x => by simp [Function.comp_apply,I,inversion_inversion _ hR]
      right_inv := fun x => by simp [Function.comp_apply,I,inversion_inversion _ hR]
      continuous_toFun := continuous_inverted c hR T tc
      continuous_invFun := continuous_inverted c hR T.symm (T.symm_apply_eq.mpr tc.symm) }
  have far : ⇑u =ᶠ[cocompact R3] id := by
    filter_upwards [(inversion_at_infinity c R) hf] with x hx
    change I (T (I x)) = x
    exact (congrArg I hx).trans (II x)
  obtain ⟨K,hK,fix⟩ := Filter.mem_cocompact.mp far
  exact ⟨u,⟨K,hK,subset_univ _,fix⟩,fun _ => rfl⟩

noncomputable def inversionChart (c : R3) {R : ℝ} (hR : R ≠ 0) : OpenPartialHomeomorph R3 R3 where
  toFun := inversion c R
  invFun := inversion c R
  source := {c}ᶜ
  target := {c}ᶜ
  map_source' _ hx := inversion_ne_center hR hx
  map_target' _ hx := inversion_ne_center hR hx
  left_inv' _ _ := inversion_inversion c hR _
  right_inv' _ _ := inversion_inversion c hR _
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := continuousOn_const.inversion continuousOn_const continuousOn_id (fun _ hx => hx)
  continuousOn_invFun := continuousOn_const.inversion continuousOn_const continuousOn_id (fun _ hx => hx)

theorem inversion_smooth (c : R3) (R : ℝ) : ContDiffOn ℝ ∞ (inversion c R) {c}ᶜ :=
  contDiffOn_const.inversion contDiffOn_const contDiffOn_id (fun _ hx => hx)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
