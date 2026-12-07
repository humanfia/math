import Mathlib

/-! # Local coordinates from an injective differential -/

open Function Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.Weinstein__translatedSecantFiberCount

variable {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [IsManifold I ∞ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- A smooth map with bijective differential is a local diffeomorphism on a boundaryless
manifold. The target is a vector space. -/
theorem localDiffeomorphAt_of_bijective {f : X → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    {x : X} (hb : Bijective (mfderiv I 𝓘(ℝ, F) f x)) : IsLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ f x := by
  let C : PartialDiffeomorph I 𝓘(ℝ, E) X E ∞ :=
    { toPartialEquiv := extChartAt I x
      open_source := isOpen_extChartAt_source x
      open_target := isOpen_extChartAt_target x
      contMDiffOn_toFun := by rw [extChartAt_source]; exact contMDiffOn_extChartAt
      contMDiffOn_invFun := contMDiffOn_extChartAt_symm x }
  let g := f ∘ C.symm
  have hx : x ∈ C.source := mem_extChartAt_source x
  have hC : ContDiffOn ℝ ∞ g C.target := (hf.comp_contMDiffOn C.symm.contMDiffOn).contDiffOn
  have hdf := ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [I.range_eq_univ, hasFDerivWithinAt_univ, writtenInExtChartAt, extChartAt_model_space_eq_id] at hdf
  let D : E →L[ℝ] F :=
    (tangentSpaceCastModel 𝓘(ℝ, F) (f x)).toContinuousLinearMap.comp
      ((mfderiv I 𝓘(ℝ, F) f x).comp (tangentSpaceCastModel I x).symm.toContinuousLinearMap)
  have hd : HasFDerivAt g D (C x) := hdf
  have hdB : Bijective D := (tangentSpaceCastModel 𝓘(ℝ, F) (f x)).bijective.comp
    (hb.comp (tangentSpaceCastModel I x).symm.bijective)
  let A := (LinearEquiv.ofBijective D.toLinearMap hdB).toContinuousLinearEquiv
  have hd' : HasFDerivAt g A.toContinuousLinearMap (C x) := hd
  let := FiniteDimensional.completeSpace ℝ E
  have hg := hC.contDiffAt (C.open_target.mem_nhds (C.map_source hx))
  let V := hg.toOpenPartialHomeomorph g hd' (by simp)
  let S := C.target ∩ (fderiv ℝ g) ⁻¹' {L | L.IsInvertible}
  have ho : IsOpen S := (hC.fderiv_of_isOpen C.open_target (m := 1) (by simp)).continuousOn.isOpen_inter_preimage
    C.open_target ContinuousLinearMap.isOpen_setOfPred_isInvertible
  let W := V.restr S
  have hsrc := V.restr_source' S ho
  have hw (z : E) (hz : z ∈ W.source) : z ∈ S := (hsrc ▸ hz).2
  have hW : C x ∈ W.source := by
    rw [hsrc]
    exact ⟨hg.mem_toOpenPartialHomeomorph_source hd' (by simp), C.map_source hx, A, hd'.fderiv.symm⟩
  let B : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞ :=
    { toPartialEquiv := W.toPartialEquiv
      open_source := W.open_source
      open_target := W.open_target
      contMDiffOn_toFun := (hC.mono (fun z hz => (hw z hz).1)).contMDiffOn
      contMDiffOn_invFun := by
        apply ContDiffOn.contMDiffOn
        intro w hwt
        have hz := hw _ (W.map_target hwt)
        have hfz := hC.contDiffAt (C.open_target.mem_nhds hz.1)
        obtain ⟨A', hA'⟩ := hz.2
        apply (W.contDiffAt_symm hwt (f₀' := A') _ hfz).contDiffWithinAt
        rw [hA']
        exact (hfz.differentiableAt (by simp)).hasFDerivAt }
  refine ⟨C.trans B, ⟨hx, hW⟩, fun y hy => ?_⟩
  change f y = f (C.symm (C y))
  exact congrArg f (C.left_inv hy.1).symm

/-- Some linear projection of the target gives coordinates on a neighborhood of each
immersed point. -/
theorem exists_graph_projection {f : X → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    {x : X} (hi : Injective (mfderiv I 𝓘(ℝ, F) f x)) :
    ∃ P : F →L[ℝ] E, IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ (P ∘ f) x := by
  let D : E →ₗ[ℝ] F := (mfderiv I 𝓘(ℝ, F) f x).toLinearMap
  let P := LinearMap.toContinuousLinearMap D.leftInverse
  have hD : D.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
  refine ⟨P, localDiffeomorphAt_of_bijective (P.contMDiff.comp hf) ?_⟩
  rw [mfderiv_comp x P.differentiableAt.mdifferentiableAt ((hf x).mdifferentiableAt (by simp)),
    P.mfderiv_eq]
  have hPD : (fun w : E => P (D w)) = id := funext (LinearMap.leftInverse_apply_of_inj hD)
  change Bijective (fun w : E => P (D w))
  rw [hPD]
  exact bijective_id

end Submission.Obl.Weinstein__translatedSecantFiberCount
