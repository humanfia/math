-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Analysis/LocalDerivativeHomotopy.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LocalLinearMaps.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LocalDerivativeComparison.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Manifold/TangentOrientation.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LocalOrientation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Basic.Sign.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Dedup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Span.Basic
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeZero
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeMaps
import Submission.DG.External.CanonicalTopology.Topology.Homology.SpherePuncture
import Submission.DG.External.CanonicalTopology.Topology.Homology.ContractiblePair
import Submission.DG.External.CanonicalTopology.Topology.Homology.SphereRank
import Submission.DG.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Submission.DG.External.CanonicalTopology.Topology.Homology.LocalCharts
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Data.Bundle
import Submission.DG.External.CanonicalTopology.LinearAlgebra.Orientation
import Submission.DG.External.CanonicalTopology.Topology.Homology.LocalCompactHomology

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Analysis/LocalDerivativeHomotopy.lean ======
section


/-
Adapted from plby/HopfProblem, Solution.lean, commit
9ac8a456b526527837d7082ff775213ca8bc9809, lines 62156–62228.
Released under Apache-2.0; see provenance/APACHE-2.0.txt at the project root.
Modified here to use a punctured ball, the local derivative estimate, and
explicit endpoint and interpolation equations.
-/

open Filter Set
open scoped Topology Asymptotics

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem exists_norm_affine_derivative_lower_bound {f : E → F}
    (A : E ≃L[ℝ] F) (hzero : f 0 = 0)
    (hf : HasFDerivAt f (A : E →L[ℝ] F) 0) :
    ∃ r > 0, ∀ x : E, ‖x‖ < r → ∀ t ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) * ‖A x‖ ≤ ‖(1 - t) • f x + t • A x‖ := by
  have hrem : (fun x => f x - A x) =o[𝓝 (0 : E)] (fun x => x) := by
    simpa only [zero_add, hzero, sub_zero, ContinuousLinearEquiv.coe_coe] using
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf)
  have hrel : (fun x => f x - A x) =o[𝓝 (0 : E)] (fun x => A x) :=
    hrem.trans_isBigO (A.isBigO_comp_rev (fun x : E => x) (𝓝 0))
  obtain ⟨r, hr, hbound⟩ := Metric.eventually_nhds_iff.mp
    (hrel.def (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨r, hr, ?_⟩
  intro x hx t ht
  have hxbound : ‖f x - A x‖ ≤ (1 / 2 : ℝ) * ‖A x‖ :=
    hbound (by simpa only [dist_zero_right] using hx)
  have hnonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hone : 1 - t ≤ 1 := by linarith [ht.1]
  have hscale : ‖(1 - t) • (f x - A x)‖ ≤ (1 / 2 : ℝ) * ‖A x‖ := by
    calc
      ‖(1 - t) • (f x - A x)‖ = (1 - t) * ‖f x - A x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      _ ≤ 1 * ‖f x - A x‖ :=
        mul_le_mul_of_nonneg_right hone (norm_nonneg _)
      _ ≤ (1 / 2 : ℝ) * ‖A x‖ := by simpa only [one_mul] using hxbound
  have hid : A x - ((1 - t) • f x + t • A x) =
      -((1 - t) • (f x - A x)) := by module
  have htriangle := norm_sub_norm_le (A x) ((1 - t) • f x + t • A x)
  rw [hid, norm_neg] at htriangle
  linarith

theorem exists_punctured_ball_derivative_homotopy
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (A : E ≃L[ℝ] F) (hzero : f 0 = 0)
    (hf : HasFDerivAt f (A : E →L[ℝ] F) 0)
    {s : Set E} (hs : s ∈ 𝓝 (0 : E)) (hc : ContinuousOn f s) :
    ∃ r > 0, Metric.ball (0 : E) r ⊆ s ∧
      ∃ g h : C((Metric.ball (0 : E) r \ {0} : Set E), ({0}ᶜ : Set F)),
        (∀ x, (g x : F) = A (x : E)) ∧
        (∀ x, (h x : F) = f (x : E)) ∧
        ∃ H : g.Homotopy h, ∀ p,
          (H p : F) = A (p.2 : E) + (p.1 : ℝ) • (f (p.2 : E) - A (p.2 : E)) := by
  obtain ⟨ρ, hρ, hbound⟩ := exists_norm_affine_derivative_lower_bound A hzero hf
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp hs
  let r := min δ ρ
  have hr : 0 < r := lt_min hδ hρ
  have hrs : Metric.ball (0 : E) r ⊆ s :=
    (Metric.ball_subset_ball (min_le_left δ ρ)).trans hδs
  let U : Set E := Metric.ball (0 : E) r \ {0}
  have hU (x : U) : (x : E) ≠ 0 := by simpa using x.property.2
  have hAx (x : U) : A (x : E) ≠ 0 := by
    intro heq
    exact hU x (A.injective (heq.trans (map_zero A).symm))
  have hblend (t : unitInterval) (x : U) :
      A (x : E) + (t : ℝ) • (f (x : E) - A (x : E)) ≠ 0 := by
    have hxρ : ‖(x : E)‖ < ρ :=
      (mem_ball_zero_iff.mp x.property.1).trans_le (min_le_right δ ρ)
    have ht : 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [t.property.1, t.property.2]
    have hb := hbound (x : E) hxρ (1 - (t : ℝ)) ht
    have heq : (1 - (1 - (t : ℝ))) • f (x : E) +
        (1 - (t : ℝ)) • A (x : E) =
        A (x : E) + (t : ℝ) • (f (x : E) - A (x : E)) := by module
    rw [heq] at hb
    intro hz
    rw [hz, norm_zero] at hb
    exact (not_le_of_gt (mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (norm_pos_iff.mpr (hAx x)))) hb
  have hfc : Continuous (fun x : U => f (x : E)) :=
    hc.comp_continuous continuous_subtype_val (fun x => hrs x.property.1)
  have hfU (x : U) : f (x : E) ∈ ({0}ᶜ : Set F) := by
    simpa using hblend 1 x
  let g : C(U, ({0}ᶜ : Set F)) :=
    ⟨fun x => ⟨A (x : E), hAx x⟩, (A.continuous.comp continuous_subtype_val).subtype_mk hAx⟩
  let h : C(U, ({0}ᶜ : Set F)) :=
    ⟨fun x => ⟨f (x : E), hfU x⟩, hfc.subtype_mk hfU⟩
  let H : g.Homotopy h :=
    { toFun := fun p => ⟨A (p.2 : E) + (p.1 : ℝ) •
          (f (p.2 : E) - A (p.2 : E)), hblend p.1 p.2⟩
      continuous_toFun := by
        have ht : Continuous (fun p : unitInterval × U => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hAc : Continuous (fun p : unitInterval × U => A (p.2 : E)) :=
          A.continuous.comp (continuous_subtype_val.comp continuous_snd)
        exact (hAc.add (ht.smul ((hfc.comp continuous_snd).sub hAc))).subtype_mk
          (fun p => hblend p.1 p.2)
      map_zero_left := by intro x; apply Subtype.ext; simp [g]
      map_one_left := by intro x; apply Subtype.ext; simp [h] }
  exact ⟨r, hr, hrs, g, h, (fun _ => rfl), (fun _ => rfl), H, (fun _ => rfl)⟩

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Analysis/LocalDerivativeHomotopy.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LocalLinearMaps.lean ======
section


noncomputable section

open Metric Set Module

universe u w z v

namespace DifferentialGeometry.Topology

section

private theorem stereoInvFunAux_map
    {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E ≃ₗᵢ[ℝ] F) (v w : E) :
    stereoInvFunAux (A v) (A w) = A (stereoInvFunAux v w) := by
  simp only [stereoInvFunAux, A.norm_map, map_smul, map_add]

private theorem stereoInvFunAux_reflection
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {v : E} (hv : v ∈ K) (w : E) :
    stereoInvFunAux v (K.reflection w) = K.reflection (stereoInvFunAux v w) := by
  simpa only [Submodule.reflection_mem_subspace_eq_self hv] using
    stereoInvFunAux_map K.reflection v w

private theorem reflection_mem_orthogonal_span
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {v w : E}
    (hv : v ∈ K) (hw : w ∈ (ℝ ∙ v)ᗮ) : K.reflection w ∈ (ℝ ∙ v)ᗮ := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  have hinner := K.reflection.inner_map_map v w
  rw [Submodule.reflection_mem_subspace_eq_self hv] at hinner
  exact hinner.trans (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw)

private theorem spherePunctureHomeomorph_symm_reflection
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (v : sphere (0 : E) 1) (hv : (v : E) ∈ K) (w : (ℝ ∙ (v : E))ᗮ) :
    (((spherePunctureHomeomorph v).symm
        ⟨K.reflection (w : E), reflection_mem_orthogonal_span K hv w.property⟩).val : E) =
      K.reflection (((spherePunctureHomeomorph v).symm w).val : E) := by
  change stereoInvFunAux (v : E) (K.reflection (w : E)) =
    K.reflection (stereoInvFunAux (v : E) (w : E))
  exact stereoInvFunAux_reflection K hv (w : E)

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (K : Submodule ℝ E) [K.HasOrthogonalProjection]

private def reflectionSphereHomeomorph : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
  K.reflection.toHomeomorph.subtype (fun x => by
    change (x ∈ sphere (0 : E) 1) ↔ K.reflection x ∈ sphere (0 : E) 1
    simp only [mem_sphere, dist_zero_right, K.reflection.norm_map])

private def reflectionSpherePunctureHomeomorph
    (v : sphere (0 : E) 1) (hv : (v : E) ∈ K) :
    ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ ({v}ᶜ : Set (sphere (0 : E) 1)) :=
  (reflectionSphereHomeomorph K).subtype (fun x => by
    change (x ≠ v) ↔ reflectionSphereHomeomorph K x ≠ v
    have hfix : reflectionSphereHomeomorph K v = v :=
      Subtype.ext (Submodule.reflection_mem_subspace_eq_self hv)
    simpa only [hfix] using
      ((reflectionSphereHomeomorph K).injective.ne_iff :
        reflectionSphereHomeomorph K x ≠ reflectionSphereHomeomorph K v ↔ x ≠ v).symm)

private def reflectionSphereDoublePunctureHomeomorph
    (v : sphere (0 : E) 1) (hv : (v : E) ∈ K) :
    {x : ({-v}ᶜ : Set (sphere (0 : E) 1)) | x.val ≠ v} ≃ₜ
      {x : ({-v}ᶜ : Set (sphere (0 : E) 1)) | x.val ≠ v} :=
  (reflectionSpherePunctureHomeomorph K (-v) (K.neg_mem hv)).subtype (fun x => by
    change (x.val ≠ v) ↔ reflectionSphereHomeomorph K x.val ≠ v
    have hfix : reflectionSphereHomeomorph K v = v :=
      Subtype.ext (Submodule.reflection_mem_subspace_eq_self hv)
    simpa only [hfix] using
      ((reflectionSphereHomeomorph K).injective.ne_iff :
        reflectionSphereHomeomorph K x.val ≠ reflectionSphereHomeomorph K v ↔ x.val ≠ v).symm)

private def reflectionOrthogonalHyperplaneHomeomorph {v : E} (hv : v ∈ K) :
    (ℝ ∙ v)ᗮ ≃ₜ (ℝ ∙ v)ᗮ :=
  K.reflection.toHomeomorph.subtype (fun x => by
    change (x ∈ (ℝ ∙ v)ᗮ) ↔ K.reflection x ∈ (ℝ ∙ v)ᗮ
    constructor
    · exact reflection_mem_orthogonal_span K hv
    · intro hx
      simpa only [Submodule.reflection_reflection] using
        reflection_mem_orthogonal_span K hv hx)

private def reflectionOrthogonalPunctureHomeomorph {v : E} (hv : v ∈ K) :
    ({0}ᶜ : Set (ℝ ∙ v)ᗮ) ≃ₜ ({0}ᶜ : Set (ℝ ∙ v)ᗮ) :=
  (reflectionOrthogonalHyperplaneHomeomorph K hv).subtype (fun x => by
    change (x ≠ 0) ↔ reflectionOrthogonalHyperplaneHomeomorph K hv x ≠ 0
    have hzero : reflectionOrthogonalHyperplaneHomeomorph K hv 0 = 0 :=
      Subtype.ext (map_zero K.reflection)
    simpa only [hzero] using
      ((reflectionOrthogonalHyperplaneHomeomorph K hv).injective.ne_iff :
        reflectionOrthogonalHyperplaneHomeomorph K hv x ≠
          reflectionOrthogonalHyperplaneHomeomorph K hv 0 ↔ x ≠ 0).symm)

private theorem sphereDoublePunctureHomeomorph_symm_reflection
    (v : sphere (0 : E) 1) (hv : (v : E) ∈ K)
    (w : ({0}ᶜ : Set (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ)) :
    (sphereDoublePunctureHomeomorph v).symm
        (reflectionOrthogonalPunctureHomeomorph K (K.neg_mem hv) w) =
      reflectionSphereDoublePunctureHomeomorph K v hv
        ((sphereDoublePunctureHomeomorph v).symm w) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact spherePunctureHomeomorph_symm_reflection K (-v) (K.neg_mem hv) w.val

private theorem sphereDoublePunctureHomeomorph_reflection
    (v : sphere (0 : E) 1) (hv : (v : E) ∈ K) :
    (reflectionSphereDoublePunctureHomeomorph K v hv).trans
        (sphereDoublePunctureHomeomorph v) =
      (sphereDoublePunctureHomeomorph v).trans
        (reflectionOrthogonalPunctureHomeomorph K (K.neg_mem hv)) := by
  apply Homeomorph.ext
  intro x
  let p := sphereDoublePunctureHomeomorph v
  let r := reflectionSphereDoublePunctureHomeomorph K v hv
  let s := reflectionOrthogonalPunctureHomeomorph K (K.neg_mem hv)
  change p (r x) = s (p x)
  have h : p.symm (s (p x)) = r (p.symm (p x)) :=
    sphereDoublePunctureHomeomorph_symm_reflection K v hv (p x)
  have hx : r x = p.symm (s (p x)) :=
    (congrArg r (p.symm_apply_apply x)).symm.trans h.symm
  exact (congrArg p hx).trans (p.apply_symm_apply (s (p x)))

end

section

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private theorem integralRelativeOpenExcisionIso_inv_natural (n : ℕ)
    (f : C(X, Y)) (A₁ B₁ : Set X) (A₂ B₂ : Set Y)
    (hA₁ : IsOpen A₁) (hB₁ : IsOpen B₁) (hc₁ : A₁ ∪ B₁ = univ)
    (hA₂ : IsOpen A₂) (hB₂ : IsOpen B₂) (hc₂ : A₂ ∪ B₂ = univ)
    (hfA : MapsTo f A₁ A₂) (hfB : MapsTo f B₁ B₂)
    (a : integralRelativeHomology n A₁) :
    let fB := singularPairRestriction f hfB
    let hfI : MapsTo fB (subspaceIntersection A₁ B₁) (subspaceIntersection A₂ B₂) :=
      fun _ hx => hfA hx
    (integralRelativeOpenExcisionIso n A₂ B₂ hA₂ hB₂ hc₂).inv.hom
        (integralRelativeHomologyMap n f hfA a) =
      integralRelativeHomologyMap n fB hfI
        ((integralRelativeOpenExcisionIso n A₁ B₁ hA₁ hB₁ hc₁).inv.hom a) := by
  let fB := singularPairRestriction f hfB
  let hfI : MapsTo fB (subspaceIntersection A₁ B₁) (subspaceIntersection A₂ B₂) :=
    fun _ hx => hfA hx
  let e₁ := (integralRelativeOpenExcisionIso n A₁ B₁ hA₁ hB₁ hc₁).toLinearEquiv
  let e₂ := (integralRelativeOpenExcisionIso n A₂ B₂ hA₂ hB₂ hc₂).toLinearEquiv
  have hcomm : (integralRelativeHomologyMap n f hfA).comp e₁.toLinearMap =
      e₂.toLinearMap.comp (integralRelativeHomologyMap n fB hfI) := by
    change (integralRelativeHomologyMap n f hfA).comp
        (integralRelativeHomologyMap n (singularSubspaceInclusion B₁)
          (subspaceIntersection_mapsTo A₁ B₁)) =
      (integralRelativeHomologyMap n (singularSubspaceInclusion B₂)
          (subspaceIntersection_mapsTo A₂ B₂)).comp (integralRelativeHomologyMap n fB hfI)
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    rfl
  change e₂.symm (integralRelativeHomologyMap n f hfA a) =
    integralRelativeHomologyMap n fB hfI (e₁.symm a)
  apply e₂.injective
  simpa only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe] using LinearMap.congr_fun hcomm (e₁.symm a)

private theorem integralHomologyContractibleCoverEquiv_natural (n : ℕ)
    (f : C(X, Y)) (A₁ B₁ : Set X) (A₂ B₂ : Set Y)
    [ContractibleSpace A₁] [ContractibleSpace B₁]
    [ContractibleSpace A₂] [ContractibleSpace B₂]
    (hA₁ : IsOpen A₁) (hB₁ : IsOpen B₁) (hc₁ : A₁ ∪ B₁ = univ)
    (hA₂ : IsOpen A₂) (hB₂ : IsOpen B₂) (hc₂ : A₂ ∪ B₂ = univ)
    (hfA : MapsTo f A₁ A₂) (hfB : MapsTo f B₁ B₂)
    (a : integralSingularHomology (n + 2) X) :
    let fB := singularPairRestriction f hfB
    let hfI : MapsTo fB (subspaceIntersection A₁ B₁) (subspaceIntersection A₂ B₂) :=
      fun _ hx => hfA hx
    integralHomologyContractibleCoverEquiv n A₂ B₂ hA₂ hB₂ hc₂
        (integralSingularHomologyMap (n + 2) f a) =
      integralSingularHomologyMap (n + 1) (singularPairRestriction fB hfI)
        (integralHomologyContractibleCoverEquiv n A₁ B₁ hA₁ hB₁ hc₁ a) := by
  let fB := singularPairRestriction f hfB
  let hfI : MapsTo fB (subspaceIntersection A₁ B₁) (subspaceIntersection A₂ B₂) :=
    fun _ hx => hfA hx
  let e₁ := integralRelativeOpenExcisionIso (n + 2) A₁ B₁ hA₁ hB₁ hc₁
  let e₂ := integralRelativeOpenExcisionIso (n + 2) A₂ B₂ hA₂ hB₂ hc₂
  change integralRelativeConnecting (n + 1) (subspaceIntersection A₂ B₂)
      (e₂.inv.hom (integralAbsoluteToRelative (n + 2) A₂
        (integralSingularHomologyMap (n + 2) f a))) =
    integralSingularHomologyMap (n + 1) (singularPairRestriction fB hfI)
      (integralRelativeConnecting (n + 1) (subspaceIntersection A₁ B₁)
        (e₁.inv.hom (integralAbsoluteToRelative (n + 2) A₁ a)))
  have hnat : integralAbsoluteToRelative (n + 2) A₂
      (integralSingularHomologyMap (n + 2) f a) =
    integralRelativeHomologyMap (n + 2) f hfA (integralAbsoluteToRelative (n + 2) A₁ a) :=
    LinearMap.congr_fun (integralAbsoluteToRelative_natural (n + 2) f hfA) a
  rw [hnat]
  rw [integralRelativeOpenExcisionIso_inv_natural (n + 2) f A₁ B₁ A₂ B₂
    hA₁ hB₁ hc₁ hA₂ hB₂ hc₂ hfA hfB]
  exact (LinearMap.congr_fun (integralRelativeConnecting_natural (n + 1) fB hfI)
    (e₁.inv.hom (integralAbsoluteToRelative (n + 2) A₁ a))).symm

private theorem integralHomologyOneContractibleCoverEquiv_natural
    [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y)) (A₁ B₁ : Set X) (A₂ B₂ : Set Y)
    [ContractibleSpace A₁] [ContractibleSpace B₁]
    [ContractibleSpace A₂] [ContractibleSpace B₂]
    (hA₁ : IsOpen A₁) (hB₁ : IsOpen B₁) (hc₁ : A₁ ∪ B₁ = univ)
    (hA₂ : IsOpen A₂) (hB₂ : IsOpen B₂) (hc₂ : A₂ ∪ B₂ = univ)
    (hfA : MapsTo f A₁ A₂) (hfB : MapsTo f B₁ B₂)
    (a : integralSingularHomology 1 X) :
    let fB := singularPairRestriction f hfB
    let hfI : MapsTo fB (subspaceIntersection A₁ B₁) (subspaceIntersection A₂ B₂) :=
      fun _ hx => hfA hx
    (integralHomologyOneContractibleCoverEquiv A₂ B₂ hA₂ hB₂ hc₂
        (integralSingularHomologyMap 1 f a)).val =
      integralSingularHomologyMap 0 (singularPairRestriction fB hfI)
        (integralHomologyOneContractibleCoverEquiv A₁ B₁ hA₁ hB₁ hc₁ a).val := by
  let fB := singularPairRestriction f hfB
  let hfI : MapsTo fB (subspaceIntersection A₁ B₁) (subspaceIntersection A₂ B₂) :=
    fun _ hx => hfA hx
  let e₁ := integralRelativeOpenExcisionIso 1 A₁ B₁ hA₁ hB₁ hc₁
  let e₂ := integralRelativeOpenExcisionIso 1 A₂ B₂ hA₂ hB₂ hc₂
  change integralRelativeConnecting 0 (subspaceIntersection A₂ B₂)
      (e₂.inv.hom (integralAbsoluteToRelative 1 A₂ (integralSingularHomologyMap 1 f a))) =
    integralSingularHomologyMap 0 (singularPairRestriction fB hfI)
      (integralRelativeConnecting 0 (subspaceIntersection A₁ B₁)
        (e₁.inv.hom (integralAbsoluteToRelative 1 A₁ a)))
  have hnat : integralAbsoluteToRelative 1 A₂ (integralSingularHomologyMap 1 f a) =
    integralRelativeHomologyMap 1 f hfA (integralAbsoluteToRelative 1 A₁ a) :=
    LinearMap.congr_fun (integralAbsoluteToRelative_natural 1 f hfA) a
  rw [hnat]
  rw [integralRelativeOpenExcisionIso_inv_natural 1 f A₁ B₁ A₂ B₂
    hA₁ hB₁ hc₁ hA₂ hB₂ hc₂ hfA hfB]
  exact (LinearMap.congr_fun (integralRelativeConnecting_natural 0 fB hfI)
    (e₁.inv.hom (integralAbsoluteToRelative 1 A₁ a))).symm

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (K : Submodule ℝ E) [K.HasOrthogonalProjection]

private def reflectionOrthogonalSphereHomeomorph {v : E} (hv : v ∈ K) :
    Metric.sphere (0 : (ℝ ∙ v)ᗮ) 1 ≃ₜ Metric.sphere (0 : (ℝ ∙ v)ᗮ) 1 :=
  (reflectionOrthogonalHyperplaneHomeomorph K hv).subtype (fun x => by
    simp only [Metric.mem_sphere, dist_zero_right]
    change (‖(x : E)‖ = 1) ↔ ‖K.reflection (x : E)‖ = 1
    rw [K.reflection.norm_map])

private theorem puncturedSpaceSphereHomotopyEquiv_reflection {v : E} (hv : v ∈ K) :
    (puncturedSpaceSphereHomotopyEquiv (ℝ ∙ v)ᗮ).toFun.comp
        (reflectionOrthogonalPunctureHomeomorph K hv) =
      ContinuousMap.comp (toContinuousMap (reflectionOrthogonalSphereHomeomorph K hv))
        (puncturedSpaceSphereHomotopyEquiv (ℝ ∙ v)ᗮ).toFun := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change ((puncturedSpaceSphereHomotopyEquiv (ℝ ∙ v)ᗮ).toFun
      (reflectionOrthogonalPunctureHomeomorph K hv x) : (ℝ ∙ v)ᗮ) =
    reflectionOrthogonalHyperplaneHomeomorph K hv
      ((puncturedSpaceSphereHomotopyEquiv (ℝ ∙ v)ᗮ).toFun x : (ℝ ∙ v)ᗮ)
  rw [puncturedSpaceSphereHomotopyEquiv_apply, puncturedSpaceSphereHomotopyEquiv_apply]
  have hnorm : ‖reflectionOrthogonalHyperplaneHomeomorph K hv x.val‖ = ‖x.val‖ :=
    K.reflection.norm_map (x.val : E)
  change ‖reflectionOrthogonalHyperplaneHomeomorph K hv x.val‖⁻¹ •
      reflectionOrthogonalHyperplaneHomeomorph K hv x.val =
    reflectionOrthogonalHyperplaneHomeomorph K hv (‖x.val‖⁻¹ • x.val)
  rw [hnorm]
  apply Subtype.ext
  exact (map_smul K.reflection ‖x.val‖⁻¹ (x.val : E)).symm

private theorem spherePoleIntersectionHomotopyEquiv_reflection
    (v : Metric.sphere (0 : E) 1) (hv : (v : E) ∈ K) :
    (spherePoleIntersectionHomotopyEquiv v).toFun.comp
        (toContinuousMap (reflectionSphereDoublePunctureHomeomorph K v hv)) =
      ContinuousMap.comp (toContinuousMap (reflectionOrthogonalSphereHomeomorph K (K.neg_mem hv)))
        (spherePoleIntersectionHomotopyEquiv v).toFun := by
  apply ContinuousMap.ext
  intro x
  have hchart := DFunLike.congr_fun (sphereDoublePunctureHomeomorph_reflection K v hv) x
  change sphereDoublePunctureHomeomorph v (reflectionSphereDoublePunctureHomeomorph K v hv x) =
    reflectionOrthogonalPunctureHomeomorph K (K.neg_mem hv)
      (sphereDoublePunctureHomeomorph v x) at hchart
  change (puncturedSpaceSphereHomotopyEquiv _).toFun
      (sphereDoublePunctureHomeomorph v (reflectionSphereDoublePunctureHomeomorph K v hv x)) =
    reflectionOrthogonalSphereHomeomorph K (K.neg_mem hv)
      ((puncturedSpaceSphereHomotopyEquiv _).toFun (sphereDoublePunctureHomeomorph v x))
  rw [hchart]
  exact DFunLike.congr_fun (puncturedSpaceSphereHomotopyEquiv_reflection K (K.neg_mem hv))
    (sphereDoublePunctureHomeomorph v x)

private theorem integralSpherePoleIntersectionHomologyEquiv_reflection (n : ℕ)
    (v : Metric.sphere (0 : E) 1) (hv : (v : E) ∈ K)
    (a : integralSingularHomology n
      (subspaceIntersection ({v}ᶜ : Set (Metric.sphere (0 : E) 1)) {-v}ᶜ)) :
    integralSingularHomologyHomotopyEquiv n (spherePoleIntersectionHomotopyEquiv v)
        (integralSingularHomologyMap n (toContinuousMap (reflectionSphereDoublePunctureHomeomorph K v hv)) a) =
      integralSingularHomologyMap n (toContinuousMap (reflectionOrthogonalSphereHomeomorph K (K.neg_mem hv)))
        (integralSingularHomologyHomotopyEquiv n (spherePoleIntersectionHomotopyEquiv v) a) := by
  have h := congrArg (integralSingularHomologyMap n)
    (spherePoleIntersectionHomotopyEquiv_reflection K v hv)
  have hleft := integralSingularHomologyMap_comp n
    (toContinuousMap (reflectionSphereDoublePunctureHomeomorph K v hv))
    (spherePoleIntersectionHomotopyEquiv v).toFun
  have hright := integralSingularHomologyMap_comp n
    (spherePoleIntersectionHomotopyEquiv v).toFun
    (toContinuousMap (reflectionOrthogonalSphereHomeomorph K (K.neg_mem hv)))
  exact LinearMap.congr_fun (hleft.symm.trans (h.trans hright)) a

private theorem integralSphereHomologyShiftEquiv_reflection (n : ℕ)
    (v : Metric.sphere (0 : E) 1) (hv : (v : E) ∈ K)
    (a : integralSingularHomology (n + 2) (Metric.sphere (0 : E) 1)) :
    integralSphereHomologyShiftEquiv n v
        (integralSingularHomologyMap (n + 2) (toContinuousMap (reflectionSphereHomeomorph K)) a) =
      integralSingularHomologyMap (n + 1) (toContinuousMap (reflectionOrthogonalSphereHomeomorph K (K.neg_mem hv)))
        (integralSphereHomologyShiftEquiv n v a) := by
  let := spherePuncture_contractible v
  let := spherePuncture_contractible (-v)
  have hfA : Set.MapsTo (toContinuousMap (reflectionSphereHomeomorph K))
      ({v}ᶜ : Set (Metric.sphere (0 : E) 1)) {v}ᶜ :=
    fun x hx => (reflectionSpherePunctureHomeomorph K v hv ⟨x, hx⟩).property
  have hfB : Set.MapsTo (toContinuousMap (reflectionSphereHomeomorph K))
      ({-v}ᶜ : Set (Metric.sphere (0 : E) 1)) {-v}ᶜ :=
    fun x hx => (reflectionSpherePunctureHomeomorph K (-v) (K.neg_mem hv) ⟨x, hx⟩).property
  let c := integralHomologyContractibleCoverEquiv n {v}ᶜ {-v}ᶜ
    isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover v)
  have hcover := integralHomologyContractibleCoverEquiv_natural n
    (toContinuousMap (reflectionSphereHomeomorph K)) {v}ᶜ {-v}ᶜ {v}ᶜ {-v}ᶜ
    isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover v)
    isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover v) hfA hfB a
  change c (integralSingularHomologyMap (n + 2) (toContinuousMap (reflectionSphereHomeomorph K)) a) =
    integralSingularHomologyMap (n + 1) (toContinuousMap (reflectionSphereDoublePunctureHomeomorph K v hv))
      (c a) at hcover
  change integralSingularHomologyHomotopyEquiv (n + 1) (spherePoleIntersectionHomotopyEquiv v)
      (c (integralSingularHomologyMap (n + 2) (toContinuousMap (reflectionSphereHomeomorph K)) a)) =
    integralSingularHomologyMap (n + 1) (toContinuousMap (reflectionOrthogonalSphereHomeomorph K (K.neg_mem hv)))
      (integralSingularHomologyHomotopyEquiv (n + 1) (spherePoleIntersectionHomotopyEquiv v) (c a))
  rw [hcover]
  exact integralSpherePoleIntersectionHomologyEquiv_reflection K (n + 1) v hv (c a)

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem integralSphereHomologyOneReducedEquiv_apply_val
    [PathConnectedSpace (Metric.sphere (0 : E) 1)]
    (v : Metric.sphere (0 : E) 1) (a : integralSingularHomology 1 (Metric.sphere (0 : E) 1)) :
    (integralSphereHomologyOneReducedEquiv v a).val =
      integralSingularHomologyMap 0 (spherePoleIntersectionHomotopyEquiv v).toFun
        (integralSphereHomologyOneKernelEquiv v a).val := rfl

variable (K : Submodule ℝ E) [K.HasOrthogonalProjection]

private theorem integralSphereHomologyOneKernelEquiv_reflection
    [PathConnectedSpace (Metric.sphere (0 : E) 1)]
    (v : Metric.sphere (0 : E) 1) (hv : (v : E) ∈ K)
    (a : integralSingularHomology 1 (Metric.sphere (0 : E) 1)) :
    (integralSphereHomologyOneKernelEquiv v
        (integralSingularHomologyMap 1 (toContinuousMap (reflectionSphereHomeomorph K)) a)).val =
      integralSingularHomologyMap 0 (toContinuousMap (reflectionSphereDoublePunctureHomeomorph K v hv))
        (integralSphereHomologyOneKernelEquiv v a).val := by
  let := spherePuncture_contractible v
  let := spherePuncture_contractible (-v)
  have hfA : Set.MapsTo (toContinuousMap (reflectionSphereHomeomorph K))
      ({v}ᶜ : Set (Metric.sphere (0 : E) 1)) {v}ᶜ :=
    fun x hx => (reflectionSpherePunctureHomeomorph K v hv ⟨x, hx⟩).property
  have hfB : Set.MapsTo (toContinuousMap (reflectionSphereHomeomorph K))
      ({-v}ᶜ : Set (Metric.sphere (0 : E) 1)) {-v}ᶜ :=
    fun x hx => (reflectionSpherePunctureHomeomorph K (-v) (K.neg_mem hv) ⟨x, hx⟩).property
  exact integralHomologyOneContractibleCoverEquiv_natural
    (toContinuousMap (reflectionSphereHomeomorph K)) {v}ᶜ {-v}ᶜ {v}ᶜ {-v}ᶜ
    isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover v)
    isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover v) hfA hfB a

private theorem integralSphereHomologyOneReducedEquiv_reflection
    [PathConnectedSpace (Metric.sphere (0 : E) 1)]
    (v : Metric.sphere (0 : E) 1) (hv : (v : E) ∈ K)
    (a : integralSingularHomology 1 (Metric.sphere (0 : E) 1)) :
    (integralSphereHomologyOneReducedEquiv v
        (integralSingularHomologyMap 1 (toContinuousMap (reflectionSphereHomeomorph K)) a)).val =
      integralSingularHomologyMap 0 (toContinuousMap (reflectionOrthogonalSphereHomeomorph K (K.neg_mem hv)))
        (integralSphereHomologyOneReducedEquiv v a).val := by
  rw [integralSphereHomologyOneReducedEquiv_apply_val,
    integralSphereHomologyOneKernelEquiv_reflection K v hv,
    integralSphereHomologyOneReducedEquiv_apply_val]
  exact integralSpherePoleIntersectionHomologyEquiv_reflection K 0 v hv
    (integralSphereHomologyOneKernelEquiv v a).val

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem starProjection_mem_orthogonal_span
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {v x : E}
    (hv : v ∈ K) (hx : x ∈ (ℝ ∙ v)ᗮ) : K.starProjection x ∈ (ℝ ∙ v)ᗮ := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  rw [← K.inner_starProjection_left_eq_right v x, Submodule.starProjection_eq_self_iff.mpr hv]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx

private theorem comap_orthogonal_span_hasOrthogonalProjection
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {v : E} (hv : v ∈ K) :
    (K.comap ((ℝ ∙ v)ᗮ).subtype).HasOrthogonalProjection := by
  constructor
  intro x
  refine ⟨⟨K.starProjection (x : E), starProjection_mem_orthogonal_span K hv x.property⟩,
    K.starProjection_apply_mem (x : E), ?_⟩
  intro y hy
  exact (Submodule.sub_starProjection_mem_orthogonal (K := K) (x : E)) (y : E) hy

private theorem starProjection_comap_orthogonal_span_apply
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {v : E} (hv : v ∈ K)
    (x : (ℝ ∙ v)ᗮ) :
    letI := comap_orthogonal_span_hasOrthogonalProjection K hv
    ((K.comap ((ℝ ∙ v)ᗮ).subtype).starProjection x : E) = K.starProjection (x : E) := by
  let := comap_orthogonal_span_hasOrthogonalProjection K hv
  have h : (K.comap ((ℝ ∙ v)ᗮ).subtype).starProjection x =
      (⟨K.starProjection (x : E), starProjection_mem_orthogonal_span K hv x.property⟩ :
        (ℝ ∙ v)ᗮ) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact K.starProjection_apply_mem (x : E)
    · intro y hy
      exact Submodule.starProjection_inner_eq_zero (x : E) (y : E) hy
  exact congrArg (fun y : (ℝ ∙ v)ᗮ => (y : E)) h

private theorem reflection_comap_orthogonal_span_apply
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {v : E} (hv : v ∈ K)
    (x : (ℝ ∙ v)ᗮ) :
    letI := comap_orthogonal_span_hasOrthogonalProjection K hv
    ((K.comap ((ℝ ∙ v)ᗮ).subtype).reflection x : E) = K.reflection (x : E) := by
  let := comap_orthogonal_span_hasOrthogonalProjection K hv
  simp only [Submodule.reflection_apply]
  change (2 : ℕ) • ((K.comap ((ℝ ∙ v)ᗮ).subtype).starProjection x : E) - (x : E) =
    (2 : ℕ) • K.starProjection (x : E) - (x : E)
  rw [starProjection_comap_orthogonal_span_apply K hv x]

private theorem finrank_comap_orthogonal_span_add_one
    (K : Submodule ℝ E) [FiniteDimensional ℝ K] {v : E} (hv : v ∈ K) (hvne : v ≠ 0) :
    Module.finrank ℝ (K.comap ((ℝ ∙ v)ᗮ).subtype) + 1 = Module.finrank ℝ K := by
  have h := Submodule.finrank_add_inf_finrank_orthogonal
    ((Submodule.span_singleton_le_iff_mem v K).mpr hv)
  rw [finrank_span_singleton hvne] at h
  have hm := Submodule.finrank_map_subtype_eq (ℝ ∙ v)ᗮ (K.comap ((ℝ ∙ v)ᗮ).subtype)
  rw [Submodule.map_comap_subtype] at hm
  rw [hm] at h
  omega

private theorem finrank_comap_orthogonal_span_codimension_one
    [FiniteDimensional ℝ E] (K : Submodule ℝ E) {v : E} (hv : v ∈ K) (hvne : v ≠ 0)
    (hK : Module.finrank ℝ K + 1 = Module.finrank ℝ E) :
    Module.finrank ℝ (K.comap ((ℝ ∙ v)ᗮ).subtype) + 1 = Module.finrank ℝ (ℝ ∙ v)ᗮ := by
  have hW := finrank_comap_orthogonal_span_add_one K hv hvne
  have hH := (ℝ ∙ v).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hvne] at hH
  omega

end

section

private theorem integralSingularHomologyMap_zero_eq_neg_of_swap
    {X : Type u} [TopologicalSpace X] (e : X ≃ Bool) (f : C(X, X))
    (hf : ∀ x, e (f x) = Bool.not (e x)) (a : integralReducedHomologyZero X) :
    integralSingularHomologyMap 0 f a.val = -a.val := by
  let p := integralZeroChainClass (integralVertexChain (e.symm false))
  let q := integralZeroChainClass (integralVertexChain (e.symm true))
  let s : ℤ →ₗ[ℤ] integralSingularHomology 0 X :=
    LinearMap.toSpanSingleton ℤ _ (p + q)
  have hvertex (x : X) :
      integralSingularHomologyMap 0 f (integralZeroChainClass (integralVertexChain x)) +
        integralZeroChainClass (integralVertexChain x) = p + q := by
    rw [integralZeroChainClass_map, integralVertexChain_map]
    obtain ⟨b, rfl⟩ := e.symm.surjective x
    have hfb : f (e.symm b) = e.symm (Bool.not b) := by
      apply e.injective
      simpa only [Equiv.apply_symm_apply] using hf (e.symm b)
    rw [hfb]
    cases b
    · exact add_comm _ _
    · rfl
  have hfactor :
      ((integralSingularHomologyMap 0 f + LinearMap.id).comp integralZeroChainClass) =
        (s.comp integralZeroAugmentation).comp integralZeroChainClass := by
    apply (integralSingularChainBasis 0 X).ext
    intro σ
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      integralSingularChainBasis_apply]
    rw [integralSimplexChain_zero_vertex, integralZeroAugmentation_vertex]
    simpa only [s, LinearMap.toSpanSingleton_apply_one] using
      hvertex (TopCat.toSSetObj₀Equiv σ)
  obtain ⟨c, hc⟩ := integralZeroChainClass_surjective a.val
  have hzero : integralZeroAugmentation a.val = 0 := a.property
  have heq : integralSingularHomologyMap 0 f a.val + a.val = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      hc, hzero, map_zero] using LinearMap.congr_fun hfactor c
  exact eq_neg_of_add_eq_zero_left heq

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def unitSphereNegation : C(sphere (0 : E) 1, sphere (0 : E) 1) :=
  ⟨fun x => -x, by fun_prop⟩

private theorem integralReducedZeroMap_oneDimSphere_neg
    (hd : finrank ℝ E = 1)
    (a : integralReducedHomologyZero (sphere (0 : E) 1)) :
    integralSingularHomologyMap 0 (unitSphereNegation (E := E)) a.val = -a.val := by
  let := Module.nontrivial_of_finrank_pos (show 0 < finrank ℝ E by omega)
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0)).mpr
    (show (0 : ℝ) ≤ 1 by norm_num)
  let e := oneDimUnitSphereEquivBool hd (⟨v, hv⟩ : sphere (0 : E) 1)
  apply integralSingularHomologyMap_zero_eq_neg_of_swap e unitSphereNegation _ a
  intro x
  obtain ⟨b, rfl⟩ := e.symm.surjective x
  have hneg : -(e.symm b) = e.symm (Bool.not b) := by
    change -(if b then -(⟨v, hv⟩ : sphere (0 : E) 1) else ⟨v, hv⟩) =
      if Bool.not b then -(⟨v, hv⟩ : sphere (0 : E) 1) else ⟨v, hv⟩
    cases b <;> simp
  change e (-(e.symm b)) = Bool.not (e (e.symm b))
  rw [hneg, e.apply_symm_apply, e.apply_symm_apply]

end

section

private theorem exists_unitSpherePoint_mem_submodule
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) (hK : 0 < finrank ℝ K) :
    ∃ v : sphere (0 : E) 1, (v : E) ∈ K := by
  let w := unitSpherePointOfFinrankPos (E := K) hK
  refine ⟨⟨w.val.val, ?_⟩, w.val.property⟩
  rw [mem_sphere, dist_zero_right]
  exact norm_eq_of_mem_sphere w

private theorem reflectionOrthogonalSphereHomeomorph_eq_native
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {v : E} (hv : v ∈ K) :
    letI := comap_orthogonal_span_hasOrthogonalProjection K hv
    reflectionOrthogonalSphereHomeomorph K hv =
      reflectionSphereHomeomorph (K.comap ((ℝ ∙ v)ᗮ).subtype) := by
  let := comap_orthogonal_span_hasOrthogonalProjection K hv
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  exact (reflection_comap_orthogonal_span_apply K hv x.val).symm

private theorem reflectionSphereHomeomorph_bot_eq_neg
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    toContinuousMap (reflectionSphereHomeomorph (⊥ : Submodule ℝ E)) =
      unitSphereNegation (E := E) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun f : E ≃ₗᵢ[ℝ] E => f (x : E)) Submodule.reflection_bot

private theorem integralReducedZeroMap_reflection_of_finrank_one
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : finrank ℝ E = 1) (K : Submodule ℝ E)
    (hK : finrank ℝ K + 1 = finrank ℝ E)
    (a : integralReducedHomologyZero (sphere (0 : E) 1)) :
    integralSingularHomologyMap 0
      (toContinuousMap (reflectionSphereHomeomorph K)) a.val = -a.val := by
  have hKbot : K = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rw [hKbot, reflectionSphereHomeomorph_bot_eq_neg]
  exact integralReducedZeroMap_oneDimSphere_neg hd a

private theorem integralSphereTopHomologyMap_reflection (n : ℕ) (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : finrank ℝ E = n + 2) (K : Submodule ℝ E)
    (hK : finrank ℝ K + 1 = finrank ℝ E)
    (a : integralSingularHomology (n + 1) (sphere (0 : E) 1)) :
    integralSingularHomologyMap (n + 1)
      (toContinuousMap (reflectionSphereHomeomorph K)) a = -a := by
  induction n generalizing E with
  | zero =>
      obtain ⟨v, hv⟩ := exists_unitSpherePoint_mem_submodule K (by omega)
      let := unitSphere_pathConnected_of_finrank (E := E) (by omega)
      let H := (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ
      let L := K.comap H.subtype
      have hdH : finrank ℝ H = 1 := unitSpherePoleHyperplane_finrank 1 hd (-v)
      have hvne : ((-v : sphere (0 : E) 1) : E) ≠ 0 := by
        intro hzero
        have hn := norm_eq_of_mem_sphere (-v)
        rw [hzero, norm_zero] at hn
        norm_num at hn
      have hL : finrank ℝ L + 1 = finrank ℝ H :=
        finrank_comap_orthogonal_span_codimension_one K (K.neg_mem hv) hvne hK
      let e := integralSphereHomologyOneReducedEquiv v
      apply e.injective
      apply Subtype.ext
      change (e (integralSingularHomologyMap 1
          (toContinuousMap (reflectionSphereHomeomorph K)) a)).val =
        (e (-a)).val
      rw [map_neg]
      change (e (integralSingularHomologyMap 1
          (toContinuousMap (reflectionSphereHomeomorph K)) a)).val =
        -(e a).val
      rw [integralSphereHomologyOneReducedEquiv_reflection K v hv,
        reflectionOrthogonalSphereHomeomorph_eq_native K (K.neg_mem hv)]
      exact integralReducedZeroMap_reflection_of_finrank_one hdH L hL (e a)
  | succ n ih =>
      obtain ⟨v, hv⟩ := exists_unitSpherePoint_mem_submodule K (by omega)
      let H := (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ
      let L := K.comap H.subtype
      have hdH : finrank ℝ H = n + 2 :=
        unitSpherePoleHyperplane_finrank (n + 2) (by omega) (-v)
      have hvne : ((-v : sphere (0 : E) 1) : E) ≠ 0 := by
        intro hzero
        have hn := norm_eq_of_mem_sphere (-v)
        rw [hzero, norm_zero] at hn
        norm_num at hn
      have hL : finrank ℝ L + 1 = finrank ℝ H :=
        finrank_comap_orthogonal_span_codimension_one K (K.neg_mem hv) hvne hK
      let e := integralSphereHomologyShiftEquiv n v
      apply e.injective
      rw [map_neg]
      change integralSphereHomologyShiftEquiv n v
          (integralSingularHomologyMap (n + 2)
            (toContinuousMap (reflectionSphereHomeomorph K)) a) = -e a
      rw [integralSphereHomologyShiftEquiv_reflection K n v hv,
        reflectionOrthogonalSphereHomeomorph_eq_native K (K.neg_mem hv)]
      exact ih H hdH L hL (e a)

end

section

private theorem reflection_mapsTo_pointComplement
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] :
    MapsTo (toContinuousMap K.reflection)
      ({0}ᶜ : Set E) ({0}ᶜ : Set E) := by
  intro x hx
  change K.reflection x ≠ 0
  change x ≠ 0 at hx
  exact fun h => hx (K.reflection.injective (h.trans (map_zero K.reflection).symm))

private theorem puncturedSpaceSphereHomotopyEquiv_reflection_ambient
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] :
    (puncturedSpaceSphereHomotopyEquiv E).toFun.comp
        (singularPairRestriction (toContinuousMap K.reflection)
          (reflection_mapsTo_pointComplement K)) =
      (toContinuousMap (reflectionSphereHomeomorph K)).comp
        (puncturedSpaceSphereHomotopyEquiv E).toFun := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change ((puncturedSpaceSphereHomotopyEquiv E).toFun
      (singularPairRestriction (toContinuousMap K.reflection)
        (reflection_mapsTo_pointComplement K) x) : E) =
    K.reflection ((puncturedSpaceSphereHomotopyEquiv E).toFun x : E)
  rw [puncturedSpaceSphereHomotopyEquiv_apply, puncturedSpaceSphereHomotopyEquiv_apply]
  change ‖K.reflection (x : E)‖⁻¹ • K.reflection (x : E) =
    K.reflection (‖(x : E)‖⁻¹ • (x : E))
  rw [K.reflection.norm_map, map_smul]

private theorem integralPuncturedSpaceSphereHomologyEquiv_reflection
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (n : ℕ)
    (a : integralSingularHomology n ({0}ᶜ : Set E)) :
    integralPuncturedSpaceSphereHomologyEquiv E n
        (integralSingularHomologyMap n
          (singularPairRestriction (toContinuousMap K.reflection)
            (reflection_mapsTo_pointComplement K)) a) =
      integralSingularHomologyMap n
        (toContinuousMap (reflectionSphereHomeomorph K))
        (integralPuncturedSpaceSphereHomologyEquiv E n a) := by
  have h := congrArg (integralSingularHomologyMap n)
    (puncturedSpaceSphereHomotopyEquiv_reflection_ambient K)
  rw [integralSingularHomologyMap_comp, integralSingularHomologyMap_comp] at h
  exact LinearMap.congr_fun h a

private theorem integralRelativeConnecting_injective_of_contractible
    {X : Type u} [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) (A : Set X) :
    Function.Injective (integralRelativeConnecting n A) := by
  cases n with
  | zero => exact integralRelativeConnecting_zero_injective A
  | succ n => exact (integralRelativeConnectingEquivOfContractible (n + 1) (by omega) A).injective

private theorem integralLocalTopHomologyMap_reflection (n : ℕ) (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : finrank ℝ E = n + 1) (K : Submodule ℝ E)
    (hK : finrank ℝ K + 1 = finrank ℝ E)
    (a : integralRelativeHomology (n + 1) ({0}ᶜ : Set E)) :
    integralRelativeHomologyMap (n + 1) (toContinuousMap K.reflection)
      (reflection_mapsTo_pointComplement K) a = -a := by
  apply integralRelativeConnecting_injective_of_contractible n ({0}ᶜ : Set E)
  rw [map_neg]
  have hnat : integralRelativeConnecting n ({0}ᶜ : Set E)
      (integralRelativeHomologyMap (n + 1) (toContinuousMap K.reflection)
        (reflection_mapsTo_pointComplement K) a) =
      integralSingularHomologyMap n
        (singularPairRestriction (toContinuousMap K.reflection)
          (reflection_mapsTo_pointComplement K))
        (integralRelativeConnecting n ({0}ᶜ : Set E) a) :=
    (LinearMap.congr_fun (integralRelativeConnecting_natural n
        (toContinuousMap K.reflection)
        (reflection_mapsTo_pointComplement K)) a).symm
  rw [hnat]
  apply (integralPuncturedSpaceSphereHomologyEquiv E n).injective
  rw [map_neg, integralPuncturedSpaceSphereHomologyEquiv_reflection K n]
  cases n with
  | zero =>
      let b := integralRelativeConnectingZeroKernelEquiv ({0}ᶜ : Set E) a
      let c := integralZeroMapKernelReducedEquiv (singularSubspaceInclusion ({0}ᶜ : Set E)) b
      let d := integralReducedZeroHomotopyEquiv (puncturedSpaceSphereHomotopyEquiv E) c
      exact integralReducedZeroMap_reflection_of_finrank_one hd K hK d
  | succ n =>
      exact integralSphereTopHomologyMap_reflection n E hd K hK
        (integralPuncturedSpaceSphereHomologyEquiv E (n + 1)
          (integralRelativeConnecting (n + 1) ({0}ᶜ : Set E) a))

end

section

private theorem integralRelativeHomologyMap_transvection
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) (v : E) (hv : ℓ v = 0) (n : ℕ) :
    let A := ContinuousLinearMap.id ℝ E + ℓ.smulRight v
    let f : C(E, E) := ⟨A, A.continuous⟩
    ∃ hp : MapsTo f ({0}ᶜ : Set E) ({0}ᶜ : Set E),
      integralRelativeHomologyMap n f hp = LinearMap.id := by
  let A := ContinuousLinearMap.id ℝ E + ℓ.smulRight v
  let f : C(E, E) := ⟨A, A.continuous⟩
  let U : Set E := {0}ᶜ
  have havoid (t : unitInterval) (x : U) :
      (x : E) + ℓ (x : E) • ((t : ℝ) • v) ≠ 0 := by
    intro h
    have hℓ : ℓ (x : E) = 0 := by
      have hh := congrArg ℓ h
      simpa only [map_add, map_smul, hv, smul_zero, add_zero, map_zero] using hh
    apply x.property
    change (x : E) = 0
    simpa only [hℓ, zero_smul, add_zero] using h
  have hp : MapsTo f U U := by
    intro x hx
    simpa [f, A, U] using havoid 1 ⟨x, hx⟩
  refine ⟨hp, ?_⟩
  let H : (singularPairRestriction (ContinuousMap.id E) (fun _ hx => hx)).Homotopy
      (singularPairRestriction f hp) :=
    { toFun := fun p => ⟨(p.2 : E) + ℓ (p.2 : E) • ((p.1 : ℝ) • v), havoid p.1 p.2⟩
      continuous_toFun := by
        have hx : Continuous (fun p : unitInterval × U => (p.2 : E)) :=
          continuous_subtype_val.comp continuous_snd
        have ht : Continuous (fun p : unitInterval × U => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        exact (hx.add ((ℓ.continuous.comp hx).smul (ht.smul continuous_const))).subtype_mk _
      map_zero_left := by
        intro x
        apply Subtype.ext
        simp [singularPairRestriction]
      map_one_left := by
        intro x
        apply Subtype.ext
        simp [singularPairRestriction, f, A] }
  have heq : integralRelativeHomologyMap n f hp =
      integralRelativeHomologyMap n (ContinuousMap.id E) (fun _ hx => hx) := by
    cases n with
    | zero =>
      exact integralRelativeHomologyMap_zero_eq_of_joined f (ContinuousMap.id E) U U hp
        (fun _ hx => hx) (fun _ => ⟨PathConnectedSpace.somePath _ _⟩)
    | succ n =>
      let := integralSingularHomology_subsingleton_of_contractible (n + 1) (by omega) E
      exact (integralRelativeHomologyMap_eq_of_restriction_homotopic n
        (ContinuousMap.id E) f U U (fun _ hx => hx) hp ⟨H⟩).symm
  exact heq.trans (integralRelativeHomologyMap_id n U)

end

section

variable {ι : Type w} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private def matrixContinuousMap (M : Matrix ι ι ℝ) : C(ι → ℝ, ι → ℝ) :=
  ⟨M.mulVecLin, M.mulVecLin.continuous_of_finiteDimensional⟩

private theorem matrixContinuousMap_one :
    matrixContinuousMap (1 : Matrix ι ι ℝ) = ContinuousMap.id (ι → ℝ) := by
  apply ContinuousMap.ext
  intro x
  exact Matrix.one_mulVec x

omit [DecidableEq ι] in
private theorem matrixContinuousMap_mul (A B : Matrix ι ι ℝ) :
    matrixContinuousMap (A * B) = (matrixContinuousMap A).comp (matrixContinuousMap B) := by
  apply ContinuousMap.ext
  intro x
  exact (Matrix.mulVec_mulVec x A B).symm

private theorem matrixContinuousMap_mapsTo_puncture (M : Matrix ι ι ℝ)
    (hM : M.det ≠ 0) :
    MapsTo (matrixContinuousMap M) ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ)) := by
  have hi : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM))
  intro x hx
  change x ≠ 0 at hx
  change M.mulVec x ≠ 0
  intro hz
  exact hx (hi (hz.trans (Matrix.mulVec_zero M).symm))

private theorem transvection_toContinuousLinearMap (i j : ι) (c : ℝ) :
    (Matrix.transvection i j c).mulVecLin.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (ι → ℝ) +
        (ContinuousLinearMap.proj j).smulRight (Pi.single i c) := by
  apply ContinuousLinearMap.ext
  intro x
  change (Matrix.transvection i j c).mulVec x = x + x j • Pi.single i c
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec_eq]
  congr 1
  ext k
  by_cases hk : k = i
  · subst k
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    exact mul_comm c (x j)
  · simp only [Pi.smul_apply, Pi.single_eq_of_ne hk, smul_zero]

private theorem integralRelativeHomologyMap_matrix_transvection
    (i j : ι) (hij : i ≠ j) (c : ℝ) :
    ∃ hp : MapsTo (matrixContinuousMap (Matrix.transvection i j c))
        ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ)),
      ∀ n : ℕ, integralRelativeHomologyMap n
        (matrixContinuousMap (Matrix.transvection i j c)) hp = LinearMap.id := by
  let ℓ : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let v : ι → ℝ := Pi.single i c
  have hv : ℓ v = 0 := by
    change (Pi.single i c : ι → ℝ) j = 0
    simp only [Pi.single_eq_of_ne hij.symm]
  let A := ContinuousLinearMap.id ℝ (ι → ℝ) + ℓ.smulRight v
  let f : C(ι → ℝ, ι → ℝ) := ⟨A, A.continuous⟩
  have he : matrixContinuousMap (Matrix.transvection i j c) = f := by
    apply ContinuousMap.ext
    intro x
    exact congrArg (fun L : (ι → ℝ) →L[ℝ] (ι → ℝ) => L x)
      (transvection_toContinuousLinearMap i j c)
  rw [he]
  obtain ⟨hp, _⟩ := integralRelativeHomologyMap_transvection ℓ v hv 0
  exact ⟨hp, fun n => (integralRelativeHomologyMap_transvection ℓ v hv n).choose_spec⟩

private theorem integralRelativeHomologyMap_matrix_transvection_prod
    (L : List (Matrix.TransvectionStruct ι ℝ)) :
    ∃ hp : MapsTo (matrixContinuousMap (L.map Matrix.TransvectionStruct.toMatrix).prod)
        ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ)),
      ∀ n : ℕ, integralRelativeHomologyMap n
        (matrixContinuousMap (L.map Matrix.TransvectionStruct.toMatrix).prod) hp =
          LinearMap.id := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, matrixContinuousMap_one]
    exact ⟨fun _ hx => hx, fun n => integralRelativeHomologyMap_id n _⟩
  | cons t L hL =>
    obtain ⟨hpL, hLmap⟩ := hL
    obtain ⟨hpt, htmap⟩ := integralRelativeHomologyMap_matrix_transvection t.i t.j t.hij t.c
    change MapsTo (matrixContinuousMap t.toMatrix)
      ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ)) at hpt
    change ∀ n : ℕ, integralRelativeHomologyMap n (matrixContinuousMap t.toMatrix) hpt =
      LinearMap.id at htmap
    simp only [List.map_cons, List.prod_cons, matrixContinuousMap_mul]
    refine ⟨hpt.comp hpL, ?_⟩
    intro n
    rw [integralRelativeHomologyMap_comp n _ _ hpL hpt, hLmap n, htmap n]
    rfl

private theorem exists_diagonal_integralRelativeHomologyMap_eq_matrix
    (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) :
    ∃ D : ι → ℝ, (Matrix.diagonal D).det = M.det ∧
      ∃ (hpM : MapsTo (matrixContinuousMap M)
          ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ)))
        (hpD : MapsTo (matrixContinuousMap (Matrix.diagonal D))
          ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ))),
        ∀ n : ℕ, integralRelativeHomologyMap n (matrixContinuousMap M) hpM =
          integralRelativeHomologyMap n (matrixContinuousMap (Matrix.diagonal D)) hpD := by
  obtain ⟨L, R, D, hfactor⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hdet : (Matrix.diagonal D).det = M.det := by
    rw [hfactor]
    simp only [Matrix.det_mul, Matrix.TransvectionStruct.det_toMatrix_prod, one_mul, mul_one]
  have hpM := matrixContinuousMap_mapsTo_puncture M hM
  have hpD := matrixContinuousMap_mapsTo_puncture (Matrix.diagonal D) (hdet.trans_ne hM)
  obtain ⟨hpL, hL⟩ := integralRelativeHomologyMap_matrix_transvection_prod L
  obtain ⟨hpR, hR⟩ := integralRelativeHomologyMap_matrix_transvection_prod R
  refine ⟨D, hdet, hpM, hpD, ?_⟩
  intro n
  have he : matrixContinuousMap M =
      ((matrixContinuousMap (L.map Matrix.TransvectionStruct.toMatrix).prod).comp
        (matrixContinuousMap (Matrix.diagonal D))).comp
          (matrixContinuousMap (R.map Matrix.TransvectionStruct.toMatrix).prod) := by
    rw [hfactor, matrixContinuousMap_mul, matrixContinuousMap_mul]
  have hcomp : integralRelativeHomologyMap n
      (((matrixContinuousMap (L.map Matrix.TransvectionStruct.toMatrix).prod).comp
        (matrixContinuousMap (Matrix.diagonal D))).comp
          (matrixContinuousMap (R.map Matrix.TransvectionStruct.toMatrix).prod))
      ((hpL.comp hpD).comp hpR) =
      integralRelativeHomologyMap n (matrixContinuousMap (Matrix.diagonal D)) hpD := by
    rw [integralRelativeHomologyMap_comp n
      (matrixContinuousMap (R.map Matrix.TransvectionStruct.toMatrix).prod)
      ((matrixContinuousMap (L.map Matrix.TransvectionStruct.toMatrix).prod).comp
        (matrixContinuousMap (Matrix.diagonal D))) hpR (hpL.comp hpD),
      integralRelativeHomologyMap_comp n (matrixContinuousMap (Matrix.diagonal D))
        (matrixContinuousMap (L.map Matrix.TransvectionStruct.toMatrix).prod) hpD hpL,
      hL n, hR n]
    rfl
  simpa only [← he] using hcomp

end

section

variable {κ : Type z} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
private def coordinateReflectionMatrix (i : κ) : Matrix κ κ ℝ :=
  Matrix.diagonal (fun j => if j = i then -1 else 1)

private theorem coordinate_reflection_det (i : κ) :
    (coordinateReflectionMatrix i).det = -1 := by
  rw [coordinateReflectionMatrix, Matrix.det_diagonal]
  exact Fintype.prod_ite_eq' i (fun _ => (-1 : ℝ))

private theorem coordinate_reflection_list_prod (L : List κ) (hL : L.Nodup) :
    (L.map coordinateReflectionMatrix).prod =
      Matrix.diagonal (fun j => if j ∈ L then (-1 : ℝ) else 1) := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ↓reduceIte,
      Matrix.diagonal_one]
  | cons i L ih =>
      obtain ⟨hi, hL⟩ := List.nodup_cons.mp hL
      rw [List.map_cons, List.prod_cons, ih hL, coordinateReflectionMatrix,
        Matrix.diagonal_mul_diagonal]
      apply congrArg Matrix.diagonal
      funext j
      by_cases hj : j = i
      · subst j
        simp only [↓reduceIte, hi, List.mem_cons, true_or, mul_one]
      · simp only [hj, List.mem_cons, false_or, ↓reduceIte, one_mul]

private theorem coordinate_reflection_list_det (L : List κ) :
    (L.map coordinateReflectionMatrix).prod.det = (-1 : ℝ) ^ L.length := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil, Matrix.det_one, List.length_nil, pow_zero]
  | cons i L ih =>
      rw [List.map_cons, List.prod_cons, Matrix.det_mul, coordinate_reflection_det, ih,
        List.length_cons, pow_succ']

private theorem coordinate_reflection_list_map (L : List κ) :
    matrixContinuousMap (L.map coordinateReflectionMatrix).prod =
      L.foldr (fun i f => (matrixContinuousMap (coordinateReflectionMatrix i)).comp f)
        (ContinuousMap.id (κ → ℝ)) := by
  induction L with
  | nil => exact matrixContinuousMap_one
  | cons i L ih =>
      rw [List.map_cons, List.prod_cons, matrixContinuousMap_mul, List.foldr_cons, ih]

private theorem diagonal_eq_abs_mul_reflections (D : κ → ℝ) (L : List κ)
    (hL : L.Nodup) (hm : ∀ i, i ∈ L ↔ D i < 0) :
    Matrix.diagonal D = Matrix.diagonal (fun i => |D i|) *
      (L.map coordinateReflectionMatrix).prod := by
  rw [coordinate_reflection_list_prod L hL, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : D i < 0
  · simp only [(hm i).mpr hi, ↓reduceIte, abs_of_neg hi, mul_neg_one, neg_neg]
  · simp only [show i ∉ L from fun h => hi ((hm i).mp h), ↓reduceIte,
      abs_of_nonneg (le_of_not_gt hi), mul_one]

private theorem exists_diagonal_abs_reflection_factorization
    (D : κ → ℝ) (hD : (Matrix.diagonal D).det ≠ 0) :
    (∀ i, 0 < |D i|) ∧
      ∃ L : List κ, L.Nodup ∧ (∀ i, i ∈ L ↔ D i < 0) ∧
        Matrix.diagonal D = Matrix.diagonal (fun i => |D i|) *
          (L.map coordinateReflectionMatrix).prod ∧
        matrixContinuousMap (Matrix.diagonal D) =
          (matrixContinuousMap (Matrix.diagonal (fun i => |D i|))).comp
            (L.foldr
              (fun i f => (matrixContinuousMap (coordinateReflectionMatrix i)).comp f)
              (ContinuousMap.id (κ → ℝ))) ∧
        (Matrix.diagonal D).det =
          (∏ i, |D i|) * (-1 : ℝ) ^ L.length := by
  have hn : (∏ i, D i) ≠ 0 := by
    simpa only [Matrix.det_diagonal] using hD
  have hpos (i : κ) : 0 < |D i| :=
    abs_pos.mpr (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i))
  let L := (Finset.univ.filter (fun i => D i < 0)).toList
  have hL : L.Nodup := Finset.nodup_toList _
  have hm (i : κ) : i ∈ L ↔ D i < 0 := by
    simp only [L, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmatrix := diagonal_eq_abs_mul_reflections D L hL hm
  refine ⟨hpos, L, hL, hm, hmatrix, ?_, ?_⟩
  · rw [hmatrix, matrixContinuousMap_mul, coordinate_reflection_list_map]
  · rw [hmatrix, Matrix.det_mul, Matrix.det_diagonal, coordinate_reflection_list_det]

end

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

private theorem euclidean_coordinate_reflection_apply
    (i : ι) (x : EuclideanSpace ℝ ι) (j : ι) :
    ((ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.reflection x) j =
      if j = i then -x j else x j := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.norm_single,
    norm_one, one_pow, div_one, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul, nsmul_eq_mul]
  split_ifs with hj
  · subst j
    ring
  · ring

private theorem coordinateReflectionMatrix_conj_eq_reflection (i : ι) :
    (EuclideanSpace.equiv ι ℝ).symm.conjContinuousAlgEquiv
        (coordinateReflectionMatrix i).mulVecLin.toContinuousLinearMap =
      ((ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.reflection.toContinuousLinearEquiv).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro j
  change (coordinateReflectionMatrix i).mulVec (fun k => x k) j =
    ((ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.reflection x) j
  rw [coordinateReflectionMatrix, Matrix.mulVec_diagonal,
    euclidean_coordinate_reflection_apply]
  split_ifs <;> simp only [neg_one_mul, one_mul]

private theorem euclidean_coordinate_hyperplane_codimension_one (i : ι) :
    finrank ℝ (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ + 1 =
      finrank ℝ (EuclideanSpace ℝ ι) := by
  have hi : EuclideanSpace.single i (1 : ℝ) ≠ 0 := by
    intro hzero
    have h := congrArg (fun x : EuclideanSpace ℝ ι => x i) hzero
    simp only [PiLp.single_eq_same, PiLp.zero_apply, one_ne_zero] at h
  have h := (ℝ ∙ EuclideanSpace.single i (1 : ℝ)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hi] at h
  omega

end

section

private theorem integralRelativeHomologyMap_conjContinuousAlgEquiv
    {E F : Type v} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] [TopologicalSpace E] [TopologicalSpace F]
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    [ContinuousConstSMul ℝ E] [ContinuousConstSMul ℝ F]
    (e : E ≃L[ℝ] F) (A : E →L[ℝ] E)
    (hf : MapsTo (⟨A, A.continuous⟩ : C(E, E)) ({0}ᶜ : Set E) ({0}ᶜ : Set E)) (n : ℕ) :
    let g : C(F, F) := ⟨e.conjContinuousAlgEquiv A, (e.conjContinuousAlgEquiv A).continuous⟩
    ∃ (he : MapsTo e ({0}ᶜ : Set E) ({0}ᶜ : Set F))
      (he' : MapsTo e.symm ({0}ᶜ : Set F) ({0}ᶜ : Set E))
      (hg : MapsTo g ({0}ᶜ : Set F) ({0}ᶜ : Set F)),
      let I := integralRelativeHomologyHomeomorphIso n e.toHomeomorph {0}ᶜ {0}ᶜ he he'
      integralRelativeHomologyMap n g hg =
        I.hom.hom.comp ((integralRelativeHomologyMap n ⟨A, A.continuous⟩ hf).comp I.inv.hom) ∧
      ∀ s : ℤ, integralRelativeHomologyMap n ⟨A, A.continuous⟩ hf = s • LinearMap.id →
        integralRelativeHomologyMap n g hg = s • LinearMap.id := by
  let f : C(E, E) := ⟨A, A.continuous⟩
  let g : C(F, F) := ⟨e.conjContinuousAlgEquiv A, (e.conjContinuousAlgEquiv A).continuous⟩
  have he : MapsTo e ({0}ᶜ : Set E) ({0}ᶜ : Set F) := by
    intro x hx
    change x ≠ 0 at hx
    change e x ≠ 0
    exact fun h => hx (e.map_eq_zero_iff.mp h)
  have he' : MapsTo e.symm ({0}ᶜ : Set F) ({0}ᶜ : Set E) := by
    intro y hy
    change y ≠ 0 at hy
    change e.symm y ≠ 0
    exact fun h => hy (e.symm.map_eq_zero_iff.mp h)
  have hg : MapsTo g ({0}ᶜ : Set F) ({0}ᶜ : Set F) := he.comp (hf.comp he')
  let I := integralRelativeHomologyHomeomorphIso n e.toHomeomorph {0}ᶜ {0}ᶜ he he'
  have hconj : integralRelativeHomologyMap n g hg =
      I.hom.hom.comp ((integralRelativeHomologyMap n f hf).comp I.inv.hom) := by
    change integralRelativeHomologyMap n
      ((⟨e, e.continuous⟩ : C(E, F)).comp
        (f.comp (⟨e.symm, e.symm.continuous⟩ : C(F, E)))) (he.comp (hf.comp he')) =
      (integralRelativeHomologyMap n ⟨e, e.continuous⟩ he).comp
        ((integralRelativeHomologyMap n f hf).comp
          (integralRelativeHomologyMap n ⟨e.symm, e.symm.continuous⟩ he'))
    rw [integralRelativeHomologyMap_comp n
      (f.comp (⟨e.symm, e.symm.continuous⟩ : C(F, E)))
      (⟨e, e.continuous⟩ : C(E, F)) (hf.comp he') he,
      integralRelativeHomologyMap_comp n (⟨e.symm, e.symm.continuous⟩ : C(F, E)) f he' hf]
  have hcancel : I.hom.hom.comp I.inv.hom = LinearMap.id :=
    congrArg (fun k => k.hom) I.inv_hom_id
  refine ⟨he, he', hg, hconj, ?_⟩
  intro s hs
  change integralRelativeHomologyMap n f hf = s • LinearMap.id at hs
  rw [hconj, hs]
  apply LinearMap.ext
  intro x
  change I.hom.hom (s • I.inv.hom x) = s • x
  exact (map_zsmul I.hom.hom.toAddMonoidHom s (I.inv.hom x)).trans
    (congrArg (fun y => s • y) (DFunLike.congr_fun hcancel x))

end

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

private theorem coordinate_reflection_mapsTo_puncture (i : ι) :
    MapsTo (matrixContinuousMap (coordinateReflectionMatrix i))
      ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ)) :=
  matrixContinuousMap_mapsTo_puncture (coordinateReflectionMatrix i)
    (by rw [coordinate_reflection_det]; norm_num)

private theorem integralRelativeHomologyMap_coordinate_reflection (i : ι) :
    integralRelativeHomologyMap (Fintype.card ι)
      (matrixContinuousMap (coordinateReflectionMatrix i))
      (coordinate_reflection_mapsTo_puncture i) = -LinearMap.id := by
  let E := EuclideanSpace ℝ ι
  let K : Submodule ℝ E := (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ
  let R := K.reflection.toContinuousLinearEquiv.toContinuousLinearMap
  let e := EuclideanSpace.equiv ι ℝ
  let A := (coordinateReflectionMatrix i).mulVecLin.toContinuousLinearMap
  have hforward : e.symm.conjContinuousAlgEquiv A = R :=
    coordinateReflectionMatrix_conj_eq_reflection i
  have hback : e.conjContinuousAlgEquiv R = A := by
    calc
      e.conjContinuousAlgEquiv R =
          e.conjContinuousAlgEquiv (e.symm.conjContinuousAlgEquiv A) :=
        congrArg e.conjContinuousAlgEquiv hforward.symm
      _ = A := by
        rw [← ContinuousLinearEquiv.symm_conjContinuousAlgEquiv]
        exact e.conjContinuousAlgEquiv.apply_symm_apply A
  have hdim : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdim)
  have hR : integralRelativeHomologyMap (Fintype.card ι)
      (⟨R, R.continuous⟩ : C(E, E)) (reflection_mapsTo_pointComplement K) =
        (-1 : ℤ) • LinearMap.id := by
    rw [hn, neg_one_zsmul]
    apply LinearMap.ext
    intro a
    change integralRelativeHomologyMap (n + 1) (toContinuousMap K.reflection)
      (reflection_mapsTo_pointComplement K) a = -a
    exact integralLocalTopHomologyMap_reflection n E (by simpa only [E, finrank_euclideanSpace] using hn)
      K (euclidean_coordinate_hyperplane_codimension_one i) a
  obtain ⟨_, _, _, _, hscalar⟩ := integralRelativeHomologyMap_conjContinuousAlgEquiv
    e R (reflection_mapsTo_pointComplement K) (Fintype.card ι)
  let g : C(ι → ℝ, ι → ℝ) := ⟨e.conjContinuousAlgEquiv R, (e.conjContinuousAlgEquiv R).continuous⟩
  have hgmap : g = matrixContinuousMap (coordinateReflectionMatrix i) := by
    apply ContinuousMap.ext
    intro x
    exact congrArg (fun f : (ι → ℝ) →L[ℝ] (ι → ℝ) => f x) hback
  have hresult : ∀ hp : MapsTo g ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ)),
      integralRelativeHomologyMap (Fintype.card ι) g hp = -LinearMap.id := by
    intro hp
    simpa only [neg_one_zsmul] using hscalar (-1) hR
  rw [hgmap] at hresult
  exact hresult (coordinate_reflection_mapsTo_puncture i)

end

section

private theorem integralRelativeHomologyMap_positive_diagonal
    {κ : Type z} [Fintype κ] [DecidableEq κ]
    (D : κ → ℝ) (hD : ∀ i, 0 < D i) :
    ∃ hp : MapsTo (matrixContinuousMap (Matrix.diagonal D))
        ({0}ᶜ : Set (κ → ℝ)) ({0}ᶜ : Set (κ → ℝ)),
      ∀ n : ℕ, integralRelativeHomologyMap n
        (matrixContinuousMap (Matrix.diagonal D)) hp = LinearMap.id := by
  let f := matrixContinuousMap (Matrix.diagonal D)
  let U : Set (κ → ℝ) := {0}ᶜ
  let a : unitInterval → κ → ℝ := fun t i => 1 - (t : ℝ) + (t : ℝ) * D i
  have ha (t : unitInterval) (i : κ) : 0 < a t i := by
    by_cases ht : (t : ℝ) = 0
    · simp only [a, ht, sub_zero, zero_mul, add_zero, zero_lt_one]
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
      exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos htpos (hD i))
  have havoid (t : unitInterval) (x : U) :
      (fun i => a t i * (x : κ → ℝ) i) ≠ 0 := by
    intro h
    apply x.property
    change (x : κ → ℝ) = 0
    funext i
    have hi : a t i * (x : κ → ℝ) i = 0 := congrFun h i
    exact (mul_eq_zero.mp hi).resolve_left (ha t i).ne'
  have hf (x : κ → ℝ) (i : κ) : f x i = D i * x i := Matrix.mulVec_diagonal D x i
  have hp : MapsTo f U U := by
    intro x hx
    change f x ≠ 0
    rw [(funext (hf x) : f x = (fun i => D i * x i))]
    simpa only [a, Set.Icc.coe_one, sub_self, one_mul, zero_add] using havoid 1 ⟨x, hx⟩
  let H : (singularPairRestriction (ContinuousMap.id (κ → ℝ)) (fun _ hx => hx)).Homotopy
      (singularPairRestriction f hp) :=
    { toFun := fun p => ⟨fun i => a p.1 i * (p.2 : κ → ℝ) i, havoid p.1 p.2⟩
      continuous_toFun := by
        have ht : Continuous (fun p : unitInterval × U => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hx : Continuous (fun p : unitInterval × U => (p.2 : κ → ℝ)) :=
          continuous_subtype_val.comp continuous_snd
        have hval : Continuous (fun p : unitInterval × U =>
            fun i => a p.1 i * (p.2 : κ → ℝ) i) := by
          apply continuous_pi
          intro i
          exact ((continuous_const.sub ht).add (ht.mul continuous_const)).mul
            ((continuous_apply i).comp hx)
        exact hval.subtype_mk _
      map_zero_left := by
        intro x
        apply Subtype.ext
        funext i
        simp [singularPairRestriction, a]
      map_one_left := by
        intro x
        apply Subtype.ext
        funext i
        change a 1 i * (x : κ → ℝ) i = f (x : κ → ℝ) i
        rw [hf]
        simp only [a, Set.Icc.coe_one, sub_self, one_mul, zero_add] }
  refine ⟨hp, ?_⟩
  intro n
  have heq : integralRelativeHomologyMap n f hp =
      integralRelativeHomologyMap n (ContinuousMap.id (κ → ℝ)) (fun _ hx => hx) := by
    cases n with
    | zero =>
      exact integralRelativeHomologyMap_zero_eq_of_joined f (ContinuousMap.id (κ → ℝ)) U U hp
        (fun _ hx => hx) (fun _ => ⟨PathConnectedSpace.somePath _ _⟩)
    | succ n =>
      let := integralSingularHomology_subsingleton_of_contractible (n + 1) (by omega) (κ → ℝ)
      exact (integralRelativeHomologyMap_eq_of_restriction_homotopic n
        (ContinuousMap.id (κ → ℝ)) f U U (fun _ hx => hx) hp ⟨H⟩).symm
  exact heq.trans (integralRelativeHomologyMap_id n U)

end

section

private theorem exists_reflection_product_integralRelativeHomologyMap_eq_matrix
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) :
    ∃ (L : List ι) (c : ℝ), L.Nodup ∧ 0 < c ∧ M.det = c * (-1 : ℝ) ^ L.length ∧
      ∃ (hpM : MapsTo (matrixContinuousMap M)
          ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ)))
        (hpL : MapsTo (matrixContinuousMap (L.map coordinateReflectionMatrix).prod)
          ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ))),
        ∀ n : ℕ, integralRelativeHomologyMap n (matrixContinuousMap M) hpM =
          integralRelativeHomologyMap n
            (matrixContinuousMap (L.map coordinateReflectionMatrix).prod) hpL := by
  obtain ⟨D, hdet, hpM, hpD, hD⟩ :=
    exists_diagonal_integralRelativeHomologyMap_eq_matrix M hM
  obtain ⟨habs, L, hL, _, hfactor, _, hdetfactor⟩ :=
    exists_diagonal_abs_reflection_factorization D (hdet.trans_ne hM)
  obtain ⟨hpA, hA⟩ := integralRelativeHomologyMap_positive_diagonal (fun i => |D i|) habs
  have hdetL : (L.map coordinateReflectionMatrix).prod.det ≠ (0 : ℝ) := by
    rw [coordinate_reflection_list_det]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hpL := matrixContinuousMap_mapsTo_puncture (L.map coordinateReflectionMatrix).prod hdetL
  refine ⟨L, ∏ i, |D i|, hL, Finset.prod_pos (fun i _ => habs i),
    hdet.symm.trans hdetfactor, hpM, hpL, ?_⟩
  intro n
  apply (hD n).trans
  have hcomp : integralRelativeHomologyMap n
      ((matrixContinuousMap (Matrix.diagonal (fun i => |D i|))).comp
        (matrixContinuousMap (L.map coordinateReflectionMatrix).prod)) (hpA.comp hpL) =
      integralRelativeHomologyMap n
        (matrixContinuousMap (L.map coordinateReflectionMatrix).prod) hpL := by
    rw [integralRelativeHomologyMap_comp n
      (matrixContinuousMap (L.map coordinateReflectionMatrix).prod)
      (matrixContinuousMap (Matrix.diagonal (fun i => |D i|))) hpL hpA, hA n]
    rfl
  simpa only [← matrixContinuousMap_mul, ← hfactor] using hcomp

end

section

private theorem integralRelativeHomologyMap_coordinate_reflection_prod
    {ι : Type u} [Fintype ι] [DecidableEq ι] (L : List ι) :
    ∃ hp : MapsTo (matrixContinuousMap (L.map coordinateReflectionMatrix).prod)
        ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ)),
      integralRelativeHomologyMap (Fintype.card ι)
        (matrixContinuousMap (L.map coordinateReflectionMatrix).prod) hp =
          ((-1 : ℤ) ^ L.length) • LinearMap.id := by
  induction L with
  | nil =>
      simp only [List.map_nil, List.prod_nil, matrixContinuousMap_one,
        List.length_nil, pow_zero, one_smul]
      exact ⟨fun _ hx => hx, integralRelativeHomologyMap_id _ _⟩
  | cons i L ih =>
      obtain ⟨hpL, hL⟩ := ih
      have hpi := coordinate_reflection_mapsTo_puncture i
      simp only [List.map_cons, List.prod_cons, matrixContinuousMap_mul, List.length_cons]
      refine ⟨hpi.comp hpL, ?_⟩
      rw [integralRelativeHomologyMap_comp _ _ _ hpL hpi,
        integralRelativeHomologyMap_coordinate_reflection, hL]
      apply LinearMap.ext
      intro a
      change -(((-1 : ℤ) ^ L.length) • a) = ((-1 : ℤ) ^ (L.length + 1)) • a
      rw [pow_succ', mul_smul, neg_one_zsmul]

private theorem integralRelativeHomologyMap_matrix_eq_det_sign
    {ι : Type u} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) :
    ∃ hp : MapsTo (matrixContinuousMap M)
        ({0}ᶜ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ)),
      integralRelativeHomologyMap (Fintype.card ι) (matrixContinuousMap M) hp =
        (SignType.sign M.det : ℤ) • LinearMap.id := by
  obtain ⟨L, c, _, hc, hdet, hpM, hpL, hmap⟩ :=
    exists_reflection_product_integralRelativeHomologyMap_eq_matrix M hM
  obtain ⟨_, hL⟩ := integralRelativeHomologyMap_coordinate_reflection_prod L
  have hs : (SignType.sign M.det : ℤ) = (-1 : ℤ) ^ L.length := by
    rw [hdet, sign_mul, sign_pos hc, one_mul, sign_pow,
      sign_neg (show (-1 : ℝ) < 0 by norm_num), SignType.coe_pow, SignType.coe_neg_one]
  refine ⟨hpM, (hmap _).trans ?_⟩
  rw [hL, hs]

end

section

theorem integralRelativeHomologyMap_linearEquiv_eq_det_sign
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E ≃L[ℝ] E) :
    integralRelativeHomologyMap (Module.finrank ℝ E) (toContinuousMap A)
      (show MapsTo A ({0}ᶜ : Set E) ({0}ᶜ : Set E) from
        fun _ hx h => hx (A.injective (h.trans (map_zero A).symm))) =
      (SignType.sign (LinearMap.det A.toLinearMap) : ℤ) • LinearMap.id := by
  let ι := Module.Free.ChooseBasisIndex ℝ E
  let b : Basis ι ℝ E := Module.Free.chooseBasis ℝ E
  let e := b.equivFunL
  let M : Matrix ι ι ℝ := LinearMap.toMatrix b b A.toLinearMap
  let B := M.mulVecLin.toContinuousLinearMap
  have hdim : Fintype.card ι = Module.finrank ℝ E := (Module.finrank_eq_card_basis b).symm
  have hdet : M.det = LinearMap.det A.toLinearMap := LinearMap.det_toMatrix b A.toLinearMap
  have hM : M.det ≠ 0 := hdet.trans_ne A.toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨hpM, hmatrix⟩ := integralRelativeHomologyMap_matrix_eq_det_sign M hM
  rw [hdim, hdet] at hmatrix
  have hconj : e.symm.conjContinuousAlgEquiv B = A.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    apply e.injective
    change e (e.symm (M.mulVec (e x))) = e (A x)
    rw [e.apply_symm_apply]
    exact LinearMap.toMatrix_mulVec_repr b b A.toLinearMap x
  obtain ⟨_, _, _, _, hscalar⟩ := integralRelativeHomologyMap_conjContinuousAlgEquiv
    e.symm B hpM (Module.finrank ℝ E)
  let g : C(E, E) := ⟨e.symm.conjContinuousAlgEquiv B, (e.symm.conjContinuousAlgEquiv B).continuous⟩
  have hgmap : g = toContinuousMap A := by
    apply ContinuousMap.ext
    intro x
    exact congrArg (fun f : E →L[ℝ] E => f x) hconj
  have hresult : ∀ hp : MapsTo g ({0}ᶜ : Set E) ({0}ᶜ : Set E),
      integralRelativeHomologyMap (Module.finrank ℝ E) g hp =
        (SignType.sign (LinearMap.det A.toLinearMap) : ℤ) • LinearMap.id := by
    intro hp
    exact hscalar _ hmatrix
  rw [hgmap] at hresult
  exact hresult _

end

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LocalLinearMaps.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LocalDerivativeComparison.lean ======
section


noncomputable section

open Filter Set
open scoped Topology

universe u

namespace DifferentialGeometry.Topology

theorem exists_ball_relative_homologyMap_eq_derivative
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (A : E ≃L[ℝ] F) (hzero : f 0 = 0)
    (hf : HasFDerivAt f (A : E →L[ℝ] F) 0)
    {s : Set E} (hs : s ∈ 𝓝 (0 : E)) (hc : ContinuousOn f s) :
    ∃ (r : ℝ) (hr : 0 < r), Metric.ball (0 : E) r ⊆ s ∧
      ∃ g h : C(Metric.ball (0 : E) r, F),
        (∀ x, g x = A (x : E)) ∧ (∀ x, h x = f (x : E)) ∧
        ∃ hg : MapsTo g
            ({(⟨0, Metric.mem_ball_self hr⟩ : Metric.ball (0 : E) r)}ᶜ : Set _)
            ({0}ᶜ : Set F),
          ∃ hh : MapsTo h
              ({(⟨0, Metric.mem_ball_self hr⟩ : Metric.ball (0 : E) r)}ᶜ : Set _)
              ({0}ᶜ : Set F),
            ∀ n : ℕ, integralRelativeHomologyMap (n + 1) h hh =
              integralRelativeHomologyMap (n + 1) g hg := by
  obtain ⟨r, hr, hrs, g₀, h₀, hg₀, hh₀, H, _⟩ :=
    DifferentialGeometry.Analysis.exists_punctured_ball_derivative_homotopy A hzero hf hs hc
  let B : Set E := Metric.ball (0 : E) r
  let z : B := ⟨0, Metric.mem_ball_self hr⟩
  let V : Set B := {z}ᶜ
  let U : Set E := Metric.ball (0 : E) r \ {0}
  have hne (x : V) : ((x : B) : E) ≠ 0 := by
    intro hx
    exact x.property (Subtype.ext hx)
  let k : C(V, U) :=
    ⟨fun x => ⟨((x : B) : E), ⟨(x : B).property, hne x⟩⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(B, F) :=
    ⟨fun x => A (x : E), A.continuous.comp continuous_subtype_val⟩
  let h : C(B, F) :=
    ⟨fun x => f (x : E),
      hc.comp_continuous continuous_subtype_val (fun x => hrs x.property)⟩
  have hg : MapsTo g V ({0}ᶜ : Set F) := by
    intro x hx hz
    have hxzero : (x : E) = 0 := A.injective (hz.trans (map_zero A).symm)
    exact hx (Subtype.ext hxzero)
  have hh : MapsTo h V ({0}ᶜ : Set F) := by
    intro x hx
    have hval := hh₀ (k ⟨x, hx⟩)
    have hnonzero : (h₀ (k ⟨x, hx⟩) : F) ≠ 0 := (h₀ (k ⟨x, hx⟩)).property
    change f (x : E) ≠ 0
    rw [hval] at hnonzero
    exact hnonzero
  have hgcomp : g₀.comp k = singularPairRestriction g hg := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact hg₀ (k x)
  have hhcomp : h₀.comp k = singularPairRestriction h hh := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact hh₀ (k x)
  have hrestr : (singularPairRestriction g hg).Homotopic
      (singularPairRestriction h hh) := by
    rw [← hgcomp, ← hhcomp]
    exact ⟨H.compContinuousMap k⟩
  refine ⟨r, hr, hrs, g, h, (fun _ => rfl), (fun _ => rfl), hg, hh, ?_⟩
  intro n
  let := integralSingularHomology_subsingleton_of_contractible (n + 1)
    (Nat.succ_ne_zero n) F
  exact (integralRelativeHomologyMap_eq_of_restriction_homotopic n g h V
    ({0}ᶜ : Set F) hg hh hrestr).symm

theorem integralRelativeHomologyMap_eq_derivative
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : C(E, F)) (A : E ≃L[ℝ] F) (hzero : f 0 = 0)
    (hf : HasFDerivAt f (A : E →L[ℝ] F) 0)
    (hpair : MapsTo f ({0}ᶜ : Set E) ({0}ᶜ : Set F)) (n : ℕ) :
    integralRelativeHomologyMap n f hpair =
      integralRelativeHomologyMap n ⟨A, A.continuous⟩
        (show MapsTo A ({0}ᶜ : Set E) ({0}ᶜ : Set F) from
          fun _ hx h => hx (A.injective (h.trans (map_zero A).symm))) := by
  let L : C(E, F) := ⟨A, A.continuous⟩
  have hL : MapsTo L ({0}ᶜ : Set E) ({0}ᶜ : Set F) :=
    fun _ hx h => hx (A.injective (h.trans (map_zero A).symm))
  change integralRelativeHomologyMap n f hpair =
    integralRelativeHomologyMap n L hL
  cases n with
  | zero =>
    exact integralRelativeHomologyMap_zero_eq_of_joined f L
      ({0}ᶜ : Set E) ({0}ᶜ : Set F) hpair hL
      (fun _ => ⟨PathConnectedSpace.somePath _ _⟩)
  | succ n =>
    obtain ⟨r, hr, _, g, h, hg, hh, hgp, hhp, hcompare⟩ :=
      exists_ball_relative_homologyMap_eq_derivative A hzero hf
        (s := Set.univ) Filter.univ_mem f.continuous.continuousOn
    let U : Set E := Metric.ball (0 : E) r
    let J := integralLocalHomologyNeighborhoodIso (n + 1) (0 : E) U
      Metric.isOpen_ball (Metric.mem_ball_self hr)
    have hJmap : J.hom.hom =
        integralRelativeHomologyMap (n + 1) (singularSubspaceInclusion U)
          (neighborhoodPointComplement_mapsTo (0 : E) U (Metric.mem_ball_self hr)) :=
      integralLocalHomologyNeighborhoodIso_hom (n + 1) (0 : E) U
        Metric.isOpen_ball (Metric.mem_ball_self hr)
    have hsurj : Function.Surjective J.hom.hom := by
      intro a
      refine ⟨J.inv.hom a, ?_⟩
      exact congrArg (fun k => k.hom a) J.inv_hom_id
    have hcomp : (integralRelativeHomologyMap (n + 1) f hpair).comp J.hom.hom =
        (integralRelativeHomologyMap (n + 1) L hL).comp J.hom.hom := by
      simp only [hJmap]
      rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
      have hincf : f.comp (singularSubspaceInclusion U) = h := by
        apply ContinuousMap.ext
        intro x
        exact (hh x).symm
      have hincL : L.comp (singularSubspaceInclusion U) = g := by
        apply ContinuousMap.ext
        intro x
        exact (hg x).symm
      simpa only [hincf, hincL] using
        ((hcompare n : integralRelativeHomologyMap (n + 1) h hhp =
          integralRelativeHomologyMap (n + 1) g hgp))
    apply LinearMap.ext
    intro a
    obtain ⟨b, rfl⟩ := hsurj a
    exact LinearMap.congr_fun hcomp b

private theorem exists_ball_local_homologyMap_eq_det_sign
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} (A : E ≃L[ℝ] E) (hzero : f 0 = 0)
    (hf : HasFDerivAt f (A : E →L[ℝ] E) 0)
    {s : Set E} (hs : s ∈ 𝓝 (0 : E)) (hc : ContinuousOn f s) :
    ∃ (r : ℝ) (hr : 0 < r), Metric.ball (0 : E) r ⊆ s ∧
      ∃ h : C(Metric.ball (0 : E) r, E), (∀ x, h x = f (x : E)) ∧
        ∃ hp : MapsTo h
            ({(⟨0, Metric.mem_ball_self hr⟩ : Metric.ball (0 : E) r)}ᶜ : Set _)
            ({0}ᶜ : Set E),
          (integralRelativeHomologyMap (Module.finrank ℝ E) h hp).comp
              (integralLocalHomologyNeighborhoodIso (Module.finrank ℝ E) (0 : E)
                (Metric.ball (0 : E) r) Metric.isOpen_ball (Metric.mem_ball_self hr)).inv.hom =
            (SignType.sign (LinearMap.det A.toLinearMap) : ℤ) • LinearMap.id := by
  obtain ⟨r, hr, hrs, g, h, hg, hh, hgp, hhp, hcompare⟩ :=
    exists_ball_relative_homologyMap_eq_derivative A hzero hf hs hc
  let U : Set E := Metric.ball (0 : E) r
  let J := integralLocalHomologyNeighborhoodIso (Module.finrank ℝ E) (0 : E) U
    Metric.isOpen_ball (Metric.mem_ball_self hr)
  let L := toContinuousMap A
  have hL : MapsTo L ({0}ᶜ : Set E) ({0}ᶜ : Set E) :=
    fun _ hx h => hx (A.injective (h.trans (map_zero A).symm))
  have hinc : L.comp (singularSubspaceInclusion U) = g := by
    apply ContinuousMap.ext
    intro x
    exact (hg x).symm
  have hJmap : J.hom.hom =
      integralRelativeHomologyMap (Module.finrank ℝ E) (singularSubspaceInclusion U)
        (neighborhoodPointComplement_mapsTo (0 : E) U (Metric.mem_ball_self hr)) :=
    integralLocalHomologyNeighborhoodIso_hom (Module.finrank ℝ E) (0 : E) U
      Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hgmap : integralRelativeHomologyMap (Module.finrank ℝ E) g hgp =
      (integralRelativeHomologyMap (Module.finrank ℝ E) L hL).comp J.hom.hom := by
    rw [hJmap, ← integralRelativeHomologyMap_comp]
    simp only [hinc]
  have hall (n : ℕ) : integralRelativeHomologyMap n h hhp =
      integralRelativeHomologyMap n g hgp := by
    cases n with
    | zero =>
        exact integralRelativeHomologyMap_zero_eq_of_joined h g _ _ hhp hgp
          (fun _ => ⟨PathConnectedSpace.somePath _ _⟩)
    | succ n => exact hcompare n
  have hcancel : J.hom.hom.comp J.inv.hom = LinearMap.id :=
    congrArg (fun k => k.hom) J.inv_hom_id
  refine ⟨r, hr, hrs, h, hh, hhp, ?_⟩
  change (integralRelativeHomologyMap (Module.finrank ℝ E) h hhp).comp J.inv.hom = _
  rw [hall, hgmap, LinearMap.comp_assoc, hcancel, LinearMap.comp_id]
  exact integralRelativeHomologyMap_linearEquiv_eq_det_sign A

private theorem exists_ball_local_homologyMap_translation_eq_det_sign
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} (a : E) (A : E ≃L[ℝ] E) (hf : HasFDerivAt f (A : E →L[ℝ] E) a)
    {s : Set E} (hs : s ∈ 𝓝 a) (hc : ContinuousOn f s) :
    ∃ (r : ℝ) (hr : 0 < r), Metric.ball a r ⊆ s ∧
      ∃ h : C(Metric.ball a r, E), (∀ x, h x = f (x : E)) ∧
        ∃ hp : MapsTo h
            ({(⟨a, Metric.mem_ball_self hr⟩ : Metric.ball a r)}ᶜ : Set _)
            ({f a}ᶜ : Set E),
          (integralRelativeHomologyMap (Module.finrank ℝ E)
              (toContinuousMap (Homeomorph.subRight (f a)))
              (show MapsTo (Homeomorph.subRight (f a)) ({f a}ᶜ : Set E) ({0}ᶜ : Set E)
                from fun _ hx => sub_ne_zero.mpr hx)).comp
              ((integralRelativeHomologyMap (Module.finrank ℝ E) h hp).comp
                (integralLocalHomologyNeighborhoodIso (Module.finrank ℝ E) a
                  (Metric.ball a r) Metric.isOpen_ball (Metric.mem_ball_self hr)).inv.hom) =
            (SignType.sign (LinearMap.det A.toLinearMap) : ℤ) •
              integralRelativeHomologyMap (Module.finrank ℝ E)
                (toContinuousMap (Homeomorph.subRight a))
                (show MapsTo (Homeomorph.subRight a) ({a}ᶜ : Set E) ({0}ᶜ : Set E)
                  from fun _ hx => sub_ne_zero.mpr hx) := by
  let F : E → E := fun x => f (a + x) - f a
  let t := (fun x : E => a + x) ⁻¹' s
  have hFzero : F 0 = 0 := by simp [F]
  have hFderiv : HasFDerivAt F (A : E →L[ℝ] E) 0 := by
    exact ((hasFDerivAt_comp_add_left a).mpr (by simpa only [add_zero] using hf)).sub_const (f a)
  have ht : t ∈ 𝓝 (0 : E) :=
    ((by fun_prop : ContinuousAt (fun x : E => a + x) 0)).preimage_mem_nhds
      (by simpa only [add_zero] using hs)
  have hFc : ContinuousOn F t :=
    (hc.comp' ((by fun_prop : ContinuousOn (fun x : E => a + x) t))
      (show MapsTo (fun x : E => a + x) t s from fun _ hx => hx)).sub
      ((continuousOn_const : ContinuousOn (fun _ : E => f a) t))
  obtain ⟨r, hr, hrt, g, hg, hgp, hsign⟩ :=
    exists_ball_local_homologyMap_eq_det_sign A hFzero hFderiv ht hFc
  let U := Metric.ball (0 : E) r
  let V := Metric.ball a r
  have hsub (x : V) : (x : E) - a ∈ U := by
    simpa only [U, V, Metric.mem_ball, dist_eq_norm, sub_zero] using x.property
  have hadd (x : E) : a + (x - a) = x := by
    simp [sub_eq_add_neg]
  have hVs : V ⊆ s := by
    intro x hx
    have hx' := hrt (hsub ⟨x, hx⟩)
    change a + (x - a) ∈ s at hx'
    simpa only [hadd] using hx'
  let h : C(V, E) := ⟨fun x => f x, (hc.mono hVs).domRestrict⟩
  let k : C(V, U) := ⟨fun x => ⟨(x : E) - a, hsub x⟩, by fun_prop⟩
  have hkp : MapsTo k ({(⟨a, Metric.mem_ball_self hr⟩ : V)}ᶜ : Set V)
      ({(⟨0, Metric.mem_ball_self hr⟩ : U)}ᶜ : Set U) := by
    intro x hx hx0
    apply hx
    apply Subtype.ext
    exact sub_eq_zero.mp (congrArg Subtype.val hx0)
  have hp : MapsTo h ({(⟨a, Metric.mem_ball_self hr⟩ : V)}ᶜ : Set V)
      ({f a}ᶜ : Set E) := by
    intro x hx hxa
    apply hgp (hkp hx)
    rw [hg (k x)]
    change f (a + ((x : E) - a)) - f a = 0
    rw [hadd]
    exact sub_eq_zero.mpr hxa
  let S := toContinuousMap (Homeomorph.subRight a)
  let T := toContinuousMap (Homeomorph.subRight (f a))
  have hS : MapsTo S ({a}ᶜ : Set E) ({0}ᶜ : Set E) := fun _ hx => sub_ne_zero.mpr hx
  have hT : MapsTo T ({f a}ᶜ : Set E) ({0}ᶜ : Set E) := fun _ hx => sub_ne_zero.mpr hx
  let n := Module.finrank ℝ E
  let J0 := integralLocalHomologyNeighborhoodIso n (0 : E) U Metric.isOpen_ball
    (Metric.mem_ball_self hr)
  let Ja := integralLocalHomologyNeighborhoodIso n a V Metric.isOpen_ball
    (Metric.mem_ball_self hr)
  have hJ0 : J0.hom.hom = integralRelativeHomologyMap n (singularSubspaceInclusion U)
      (neighborhoodPointComplement_mapsTo (0 : E) U (Metric.mem_ball_self hr)) := rfl
  have hJa : Ja.hom.hom = integralRelativeHomologyMap n (singularSubspaceInclusion V)
      (neighborhoodPointComplement_mapsTo a V (Metric.mem_ball_self hr)) := rfl
  have hcomm : (integralRelativeHomologyMap n S hS).comp Ja.hom.hom =
      J0.hom.hom.comp (integralRelativeHomologyMap n k hkp) := by
    rw [hJ0, hJa, ← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    rfl
  have hcancel0 : J0.inv.hom.comp J0.hom.hom = LinearMap.id :=
    congrArg (fun q => q.hom) J0.hom_inv_id
  have hcancelA : Ja.hom.hom.comp Ja.inv.hom = LinearMap.id :=
    congrArg (fun q => q.hom) Ja.inv_hom_id
  have hkmap : (integralRelativeHomologyMap n k hkp).comp Ja.inv.hom =
      J0.inv.hom.comp (integralRelativeHomologyMap n S hS) := by
    calc
      (integralRelativeHomologyMap n k hkp).comp Ja.inv.hom =
          (J0.inv.hom.comp J0.hom.hom).comp
            ((integralRelativeHomologyMap n k hkp).comp Ja.inv.hom) := by
        rw [hcancel0, LinearMap.id_comp]
      _ = J0.inv.hom.comp
          ((J0.hom.hom.comp (integralRelativeHomologyMap n k hkp)).comp Ja.inv.hom) := by
        simp only [LinearMap.comp_assoc]
      _ = J0.inv.hom.comp
          (((integralRelativeHomologyMap n S hS).comp Ja.hom.hom).comp Ja.inv.hom) := by
        rw [← hcomm]
      _ = J0.inv.hom.comp (integralRelativeHomologyMap n S hS) := by
        rw [LinearMap.comp_assoc, hcancelA, LinearMap.comp_id]
  have hsquare : T.comp h = g.comp k := by
    apply ContinuousMap.ext
    intro x
    change f (x : E) - f a = g (k x)
    rw [hg (k x)]
    change f (x : E) - f a = f (a + ((x : E) - a)) - f a
    rw [hadd]
  have hsquareMap : (integralRelativeHomologyMap n T hT).comp
      (integralRelativeHomologyMap n h hp) =
      (integralRelativeHomologyMap n g hgp).comp (integralRelativeHomologyMap n k hkp) := by
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    simp only [hsquare]
  refine ⟨r, hr, hVs, h, fun _ => rfl, hp, ?_⟩
  change (integralRelativeHomologyMap n T hT).comp
      ((integralRelativeHomologyMap n h hp).comp Ja.inv.hom) =
    (SignType.sign (LinearMap.det A.toLinearMap) : ℤ) • integralRelativeHomologyMap n S hS
  rw [← LinearMap.comp_assoc, hsquareMap, LinearMap.comp_assoc, hkmap,
    ← LinearMap.comp_assoc, hsign]
  apply LinearMap.ext
  intro x
  rfl

private theorem integralLocalHomologyOpenPartialHomeomorphIso_translation_eq_det_sign_of_hasFDerivAt
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph E E) (a : E) (ha : a ∈ e.source)
    (A : E ≃L[ℝ] E) (hf : HasFDerivAt e (A : E →L[ℝ] E) a) :
    (integralRelativeHomologyMap (Module.finrank ℝ E)
        (toContinuousMap (Homeomorph.subRight (e a)))
        (show MapsTo (Homeomorph.subRight (e a)) ({e a}ᶜ : Set E) ({0}ᶜ : Set E)
          from fun _ hx => sub_ne_zero.mpr hx)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E) e a ha).hom.hom =
      (SignType.sign (LinearMap.det A.toLinearMap) : ℤ) •
        integralRelativeHomologyMap (Module.finrank ℝ E)
          (toContinuousMap (Homeomorph.subRight a))
          (show MapsTo (Homeomorph.subRight a) ({a}ᶜ : Set E) ({0}ᶜ : Set E)
            from fun _ hx => sub_ne_zero.mpr hx) := by
  obtain ⟨r, hr, hrs, h, hh, hp, hsign⟩ :=
    exists_ball_local_homologyMap_translation_eq_det_sign a A hf
      (e.open_source.mem_nhds ha) e.continuousOn
  let n := Module.finrank ℝ E
  let U := Metric.ball a r
  let I := integralLocalHomologyOpenPartialHomeomorphIso n e a ha
  let J := integralLocalHomologyNeighborhoodIso n a U Metric.isOpen_ball (Metric.mem_ball_self hr)
  let g : C(U, E) := ⟨fun x => e x, (e.continuousOn.mono hrs).domRestrict⟩
  have hgh : g = h := by
    apply ContinuousMap.ext
    intro x
    exact (hh x).symm
  have hsmall : I.hom.hom.comp J.hom.hom = integralRelativeHomologyMap n h hp := by
    have H := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
      n e a U Metric.isOpen_ball (Metric.mem_ball_self hr) hrs
    change I.hom.hom.comp J.hom.hom = integralRelativeHomologyMap n g _ at H
    simpa only [hgh] using H
  have hcancel : J.hom.hom.comp J.inv.hom = LinearMap.id :=
    congrArg (fun f => f.hom) J.inv_hom_id
  have hI : I.hom.hom = (integralRelativeHomologyMap n h hp).comp J.inv.hom := by
    have H := congrArg (fun f => f.comp J.inv.hom) hsmall
    simpa only [LinearMap.comp_assoc, hcancel, LinearMap.comp_id] using H
  change (integralRelativeHomologyMap n _ _).comp I.hom.hom = _
  rw [hI]
  exact hsign

theorem integralLocalHomologyOpenPartialHomeomorphIso_translation_eq_det_sign
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph E E) (a : E) (ha : a ∈ e.source)
    (he : DifferentiableAt ℝ e a) (he' : DifferentiableAt ℝ e.symm (e a)) :
    (integralRelativeHomologyMap (Module.finrank ℝ E)
        (toContinuousMap (Homeomorph.subRight (e a)))
        (show MapsTo (Homeomorph.subRight (e a)) ({e a}ᶜ : Set E) ({0}ᶜ : Set E)
          from fun _ hx => sub_ne_zero.mpr hx)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E) e a ha).hom.hom =
      (SignType.sign (LinearMap.det (fderiv ℝ e a).toLinearMap) : ℤ) •
        integralRelativeHomologyMap (Module.finrank ℝ E)
          (toContinuousMap (Homeomorph.subRight a))
          (show MapsTo (Homeomorph.subRight a) ({a}ᶜ : Set E) ({0}ᶜ : Set E)
            from fun _ hx => sub_ne_zero.mpr hx) := by
  let D := fderiv ℝ e a
  let D' := fderiv ℝ e.symm (e a)
  have hleft : D'.comp D = ContinuousLinearMap.id ℝ E := by
    calc
      D'.comp D = fderiv ℝ (e.symm ∘ e) a := (fderiv_comp a he' he).symm
      _ = fderiv ℝ (id : E → E) a := Filter.EventuallyEq.fderiv_eq
        ((e.eventually_left_inverse ha : (e.symm ∘ e : E → E) =ᶠ[𝓝 a] id))
      _ = ContinuousLinearMap.id ℝ E := fderiv_id
  have hright : D.comp D' = ContinuousLinearMap.id ℝ E := by
    have he0 : DifferentiableAt ℝ e (e.symm (e a)) := by rwa [e.left_inv ha]
    calc
      D.comp D' = (fderiv ℝ e (e.symm (e a))).comp D' := by rw [e.left_inv ha]
      _ = fderiv ℝ (e ∘ e.symm) (e a) := (fderiv_comp (e a) he0 he').symm
      _ = fderiv ℝ (id : E → E) (e a) :=
        Filter.EventuallyEq.fderiv_eq
          ((e.eventually_right_inverse (e.map_source ha) : (e ∘ e.symm : E → E) =ᶠ[𝓝 (e a)] id))
      _ = ContinuousLinearMap.id ℝ E := fderiv_id
  let A := ContinuousLinearEquiv.equivOfInverse' D D' hright hleft
  exact integralLocalHomologyOpenPartialHomeomorphIso_translation_eq_det_sign_of_hasFDerivAt
    e a ha A he.hasFDerivAt

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LocalDerivativeComparison.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Manifold/TangentOrientation.lean ======
section


section
open Filter Module Set
open scoped Topology

universe u v w

namespace DifferentialGeometry.Topology

open Classical in
private theorem basis_orientation_eventually_eq
    {X : Type u} [TopologicalSpace X] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (b : X → Basis ι ℝ E) (x : X)
    (hb : ∀ i, ContinuousAt (fun y => b y i) x) :
    ∀ᶠ y in 𝓝 x, (b y).orientation = (b x).orientation := by
  classical
  let : FiniteDimensional ℝ E := (b x).finiteDimensional_of_finite
  have hmatrix : ContinuousAt (fun y => (b x).toMatrix (b y)) x := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    change ContinuousAt (fun y => (b x).coord i (b y j)) x
    exact ((b x).coord i).continuous_of_finiteDimensional.continuousAt.comp (hb j)
  have hdet : ContinuousAt (fun y => (b x).det (b y)) x := by
    simpa only [Basis.det_apply, Function.comp_def, id_eq] using
      continuous_id.matrix_det.continuousAt.comp hmatrix
  have hpos : 0 < (b x).det (b x) := by rw [Basis.det_self]; exact zero_lt_one
  filter_upwards [hdet.eventually (Ioi_mem_nhds hpos)] with y hy
  exact ((b x).orientation_eq_iff_det_pos (b y)).mpr hy |>.symm

end DifferentialGeometry.Topology

end

section
open Bundle Filter Module Set
open scoped Manifold Topology

universe u v w

namespace DifferentialGeometry.Topology

open Classical in
private theorem local_frame_tangent_orientation_eq_on_nhds
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (s : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x) (U : Set M)
    (hs : IsLocalFrameOn 𝓘(ℝ, E) E 0 s U) (hU : IsOpen U) (p : M) (hp : p ∈ U) :
    ∃ (V : Set M) (hVU : V ⊆ U) (hVs : V ⊆ (chartAt E p).source),
      IsOpen V ∧ p ∈ V ∧ ∀ (x : M) (hx : x ∈ V),
        Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              hVs hx)).toLinearEquiv (hs.toBasisAt (hVU hx)).orientation =
          Orientation.map _
            ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ p
              (by simpa only [TangentBundle.trivializationAt_baseSet] using
                mem_chart_source E p)).toLinearEquiv (hs.toBasisAt hp).orientation := by
  let T := U ∩ (chartAt E p).source
  have hT : IsOpen T := hU.inter (chartAt E p).open_source
  have hpT : p ∈ T := ⟨hp, mem_chart_source E p⟩
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  let A (x : M) (hx : x ∈ T) : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
    e.continuousLinearEquivAt ℝ x
      (by simpa only [e, TangentBundle.trivializationAt_baseSet] using hx.2)
  let b₀ := (hs.toBasisAt hp).map (A p hpT).toLinearEquiv
  let b (x : M) : Basis ι ℝ E :=
    if hx : x ∈ T then (hs.toBasisAt hx.1).map (A x hx).toLinearEquiv else b₀
  have hb (i : ι) : ContinuousAt (fun x => b x i) p := by
    have hc := (FiberBundle.continuousAt_section E p).mp
      (hs.contMDiffAt hU hp i).continuousAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [hT.mem_nhds hpT] with x hx
    simp only [b, dite_eq_left hx, Basis.map_apply, IsLocalFrameOn.toBasisAt_coe]
    rfl
  have hlocal := basis_orientation_eventually_eq b p hb
  have hmem : ∀ᶠ x in 𝓝 p, x ∈ T := hT.mem_nhds hpT
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.mp (hmem.and hlocal)
  refine ⟨V, fun x hx => (hV x hx).1.1, fun x hx => (hV x hx).1.2, hVo, hpV, ?_⟩
  intro x hx
  have heq := (hV x hx).2
  simpa only [b, dite_eq_left (hV x hx).1, dite_eq_left hpT, Basis.orientation_map, A, e] using heq

open Classical in
theorem tangent_orientation_locality_of_local_frames
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) ι)
    (hframes : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ s : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x,
        ∃ hs : IsLocalFrameOn 𝓘(ℝ, E) E 0 s U,
          ∀ (x : M) (hx : x ∈ U), (hs.toBasisAt hx).orientation = o x) :
    ∀ p : M, ∃ (U : Set M) (hUs : U ⊆ (chartAt E p).source),
      IsOpen U ∧ p ∈ U ∧ ∀ (x : M) (hx : x ∈ U),
        Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              hUs hx)).toLinearEquiv (o x) =
          Orientation.map _
            ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ p
              (by simpa only [TangentBundle.trivializationAt_baseSet] using
                mem_chart_source E p)).toLinearEquiv (o p) := by
  intro p
  obtain ⟨U, hU, hp, s, hs, ho⟩ := hframes p
  obtain ⟨V, hVU, hVs, hV, hpV, hlocal⟩ :=
    local_frame_tangent_orientation_eq_on_nhds s U hs hU p hp
  refine ⟨V, hVs, hV, hpV, ?_⟩
  intro x hx
  simpa only [ho x (hVU hx), ho p hp] using hlocal x hx

end DifferentialGeometry.Topology

end

section
open Bundle Filter Module Set
open scoped Manifold Topology

universe u v w

namespace DifferentialGeometry.Topology

open Classical in
private theorem orientation_map_eventually_eq
    {X : Type u} [TopologicalSpace X] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type w} [Finite ι]
    (b : Basis ι ℝ E) (A : X → E ≃L[ℝ] E) (x : X)
    (hA : ContinuousAt (fun y => (A y : E →L[ℝ] E)) x)
    (ω : Orientation ℝ E ι) :
    ∀ᶠ y in 𝓝 x, Orientation.map ι (A y).toLinearEquiv ω =
      Orientation.map ι (A x).toLinearEquiv ω := by
  let : Fintype ι := Fintype.ofFinite ι
  have hb (i : ι) : ContinuousAt (fun y => (b.map (A y).toLinearEquiv) i) x := by
    change ContinuousAt (fun y => (A y : E →L[ℝ] E) (b i)) x
    exact hA.clm_apply continuousAt_const
  have h := basis_orientation_eventually_eq (fun y => b.map (A y).toLinearEquiv) x hb
  rcases b.orientation_eq_or_eq_neg ω with hω | hω
  · filter_upwards [h] with y hy
    simpa only [hω, Basis.orientation_map] using hy
  · filter_upwards [h] with y hy
    simpa only [hω, Orientation.map_neg, Basis.orientation_map] using congrArg Neg.neg hy

end DifferentialGeometry.Topology
end

section
noncomputable section

open Bundle Set
open scoped Manifold Topology

universe u v w

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

open Classical in
private def tangentChartFiberEquiv (p x : M) : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
  if hx : x ∈ (chartAt E p).source then
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)
  else
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearEquivAt ℝ x
      (by simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source E x)

variable {ι : Type w} [TopologicalSpace (Orientation ℝ E ι)]

private def tangentOrientationPretrivialization (p : M) :
    Pretrivialization (Orientation ℝ E ι)
      (TotalSpace.proj : TotalSpace (Orientation ℝ E ι)
        (fun x : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) ι) → M) :=
  let A (x : M) := Orientation.map ι (tangentChartFiberEquiv p x).toLinearEquiv
  { toFun := fun z => (z.proj, A z.proj z.2)
    invFun := fun y => ⟨y.1, (A y.1).symm y.2⟩
    source := TotalSpace.proj ⁻¹' (chartAt E p).source
    target := (chartAt E p).source ×ˢ univ
    map_source' := fun _ hz => ⟨hz, mem_univ _⟩
    map_target' := fun _ hy => hy.1
    left_inv' := by
      rintro ⟨x, ω⟩ _
      exact congrArg (fun v => (⟨x, v⟩ : TotalSpace (Orientation ℝ E ι)
        (fun y : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) y) ι)))
          ((A x).symm_apply_apply ω)
    right_inv' := by
      rintro ⟨x, ω⟩ _
      exact Prod.ext rfl ((A x).apply_symm_apply ω)
    open_target := (chartAt E p).open_source.prod isOpen_univ
    baseSet := (chartAt E p).source
    open_baseSet := (chartAt E p).open_source
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }

private theorem tangentOrientationPretrivialization_baseSet (p : M) :
    (tangentOrientationPretrivialization (E := E) (ι := ι) p).baseSet = (chartAt E p).source := rfl

open Classical in
private theorem tangentOrientationPretrivialization_apply
    (p x : M) (hx : x ∈ (chartAt E p).source)
    (ω : Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) ι) :
    tangentOrientationPretrivialization p ⟨x, ω⟩ =
      (x, Orientation.map ι
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
          (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv ω) := by
  change (x, Orientation.map ι (tangentChartFiberEquiv p x).toLinearEquiv ω) = _
  rw [tangentChartFiberEquiv, dite_eq_left hx]

open Classical in
private theorem tangentOrientationPretrivialization_symm_apply
    (p x : M) (hx : x ∈ (chartAt E p).source) (ω : Orientation ℝ E ι) :
    (tangentOrientationPretrivialization p).toPartialEquiv.symm (x, ω) =
      (⟨x, Orientation.map ι
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
          (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).symm.toLinearEquiv
          ω⟩ : TotalSpace (Orientation ℝ E ι)
            (fun y : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) y) ι)) := by
  change (⟨x, (Orientation.map ι (tangentChartFiberEquiv p x).toLinearEquiv).symm ω⟩ :
    TotalSpace (Orientation ℝ E ι)
      (fun y : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) y) ι)) = _
  rw [Orientation.map_symm, tangentChartFiberEquiv, dite_eq_left hx,
    ContinuousLinearEquiv.toLinearEquiv_symm]

end DifferentialGeometry.Topology

end
end

section
open Bundle Filter Module Set
open scoped Manifold Topology

universe u v w

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

open Classical in
private theorem tangentOrientationPretrivialization_change_apply
    {ι : Type w} [TopologicalSpace (Orientation ℝ E ι)]
    (p q x : M) (hx : x ∈ (chartAt E p).source ∩ (chartAt E q).source)
    (ω : Orientation ℝ E ι) :
    tangentOrientationPretrivialization q
        ((tangentOrientationPretrivialization p).toPartialEquiv.symm (x, ω)) =
      (x, Orientation.map ι
        (((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).coordChangeL ℝ
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) q) x).toLinearEquiv) ω) := by
  rw [tangentOrientationPretrivialization_symm_apply p x hx.1,
    tangentOrientationPretrivialization_apply q x hx.2]
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  let f := trivializationAt E (TangentSpace 𝓘(ℝ, E)) q
  have hx' : x ∈ e.baseSet ∩ f.baseSet := by
    simpa only [e, f, TangentBundle.trivializationAt_baseSet] using hx
  refine congrArg (Prod.mk x) ?_
  change Orientation.map ι (f.continuousLinearEquivAt ℝ x hx'.2).toLinearEquiv
    (Orientation.map ι (e.continuousLinearEquivAt ℝ x hx'.1).symm.toLinearEquiv ω) = _
  rw [← DifferentialGeometry.orientation_map_trans]
  change Orientation.map ι
    ((e.continuousLinearEquivAt ℝ x hx'.1).symm.trans
      (f.continuousLinearEquivAt ℝ x hx'.2)).toLinearEquiv ω = _
  rw [Trivialization.comp_continuousLinearEquivAt_eq_coord_change e f hx']

open Classical in
private theorem tangent_orientation_coordChange_continuousOn
    {ι : Type w} [Finite ι] [TopologicalSpace (Orientation ℝ E ι)]
    [DiscreteTopology (Orientation ℝ E ι)] (b : Basis ι ℝ E) (p q : M) :
    ContinuousOn (fun z : M × Orientation ℝ E ι =>
      (z.1, Orientation.map ι
        (((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).coordChangeL ℝ
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) q) z.1).toLinearEquiv) z.2))
      (((chartAt E p).source ∩ (chartAt E q).source) ×ˢ univ) := by
  intro z hz
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  let f := trivializationAt E (TangentSpace 𝓘(ℝ, E)) q
  have hx : z.1 ∈ e.baseSet ∩ f.baseSet := by
    simpa only [e, f, TangentBundle.trivializationAt_baseSet] using hz.1
  have hA : ContinuousAt (fun x => (e.coordChangeL ℝ f x : E →L[ℝ] E)) z.1 :=
    (continuousOn_coordChange ℝ e f).continuousAt
      ((e.open_baseSet.inter f.open_baseSet).mem_nhds hx)
  have hlocal := orientation_map_eventually_eq b (e.coordChangeL ℝ f) z.1 hA z.2
  have hcont : ContinuousAt
      (fun x => Orientation.map ι (e.coordChangeL ℝ f x).toLinearEquiv z.2) z.1 :=
    continuousAt_const.congr_of_eventuallyEq hlocal
  have hjoint : ContinuousAt
      (fun y : M × Orientation ℝ E ι =>
        Orientation.map ι (e.coordChangeL ℝ f y.1).toLinearEquiv y.2) z :=
    continuousAt_prod_of_discrete_right.mpr hcont
  exact (continuousAt_fst.prodMk hjoint).continuousWithinAt

open Classical in
private theorem tangentOrientationPretrivialization_continuous_change
    {ι : Type w} [Finite ι] [TopologicalSpace (Orientation ℝ E ι)]
    [DiscreteTopology (Orientation ℝ E ι)] (b : Basis ι ℝ E) (p q : M) :
    ContinuousOn
      (tangentOrientationPretrivialization (E := E) (ι := ι) q ∘
        (tangentOrientationPretrivialization (E := E) (ι := ι) p).toPartialEquiv.symm)
      ((tangentOrientationPretrivialization (E := E) (ι := ι) p).target ∩
        (tangentOrientationPretrivialization (E := E) (ι := ι) p).toPartialEquiv.symm ⁻¹'
          (tangentOrientationPretrivialization (E := E) (ι := ι) q).source) := by
  rw [Pretrivialization.target_inter_preimage_symm_source_eq,
    tangentOrientationPretrivialization_baseSet, tangentOrientationPretrivialization_baseSet,
    Set.inter_comm (chartAt E q).source (chartAt E p).source]
  apply (tangent_orientation_coordChange_continuousOn b p q).congr
  intro z hz
  exact tangentOrientationPretrivialization_change_apply p q z.1 hz.1 z.2

open Classical in
private theorem tangentOrientationPretrivialization_continuous_transition
    [FiniteDimensional ℝ E]
    [TopologicalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E)))]
    [DiscreteTopology (Orientation ℝ E (Fin (Module.finrank ℝ E)))] (p q : M) :
    ContinuousOn
      (tangentOrientationPretrivialization (E := E) (ι := Fin (Module.finrank ℝ E)) q ∘
        (tangentOrientationPretrivialization (E := E)
          (ι := Fin (Module.finrank ℝ E)) p).toPartialEquiv.symm)
      ((tangentOrientationPretrivialization (E := E)
          (ι := Fin (Module.finrank ℝ E)) p).target ∩
        (tangentOrientationPretrivialization (E := E)
          (ι := Fin (Module.finrank ℝ E)) p).toPartialEquiv.symm ⁻¹'
          (tangentOrientationPretrivialization (E := E)
            (ι := Fin (Module.finrank ℝ E)) q).source) :=
  tangentOrientationPretrivialization_continuous_change (Module.finBasis ℝ E) p q

end DifferentialGeometry.Topology
end

section
noncomputable section

open Bundle Set
open scoped Manifold Topology

universe u v

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

section

variable [TopologicalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E)))]
  [DiscreteTopology (Orientation ℝ E (Fin (Module.finrank ℝ E)))]
  [∀ x : M, TopologicalSpace (Orientation ℝ (TangentSpace 𝓘(ℝ, E) x)
    (Fin (Module.finrank ℝ E)))]
  [∀ x : M, DiscreteTopology (Orientation ℝ (TangentSpace 𝓘(ℝ, E) x)
    (Fin (Module.finrank ℝ E)))]

private def tangentOrientationFiberPrebundle :
    FiberPrebundle (Orientation ℝ E (Fin (Module.finrank ℝ E)))
      (fun x : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E))) where
  pretrivializationAtlas := range
    (tangentOrientationPretrivialization (E := E) (ι := Fin (Module.finrank ℝ E)))
  pretrivializationAt := tangentOrientationPretrivialization (E := E)
    (ι := Fin (Module.finrank ℝ E))
  mem_base_pretrivializationAt := mem_chart_source E
  pretrivialization_mem_atlas := mem_range_self
  continuous_trivChange := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact tangentOrientationPretrivialization_continuous_transition (E := E) q p
  totalSpaceMk_isInducing := by
    intro x
    change Topology.IsInducing (fun ω =>
      (x, Orientation.map (Fin (Module.finrank ℝ E))
        (tangentChartFiberEquiv (E := E) x x).toLinearEquiv ω))
    exact Topology.isInducing_const_prod.mpr
      (Orientation.map (Fin (Module.finrank ℝ E))
        (tangentChartFiberEquiv (E := E) x x).toLinearEquiv).toHomeomorphOfDiscrete.isInducing

end

@[instance_reducible]
private def tangentOrientationCoverTopology :
    TopologicalSpace (TotalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E)))
      (fun x : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))) := by
  let : TopologicalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E))) := ⊥
  let : DiscreteTopology (Orientation ℝ E (Fin (Module.finrank ℝ E))) :=
    discreteTopology_bot _
  let : ∀ x : M, TopologicalSpace (Orientation ℝ (TangentSpace 𝓘(ℝ, E) x)
      (Fin (Module.finrank ℝ E))) := fun _ => ⊥
  let : ∀ x : M, DiscreteTopology (Orientation ℝ (TangentSpace 𝓘(ℝ, E) x)
      (Fin (Module.finrank ℝ E))) := fun _ => discreteTopology_bot _
  exact (tangentOrientationFiberPrebundle (E := E) (M := M)).totalSpaceTopology

private theorem tangentOrientationCoverTopology_isCoveringMap :
    @IsCoveringMap
      (TotalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E)))
        (fun x : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E))))
      M (tangentOrientationCoverTopology (E := E) (M := M)) _ TotalSpace.proj := by
  let : TopologicalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E))) := ⊥
  let : DiscreteTopology (Orientation ℝ E (Fin (Module.finrank ℝ E))) :=
    discreteTopology_bot _
  let : ∀ x : M, TopologicalSpace (Orientation ℝ (TangentSpace 𝓘(ℝ, E) x)
      (Fin (Module.finrank ℝ E))) := fun _ => ⊥
  let : ∀ x : M, DiscreteTopology (Orientation ℝ (TangentSpace 𝓘(ℝ, E) x)
      (Fin (Module.finrank ℝ E))) := fun _ => discreteTopology_bot _
  let P := tangentOrientationFiberPrebundle (E := E) (M := M)
  let : TopologicalSpace (TotalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E)))
      (fun x : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) x)
        (Fin (Module.finrank ℝ E)))) := P.totalSpaceTopology
  let : FiberBundle (Orientation ℝ E (Fin (Module.finrank ℝ E)))
      (fun x : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) x)
        (Fin (Module.finrank ℝ E))) := P.toFiberBundle
  change @IsCoveringMap
    (TotalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E)))
      (fun x : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E))))
    M P.totalSpaceTopology _ TotalSpace.proj
  exact FiberBundle.isCoveringMap

end DifferentialGeometry.Topology

end
end

section
open Bundle
open scoped Manifold Topology

universe u v

namespace DifferentialGeometry.Topology

private theorem existsUnique_tangent_orientation_cover_section
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [SimplyConnectedSpace M] (p : M)
    (ω : Orientation ℝ (TangentSpace 𝓘(ℝ, E) p) (Fin (Module.finrank ℝ E))) :
    let : TopologicalSpace (TotalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E)))
      (fun x : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))) :=
        tangentOrientationCoverTopology (E := E) (M := M)
    ∃! s : C(M, TotalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E)))
        (fun x : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))),
      s p = ⟨p, ω⟩ ∧ TotalSpace.proj ∘ s = id := by
  let : TopologicalSpace (TotalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (fun x : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))) :=
      tangentOrientationCoverTopology (E := E) (M := M)
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  exact IsCoveringMap.existsUnique_continuousMap_lifts
    (tangentOrientationCoverTopology_isCoveringMap (E := E) (M := M))
    (ContinuousMap.id M) p ⟨p, ω⟩ rfl

end DifferentialGeometry.Topology
end

section
open Bundle Filter Set
open scoped Manifold Topology

universe u v

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

private theorem exists_continuous_tangent_orientation_of_simplyConnected
    [SimplyConnectedSpace M] (p : M)
    (ω : Orientation ℝ (TangentSpace 𝓘(ℝ, E) p) (Fin (Module.finrank ℝ E))) :
    ∃ o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)),
      o p = ω ∧ @Continuous M
        (TotalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E)))
          (fun x : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E))))
        _ (tangentOrientationCoverTopology (E := E) (M := M)) (fun x => ⟨x, o x⟩) := by
  let : TopologicalSpace (TotalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (fun x : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))) :=
      tangentOrientationCoverTopology (E := E) (M := M)
  obtain ⟨s, ⟨hp, hs⟩, _⟩ := existsUnique_tangent_orientation_cover_section p ω
  have hproj (x : M) : (s x).proj = x := congrFun hs x
  let o (x : M) : Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)) :=
    cast (congrArg (fun y => Orientation ℝ (TangentSpace 𝓘(ℝ, E) y)
      (Fin (Module.finrank ℝ E))) (hproj x)) (s x).2
  have heq (x : M) : (⟨x, o x⟩ : TotalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E)))
      (fun y : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) y)
        (Fin (Module.finrank ℝ E)))) = s x :=
    (TotalSpace.mk_cast (F := Orientation ℝ E (Fin (Module.finrank ℝ E)))
      (E := fun y : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) y)
        (Fin (Module.finrank ℝ E))) (hproj x) (s x).2).trans (TotalSpace.eta (s x))
  refine ⟨o, (TotalSpace.mk_injective p) ((heq p).trans hp), ?_⟩
  exact s.continuous.congr (fun x => (heq x).symm)

private theorem tangent_orientation_locality_of_continuous_cover_section
    (o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))
    (ho : @Continuous M
      (TotalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E)))
        (fun x : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E))))
      _ (tangentOrientationCoverTopology (E := E) (M := M)) (fun x => ⟨x, o x⟩)) :
    ∀ p : M, ∃ (U : Set M) (hUs : U ⊆ (chartAt E p).source),
      IsOpen U ∧ p ∈ U ∧ ∀ (x : M) (hx : x ∈ U),
        Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              hUs hx)).toLinearEquiv (o x) =
          Orientation.map _
            ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ p
              (by simpa only [TangentBundle.trivializationAt_baseSet] using
                mem_chart_source E p)).toLinearEquiv (o p) := by
  let : TopologicalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E))) := ⊥
  let : DiscreteTopology (Orientation ℝ E (Fin (Module.finrank ℝ E))) :=
    discreteTopology_bot _
  let : ∀ x : M, TopologicalSpace (Orientation ℝ (TangentSpace 𝓘(ℝ, E) x)
    (Fin (Module.finrank ℝ E))) := fun _ => ⊥
  let : ∀ x : M, DiscreteTopology (Orientation ℝ (TangentSpace 𝓘(ℝ, E) x)
    (Fin (Module.finrank ℝ E))) := fun _ => discreteTopology_bot _
  let P := tangentOrientationFiberPrebundle (E := E) (M := M)
  let : TopologicalSpace (TotalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (fun x : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))) :=
      P.totalSpaceTopology
  change Continuous (fun x => (⟨x, o x⟩ : TotalSpace
    (Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (fun y : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) y)
      (Fin (Module.finrank ℝ E))))) at ho
  intro p
  let e := P.trivializationOfMemPretrivializationAtlas (P.pretrivialization_mem_atlas p)
  let f := fun x : M => (e ⟨x, o x⟩).2
  have hc : ContinuousAt f p := by
    have he := e.toOpenPartialHomeomorph.continuousAt
      (show (⟨p, o p⟩ : TotalSpace (Orientation ℝ E (Fin (Module.finrank ℝ E)))
        (fun y : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) y)
          (Fin (Module.finrank ℝ E)))) ∈ e.source from mem_chart_source E p)
    have hs : ContinuousAt (fun x : M => (⟨x, o x⟩ : TotalSpace
        (Orientation ℝ E (Fin (Module.finrank ℝ E)))
        (fun y : M => Orientation ℝ (TangentSpace 𝓘(ℝ, E) y)
          (Fin (Module.finrank ℝ E))))) p := ho.continuousAt
    have hcomp : ContinuousAt (fun x : M => e ⟨x, o x⟩) p :=
      he.comp_of_eq hs rfl
    exact continuous_snd.continuousAt.comp hcomp
  have hlocal : ∀ᶠ x in 𝓝 p, f x = f p :=
    hc.eventually ((isOpen_discrete {f p}).mem_nhds (mem_singleton (f p)))
  have hmem : ∀ᶠ x in 𝓝 p, x ∈ (chartAt E p).source := chart_source_mem_nhds E p
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.mp (hmem.and hlocal)
  refine ⟨U, fun x hx => (hU x hx).1, hUo, hpU, ?_⟩
  intro x hx
  have hcoord (y : M) (hy : y ∈ (chartAt E p).source) :
      f y = Orientation.map _
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ y
          (by simpa only [TangentBundle.trivializationAt_baseSet] using hy)).toLinearEquiv
            (o y) := by
    exact congrArg Prod.snd (tangentOrientationPretrivialization_apply p y hy (o y))
  exact (hcoord x (hU x hx).1).symm.trans
    ((hU x hx).2.trans (hcoord p (mem_chart_source E p)))

theorem exists_tangent_orientation_locality_of_simplyConnected
    [SimplyConnectedSpace M] (p : M)
    (ω : Orientation ℝ (TangentSpace 𝓘(ℝ, E) p) (Fin (Module.finrank ℝ E))) :
    ∃ o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)),
      o p = ω ∧ ∀ q : M, ∃ (U : Set M) (hUs : U ⊆ (chartAt E q).source),
        IsOpen U ∧ q ∈ U ∧ ∀ (x : M) (hx : x ∈ U),
          Orientation.map _
            ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) q).continuousLinearEquivAt ℝ x
              (by simpa only [TangentBundle.trivializationAt_baseSet] using
                hUs hx)).toLinearEquiv (o x) =
            Orientation.map _
              ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) q).continuousLinearEquivAt ℝ q
                (by simpa only [TangentBundle.trivializationAt_baseSet] using
                  mem_chart_source E q)).toLinearEquiv (o q) := by
  obtain ⟨o, hp, ho⟩ := exists_continuous_tangent_orientation_of_simplyConnected p ω
  exact ⟨o, hp, tangent_orientation_locality_of_continuous_cover_section o ho⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Manifold/TangentOrientation.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LocalOrientation.lean ======
section


noncomputable section

open Set Bundle
open scoped Manifold Topology

universe u v w

namespace DifferentialGeometry.Topology

private theorem det_pos_of_orientations_agree
    {E : Type u} {F : Type v}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (A B : F ≃ₗ[ℝ] E) (o : Orientation ℝ F (Fin (Module.finrank ℝ E)))
    (ω : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (hA : Orientation.map _ A o = ω)
    (hB : Orientation.map _ B o = ω) :
    0 < LinearMap.det (A.symm.trans B : E →ₗ[ℝ] E) := by
  have hinv : Orientation.map _ A.symm ω = o := by
    rw [← hA]
    exact (Orientation.map _ A).symm_apply_apply o
  apply (Orientation.map_eq_iff_det_pos ω (A.symm.trans B) (by simp)).mp
  rw [DifferentialGeometry.orientation_map_trans, hinv, hB]

private theorem tangent_trivialization_transition_eq_fderiv
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (x y p : M) (hx : p ∈ (chartAt E x).source) (hy : p ∈ (chartAt E y).source) :
    (((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).symm.trans
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hy)) : E →L[ℝ] E) =
      fderiv ℝ ((chartAt E y) ∘ (chartAt E x).symm) (chartAt E x p) := by
  have hcomp :
      (((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).symm.trans
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hy)) : E →L[ℝ] E) =
        tangentCoordChange 𝓘(ℝ, E) x y p := by
    change ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hy) :
        TangentSpace 𝓘(ℝ, E) p →L[ℝ] E).comp
        (((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).symm :
          E →L[ℝ] TangentSpace 𝓘(ℝ, E) p) = _
    rw [Trivialization.coe_continuousLinearEquivAt_eq', Trivialization.symm_continuousLinearEquivAt_eq',
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy,
      TangentBundle.symmL_trivializationAt_eq_core hx]
    apply ContinuousLinearMap.ext
    intro z
    exact tangentCoordChange_comp (I := 𝓘(ℝ, E)) (w := x) (x := p) (y := y) (z := p)
      ⟨⟨by simpa only [extChartAt_source] using hx, mem_extChartAt_source p⟩,
        by simpa only [extChartAt_source] using hy⟩
  simpa only [tangentCoordChange_def, mfld_simps, fderivWithin_univ] using hcomp

theorem integralLocalHomology_chart_maps_eq_det_sign
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T1Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (x y p : M) (hx : p ∈ (chartAt E x).source) (hy : p ∈ (chartAt E y).source) :
    (SignType.sign (LinearMap.det
      (fderiv ℝ ((chartAt E y) ∘ (chartAt E x).symm) (chartAt E x p)).toLinearMap) : ℤ) •
      (integralRelativeHomologyMap (Module.finrank ℝ E)
        (toContinuousMap (Homeomorph.subRight (chartAt E x p)))
        (show MapsTo (Homeomorph.subRight (chartAt E x p))
          ({chartAt E x p}ᶜ : Set E) ({0}ᶜ : Set E) from fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
          (chartAt E x) p hx).hom.hom =
      (integralRelativeHomologyMap (Module.finrank ℝ E)
        (toContinuousMap (Homeomorph.subRight (chartAt E y p)))
        (show MapsTo (Homeomorph.subRight (chartAt E y p))
          ({chartAt E y p}ᶜ : Set E) ({0}ᶜ : Set E) from fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
          (chartAt E y) p hy).hom.hom := by
  let n := Module.finrank ℝ E
  let e := chartAt E x
  let f := chartAt E y
  let g := e.symm.trans f
  let c : ℤ := SignType.sign (LinearMap.det (fderiv ℝ g (e p)).toLinearMap)
  have hga : e p ∈ g.source := by
    change e p ∈ e.target ∧ e.symm (e p) ∈ f.source
    exact ⟨e.map_source hx, by rwa [e.left_inv hx]⟩
  have hgp : g (e p) = f p := by
    change f (e.symm (e p)) = f p
    rw [e.left_inv hx]
  have hd : HasFDerivAt g (tangentCoordChange 𝓘(ℝ, E) x y p) (e p) := by
    change HasFDerivAt ((chartAt E y) ∘ (chartAt E x).symm)
      (tangentCoordChange 𝓘(ℝ, E) x y p) (chartAt E x p)
    simpa only [mfld_simps, hasFDerivWithinAt_univ] using
      (hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E)) (x := x) (y := y) (z := p)
        ⟨by simpa only [extChartAt_source] using hx,
          by simpa only [extChartAt_source] using hy⟩)
  have hd' : HasFDerivAt g.symm (tangentCoordChange 𝓘(ℝ, E) y x p) (g (e p)) := by
    rw [hgp]
    change HasFDerivAt ((chartAt E x) ∘ (chartAt E y).symm)
      (tangentCoordChange 𝓘(ℝ, E) y x p) (chartAt E y p)
    simpa only [mfld_simps, hasFDerivWithinAt_univ] using
      (hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E)) (x := y) (y := x) (z := p)
        ⟨by simpa only [extChartAt_source] using hy,
          by simpa only [extChartAt_source] using hx⟩)
  have hsign := integralLocalHomologyOpenPartialHomeomorphIso_translation_eq_det_sign
    g (e p) hga hd.differentiableAt hd'.differentiableAt
  let U := e.source ∩ f.source
  have hU : IsOpen U := e.open_source.inter f.open_source
  have hpU : p ∈ U := ⟨hx, hy⟩
  have hUe : U ⊆ e.source := fun _ hz => hz.1
  have hUf : U ⊆ f.source := fun _ hz => hz.2
  let J := integralLocalHomologyNeighborhoodIso n p U hU hpU
  let Jg := integralLocalHomologyNeighborhoodIso n (e p) g.source g.open_source hga
  let Ie := integralLocalHomologyOpenPartialHomeomorphIso n e p hx
  let If := integralLocalHomologyOpenPartialHomeomorphIso n f p hy
  let Ig := integralLocalHomologyOpenPartialHomeomorphIso n g (e p) hga
  have hUeg : MapsTo e U g.source := by
    intro z hz
    change e z ∈ e.target ∧ e.symm (e z) ∈ f.source
    refine ⟨e.map_source hz.1, ?_⟩
    rw [e.left_inv hz.1]
    exact hz.2
  let q : C(U, g.source) :=
    ⟨fun z => ⟨e z, hUeg z.property⟩,
      ((e.continuousOn.mono hUe).domRestrict).subtype_mk _⟩
  have hq : MapsTo q ({(⟨p, hpU⟩ : U)}ᶜ : Set U)
      ({(⟨e p, hga⟩ : g.source)}ᶜ : Set g.source) := by
    intro z hz heq
    apply hz
    apply Subtype.ext
    apply e.injOn z.property.1 hx
    exact congrArg (fun w : g.source => (w : E)) heq
  let F : C(U, E) := ⟨fun z => f z, (f.continuousOn.mono hUf).domRestrict⟩
  have hF : MapsTo F ({(⟨p, hpU⟩ : U)}ᶜ : Set U) ({f p}ᶜ : Set E) :=
    fun z hz heq => hz (Subtype.ext (f.injOn z.property.2 hy heq))
  let G : C(g.source, E) := ⟨fun z => g z, g.continuousOn.domRestrict⟩
  have hG : MapsTo G ({(⟨e p, hga⟩ : g.source)}ᶜ : Set g.source)
      ({g (e p)}ᶜ : Set E) :=
    fun z hz heq => hz (Subtype.ext (g.injOn z.property hga heq))
  let Te := toContinuousMap (Homeomorph.subRight (e p))
  let Tf := toContinuousMap (Homeomorph.subRight (f p))
  let Tg := toContinuousMap (Homeomorph.subRight (g (e p)))
  have hTe : MapsTo Te ({e p}ᶜ : Set E) ({0}ᶜ : Set E) := fun _ hz => sub_ne_zero.mpr hz
  have hTf : MapsTo Tf ({f p}ᶜ : Set E) ({0}ᶜ : Set E) := fun _ hz => sub_ne_zero.mpr hz
  have hTg : MapsTo Tg ({g (e p)}ᶜ : Set E) ({0}ᶜ : Set E) := fun _ hz => sub_ne_zero.mpr hz
  change (integralRelativeHomologyMap n Tg hTg).comp Ig.hom.hom =
    c • integralRelativeHomologyMap n Te hTe at hsign
  have heJ : Ie.hom.hom.comp J.hom.hom =
      Jg.hom.hom.comp (integralRelativeHomologyMap n q hq) := by
    rw [integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n e p U hU hpU hUe]
    change integralRelativeHomologyMap n _ _ =
      (integralRelativeHomologyMap n _ _).comp (integralRelativeHomologyMap n _ _)
    rw [← integralRelativeHomologyMap_comp]
    rfl
  have hfJ : If.hom.hom.comp J.hom.hom = integralRelativeHomologyMap n F hF :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n f p U hU hpU hUf
  have hgJ : Ig.hom.hom.comp Jg.hom.hom = integralRelativeHomologyMap n G hG :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
      n g (e p) g.source g.open_source hga Subset.rfl
  have hmiddle : Ig.hom.hom.comp (Jg.hom.hom.comp (integralRelativeHomologyMap n q hq)) =
      (integralRelativeHomologyMap n G hG).comp (integralRelativeHomologyMap n q hq) := by
    rw [← LinearMap.comp_assoc, hgJ]
  have hmaps : Tg.comp (G.comp q) = Tf.comp F := by
    ext z
    change f (e.symm (e z)) - f (e.symm (e p)) = f z - f p
    rw [e.left_inv z.property.1, e.left_inv hx]
  let L := c • (integralRelativeHomologyMap n Te hTe).comp Ie.hom.hom
  let R := (integralRelativeHomologyMap n Tf hTf).comp If.hom.hom
  have hcomp : L.comp J.hom.hom = R.comp J.hom.hom := by
    calc
      L.comp J.hom.hom = (c • integralRelativeHomologyMap n Te hTe).comp
          (Ie.hom.hom.comp J.hom.hom) := by
        simp only [L, LinearMap.smul_comp, LinearMap.comp_assoc]
      _ = ((integralRelativeHomologyMap n Tg hTg).comp Ig.hom.hom).comp
          (Ie.hom.hom.comp J.hom.hom) := by rw [hsign]
      _ = (integralRelativeHomologyMap n Tg hTg).comp
          (Ig.hom.hom.comp (Jg.hom.hom.comp (integralRelativeHomologyMap n q hq))) := by
        rw [heJ, LinearMap.comp_assoc]
      _ = (integralRelativeHomologyMap n Tg hTg).comp
          ((integralRelativeHomologyMap n G hG).comp (integralRelativeHomologyMap n q hq)) := by
        rw [hmiddle]
      _ = (integralRelativeHomologyMap n Tf hTf).comp (integralRelativeHomologyMap n F hF) := by
        rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp,
          ← integralRelativeHomologyMap_comp]
        simp only [hmaps]
      _ = (integralRelativeHomologyMap n Tf hTf).comp (If.hom.hom.comp J.hom.hom) := by rw [hfJ]
      _ = R.comp J.hom.hom := (LinearMap.comp_assoc _ _ _).symm
  change L = R
  apply LinearMap.ext
  intro z
  have hz : J.hom.hom (J.inv.hom z) = z := congrArg (fun k => k.hom z) J.inv_hom_id
  have h := LinearMap.congr_fun hcomp (J.inv.hom z)
  change L (J.hom.hom (J.inv.hom z)) = R (J.hom.hom (J.inv.hom z)) at h
  rw [hz] at h
  exact h

theorem oriented_local_homology_chart_maps_eq
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T1Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (x y p : M) (hx : p ∈ (chartAt E x).source) (hy : p ∈ (chartAt E y).source)
    (o : Orientation ℝ (TangentSpace 𝓘(ℝ, E) p) (Fin (Module.finrank ℝ E)))
    (hori : Orientation.map _
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearEquivAt ℝ p
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv o =
      Orientation.map _
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y).continuousLinearEquivAt ℝ p
          (by simpa only [TangentBundle.trivializationAt_baseSet] using hy)).toLinearEquiv o) :
    (integralRelativeHomologyMap (Module.finrank ℝ E)
        (toContinuousMap (Homeomorph.subRight (chartAt E x p)))
        (show MapsTo (Homeomorph.subRight (chartAt E x p))
          ({chartAt E x p}ᶜ : Set E) ({0}ᶜ : Set E)
          from fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
          (chartAt E x) p hx).hom.hom =
      (integralRelativeHomologyMap (Module.finrank ℝ E)
        (toContinuousMap (Homeomorph.subRight (chartAt E y p)))
        (show MapsTo (Homeomorph.subRight (chartAt E y p))
          ({chartAt E y p}ᶜ : Set E) ({0}ᶜ : Set E)
          from fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
          (chartAt E y) p hy).hom.hom := by
  have hdet : 0 < LinearMap.det
      (fderiv ℝ ((chartAt E y) ∘ (chartAt E x).symm) (chartAt E x p)).toLinearMap := by
    have h := det_pos_of_orientations_agree
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearEquivAt ℝ p
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y).continuousLinearEquivAt ℝ p
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hy)).toLinearEquiv
      o _ rfl hori.symm
    have hd := tangent_trivialization_transition_eq_fderiv x y p hx hy
    rw [← hd]
    exact h
  have h := integralLocalHomology_chart_maps_eq_det_sign x y p hx hy
  rw [sign_pos hdet, SignType.coe_one, one_smul] at h
  exact h

open ContinuousMap in
theorem exists_compact_neighborhood_class_with_oriented_chart_maps
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (p : M) (μ : integralLocalHomology (Module.finrank ℝ E) (0 : E)) :
    ∃ (K : Set M) (hK : K ⊆ (chartAt E p).source), IsCompact K ∧ p ∈ interior K ∧
      ∃! a : integralRelativeHomology (Module.finrank ℝ E) Kᶜ,
        ∀ (x : M) (hx : x ∈ K) (y : M) (hy : x ∈ (chartAt E y).source)
          (o : Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E))),
          Orientation.map _
            ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
              (by simpa only [TangentBundle.trivializationAt_baseSet] using hK hx)).toLinearEquiv o =
            Orientation.map _
              ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) y).continuousLinearEquivAt ℝ x
                (by simpa only [TangentBundle.trivializationAt_baseSet] using hy)).toLinearEquiv o →
          integralRelativeHomologyMap (Module.finrank ℝ E)
            (toContinuousMap (Homeomorph.subRight (chartAt E y x)))
            (show MapsTo (Homeomorph.subRight (chartAt E y x))
              ({chartAt E y x}ᶜ : Set E) ({0}ᶜ : Set E)
              from fun _ hz => sub_ne_zero.mpr hz)
            ((integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
              (chartAt E y) x hy).hom.hom
              (integralRelativeHomologyMap (Module.finrank ℝ E) (ContinuousMap.id M)
                (show Kᶜ ⊆ ({x}ᶜ : Set M) from
                  fun _ hz heq => hz (heq.symm ▸ hx)) a)) = μ := by
  obtain ⟨K, hK, hcompact, hpK, a, ha, huniq⟩ := exists_compact_chart_neighborhood_class
    (Module.finrank ℝ E) (chartAt E p) p (mem_chart_source E p) μ
  refine ⟨K, hK, hcompact, hpK, a, ?_, ?_⟩
  · intro x hx y hy o hori
    have hmaps := oriented_local_homology_chart_maps_eq p y x (hK hx) hy o hori
    have h := LinearMap.congr_fun hmaps
      (integralRelativeHomologyMap (Module.finrank ℝ E) (ContinuousMap.id M)
        (show Kᶜ ⊆ ({x}ᶜ : Set M) from fun _ hz heq => hz (heq.symm ▸ hx)) a)
    exact h.symm.trans (ha x hx)
  · intro b hb
    apply huniq b
    intro x hx
    let A := ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hK hx)).toLinearEquiv
    exact hb x hx p (hK hx)
      (Orientation.map _ A.symm (Module.finBasis ℝ E).orientation) rfl

end DifferentialGeometry.Topology

end

noncomputable section

open CategoryTheory Set Bundle Module
open scoped Manifold Topology

universe u v w

namespace DifferentialGeometry.Topology

open scoped Classical in
private theorem orientation_coordinate_class_transition
    {E : Type u} {F : Type v} {H : Type w}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup H]
    (A B : F ≃ₗ[ℝ] E) (o : Orientation ℝ F (Fin (finrank ℝ E)))
    (ω : Orientation ℝ E (Fin (finrank ℝ E))) (c : H) :
    (SignType.sign (LinearMap.det (A.symm.trans B : E →ₗ[ℝ] E)) : ℤ) •
        (if Orientation.map _ A o = ω then c else -c) =
      if Orientation.map _ B o = ω then c else -c := by
  let a := Orientation.map (Fin (finrank ℝ E)) A o
  let b := Orientation.map (Fin (finrank ℝ E)) B o
  have hmap : Orientation.map _ (A.symm.trans B) a = b := by
    rw [DifferentialGeometry.orientation_map_trans]
    change Orientation.map _ B ((Orientation.map _ A).symm (Orientation.map _ A o)) = b
    rw [Equiv.symm_apply_apply]
  have hpos (h : b = a) : 0 < LinearMap.det (A.symm.trans B : E →ₗ[ℝ] E) :=
    (Orientation.map_eq_iff_det_pos a (A.symm.trans B) (by simp)).mp (hmap.trans h)
  have hneg (h : b = -a) : LinearMap.det (A.symm.trans B : E →ₗ[ℝ] E) < 0 :=
    (Orientation.map_eq_neg_iff_det_neg a (A.symm.trans B) (by simp)).mp (hmap.trans h)
  change (SignType.sign (LinearMap.det (A.symm.trans B : E →ₗ[ℝ] E)) : ℤ) •
    (if a = ω then c else -c) = if b = ω then c else -c
  by_cases ha : a = ω
  · by_cases hb : b = ω
    · rw [ite_eq_left ha, ite_eq_left hb, sign_pos (hpos (hb.trans ha.symm))]
      simp
    · have hb' : b = -ω := (Orientation.ne_iff_eq_neg b ω (by simp)).mp hb
      have hba : b = -a := hb'.trans (congrArg Neg.neg ha).symm
      rw [ite_eq_left ha, ite_eq_right hb, sign_neg (hneg hba)]
      simp
  · have ha' : a = -ω := (Orientation.ne_iff_eq_neg a ω (by simp)).mp ha
    by_cases hb : b = ω
    · have hba : b = -a := (Orientation.ne_iff_eq_neg b a (by simp)).mp
        (fun h => ha (h.symm.trans hb))
      rw [ite_eq_right ha, ite_eq_left hb, sign_neg (hneg hba)]
      simp
    · have hb' : b = -ω := (Orientation.ne_iff_eq_neg b ω (by simp)).mp hb
      rw [ite_eq_right ha, ite_eq_right hb, sign_pos (hpos (hb'.trans ha'.symm))]
      simp

private def normalizedChartLocalIso
    {E M : Type u} [NormedAddCommGroup E] [TopologicalSpace M] [T1Space M]
    [ChartedSpace E M] (n : ℕ) (p x : M) (hx : x ∈ (chartAt E p).source) :
    integralLocalHomology n x ≅ integralLocalHomology n (0 : E) :=
  integralLocalHomologyOpenPartialHomeomorphIso n (chartAt E p) x hx ≪≫
    integralRelativeHomologyHomeomorphIso n (Homeomorph.subRight (chartAt E p x))
      ({chartAt E p x}ᶜ : Set E) {0}ᶜ
      (fun _ hz => sub_ne_zero.mpr hz)
      (fun z hz heq => by
        apply hz
        change z + chartAt E p x = chartAt E p x at heq
        exact add_right_cancel (heq.trans (zero_add _).symm))

private def tangentChartOrientation
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (p x : M) (hx : x ∈ (chartAt E p).source)
    (o : Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E))) :
    Orientation ℝ E (Fin (Module.finrank ℝ E)) :=
  Orientation.map _
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv o

open scoped Classical in
private theorem normalized_chart_local_class_coordinate_change
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T1Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (p q x : M) (hp : x ∈ (chartAt E p).source) (hq : x ∈ (chartAt E q).source)
    (o : Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))
    (ω : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (c : integralLocalHomology (Module.finrank ℝ E) (0 : E)) :
    (normalizedChartLocalIso (Module.finrank ℝ E) q x hq).hom.hom
        ((normalizedChartLocalIso (Module.finrank ℝ E) p x hp).inv.hom
          (if tangentChartOrientation p x hp o = ω then c else -c)) =
      if tangentChartOrientation q x hq o = ω then c else -c := by
  let A := ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hp)).toLinearEquiv
  let B := ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) q).continuousLinearEquivAt ℝ x
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hq)).toLinearEquiv
  let I := normalizedChartLocalIso (Module.finrank ℝ E) p x hp
  let J := normalizedChartLocalIso (Module.finrank ℝ E) q x hq
  let b := if tangentChartOrientation p x hp o = ω then c else -c
  have hI : I.hom.hom (I.inv.hom b) = b :=
    congrArg (fun f => f.hom b) I.inv_hom_id
  have h := LinearMap.congr_fun (integralLocalHomology_chart_maps_eq_det_sign p q x hp hq)
    (I.inv.hom b)
  change (SignType.sign (LinearMap.det
      (fderiv ℝ ((chartAt E q) ∘ (chartAt E p).symm) (chartAt E p x)).toLinearMap) : ℤ) •
    I.hom.hom (I.inv.hom b) = J.hom.hom (I.inv.hom b) at h
  rw [hI] at h
  have hderiv := tangent_trivialization_transition_eq_fderiv p q x hp hq
  have hdet : LinearMap.det
      (fderiv ℝ ((chartAt E q) ∘ (chartAt E p).symm) (chartAt E p x)).toLinearMap =
      LinearMap.det (A.symm.trans B : E →ₗ[ℝ] E) :=
    congrArg (fun f : E →L[ℝ] E => LinearMap.det f.toLinearMap) hderiv.symm
  rw [hdet] at h
  exact h.symm.trans (orientation_coordinate_class_transition A B o ω c)

open Classical in
theorem exists_locally_realized_family_of_tangent_orientation_locality
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))
    (ω : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (c : integralLocalHomology (Module.finrank ℝ E) (0 : E))
    (hlocal : ∀ p : M, ∃ (U : Set M) (hUs : U ⊆ (chartAt E p).source),
      IsOpen U ∧ p ∈ U ∧ ∀ (x : M) (hx : x ∈ U),
        (Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              (hUs hx))).toLinearEquiv
          (o x)) =
          (Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ p
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              (mem_chart_source E p))).toLinearEquiv
          (o p))) :
    ∃! μ : ∀ x : M, integralLocalHomology (Module.finrank ℝ E) x,
      (∀ (p x : M) (hx : x ∈ (chartAt E p).source),
        ((integralRelativeHomologyMap (Module.finrank ℝ E)
          (toContinuousMap (Homeomorph.subRight (chartAt E p x)))
          (show MapsTo (Homeomorph.subRight (chartAt E p x))
            ({chartAt E p x}ᶜ : Set E) ({0}ᶜ : Set E) from
              fun _ hz => sub_ne_zero.mpr hz)).comp
          (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
            (chartAt E p) x hx).hom.hom) (μ x) =
          if (Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              hx)).toLinearEquiv
          (o x)) = ω then c else -c) ∧
      ∀ p : M, ∃ L : Set M, IsCompact L ∧ p ∈ interior L ∧
        ∃ a : integralRelativeHomology (Module.finrank ℝ E) Lᶜ,
          ∀ (x : M) (hx : x ∈ L),
            integralRelativeHomologyMap (Module.finrank ℝ E) (ContinuousMap.id M)
              (show Lᶜ ⊆ ({x}ᶜ : Set M) from
                compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) a = μ x := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let μ (x : M) : integralLocalHomology (Module.finrank ℝ E) x :=
    (normalizedChartLocalIso (Module.finrank ℝ E) x x (mem_chart_source E x)).inv.hom
      (if tangentChartOrientation x x (mem_chart_source E x) (o x) = ω then c else -c)
  have hmaps (p x : M) (hx : x ∈ (chartAt E p).source) :
      (normalizedChartLocalIso (Module.finrank ℝ E) p x hx).hom.hom (μ x) =
        if tangentChartOrientation p x hx (o x) = ω then c else -c :=
    normalized_chart_local_class_coordinate_change x p x (mem_chart_source E x) hx (o x) ω c
  refine ⟨μ, ⟨hmaps, ?_⟩, ?_⟩
  · intro p
    obtain ⟨U, hUs, hU, hpU, hori⟩ := hlocal p
    let d := if tangentChartOrientation p p (mem_chart_source E p) (o p) = ω then c else -c
    obtain ⟨K, hKs, _, hpK, a, ha, _⟩ := exists_compact_chart_neighborhood_class
      (Module.finrank ℝ E) (chartAt E p) p (mem_chart_source E p) d
    obtain ⟨L, hL, hpL, hLU⟩ := exists_compact_between isCompact_singleton
      (isOpen_interior.inter hU) (singleton_subset_iff.mpr ⟨hpK, hpU⟩)
    have hLK : L ⊆ K := hLU.trans (inter_subset_left.trans interior_subset)
    let hKL : MapsTo (ContinuousMap.id M) Kᶜ Lᶜ := compl_subset_compl.mpr hLK
    let b := integralRelativeHomologyMap (Module.finrank ℝ E) (ContinuousMap.id M) hKL a
    refine ⟨L, hL, hpL (mem_singleton p), b, ?_⟩
    intro x hx
    let I := normalizedChartLocalIso (Module.finrank ℝ E) p x (hKs (hLK hx))
    apply I.toLinearEquiv.injective
    change I.hom.hom _ = I.hom.hom (μ x)
    have hpoint := hmaps p x (hKs (hLK hx))
    have hconst : tangentChartOrientation p x (hKs (hLK hx)) (o x) =
        tangentChartOrientation p p (mem_chart_source E p) (o p) :=
      hori x (hLU hx).2
    rw [hconst] at hpoint
    change I.hom.hom (μ x) = d at hpoint
    rw [hpoint]
    let hLx : MapsTo (ContinuousMap.id M) Lᶜ ({x}ᶜ : Set M) :=
      compl_subset_compl.mpr (singleton_subset_iff.mpr hx)
    have hcomp := LinearMap.congr_fun (integralRelativeHomologyMap_comp (Module.finrank ℝ E)
      (ContinuousMap.id M) (ContinuousMap.id M) hKL hLx) a
    exact (congrArg I.hom.hom hcomp.symm).trans (ha x (hLK hx))
  · intro ν hν
    funext x
    apply (normalizedChartLocalIso (Module.finrank ℝ E) x x
      (mem_chart_source E x)).toLinearEquiv.injective
    exact (hν.1 x x (mem_chart_source E x)).trans
      (hmaps x x (mem_chart_source E x)).symm

end DifferentialGeometry.Topology

end

section
open Bundle Set
open scoped Manifold Topology

universe u

namespace DifferentialGeometry.Topology

open Classical in
theorem exists_locally_realized_family_of_tangent_local_frames
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    (o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))
    (ω : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (c : integralLocalHomology (Module.finrank ℝ E) (0 : E))
    (hframes : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ s : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace 𝓘(ℝ, E) x,
        ∃ hs : IsLocalFrameOn 𝓘(ℝ, E) E 0 s U,
          ∀ (x : M) (hx : x ∈ U), (hs.toBasisAt hx).orientation = o x) :
    ∃! μ : ∀ x : M, integralLocalHomology (Module.finrank ℝ E) x,
      (∀ (p x : M) (hx : x ∈ (chartAt E p).source),
        ((integralRelativeHomologyMap (Module.finrank ℝ E)
          (toContinuousMap (Homeomorph.subRight (chartAt E p x)))
          (show MapsTo (Homeomorph.subRight (chartAt E p x))
            ({chartAt E p x}ᶜ : Set E) ({0}ᶜ : Set E) from
              fun _ hz => sub_ne_zero.mpr hz)).comp
          (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
            (chartAt E p) x hx).hom.hom) (μ x) =
          if (Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              hx)).toLinearEquiv
          (o x)) = ω then c else -c) ∧
      ∀ p : M, ∃ L : Set M, IsCompact L ∧ p ∈ interior L ∧
        ∃ a : integralRelativeHomology (Module.finrank ℝ E) Lᶜ,
          ∀ (x : M) (hx : x ∈ L),
            integralRelativeHomologyMap (Module.finrank ℝ E) (ContinuousMap.id M)
              (show Lᶜ ⊆ ({x}ᶜ : Set M) from
                compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) a = μ x := by
  exact exists_locally_realized_family_of_tangent_orientation_locality o ω c
    (tangent_orientation_locality_of_local_frames o hframes)

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/LocalOrientation.lean ======
