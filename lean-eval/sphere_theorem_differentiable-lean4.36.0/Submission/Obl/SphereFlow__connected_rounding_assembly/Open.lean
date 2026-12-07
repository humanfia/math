import Mathlib
import ChallengeDeps

set_option linter.unusedSectionVars false

open Bundle Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__connected_rounding_assembly

open scoped Classical

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]
  (U : Opens M)

lemma mfderiv_val (x : U) :
    mfderiv I I (Subtype.val : U → M) x =
      (ContinuousLinearMap.id ℝ E : E →L[ℝ] E) := by
  apply HasMFDerivAt.mfderiv
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  change HasFDerivWithinAt (writtenInExtChartAt I I x (Subtype.val : U → M))
    (ContinuousLinearMap.id ℝ E) (range I) (extChartAt I x x)
  rw [I.range_eq_univ, hasFDerivWithinAt_univ]
  apply (hasFDerivAt_id (extChartAt I x x)).congr_of_eventuallyEq
  filter_upwards [extChartAt_target_mem_nhds (I := I) x] with y hy
  change extChartAt I x.val (((extChartAt I x).symm y).val) = y
  change extChartAt I x ((extChartAt I x).symm y) = y
  exact (extChartAt I x).right_inv hy

lemma mdiff_val_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {JH : Type*} [TopologicalSpace JH] {J : ModelWithCorners ℝ F JH}
    {N : Type*} [TopologicalSpace N] [ChartedSpace JH N] [IsManifold J 1 N]
    {f : M → N} {x : U} :
    MDifferentiableAt I J (fun x : U ↦ f x) x ↔ MDifferentiableAt I J f x.val :=
  (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtype_val _ _).symm

lemma mpullback_val (X : (x : M) → TangentSpace I x) :
    VectorField.mpullback I I (Subtype.val : U → M) X = fun x ↦ X x.val := by
  funext x
  simp only [VectorField.mpullback, mfderiv_val]
  change (ContinuousLinearMap.id ℝ E).inverse (X x.val) = X x.val
  simp only [ContinuousLinearMap.inverse_id]
  rfl

lemma contMDiffAt_restrict_iff (X : (x : M) → TangentSpace I x) (x : U) :
    ContMDiffAt I I.tangent ∞ (fun y : U ↦ TotalSpace.mk' E (E := TangentSpace I) y (X y.val)) x ↔
      ContMDiffAt I I.tangent ∞ (fun y : M ↦ TotalSpace.mk' E y (X y)) x.val := by
  constructor
  · intro h
    apply (contMDiffAt_subtype_iff (U := U)).mp
    have ht := (contMDiff_subtype_val (I := I) (U := U) (n := ∞)).contMDiff_tangentMap
      (m := ∞) (by simp)
    have hh := ht.contMDiffAt.comp x h
    simp only [Function.comp_def, tangentMap, mfderiv_val] at hh
    exact hh
  · intro h
    have hh := h.mpullback_vectorField_preimage
      (contMDiff_subtype_val (I := I) (U := U) (n := ∞) x)
      (by rw [mfderiv_val]; exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩) (by simp)
    simpa only [mpullback_val] using hh

lemma mdifferentiableAt_restrict_iff (X : (x : M) → TangentSpace I x) (x : U) :
    MDifferentiableAt I I.tangent (fun y : U ↦ TotalSpace.mk' E (E := TangentSpace I) y (X y.val)) x ↔
      MDifferentiableAt I I.tangent (fun y : M ↦ TotalSpace.mk' E y (X y)) x.val := by
  constructor
  · intro h
    apply (mdiff_val_iff (I := I) U).mp
    have ht := (contMDiff_subtype_val (I := I) (U := U) (n := ∞)).contMDiff_tangentMap
      (m := ∞) (by simp)
    have hh := (ht.mdifferentiable (by simp)).mdifferentiableAt.comp x h
    simp only [Function.comp_def, tangentMap, mfderiv_val] at hh
    exact hh
  · intro h
    have hh := h.mpullback_vectorField
      (contMDiff_subtype_val (I := I) (U := U) (n := ∞) x)
      (by rw [mfderiv_val]; exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩) (by simp)
    simpa only [mpullback_val] using hh


/-- Extension of a function by zero outside an open set. -/
def extendFun {F : Type*} [Zero F] (f : U → F) (x : M) : F :=
  if hx : x ∈ U then f ⟨x, hx⟩ else 0

@[simp] lemma extendFun_val {F : Type*} [Zero F] (f : U → F) (x : U) :
    extendFun U f x.val = f x := by
  simp [extendFun, x.property]

def extendField (X : (x : U) → TangentSpace I x) : (x : M) → TangentSpace I x :=
  extendFun U X

@[simp] lemma extendField_val (X : (x : U) → TangentSpace I x) (x : U) :
    extendField U X x.val = X x := extendFun_val U X x

lemma extendField_restrict (X : (x : M) → TangentSpace I x) (x : U) :
    extendField (I := I) U (fun y ↦ X y.val) =ᶠ[𝓝 x.val] X := by
  filter_upwards [U.isOpen.mem_nhds x.property] with y hy
  exact extendField_val U (fun y ↦ X y.val) ⟨y, hy⟩

lemma mdifferentiableAt_extendField (X : (x : U) → TangentSpace I x) (x : U)
    (hX : MDifferentiableAt I I.tangent (T% X) x) :
    MDifferentiableAt I I.tangent (T% (extendField U X)) x.val := by
  apply (mdifferentiableAt_restrict_iff U _ x).mp
  simpa only [extendField_val] using hX

lemma contMDiffAt_extendField (X : (x : U) → TangentSpace I x) (x : U)
    (hX : ContMDiffAt I I.tangent ∞ (T% X) x) :
    ContMDiffAt I I.tangent ∞ (T% (extendField U X)) x.val := by
  apply (contMDiffAt_restrict_iff U _ x).mp
  simpa only [extendField_val] using hX

lemma contMDiff_extendField (hU : IsClosed (U : Set M))
    (X : (x : U) → TangentSpace I x) (hX : ContMDiff I I.tangent ∞ (T% X)) :
    ContMDiff I I.tangent ∞ (T% (extendField U X)) := by
  intro x
  by_cases hx : x ∈ U
  · exact contMDiffAt_extendField U X ⟨x, hx⟩ (hX ⟨x, hx⟩)
  · apply (contMDiffAt_zeroSection (IB := I) (F := E) (E := TangentSpace I)).congr_of_eventuallyEq
    filter_upwards [hU.isOpen_compl.mem_nhds hx] with y hy
    change y ∉ U at hy
    simp [extendField, extendFun, hy, zeroSection]
    rfl

lemma mdifferentiableAt_extendFun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : U → F) (x : U) (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) :
    MDifferentiableAt I 𝓘(ℝ, F) (extendFun U f) x.val := by
  apply (mdiff_val_iff (I := I) U).mp
  simpa only [extendFun_val] using hf

lemma mvfderiv_restrict (f : M → ℝ) (x : U)
    (hf : MDifferentiableAt I 𝓘(ℝ) f x.val) :
    mvfderiv I (fun y : U ↦ f y.val) x = mvfderiv I f x.val := by
  have h := mfderiv_comp x hf
    ((contMDiff_subtype_val (I := I) (U := U) (n := ∞) x).mdifferentiableAt (by simp))
  simp only [mfderiv_val] at h
  exact h

lemma mlieBracket_restrict (X Y : (x : M) → TangentSpace I x) (x : U)
    (hX : MDifferentiableAt I I.tangent (T% X) x.val)
    (hY : MDifferentiableAt I I.tangent (T% Y) x.val) :
    VectorField.mlieBracket I (fun y : U ↦ X y.val) (fun y : U ↦ Y y.val) x =
      VectorField.mlieBracket I X Y x.val := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 2) U := IsManifold.of_le (n := ∞) (by simp)
  have h := VectorField.mpullback_mlieBracket hX hY
    (contMDiff_subtype_val (I := I) (U := U) (n := ∞) x) (by simp)
  simpa only [mpullback_val] using h.symm


lemma extendField_add (X Y : (x : U) → TangentSpace I x) :
    extendField U (X + Y) = extendField U X + extendField U Y := by
  funext x
  change extendFun U (X + Y) x = extendFun U X x + extendFun U Y x
  by_cases hx : x ∈ U <;> simp [extendFun, hx]
  rfl

lemma extendField_smul (f : U → ℝ) (X : (x : U) → TangentSpace I x) :
    extendField U (f • X) = extendFun U f • extendField U X := by
  funext x
  change extendFun U (f • X) x = extendFun U f x • extendFun U X x
  by_cases hx : x ∈ U <;> simp [extendFun, hx]
  rfl

end
end Submission.Obl.SphereFlow__connected_rounding_assembly
