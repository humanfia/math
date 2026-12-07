import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Coefficient sections on regions avoiding infinity

A region in a one-point compactification that avoids infinity is exactly a
region in its finite part. Locally constant sheet labels therefore lift to
that entire region without making any extension across its boundary.
-/

namespace Submission.Lib.HS304TestTopology

open Set

/-- A region avoiding the image of infinity is homeomorphic to its finite
part, with no closedness or compactness assumption on the region. -/
noncomputable def finitePartRegionHomeomorph {X Y : Type*} [TopologicalSpace X]
    (q : OnePoint X → Y) (V : Set Y) (hinfty : q OnePoint.infty ∉ V) :
    {x : X | q (OnePoint.some x) ∈ V} ≃ₜ {x : OnePoint X | q x ∈ V} := by
  let D : Set (OnePoint X) := q ⁻¹' V
  have hsurj : Function.Surjective (D.restrictPreimage (OnePoint.some : X → OnePoint X)) := by
    intro x
    have hne : x.1 ≠ OnePoint.infty := by
      intro h
      exact hinfty (h ▸ x.2)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hne
    refine ⟨⟨w, ?_⟩, ?_⟩
    · change q (OnePoint.some w) ∈ V
      rw [hw]
      exact x.2
    · exact Subtype.ext hw
  exact ((OnePoint.isOpenEmbedding_coe (X := X)).isEmbedding.restrictPreimage D).toHomeomorphOfSurjective hsurj

theorem finitePartRegionHomeomorph_apply {X Y : Type*} [TopologicalSpace X]
    (q : OnePoint X → Y) (V : Set Y) (hinfty : q OnePoint.infty ∉ V)
    (x : {x : X | q (OnePoint.some x) ∈ V}) :
    (finitePartRegionHomeomorph q V hinfty x).1 = OnePoint.some x.1 := rfl

/-- A locally constant coefficient section on the finite part defines a
locally constant section on the region in the compactification. -/
noncomputable def finitePartRegionExtension {X Y A : Type*} [TopologicalSpace X]
    (q : OnePoint X → Y) (V : Set Y) (hinfty : q OnePoint.infty ∉ V)
    (f : LocallyConstant {x : X | q (OnePoint.some x) ∈ V} A) :
    LocallyConstant {x : OnePoint X | q x ∈ V} A :=
  f.comap ⟨(finitePartRegionHomeomorph q V hinfty).symm,
    (finitePartRegionHomeomorph q V hinfty).symm.continuous⟩

theorem finitePartRegionExtension_apply {X Y A : Type*} [TopologicalSpace X]
    (q : OnePoint X → Y) (V : Set Y) (hinfty : q OnePoint.infty ∉ V)
    (f : LocallyConstant {x : X | q (OnePoint.some x) ∈ V} A)
    (w : {x : X | q (OnePoint.some x) ∈ V}) :
    finitePartRegionExtension q V hinfty f (finitePartRegionHomeomorph q V hinfty w) = f w := by
  change f ((finitePartRegionHomeomorph q V hinfty).symm
    (finitePartRegionHomeomorph q V hinfty w)) = f w
  rw [Homeomorph.symm_apply_apply]

theorem finitePartRegionExtension_apply_some {X Y A : Type*} [TopologicalSpace X]
    (q : OnePoint X → Y) (V : Set Y) (hinfty : q OnePoint.infty ∉ V)
    (f : LocallyConstant {x : X | q (OnePoint.some x) ∈ V} A) (w : X)
    (hw : q (OnePoint.some w) ∈ V) :
    finitePartRegionExtension q V hinfty f ⟨OnePoint.some w, hw⟩ = f ⟨w, hw⟩ :=
  finitePartRegionExtension_apply q V hinfty f ⟨w, hw⟩

/-- Transport from the finite part retains an equivariant label law. This
applies both to additive finite sheet labels and their circle multipliers. -/
theorem finitePartRegionExtension_intertwines {X Y A : Type*} [TopologicalSpace X]
    (q : OnePoint X → Y) (V : Set Y) (hinfty : q OnePoint.infty ∉ V)
    (f : LocallyConstant {x : X | q (OnePoint.some x) ∈ V} A)
    (r : X → X) (h : OnePoint X → OnePoint X)
    (hsome : ∀ x : X, h (OnePoint.some x) = OnePoint.some (r x))
    (hq : ∀ x : OnePoint X, q (h x) = q x) (Phi : A → A)
    (hf : ∀ w : {x : X | q (OnePoint.some x) ∈ V},
      f ⟨r w.1, by
        change q (OnePoint.some (r w.1)) ∈ V
        rw [← hsome, hq]
        exact w.2⟩ = Phi (f w))
    (y : {x : OnePoint X | q x ∈ V}) :
    finitePartRegionExtension q V hinfty f ⟨h y.1, by
      change q (h y.1) ∈ V
      rw [hq]
      exact y.2⟩ =
      Phi (finitePartRegionExtension q V hinfty f y) := by
  obtain ⟨w, rfl⟩ := (finitePartRegionHomeomorph q V hinfty).surjective y
  have he :
      (⟨h (finitePartRegionHomeomorph q V hinfty w).1,
        by
          change q (h (finitePartRegionHomeomorph q V hinfty w).1) ∈ V
          rw [hq]
          exact (finitePartRegionHomeomorph q V hinfty w).2⟩ :
          {x : OnePoint X | q x ∈ V}) =
      finitePartRegionHomeomorph q V hinfty
        ⟨r w.1, by
          change q (OnePoint.some (r w.1)) ∈ V
          rw [← hsome, hq]
          exact w.2⟩ := by
    apply Subtype.ext
    exact hsome w.1
  rw [he, finitePartRegionExtension_apply, finitePartRegionExtension_apply]
  exact hf w

end Submission.Lib.HS304TestTopology
