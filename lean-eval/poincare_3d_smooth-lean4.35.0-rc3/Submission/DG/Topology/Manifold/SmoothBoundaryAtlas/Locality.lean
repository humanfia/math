-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/SmoothBoundaryAtlas/LocalMaps.lean, DifferentialGeometry/Topology/Manifold/SmoothBoundaryAtlas/Locality.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.SmoothBoundaryAtlas.Maps
import Submission.DG.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
import Submission.DG.Topology.Manifold.PartialDiffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothBoundaryAtlas/LocalMaps.lean ======
section


noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} [NeZero n] {K : Set M} (C : SmoothBoundaryAtlas I n K)
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M']
  {m : ℕ} [NeZero m] {K' : Set M'} (C' : SmoothBoundaryAtlas I' m K')

def partialDiffeomorphOfAmbient
    (φ : PartialDiffeomorph I I' M M' ∞) (x₀ : K) (y₀ : K')
    (hK : ∀ x ∈ φ.source, x ∈ K ↔ φ x ∈ K') :
    let _ := C.toChartedSpace
    let _ := C'.toChartedSpace
    PartialDiffeomorph (𝓡∂ n) (𝓡∂ m) K K' ∞ := by
  let _ := C.toChartedSpace
  let _ := C'.toChartedSpace
  let ψ := OpenPartialHomeomorph.restrictSubtypes φ.toOpenPartialHomeomorph K K' x₀ y₀ hK
  refine
    { ψ with
      contMDiffOn_toFun := ?_
      contMDiffOn_invFun := ?_ }
  · apply (C'.contMDiffOn_iff_subtype_val _ _).mpr
    have h := φ.contMDiffOn_toFun.comp C.contMDiff_subtype_val.contMDiffOn
      (fun x hx => hx)
    apply h.congr
    intro x hx
    exact OpenPartialHomeomorph.restrictSubtypes_apply φ.toOpenPartialHomeomorph K K' x₀ y₀ hK x hx
  · apply (C.contMDiffOn_iff_subtype_val _ _).mpr
    have h := φ.contMDiffOn_invFun.comp C'.contMDiff_subtype_val.contMDiffOn
      (fun x hx => hx)
    apply h.congr
    intro x hx
    exact OpenPartialHomeomorph.restrictSubtypes_symm_apply φ.toOpenPartialHomeomorph K K' x₀ y₀ hK x hx

theorem partialDiffeomorphOfAmbient_source
    (φ : PartialDiffeomorph I I' M M' ∞) (x₀ : K) (y₀ : K')
    (hK : ∀ x ∈ φ.source, x ∈ K ↔ φ x ∈ K') :
    let _ := C.toChartedSpace
    let _ := C'.toChartedSpace
    (C.partialDiffeomorphOfAmbient C' φ x₀ y₀ hK).source = Subtype.val ⁻¹' φ.source := rfl

theorem partialDiffeomorphOfAmbient_apply_val
    (φ : PartialDiffeomorph I I' M M' ∞) (x₀ : K) (y₀ : K')
    (hK : ∀ x ∈ φ.source, x ∈ K ↔ φ x ∈ K') (x : K) (hx : x.val ∈ φ.source) :
    (C.partialDiffeomorphOfAmbient C' φ x₀ y₀ hK x).val = φ x.val :=
  OpenPartialHomeomorph.restrictSubtypes_apply φ.toOpenPartialHomeomorph K K' x₀ y₀ hK x hx

theorem partialDiffeomorphOfAmbient_symm_apply_val
    (φ : PartialDiffeomorph I I' M M' ∞) (x₀ : K) (y₀ : K')
    (hK : ∀ x ∈ φ.source, x ∈ K ↔ φ x ∈ K') (y : K') (hy : y.val ∈ φ.target) :
    let _ := C.toChartedSpace
    let _ := C'.toChartedSpace
    ((C.partialDiffeomorphOfAmbient C' φ x₀ y₀ hK).symm y).val = φ.symm y.val :=
  OpenPartialHomeomorph.restrictSubtypes_symm_apply φ.toOpenPartialHomeomorph K K' x₀ y₀ hK y hy


def partialDiffeomorphOfBoundaryChart
    (φ : PartialDiffeomorph I (𝓡 n) M (EuclideanSpace ℝ (Fin n)) ∞) (x₀ : K)
    (hK : ∀ x ∈ φ.source, x ∈ K ↔ 0 ≤ φ x 0) :
    let _ := C.toChartedSpace
    PartialDiffeomorph (𝓡∂ n) (𝓡∂ n) K (EuclideanHalfSpace n) ∞ := by
  let _ := C.toChartedSpace
  let ψ := OpenPartialHomeomorph.restrictSubtypes φ.toOpenPartialHomeomorph
    K {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0} x₀ (0 : EuclideanHalfSpace n) hK
  refine
    { ψ with
      contMDiffOn_toFun := ?_
      contMDiffOn_invFun := ?_ }
  · intro x hx
    rw [contMDiffWithinAt_iff_target]
    refine ⟨ψ.continuousOn x hx, ?_⟩
    have h := φ.contMDiffOn_toFun.comp C.contMDiff_subtype_val.contMDiffOn (fun y hy => hy)
    have heq : EqOn (fun y : K => (ψ y).val) (φ ∘ Subtype.val) ψ.source := by
      intro y hy
      exact OpenPartialHomeomorph.restrictSubtypes_apply φ.toOpenPartialHomeomorph
        K {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0} x₀ (0 : EuclideanHalfSpace n) hK y hy
    change ContMDiffWithinAt (𝓡∂ n) (𝓡 n) ∞ (fun y : K => (ψ y).val) ψ.source x
    exact (h.congr heq) x hx
  · apply (C.contMDiffOn_iff_subtype_val _ _).mpr
    have h := φ.contMDiffOn_invFun.comp (𝓡∂ n).contMDiff.contMDiffOn (fun y hy => hy)
    apply h.congr
    intro y hy
    exact OpenPartialHomeomorph.restrictSubtypes_symm_apply φ.toOpenPartialHomeomorph
      K {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0} x₀ (0 : EuclideanHalfSpace n) hK y hy

theorem partialDiffeomorphOfBoundaryChart_source
    (φ : PartialDiffeomorph I (𝓡 n) M (EuclideanSpace ℝ (Fin n)) ∞) (x₀ : K)
    (hK : ∀ x ∈ φ.source, x ∈ K ↔ 0 ≤ φ x 0) :
    let _ := C.toChartedSpace
    (C.partialDiffeomorphOfBoundaryChart φ x₀ hK).source = Subtype.val ⁻¹' φ.source := rfl

theorem partialDiffeomorphOfBoundaryChart_apply_val
    (φ : PartialDiffeomorph I (𝓡 n) M (EuclideanSpace ℝ (Fin n)) ∞) (x₀ : K)
    (hK : ∀ x ∈ φ.source, x ∈ K ↔ 0 ≤ φ x 0) (x : K) (hx : x.val ∈ φ.source) :
    (C.partialDiffeomorphOfBoundaryChart φ x₀ hK x).val = φ x.val :=
  OpenPartialHomeomorph.restrictSubtypes_apply φ.toOpenPartialHomeomorph K
    {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0} x₀ (0 : EuclideanHalfSpace n) hK x hx

theorem partialDiffeomorphOfBoundaryChart_symm_apply_val
    (φ : PartialDiffeomorph I (𝓡 n) M (EuclideanSpace ℝ (Fin n)) ∞) (x₀ : K)
    (hK : ∀ x ∈ φ.source, x ∈ K ↔ 0 ≤ φ x 0)
    (y : EuclideanHalfSpace n) (hy : y.val ∈ φ.target) :
    let _ := C.toChartedSpace
    ((C.partialDiffeomorphOfBoundaryChart φ x₀ hK).symm y).val = φ.symm y.val :=
  OpenPartialHomeomorph.restrictSubtypes_symm_apply φ.toOpenPartialHomeomorph K
    {v : EuclideanSpace ℝ (Fin n) | 0 ≤ v 0} x₀ (0 : EuclideanHalfSpace n) hK y hy

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothBoundaryAtlas/LocalMaps.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothBoundaryAtlas/Locality.lean ======
section


section

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} [NeZero n] {K : Set M} (C : SmoothBoundaryAtlas I n K)
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M']
  {m : ℕ} [NeZero m] {K' : Set M'} (C' : SmoothBoundaryAtlas I' m K')


theorem isLocalDiffeomorphAt_of_ambient_chart_eq
    (φ : PartialDiffeomorph I I' M M' ∞) (x₀ : K) (y₀ : K')
    (hK : ∀ x ∈ φ.source, x ∈ K ↔ φ x ∈ K')
    (f : K → K') (hf : ∀ x : K, x.val ∈ φ.source → (f x).val = φ x.val)
    (x : K) (hx : x.val ∈ φ.source) :
    let _ := C.toChartedSpace
    let _ := C'.toChartedSpace
    IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ m) ∞ f x := by
  let _ := C.toChartedSpace
  let _ := C'.toChartedSpace
  let ψ := C.partialDiffeomorphOfAmbient C' φ x₀ y₀ hK
  have hlocal := ψ.isLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ m) ∞ hx
  apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq _ hlocal
  filter_upwards [(φ.open_source.preimage continuous_subtype_val).mem_nhds hx] with y hy
  apply Subtype.ext
  exact (hf y hy).trans (C.partialDiffeomorphOfAmbient_apply_val C' φ x₀ y₀ hK y hy).symm

end DifferentialGeometry.Topology.SmoothBoundaryAtlas

end

end

section

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} [NeZero n] {K : Set M} (C : SmoothBoundaryAtlas I n K)
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M']
  {m : ℕ} [NeZero m] {K' : Set M'} (D : SmoothBoundaryAtlas I' m K')

theorem isLocalDiffeomorphAt_of_open_ambient_map
    (U : TopologicalSpace.Opens M) (g : U → M')
    (hg : IsLocalDiffeomorph I I' ∞ g)
    (hK : ∀ y : U, y.val ∈ K ↔ g y ∈ K')
    (f : K → K') (hf : ∀ (y : K) (hy : y.val ∈ U), (f y).val = g ⟨y.val,hy⟩)
    (x : K) (hx : x.val ∈ U) :
    let _ := C.toChartedSpace
    let _ := D.toChartedSpace
    IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ m) ∞ f x := by
  let _ := C.toChartedSpace
  let _ := D.toChartedSpace
  let xU : U := ⟨x.val,hx⟩
  obtain ⟨φ,hxφ,hφ⟩ := hg xU
  let j := PartialDiffeomorph.subtypeVal (I := I) U ⟨xU⟩
  let ψ := j.symm.trans φ
  have hinv (y : M) (hy : y ∈ U) : j.symm y = ⟨y,hy⟩ := by
    apply Subtype.ext
    exact (U.openPartialHomeomorphSubtypeCoe ⟨xU⟩).right_inv (by simpa using hy)
  have hsource (y : M) (hy : y ∈ ψ.source) : y ∈ U := by
    have hh := hy.1
    simpa [j, PartialDiffeomorph.subtypeVal] using hh
  have heq (y : M) (hy : y ∈ ψ.source) : ψ y = g ⟨y,hsource y hy⟩ := by
    change φ (j.symm y) = _
    exact (hφ hy.2).symm.trans (congrArg g (hinv y (hsource y hy)))
  apply C.isLocalDiffeomorphAt_of_ambient_chart_eq D ψ x (f x)
  · intro y hy
    exact (hK ⟨y,hsource y hy⟩).trans (by rw [heq y hy])
  · intro y hy
    exact (hf y (hsource y.val hy)).trans (heq y.val hy).symm
  · refine ⟨?_,?_⟩
    · simpa [j, PartialDiffeomorph.subtypeVal] using hx
    · change j.symm x.val ∈ φ.source
      exact (hinv x.val hx).symm ▸ hxφ

end DifferentialGeometry.Topology.SmoothBoundaryAtlas

end

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothBoundaryAtlas/Locality.lean ======
