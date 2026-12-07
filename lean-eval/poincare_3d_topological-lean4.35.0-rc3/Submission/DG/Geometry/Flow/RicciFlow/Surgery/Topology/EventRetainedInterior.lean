-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/SmoothEmbeddingInterior.lean, DifferentialGeometry/Topology/Manifold/SmoothEmbeddingInteriorImage.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EventRetainedInterior.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Embedding.Lift
import Submission.DG.Topology.Manifold.ImmersionImageNhds
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.EventRetainedMaps
import Submission.DG.Topology.Embedding.Diffeomorph
import Submission.DG.Topology.Manifold.OpenEmbedding
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.EventData

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothEmbeddingInterior.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Manifold

section Range

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
  {K : ModelWithCorners 𝕜 G H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
  {m n : ℕ∞ω} {e : M → N} {f : N → P} {x : M}

theorem IsSmoothEmbedding.contMDiffAt_of_comp_of_range_mem_nhds
    (he : IsSmoothEmbedding I J m e) (hn : n ≤ m)
    (hrange : range e ∈ 𝓝 (e x)) (hfe : ContMDiffAt I K n (f ∘ e) x) :
    ContMDiffAt J K n f (e x) := by
  let U : TopologicalSpace.Opens N := ⟨interior (range e), isOpen_interior⟩
  let y : U := ⟨e x, mem_interior_iff_mem_nhds.mpr hrange⟩
  have hsub : range (Subtype.val : U → N) ⊆ range e := by
    rintro _ ⟨z, rfl⟩
    exact interior_subset z.property
  let r : U → M := he.lift (Subtype.val : U → N) hsub
  have hr : ContMDiff J I n r :=
    (he.contMDiff_lift (contMDiff_subtype_val (I := J) (U := U)) hsub).of_le hn
  have hry : r y = x := he.isEmbedding.injective (he.comp_lift hsub y)
  have hfe' : ContMDiffAt I K n (f ∘ e) (r y) := by
    rw [hry]
    exact hfe
  have hres : ContMDiffAt J K n (fun z : U => f z.val) y := by
    apply (hfe'.comp y hr.contMDiffAt).congr_of_eventuallyEq
    filter_upwards with z
    exact congrArg f (he.comp_lift hsub z).symm
  exact contMDiffAt_subtype_iff.mp hres

end Range

section Interior

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {K : ModelWithCorners ℝ G H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [TopologicalSpace P] [ChartedSpace H'' P]
  {n : ℕ∞ω} {e : M → N} {f : N → P} {x : M}

omit [IsManifold J ∞ N] in
theorem IsSmoothEmbedding.contMDiffAt_of_comp_of_isInteriorPoint
    (he : IsSmoothEmbedding I J ∞ e) (hn : n ≤ ∞)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (hx : I.IsInteriorPoint x)
    (hfe : ContMDiffAt I K n (f ∘ e) x) : ContMDiffAt J K n f (e x) := by
  have hrange : range e ∈ 𝓝 (e x) := by
    simpa only [image_univ] using
      DifferentialGeometry.Topology.immersion_image_mem_nhds
        (he.isImmersion.isImmersionAt x) hdim hx (s := univ) Filter.univ_mem
  exact he.contMDiffAt_of_comp_of_range_mem_nhds hn hrange hfe

end Interior

end Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothEmbeddingInterior.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SmoothEmbeddingInteriorImage.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : M → N} {x : M}

theorem IsSmoothEmbedding.isInteriorPoint_of_mem_interior_range
    (hf : IsSmoothEmbedding I J ∞ f)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hx : f x ∈ interior (range f)) (hfx : J.IsInteriorPoint (f x)) :
    I.IsInteriorPoint x := by
  let U : TopologicalSpace.Opens N := ⟨interior (range f), isOpen_interior⟩
  let y : U := ⟨f x, hx⟩
  have hsub : range (Subtype.val : U → N) ⊆ range f := by
    rintro _ ⟨z, rfl⟩
    exact interior_subset z.property
  let g : U → M := hf.lift (Subtype.val : U → N) hsub
  have hg : ContMDiff J I ∞ g :=
    hf.contMDiff_lift (contMDiff_subtype_val (I := J) (U := U)) hsub
  have hgy : g y = x := hf.isEmbedding.injective (hf.comp_lift hsub y)
  have hcomp : f ∘ g = (Subtype.val : U → N) := funext (hf.comp_lift hsub)
  have hfull : Function.Injective (mfderiv J J (f ∘ g) y) := by
    rw [hcomp]
    exact ((IsSmoothEmbedding.of_opens (I := J) (n := ∞) U).isImmersion.isImmersionAt y).mfderiv_injective
      (by simp)
  rw [mfderiv_comp y (hf.contMDiff.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))] at hfull
  have hinj : Function.Injective (mfderiv J I g y) := Function.Injective.of_comp hfull
  let L : F →L[ℝ] E := mfderiv J I g y
  have hsurj : Function.Surjective (mfderiv J I g y) :=
    (L.toLinearMap.linearEquivOfInjective hinj hdim.symm).surjective
  have hi : I.IsInteriorPoint (g y) :=
    (hg.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv hsurj
      (J.isInteriorPoint_iff_isInteriorPoint_val.mpr hfx)
  rwa [hgy] at hi

end Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SmoothEmbeddingInteriorImage.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EventRetainedInterior.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

theorem exists_oldTerminal_eq_of_mem_interior_old
    (x : E.incoming.terminalRegularOpen)
    (hx : x.1 ∈ interior (Subtype.val '' E.old)) :
    letI : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
    ∃ w : E.old, E.oldTerminal w = x ∧ (𝓡∂ 3).IsInteriorPoint w ∧
      E.RegularCrossing x.1 (E.oldOutput w) := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
  obtain ⟨z, hz, hzx⟩ := interior_subset hx
  let w : E.old := ⟨z, hz⟩
  have hrange : Set.range (fun y : E.old => (y.1.1 : P.Carrier)) =
      Subtype.val '' E.old := by
    ext p
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.1, y.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  have hw : (𝓡∂ 3).IsInteriorPoint w :=
    E.old_induced.isInteriorPoint_of_mem_interior_range rfl (by
      change z.1 ∈ interior _
      rw [hrange, hzx]
      exact hx) BoundarylessManifold.isInteriorPoint
  exact ⟨w, Subtype.ext ((E.oldTerminal_eq w).trans hzx), hw, w, hw, hzx, rfl⟩

theorem exists_oldTerminal_eq_of_mem_interior_retained
    (hOld : E.old = E.transition.trace.retainedCore)
    (x : E.incoming.terminalRegularOpen)
    (hx : x.1 ∈ interior (Subtype.val '' E.transition.trace.retainedCore)) :
    ∃ z : E.old, E.oldTerminal z = x ∧ E.RegularCrossing x.val (E.oldOutput z) ∧
      E.transition.trace.presentation (E.transition.trace.capping.coreInclusion z.val) =
        Sum.inl (E.oldOutput z) := by
  rw [← hOld] at hx
  obtain ⟨z, hz, _, hcross⟩ := E.exists_oldTerminal_eq_of_mem_interior_old x hx
  exact ⟨z, hz, hcross, E.oldOutput_eq z⟩

end MetricCutCapEvent

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

noncomputable section
open Set Function Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent

universe u
variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

theorem exists_regularCrossing_of_mem_interior_oldOutput
    (q : Q.Carrier) (hq : q ∈ interior (range E.oldOutput)) :
    ∃ p : P.Carrier, E.RegularCrossing p q := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.transition.trace.tubes.core := E.transition.coreCharts
  let : IsManifold (𝓡∂ 3) ∞ E.transition.trace.tubes.core := E.transition.coreSmooth
  let : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
  let : IsManifold (𝓡∂ 3) ∞ E.old := E.oldSmooth
  let V : Opens Q.Carrier := ⟨interior (range E.oldOutput), isOpen_interior⟩
  let i : V → Q.Carrier ⊕ E.discarded.Carrier := fun y => Sum.inl y.val
  have hi : IsSmoothEmbedding ThreeModel ThreeModel ∞ i :=
    (IsSmoothEmbedding.sumInl (I := ThreeModel) (M := Q.Carrier)
      (M' := E.discarded.Carrier)).comp_of_boundarylessManifold_middle
        (IsSmoothEmbedding.of_opens V) (by simp)
  let z : V → E.capped.Carrier := E.transition.presentation.symm ∘ i
  have hz : IsSmoothEmbedding ThreeModel ThreeModel ∞ z :=
    hi.diffeomorph_comp E.transition.presentation.symm
  have hsub : range z ⊆ range E.transition.trace.capping.coreInclusion := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := interior_subset y.property
    refine ⟨x.val, ?_⟩
    apply E.transition.presentation.injective
    change E.transition.presentation (E.transition.trace.capping.coreInclusion x.val) =
      E.transition.presentation (E.transition.presentation.symm (i y))
    rw [E.transition.presentation.apply_symm_apply]
    exact (congrFun E.transition.presentation_eq (E.transition.trace.capping.coreInclusion x.val)).trans
      ((E.oldOutput_eq x).trans (congrArg Sum.inl hx))
  let k : V → E.transition.trace.tubes.core :=
    E.transition.core_inclusion_smooth.lift z hsub
  have hk : ContMDiff ThreeModel (𝓡∂ 3) ∞ k :=
    E.transition.core_inclusion_smooth.contMDiff_lift hz.contMDiff hsub
  have hkz : E.transition.trace.capping.coreInclusion ∘ k = z :=
    funext (E.transition.core_inclusion_smooth.comp_lift hsub)
  let f : V → P.Carrier := Subtype.val ∘ k
  have hf : ContMDiff ThreeModel ThreeModel ∞ f := E.transition.core_induced.contMDiff.comp hk
  have hkinj (y : V) : Injective (mfderiv ThreeModel (𝓡∂ 3) k y) := by
    have hinj := (hz.isImmersion.isImmersionAt y).mfderiv_injective (by simp)
    rw [← hkz, mfderiv_comp y
      (E.transition.core_inclusion_smooth.contMDiff.mdifferentiableAt (by simp))
      (hk.mdifferentiableAt (by simp))] at hinj
    exact Function.Injective.of_comp hinj
  have hfinj (y : V) : Injective (mfderiv ThreeModel ThreeModel f y) := by
    have hi := (E.transition.core_induced.isImmersion.isImmersionAt (k y)).mfderiv_injective (by simp)
    rw [show f = Subtype.val ∘ k from rfl,
      mfderiv_comp y (E.transition.core_induced.contMDiff.mdifferentiableAt (by simp))
        (hk.mdifferentiableAt (by simp))]
    exact hi.comp (hkinj y)
  have hlocal := DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
    f hf hfinj rfl
  have hmem (y : V) : ∃ x : E.old, f y = x.val.val ∧ E.oldOutput x = y.val := by
    obtain ⟨x, hx⟩ := interior_subset y.property
    have hkx : k y = x.val := by
      apply E.transition.core_inclusion_smooth.isEmbedding.injective
      rw [E.transition.core_inclusion_smooth.comp_lift hsub y]
      apply E.transition.presentation.injective
      change E.transition.presentation (E.transition.presentation.symm (i y)) = _
      rw [E.transition.presentation.apply_symm_apply]
      exact ((congrFun E.transition.presentation_eq
        (E.transition.trace.capping.coreInclusion x.val)).trans
          ((E.oldOutput_eq x).trans (congrArg Sum.inl hx))).symm
    exact ⟨x, congrArg Subtype.val hkx, hx⟩
  have hsubold : range f ⊆ Subtype.val '' E.old := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx, _⟩ := hmem y
    exact ⟨x.val, x.property, hx.symm⟩
  let y : V := ⟨q, hq⟩
  obtain ⟨x, hxy, hxq⟩ := hmem y
  have hpi : x.val.val ∈ interior (Subtype.val '' E.old) := by
    rw [← hxy]
    apply interior_mono hsubold
    rw [hlocal.isOpenMap.isOpen_range.interior_eq]
    exact mem_range_self y
  obtain ⟨x', hx', _, hcross⟩ :=
    E.exists_oldTerminal_eq_of_mem_interior_old (E.oldTerminal x) (by
      rw [E.oldTerminal_eq]
      exact hpi)
  have heq : x' = x := E.oldTerminal_isSmoothEmbedding.isEmbedding.injective hx'
  refine ⟨x.val.val, ?_⟩
  simpa only [heq, hxq, E.oldTerminal_eq] using hcross

theorem exists_terminal_regularCrossing_of_mem_interior_oldOutput
    (q : Q.Carrier) (hq : q ∈ interior (range E.oldOutput)) :
    ∃ p : E.incoming.terminalRegularOpen, E.RegularCrossing p.val q := by
  obtain ⟨p, x, hx, hxp, hxq⟩ := E.exists_regularCrossing_of_mem_interior_oldOutput q hq
  refine ⟨E.oldTerminal x, x, hx, ?_, hxq⟩
  exact (E.oldTerminal_eq x).symm

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.MetricCutCapEvent
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/EventRetainedInterior.lean ======
