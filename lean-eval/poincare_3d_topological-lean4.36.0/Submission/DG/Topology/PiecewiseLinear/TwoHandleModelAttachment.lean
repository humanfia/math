-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SmoothChartFamilyGluing.lean, DifferentialGeometry/Topology/PiecewiseLinear/SmoothHandleModelAttachment.lean, DifferentialGeometry/Topology/PiecewiseLinear/HandleModelCharts.lean, DifferentialGeometry/Topology/PiecewiseLinear/TwoHandleModelAttachment.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Submission.DG.Topology.InvarianceOfDomainManifold
import Submission.DG.Topology.Attachment.Basic
import Submission.DG.Topology.Handle.SmoothStage
import Submission.DG.Topology.Manifold.Attachment.AdjunctionSeparation
import Submission.DG.Topology.PiecewiseLinear.ConcaveCornerChart

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SmoothChartFamilyGluing.lean ======
section


open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isManifold_of_isOpenEmbedding_of_charts
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {X : Type} [TopologicalSpace X] {J : Type}
    (U : TopologicalSpace.Opens M) (ι : M → X) (hι : IsOpenEmbedding (fun p : U => ι p.val))
    (κ : J → OpenPartialHomeomorph X (EuclideanHalfSpace 3))
    (hcov : ∀ x, x ∈ ι '' U ∨ ∃ j, x ∈ (κ j).source)
    (hκκ : ∀ j k, ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ((κ j).symm.trans (κ k))
      ((κ j).symm.trans (κ k)).source)
    (hfwd : ∀ j, ∀ m ∈ U, ι m ∈ (κ j).source →
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (fun m => κ j (ι m)) m)
    (Θ : J → EuclideanHalfSpace 3 → M)
    (hbwd : ∀ j, ∀ y ∈ (κ j).target, (κ j).symm y ∈ ι '' U →
      Θ j y ∈ U ∧ (κ j).symm y = ι (Θ j y) ∧ ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (Θ j) y) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) X,
      letI := cs
      IsManifold (𝓡∂ 3) ∞ X ∧
        ∀ m ∈ U, ((𝓡∂ 3).IsBoundaryPoint (ι m) ↔ (𝓡∂ 3).IsBoundaryPoint m) := by
  classical
  have hιU : IsOpen (ι '' U) := by
    have h : range (fun p : U => ι p.val) = ι '' U := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p.val, p.2, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨⟨m, hm⟩, rfl⟩
    rw [← h]
    exact hι.isOpen_range
  let chartL : U → OpenPartialHomeomorph X (EuclideanHalfSpace 3) :=
    fun p => (chartAt (EuclideanHalfSpace 3) p).lift_openEmbedding hι
  let chartFn : X → OpenPartialHomeomorph X (EuclideanHalfSpace 3) := fun x =>
    if hx : x ∈ ι '' U then chartL ⟨hx.choose, hx.choose_spec.1⟩
    else κ ((hcov x).resolve_left hx).choose
  let cs : ChartedSpace (EuclideanHalfSpace 3) X :=
    { atlas := range chartL ∪ range κ
      chartAt := chartFn
      mem_chart_source := fun x => by
        by_cases hx : x ∈ ι '' U
        · simp only [chartFn, dite_eq_left hx]
          exact ⟨_, mem_chart_source _ _, hx.choose_spec.2⟩
        · simp only [chartFn, dite_eq_right hx]
          exact ((hcov x).resolve_left hx).choose_spec
      chart_mem_atlas := fun x => by
        by_cases hx : x ∈ ι '' U
        · simp only [chartFn, dite_eq_left hx]
          exact Or.inl ⟨_, rfl⟩
        · simp only [chartFn, dite_eq_right hx]
          exact Or.inr ⟨_, rfl⟩ }
  refine ⟨cs, ?_, ?_⟩
  · apply isManifold_of_contDiffOn (𝓡∂ 3) ∞ X
    intro e e' he he'
    have hT : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (e.symm.trans e') (e.symm.trans e').source := by
      change e ∈ range chartL ∪ range κ at he
      change e' ∈ range chartL ∪ range κ at he'
      rcases he with ⟨p, rfl⟩ | ⟨j, rfl⟩
      · rcases he' with ⟨q, rfl⟩ | ⟨k, rfl⟩
        · change ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞
            (((chartAt (EuclideanHalfSpace 3) p).lift_openEmbedding hι).symm.trans
              ((chartAt (EuclideanHalfSpace 3) q).lift_openEmbedding hι))
            (((chartAt (EuclideanHalfSpace 3) p).lift_openEmbedding hι).symm.trans
              ((chartAt (EuclideanHalfSpace 3) q).lift_openEmbedding hι)).source
          rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
          exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)).comp
            ((contMDiffOn_symm_of_mem_maximalAtlas
              (IsManifold.chart_mem_maximalAtlas p)).mono fun z hz => hz.1)
            fun z hz => hz.2
        · intro y hy
          apply ContMDiffAt.contMDiffWithinAt
          have hy1 : y ∈ (chartAt (EuclideanHalfSpace 3) p).target := hy.1
          have hmS : ι ((chartAt (EuclideanHalfSpace 3) p).symm y).val ∈ (κ k).source := hy.2
          have h1 : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (chartAt (EuclideanHalfSpace 3) p).symm y :=
            (contMDiffOn_symm_of_mem_maximalAtlas
              (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt
              ((chartAt (EuclideanHalfSpace 3) p).open_target.mem_nhds hy1)
          have h2 : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (Subtype.val : U → M)
              ((chartAt (EuclideanHalfSpace 3) p).symm y) :=
            contMDiff_subtype_val.contMDiffAt
          have h3 := hfwd k _ ((chartAt (EuclideanHalfSpace 3) p).symm y).2 hmS
          have hc := h3.comp y (h2.comp y h1)
          exact hc
      · rcases he' with ⟨q, rfl⟩ | ⟨k, rfl⟩
        · intro y hy
          apply ContMDiffAt.contMDiffWithinAt
          have key : ∀ y' ∈ ((κ j).symm.trans (chartL q)).source,
              y' ∈ (κ j).target ∧ (κ j).symm y' ∈ ι '' U := by
            intro y' hy'
            obtain ⟨p', -, hpe⟩ := hy'.2
            exact ⟨hy'.1, ⟨p'.val, p'.2, hpe⟩⟩
          let ΘU : EuclideanHalfSpace 3 → U := fun w =>
            if h : Θ j w ∈ U then ⟨Θ j w, h⟩ else q
          have heq : ∀ᶠ y' in 𝓝 y, ((κ j).symm.trans (chartL q)) y' =
              ((chartAt (EuclideanHalfSpace 3) q) ∘ ΘU) y' := by
            filter_upwards [((κ j).symm.trans (chartL q)).open_source.mem_nhds hy] with y' hy'
            obtain ⟨hvt, hvU⟩ := key y' hy'
            obtain ⟨hΘU, hκ, -⟩ := hbwd j _ hvt hvU
            have hk : ΘU y' = ⟨Θ j y', hΘU⟩ := dite_eq_left hΘU
            change (chartL q) ((κ j).symm y') = _
            rw [hκ, Function.comp_apply, hk]
            exact OpenPartialHomeomorph.lift_openEmbedding_apply (chartAt (EuclideanHalfSpace 3) q)
              hι (x := ⟨Θ j y', hΘU⟩)
          obtain ⟨hvt, hvU⟩ := key y hy
          obtain ⟨hΘU, hκ, hΘs⟩ := hbwd j _ hvt hvU
          have hnbhd : ∀ᶠ w in 𝓝 y, Θ j w ∈ U := by
            filter_upwards [((κ j).isOpen_inter_preimage_symm hιU).mem_nhds ⟨hvt, hvU⟩]
              with w hw
            exact (hbwd j w hw.1 hw.2).1
          have hΘUat : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ ΘU y := by
            refine (ContMDiffAt.subtypeVal_comp_iff U ΘU _).mp ?_
            apply hΘs.congr_of_eventuallyEq
            filter_upwards [hnbhd] with w hw
            simp only [Function.comp_apply, ΘU, dite_eq_left hw]
          have hq' : ΘU y ∈ (chartAt (EuclideanHalfSpace 3) q).source := by
            obtain ⟨p', hp', hpe⟩ := hy.2
            have hp'eq : p' = ΘU y := by
              rw [show ΘU y = ⟨Θ j y, hΘU⟩ from dite_eq_left hΘU]
              exact hι.injective (hpe.trans hκ)
            rw [← hp'eq]
            exact hp'
          have hT3 : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (chartAt (EuclideanHalfSpace 3) q) (ΘU y) :=
            (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)).contMDiffAt
              ((chartAt (EuclideanHalfSpace 3) q).open_source.mem_nhds hq')
          exact (hT3.comp y hΘUat).congr_of_eventuallyEq heq
        · exact hκκ j k
    have hcoord := hT.comp ((𝓡∂ 3).contMDiffOn_symm.mono
      (inter_subset_right : (𝓡∂ 3).symm ⁻¹' (e.symm.trans e').source ∩ range (𝓡∂ 3) ⊆
        range (𝓡∂ 3))) (fun z hz => hz.1)
    exact ((𝓡∂ 3).contMDiff.comp_contMDiffOn hcoord).contDiffOn
  · intro m hm
    let p : U := ⟨m, hm⟩
    have hsrc : ι m ∈ (chartL p).source := ⟨p, mem_chart_source _ p, rfl⟩
    have h1 := isBoundaryPoint_iff_any_chart_real (𝓡∂ 3) hsrc
    have h2 := isBoundaryPoint_iff_any_chart_real (𝓡∂ 3)
      (mem_chart_source (EuclideanHalfSpace 3) m)
    have hval : (chartL p) (ι m) = chartAt (EuclideanHalfSpace 3) p p :=
      OpenPartialHomeomorph.lift_openEmbedding_apply (chartAt (EuclideanHalfSpace 3) p) hι
        (x := p)
    have hval2 : chartAt (EuclideanHalfSpace 3) p p = chartAt (EuclideanHalfSpace 3) m m := rfl
    rw [h1, hval, hval2, ← h2]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SmoothChartFamilyGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SmoothHandleModelAttachment.lean ======
section


open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.Manifold.Attachment (adjunctionLower_injective
  adjunctionCell_eq_lower_iff adjunction_inclusions_cover adjunction_t2Space
  isClosedEmbedding_adjunctionLower isClosedEmbedding_adjunctionCell)

theorem continuousOn_toHalfSpace :
    ContinuousOn toHalfSpace {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0} := by
  refine (Topology.IsInducing.subtypeVal
    (t := {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0})).continuousOn_iff.mpr ?_
  exact continuousOn_id.congr fun v hv => toHalfSpace_val hv

theorem contMDiffAt_toHalfSpace_comp {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {I : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {g : N → EuclideanSpace ℝ (Fin 3)} {x : N}
    (hg : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ g x)
    (hpos : ∀ᶠ x' in 𝓝 x, 0 ≤ g x' 0) :
    ContMDiffAt I (𝓡∂ 3) ∞ (fun x' => toHalfSpace (g x')) x := by
  have heq : (fun x' => (toHalfSpace (g x')).val) =ᶠ[𝓝 x] g := by
    filter_upwards [hpos] with x' hx'
    exact toHalfSpace_val hx'
  rw [contMDiffAt_iff_target]
  refine ⟨?_, ?_⟩
  · refine (Topology.IsInducing.subtypeVal
      (t := {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 0})).continuousAt_iff.mpr ?_
    exact hg.continuousAt.congr heq.symm
  · simp only [extChartAt_self_eq]
    exact hg.congr_of_eventuallyEq heq

theorem exists_openPartialHomeomorph_of_modelChart {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {γ : X → Z} {Γ : Z → X} {C : Set X} {W : Set Z} (hC : IsOpen C)
    (hγc : ContinuousOn γ C) (hΓc : ContinuousOn Γ W) (hγW : MapsTo γ C W) (hΓC : MapsTo Γ W C)
    (hΓγ : ∀ x ∈ C, Γ (γ x) = x) (hγΓ : ∀ p ∈ W, γ (Γ p) = p) {D : Set Z} (hD : IsOpen D)
    {Tg : Set (EuclideanHalfSpace 3)} (hTg : IsOpen Tg) {ζ : Z → EuclideanSpace ℝ (Fin 3)}
    {ζinv : EuclideanSpace ℝ (Fin 3) → Z}
    (hζ : ∀ p ∈ D, p ∈ W → 0 ≤ ζ p 0 ∧ toHalfSpace (ζ p) ∈ Tg)
    (hζinv : ∀ y ∈ Tg, ζinv y.val ∈ D ∧ ζinv y.val ∈ W)
    (hleft : ∀ p ∈ D, p ∈ W → ζinv (ζ p) = p) (hright : ∀ y ∈ Tg, ζ (ζinv y.val) = y.val)
    (hζc : ContinuousOn ζ (D ∩ W))
    (hζinvc : ContinuousOn (fun y : EuclideanHalfSpace 3 => ζinv y.val) Tg) :
    ∃ κ : OpenPartialHomeomorph X (EuclideanHalfSpace 3), κ.source = C ∩ γ ⁻¹' D ∧
      κ.target = Tg ∧ (∀ x, κ x = toHalfSpace (ζ (γ x))) ∧ ∀ y, κ.symm y = Γ (ζinv y.val) := by
  have hto : ContinuousOn (fun x => toHalfSpace (ζ (γ x))) (C ∩ γ ⁻¹' D) := by
    have h1 : ContinuousOn (fun x => ζ (γ x)) (C ∩ γ ⁻¹' D) :=
      hζc.comp (hγc.mono inter_subset_left) fun x hx => ⟨hx.2, hγW hx.1⟩
    exact continuousOn_toHalfSpace.comp h1 fun x hx => (hζ _ hx.2 (hγW hx.1)).1
  have hinv : ContinuousOn (fun y : EuclideanHalfSpace 3 => Γ (ζinv y.val)) Tg :=
    hΓc.comp hζinvc fun y hy => (hζinv y hy).2
  refine ⟨{ toFun := fun x => toHalfSpace (ζ (γ x))
            invFun := fun y => Γ (ζinv y.val)
            source := C ∩ γ ⁻¹' D
            target := Tg
            map_source' := fun x hx => (hζ _ hx.2 (hγW hx.1)).2
            map_target' := fun y hy => by
              obtain ⟨h1, h2⟩ := hζinv y hy
              refine ⟨hΓC h2, ?_⟩
              change γ (Γ (ζinv y.val)) ∈ D
              rw [hγΓ _ h2]
              exact h1
            left_inv' := fun x hx => by
              obtain ⟨h0, -⟩ := hζ _ hx.2 (hγW hx.1)
              rw [toHalfSpace_val h0, hleft _ hx.2 (hγW hx.1), hΓγ x hx.1]
            right_inv' := fun y hy => by
              obtain ⟨-, h2⟩ := hζinv y hy
              rw [hγΓ _ h2, hright y hy]
              exact Subtype.ext (toHalfSpace_val y.2)
            open_source := hγc.isOpen_inter_preimage hC hD
            open_target := hTg
            continuousOn_toFun := hto
            continuousOn_invFun := hinv }, rfl, rfl, fun x => rfl, fun y => rfl⟩

theorem exists_modelCoordinates_of_collar {M A P Z : Type*} [TopologicalSpace M]
    [TopologicalSpace A] [TopologicalSpace P] [TopologicalSpace Z] [CompactSpace A] [T2Space P]
    [T2Space M] {i : A → P} (hi : IsClosedEmbedding i) {ψ : A → M} (hψ : IsClosedEmbedding ψ)
    {Ext : P → Z} (hExt : IsClosedEmbedding Ext) {O : Set Z}
    (hHO : ∀ p ∈ O, p ∈ range Ext → p ∈ range (Ext ∘ i)) (hiO : ∀ z, Ext (i z) ∈ O)
    (hOcl : closure O ∩ range Ext ⊆ O) {V : Set M} (hV : IsOpen V) {θ : M → Z} {Θ : Z → M}
    (hθV : MapsTo θ V O) (hΘO : MapsTo Θ O V) (hΘθ : ∀ m ∈ V, Θ (θ m) = m)
    (hθΘ : ∀ p ∈ O, θ (Θ p) = p) (hΘi : ∀ z, Θ (Ext (i z)) = ψ z) (hθc : ContinuousOn θ V)
    (hΘc : ContinuousOn Θ O) :
    ∃ (γ : AdjunctionSpace i ψ → Z) (Γ : Z → AdjunctionSpace i ψ),
      IsOpen (range (adjunctionCell i ψ) ∪ adjunctionLower ψ '' V) ∧
      ContinuousOn γ (range (adjunctionCell i ψ) ∪ adjunctionLower ψ '' V) ∧
      ContinuousOn Γ (range Ext ∪ O) ∧
      MapsTo γ (range (adjunctionCell i ψ) ∪ adjunctionLower ψ '' V) (range Ext ∪ O) ∧
      MapsTo Γ (range Ext ∪ O) (range (adjunctionCell i ψ) ∪ adjunctionLower ψ '' V) ∧
      (∀ x ∈ range (adjunctionCell i ψ) ∪ adjunctionLower ψ '' V, Γ (γ x) = x) ∧
      (∀ p ∈ range Ext ∪ O, γ (Γ p) = p) ∧
      (∀ b, γ (adjunctionCell i ψ b) = Ext b) ∧ (∀ m, γ (adjunctionLower ψ m) = θ m) ∧
      (∀ b, Γ (Ext b) = adjunctionCell i ψ b) ∧
      ∀ p, p ∉ range Ext → Γ p = adjunctionLower ψ (Θ p) := by
  classical
  have hθψ : ∀ z, θ (ψ z) = Ext (i z) := by
    intro z
    rw [← hΘi z]
    exact hθΘ _ (hiO z)
  have hψV : ∀ z, ψ z ∈ V := by
    intro z
    rw [← hΘi z]
    exact hΘO (hiO z)
  have hlowCE : IsClosedEmbedding (adjunctionLower (i := i) ψ) :=
    isClosedEmbedding_adjunctionLower i ψ hi.injective hψ.injective hi.continuous hψ.continuous
  have hcellCE : IsClosedEmbedding (adjunctionCell i ψ) :=
    isClosedEmbedding_adjunctionCell i ψ hi.injective hψ.injective hi.continuous hψ.continuous
  have hlowinj : Function.Injective (adjunctionLower (i := i) ψ) :=
    adjunctionLower_injective i ψ hi.injective
  have hcl : ∀ b m, adjunctionCell i ψ b = adjunctionLower ψ m → ∃ z, i z = b ∧ ψ z = m :=
    fun b m h => (adjunctionCell_eq_lower_iff i ψ hi.injective b m).mp h
  let C : Set (AdjunctionSpace i ψ) := range (adjunctionCell i ψ) ∪ adjunctionLower ψ '' V
  have hClow : ∀ m, adjunctionLower (i := i) ψ m ∈ C ↔ m ∈ V := by
    intro m
    constructor
    · rintro (⟨b, hb⟩ | ⟨m', hm', he⟩)
      · obtain ⟨z, -, hz⟩ := hcl b m hb
        rw [← hz]
        exact hψV z
      · rwa [hlowinj he] at hm'
    · intro hm
      exact Or.inr ⟨m, hm, rfl⟩
  have hq := isQuotientMap_adjunctionMk i ψ
  have hCopen : IsOpen C := by
    rw [← hq.isOpen_preimage, isOpen_sum_iff]
    constructor
    · have h : Sum.inl ⁻¹' (adjunctionMk i ψ ⁻¹' C) = univ :=
        eq_univ_of_forall fun b => Or.inl ⟨b, rfl⟩
      rw [h]
      exact isOpen_univ
    · have h : Sum.inr ⁻¹' (adjunctionMk i ψ ⁻¹' C) = V := by
        ext m
        exact hClow m
      rw [h]
      exact hV
  let γ : AdjunctionSpace i ψ → Z :=
    Quot.lift (Sum.elim Ext θ) (by
      rintro _ _ ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (hθψ z).symm
      · exact hθψ z)
  let Γ : Z → AdjunctionSpace i ψ := fun p =>
    if h : p ∈ range Ext then adjunctionCell i ψ h.choose else adjunctionLower ψ (Θ p)
  have hγc : ∀ b, γ (adjunctionCell i ψ b) = Ext b := fun b => rfl
  have hγl : ∀ m, γ (adjunctionLower ψ m) = θ m := fun m => rfl
  have hΓc : ∀ b, Γ (Ext b) = adjunctionCell i ψ b := by
    intro b
    have h : Ext b ∈ range Ext := ⟨b, rfl⟩
    simp only [Γ, dite_eq_left h]
    rw [hExt.injective h.choose_spec]
  have hΓl : ∀ p, p ∉ range Ext → Γ p = adjunctionLower ψ (Θ p) := fun p hp => dite_eq_right hp
  have hγΓ : ∀ p ∈ range Ext ∪ O, γ (Γ p) = p := by
    intro p hp
    by_cases hpe : p ∈ range Ext
    · obtain ⟨b, rfl⟩ := hpe
      rw [hΓc, hγc]
    · rw [hΓl p hpe, hγl]
      exact hθΘ p (hp.resolve_left hpe)
  have hΓγ : ∀ x ∈ C, Γ (γ x) = x := by
    rintro _ (⟨b, rfl⟩ | ⟨m, hm, rfl⟩)
    · rw [hγc, hΓc]
    · rw [hγl]
      by_cases hpe : θ m ∈ range Ext
      · obtain ⟨z, hz⟩ := hHO _ (hθV hm) hpe
        have hmz : m = ψ z := by
          rw [← hΘθ m hm, ← hz]
          exact hΘi z
        rw [← hz, Function.comp_apply, hΓc, hmz, adjunction_coherence]
      · rw [hΓl _ hpe, hΘθ m hm]
  have hγW : MapsTo γ C (range Ext ∪ O) := by
    rintro _ (⟨b, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact Or.inl ⟨b, rfl⟩
    · exact Or.inr (hθV hm)
  have hΓC : MapsTo Γ (range Ext ∪ O) C := by
    intro p hp
    by_cases hpe : p ∈ range Ext
    · obtain ⟨b, rfl⟩ := hpe
      rw [hΓc]
      exact Or.inl ⟨b, rfl⟩
    · rw [hΓl p hpe]
      exact Or.inr ⟨Θ p, hΘO (hp.resolve_left hpe), rfl⟩
  have hγcell : ContinuousOn γ (range (adjunctionCell i ψ)) := by
    rw [← image_univ]
    exact hcellCE.isInducing.continuousOn_image_iff.mpr hExt.continuous.continuousOn
  have hγlow : ContinuousOn γ (adjunctionLower ψ '' V) :=
    hlowCE.isInducing.continuousOn_image_iff.mpr hθc
  have hγcont : ContinuousOn γ C := by
    intro x hx
    have h1 : ContinuousWithinAt γ (range (adjunctionCell i ψ)) x := by
      by_cases hxc : x ∈ range (adjunctionCell i ψ)
      · exact hγcell x hxc
      · exact continuousWithinAt_of_notMem_closure (by rwa [hcellCE.isClosed_range.closure_eq])
    have h2 : ContinuousWithinAt γ (adjunctionLower ψ '' V) x := by
      by_cases hxl : x ∈ adjunctionLower ψ '' V
      · exact hγlow x hxl
      · apply continuousWithinAt_of_notMem_closure
        intro hcl'
        have hxr : x ∈ range (adjunctionLower (i := i) ψ) :=
          hlowCE.isClosed_range.closure_subset (closure_mono (image_subset_range _ _) hcl')
        obtain ⟨m, rfl⟩ := hxr
        exact hxl ⟨m, (hClow m).mp hx, rfl⟩
    exact h1.union h2
  have hΓcont : ContinuousOn Γ (range Ext ∪ O) := by
    have h1 : ContinuousOn Γ (range Ext) := by
      rw [← image_univ]
      refine hExt.isInducing.continuousOn_image_iff.mpr ?_
      have h : Γ ∘ Ext = adjunctionCell i ψ := funext hΓc
      rw [h]
      exact (continuous_adjunctionCell i ψ).continuousOn
    have h2 : ContinuousOn Γ O := by
      have heq : EqOn Γ (fun p => adjunctionLower ψ (Θ p)) O := by
        intro p hp
        by_cases hpe : p ∈ range Ext
        · obtain ⟨z, hz⟩ := hHO p hp hpe
          rw [← hz, Function.comp_apply, hΓc, adjunction_coherence i ψ z]
          exact congrArg (adjunctionLower ψ) (hΘi z).symm
        · exact hΓl p hpe
      exact ((continuous_adjunctionLower i ψ).comp_continuousOn hΘc).congr heq
    intro p hp
    apply ContinuousWithinAt.union
    · by_cases hpe : p ∈ range Ext
      · exact h1 p hpe
      · exact continuousWithinAt_of_notMem_closure (by rwa [hExt.isClosed_range.closure_eq])
    · by_cases hpO : p ∈ O
      · exact h2 p hpO
      · apply continuousWithinAt_of_notMem_closure
        intro hcl'
        rcases hp with hpe | hpO'
        · exact hpO (hOcl ⟨hcl', hpe⟩)
        · exact hpO hpO'
  exact ⟨γ, Γ, hCopen, hγcont, hΓcont, hγW, hΓC, hΓγ, hγΓ, hγc, hγl, hΓc, hΓl⟩

theorem adjunctionLower_boundary_sdiff_union_eq {M A P : Type*} {i : A → P} {ψ : A → M}
    {Bm : Set M} {R : Set A} {Fr : Set P} (hRFr : ∀ z, z ∉ R → i z ∈ Fr) :
    adjunctionLower ψ '' (Bm \ ψ '' R) ∪ adjunctionCell i ψ '' Fr =
      adjunctionLower ψ '' (Bm \ range ψ) ∪ adjunctionCell i ψ '' Fr := by
  ext x
  constructor
  · rintro (⟨m, ⟨hmB, hmR⟩, rfl⟩ | hx)
    · by_cases hm : m ∈ range ψ
      · obtain ⟨z, rfl⟩ := hm
        have hz : z ∉ R := fun hz => hmR ⟨z, hz, rfl⟩
        refine Or.inr ⟨i z, hRFr z hz, ?_⟩
        exact adjunction_coherence i ψ z
      · exact Or.inl ⟨m, ⟨hmB, hm⟩, rfl⟩
    · exact Or.inr hx
  · rintro (⟨m, ⟨hmB, hm⟩, rfl⟩ | hx)
    · exact Or.inl ⟨m, ⟨hmB, fun ⟨z, _, hz⟩ => hm ⟨z, hz⟩⟩, rfl⟩
    · exact Or.inr hx

theorem isSmoothHandleStage_adjunction_of_modelCharts
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    {A P : Type} [TopologicalSpace A] [TopologicalSpace P] [CompactSpace A] [CompactSpace P]
    [T2Space P] {i : A → P} (hi : IsClosedEmbedding i) {ψ : A → M} (hψ : IsClosedEmbedding ψ)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ext : P → Z}
    (hExt : IsClosedEmbedding Ext) {O : Set Z}
    (hHO : ∀ p ∈ O, p ∈ range Ext → p ∈ range (Ext ∘ i)) (hiO : ∀ z, Ext (i z) ∈ O)
    (hOcl : closure O ∩ range Ext ⊆ O) {V : Set M} (hV : IsOpen V) {θ : M → Z} {Θ : Z → M}
    (hθV : MapsTo θ V O) (hΘO : MapsTo Θ O V) (hΘθ : ∀ m ∈ V, Θ (θ m) = m)
    (hθΘ : ∀ p ∈ O, θ (Θ p) = p) (hΘi : ∀ z, Θ (Ext (i z)) = ψ z)
    (hθs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, Z) ∞ θ V) (hΘs : ContMDiffOn 𝓘(ℝ, Z) (𝓡∂ 3) ∞ Θ O)
    {J : Type} (D : J → Set Z) (hD : ∀ j, IsOpen (D j))
    (Tg : J → Set (EuclideanHalfSpace 3)) (hTg : ∀ j, IsOpen (Tg j))
    (ζ : J → Z → EuclideanSpace ℝ (Fin 3)) (ζinv : J → EuclideanSpace ℝ (Fin 3) → Z)
    (hζ : ∀ j, ∀ p ∈ D j, p ∈ range Ext ∪ O → 0 ≤ ζ j p 0 ∧ toHalfSpace (ζ j p) ∈ Tg j)
    (hζinv : ∀ j, ∀ y ∈ Tg j, ζinv j y.val ∈ D j ∧ ζinv j y.val ∈ range Ext ∪ O)
    (hleft : ∀ j, ∀ p ∈ D j, p ∈ range Ext ∪ O → ζinv j (ζ j p) = p)
    (hright : ∀ j, ∀ y ∈ Tg j, ζ j (ζinv j y.val) = y.val)
    (hζc : ∀ j, ContinuousOn (ζ j) (D j ∩ (range Ext ∪ O)))
    (hζinvc : ∀ j, ContinuousOn (fun y : EuclideanHalfSpace 3 => ζinv j y.val) (Tg j))
    {Rim : Set Z} (hRim : Rim ⊆ range Ext)
    (hA : ∀ j, ∀ y ∈ Tg j, ζinv j y.val ∉ Rim →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Z) ∞ (fun y : EuclideanHalfSpace 3 => ζinv j y.val) y)
    (hB : ∀ j, ∀ p ∈ D j, p ∈ range Ext ∪ O → p ∉ Rim → ContDiffAt ℝ ∞ (ζ j) p)
    (ρ : Z → J) (hρ : ∀ j, ∀ p ∈ D j, p ∈ Rim → j = ρ p) (hDcov : ∀ b, ∃ j, Ext b ∈ D j)
    {Fr : Set P} (hFr : ∀ j b, Ext b ∈ D j → (ζ j (Ext b) 0 = 0 ↔ b ∈ Fr)) :
    IsSmoothHandleStage (AdjunctionSpace i ψ)
      (adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ range ψ) ∪ adjunctionCell i ψ '' Fr) := by
  classical
  obtain ⟨γ, Γ, hCopen, hγcont, hΓcont, hγW, hΓC, hΓγ, hγΓ, hγc, hγl, hΓc, hΓl⟩ :=
    exists_modelCoordinates_of_collar hi hψ hExt hHO hiO hOcl hV hθV hΘO hΘθ hθΘ hΘi
      hθs.continuousOn hΘs.continuousOn
  have hchart : ∀ j, ∃ κ : OpenPartialHomeomorph (AdjunctionSpace i ψ) (EuclideanHalfSpace 3),
      κ.source = (range (adjunctionCell i ψ) ∪ adjunctionLower ψ '' V) ∩ γ ⁻¹' D j ∧
      κ.target = Tg j ∧ (∀ x, κ x = toHalfSpace (ζ j (γ x))) ∧
      ∀ y, κ.symm y = Γ (ζinv j y.val) := fun j =>
    exists_openPartialHomeomorph_of_modelChart hCopen hγcont hΓcont hγW hΓC hΓγ hγΓ (hD j)
      (hTg j) (hζ j) (hζinv j) (hleft j) (hright j) (hζc j) (hζinvc j)
  choose κ hκs hκt hκf hκi using hchart
  have hθψ : ∀ z, θ (ψ z) = Ext (i z) := by
    intro z
    rw [← hΘi z]
    exact hθΘ _ (hiO z)
  have hT2 : T2Space (AdjunctionSpace i ψ) :=
    adjunction_t2Space i ψ hi.injective hψ.injective hi.continuous hψ.continuous
  have hlowCE : IsClosedEmbedding (adjunctionLower (i := i) ψ) :=
    isClosedEmbedding_adjunctionLower i ψ hi.injective hψ.injective hi.continuous hψ.continuous
  have hcellinj : Function.Injective (adjunctionCell i ψ) :=
    (isClosedEmbedding_adjunctionCell i ψ hi.injective hψ.injective hi.continuous
      hψ.continuous).injective
  have hlowinj : Function.Injective (adjunctionLower (i := i) ψ) :=
    adjunctionLower_injective i ψ hi.injective
  have hcl : ∀ b m, adjunctionCell i ψ b = adjunctionLower ψ m → ∃ z, i z = b ∧ ψ z = m :=
    fun b m h => (adjunctionCell_eq_lower_iff i ψ hi.injective b m).mp h
  have hcover : ∀ x : AdjunctionSpace i ψ,
      x ∈ range (adjunctionCell i ψ) ∨ x ∈ range (adjunctionLower (i := i) ψ) := by
    intro x
    have hx : x ∈ range (adjunctionCell i ψ) ∪ range (adjunctionLower (i := i) ψ) := by
      rw [adjunction_inclusions_cover i ψ]
      trivial
    exact hx
  let Mc : TopologicalSpace.Opens M := ⟨(range ψ)ᶜ, hψ.isClosed_range.isOpen_compl⟩
  have hLlow : ∀ m, adjunctionLower (i := i) ψ m ∈ adjunctionLower ψ '' (Mc : Set M) ↔
      m ∉ range ψ := by
    intro m
    constructor
    · rintro ⟨m', hm', he⟩
      rw [hlowinj he] at hm'
      exact hm'
    · intro hm
      exact ⟨m, hm, rfl⟩
  have hLcell : ∀ b, adjunctionCell i ψ b ∉ adjunctionLower ψ '' (Mc : Set M) := by
    rintro b ⟨m, hm, he⟩
    obtain ⟨z, -, hz⟩ := hcl b m he.symm
    exact hm ⟨z, hz⟩
  have hLopen : IsOpen (adjunctionLower (i := i) ψ '' (Mc : Set M)) := by
    rw [← (isQuotientMap_adjunctionMk i ψ).isOpen_preimage, isOpen_sum_iff]
    constructor
    · have h : Sum.inl ⁻¹' (adjunctionMk i ψ ⁻¹' (adjunctionLower ψ '' (Mc : Set M))) = ∅ :=
        eq_empty_of_forall_notMem fun b hb => hLcell b hb
      rw [h]
      exact isOpen_empty
    · have h : Sum.inr ⁻¹' (adjunctionMk i ψ ⁻¹' (adjunctionLower ψ '' (Mc : Set M))) =
          (range ψ)ᶜ := by
        ext m
        exact hLlow m
      rw [h]
      exact hψ.isClosed_range.isOpen_compl
  have hLE : IsOpenEmbedding (fun p : Mc => adjunctionLower (i := i) ψ p.val) := by
    refine ⟨hlowCE.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
    have h : range (fun p : Mc => adjunctionLower (i := i) ψ p.val) =
        adjunctionLower ψ '' (Mc : Set M) := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p.val, p.2, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨⟨m, hm⟩, rfl⟩
    rw [h]
    exact hLopen
  have hcellsrc : ∀ b j, Ext b ∈ D j → adjunctionCell i ψ b ∈ (κ j).source := by
    intro b j hj
    rw [hκs]
    refine ⟨Or.inl ⟨b, rfl⟩, ?_⟩
    rw [mem_preimage, hγc]
    exact hj
  have hcov : ∀ x, x ∈ adjunctionLower ψ '' (Mc : Set M) ∨ ∃ j, x ∈ (κ j).source := by
    intro x
    rcases hcover x with ⟨b, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨j, hj⟩ := hDcov b
      exact Or.inr ⟨j, hcellsrc b j hj⟩
    · by_cases hm : m ∈ range ψ
      · obtain ⟨z, rfl⟩ := hm
        obtain ⟨j, hj⟩ := hDcov (i z)
        refine Or.inr ⟨j, ?_⟩
        rw [← adjunction_coherence i ψ z]
        exact hcellsrc (i z) j hj
      · exact Or.inl ⟨m, hm, rfl⟩
  have hκκ : ∀ j k, ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ((κ j).symm.trans (κ k))
      ((κ j).symm.trans (κ k)).source := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      exact contMDiffOn_id.congr fun y hy => (κ j).right_inv hy.1
    · intro y hy
      apply ContMDiffAt.contMDiffWithinAt
      have hsrc : ∀ y' ∈ ((κ j).symm.trans (κ k)).source,
          y' ∈ Tg j ∧ ζinv j y'.val ∈ D j ∧ ζinv j y'.val ∈ D k ∧
            ζinv j y'.val ∈ range Ext ∪ O := by
        intro y' hy'
        have h1 : y' ∈ Tg j := by
          rw [← hκt j]
          exact hy'.1
        obtain ⟨h2, h3⟩ := hζinv j y' h1
        have h4 : (κ j).symm y' ∈ (κ k).source := hy'.2
        rw [hκs, hκi, mem_inter_iff, mem_preimage, hγΓ _ h3] at h4
        exact ⟨h1, h2, h4.2, h3⟩
      have hval : ∀ y' ∈ ((κ j).symm.trans (κ k)).source,
          ((κ j).symm.trans (κ k)) y' = toHalfSpace (ζ k (ζinv j y'.val)) := by
        intro y' hy'
        obtain ⟨-, -, -, h3⟩ := hsrc y' hy'
        rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hκf, hκi, hγΓ _ h3]
      obtain ⟨hy1, hDj, hDk, hW⟩ := hsrc y hy
      have hrim : ζinv j y.val ∉ Rim := fun h =>
        hjk ((hρ j _ hDj h).trans (hρ k _ hDk h).symm)
      have hg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun y' : EuclideanHalfSpace 3 => ζ k (ζinv j y'.val)) y :=
        (hB k _ hDk hW hrim).contMDiffAt.comp y (hA j y hy1 hrim)
      have hpos : ∀ᶠ y' in 𝓝 y, 0 ≤ ζ k (ζinv j y'.val) 0 := by
        filter_upwards [((κ j).symm.trans (κ k)).open_source.mem_nhds hy] with y' hy'
        obtain ⟨-, -, h2, h3⟩ := hsrc y' hy'
        exact (hζ k _ h2 h3).1
      refine (contMDiffAt_toHalfSpace_comp hg hpos).congr_of_eventuallyEq ?_
      filter_upwards [((κ j).symm.trans (κ k)).open_source.mem_nhds hy] with y' hy'
      exact hval y' hy'
  have hfwd : ∀ j, ∀ m ∈ Mc, adjunctionLower (i := i) ψ m ∈ (κ j).source →
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (fun m => κ j (adjunctionLower ψ m)) m := by
    intro j m hm hmS
    rw [hκs] at hmS
    obtain ⟨hmC, hmD⟩ := hmS
    have hmV : m ∈ V := by
      rcases hmC with ⟨b, hb⟩ | ⟨m', hm', he⟩
      · obtain ⟨z, -, hz⟩ := hcl b m hb
        exact absurd ⟨z, hz⟩ hm
      · rwa [hlowinj he] at hm'
    have hmD' : θ m ∈ D j := by
      rw [mem_preimage, hγl] at hmD
      exact hmD
    have hfun : (fun m => κ j (adjunctionLower ψ m)) = fun m => toHalfSpace (ζ j (θ m)) := by
      funext m'
      rw [hκf, hγl]
    rw [hfun]
    have hθO : θ m ∈ O := hθV hmV
    have hrim : θ m ∉ Rim := by
      intro h
      obtain ⟨z, hz⟩ := hHO _ hθO (hRim h)
      have hmz : m = ψ z := by
        rw [← hΘθ m hmV, ← hz]
        exact hΘi z
      exact hm ⟨z, hmz.symm⟩
    have hθm : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Z) ∞ θ m := hθs.contMDiffAt (hV.mem_nhds hmV)
    have hg := (hB j _ hmD' (Or.inr hθO) hrim).contMDiffAt.comp m hθm
    refine contMDiffAt_toHalfSpace_comp hg ?_
    filter_upwards [hV.mem_nhds hmV, hθm.continuousAt.preimage_mem_nhds ((hD j).mem_nhds hmD')]
      with m' h1 h2
    exact (hζ j _ h2 (Or.inr (hθV h1))).1
  let Θj : J → EuclideanHalfSpace 3 → M := fun j y => Θ (ζinv j y.val)
  have hbwd : ∀ j, ∀ y ∈ (κ j).target, (κ j).symm y ∈ adjunctionLower ψ '' (Mc : Set M) →
      Θj j y ∈ Mc ∧ (κ j).symm y = adjunctionLower ψ (Θj j y) ∧
        ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (Θj j) y := by
    intro j y hy hyU
    rw [hκt] at hy
    obtain ⟨-, hyW⟩ := hζinv j y hy
    rw [hκi] at hyU
    have hne : ζinv j y.val ∉ range Ext := by
      rintro ⟨b, hb⟩
      rw [← hb, hΓc] at hyU
      exact hLcell b hyU
    have hO : ζinv j y.val ∈ O := hyW.resolve_left hne
    refine ⟨?_, by rw [hκi, hΓl _ hne], ?_⟩
    · rintro ⟨z, hz⟩
      apply hne
      refine ⟨i z, ?_⟩
      rw [← hθΘ _ hO]
      rw [← hθψ z]
      exact congrArg θ hz
    · have hN : IsOpen (Tg j ∩
          (fun y' : EuclideanHalfSpace 3 => ζinv j y'.val) ⁻¹' (range Ext)ᶜ) :=
        (hζinvc j).isOpen_inter_preimage (hTg j) hExt.isClosed_range.isOpen_compl
      have hmaps : MapsTo (fun y' : EuclideanHalfSpace 3 => ζinv j y'.val)
          (Tg j ∩ (fun y' : EuclideanHalfSpace 3 => ζinv j y'.val) ⁻¹' (range Ext)ᶜ) O :=
        fun y' hy' => ((hζinv j y' hy'.1).2).resolve_left hy'.2
      have hc := (hΘs _ hO).comp y (hA j y hy fun h => hne (hRim h)).contMDiffWithinAt hmaps
      exact hc.contMDiffAt (hN.mem_nhds ⟨hy, hne⟩)
  obtain ⟨cs, hman, hbd⟩ := exists_isManifold_of_isOpenEmbedding_of_charts Mc
    (adjunctionLower ψ) hLE κ hcov hκκ hfwd Θj hbwd
  refine ⟨AdjunctionSpace i ψ, inferInstance, cs, hman, hT2, inferInstance,
    Homeomorph.refl _, ?_⟩
  have himg : ∀ s : Set (AdjunctionSpace i ψ), (Homeomorph.refl (AdjunctionSpace i ψ)) '' s = s :=
    fun s => image_id s
  rw [himg]
  have hcellcase : ∀ b, (𝓡∂ 3).IsBoundaryPoint (adjunctionCell i ψ b) ↔ b ∈ Fr := by
    intro b
    obtain ⟨j, hj⟩ := hDcov b
    have h1 := isBoundaryPoint_iff_any_chart_real (𝓡∂ 3) (hcellsrc b j hj)
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h1
    have hval : (𝓡∂ 3) (κ j (adjunctionCell i ψ b)) = ζ j (Ext b) := by
      rw [hκf, hγc]
      exact toHalfSpace_val (hζ j _ hj (Or.inl ⟨b, rfl⟩)).1
    rw [hval] at h1
    rw [h1, ← hFr j b hj]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hcellmem : ∀ b, adjunctionCell i ψ b ∈
      adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ range ψ) ∪ adjunctionCell i ψ '' Fr ↔
        b ∈ Fr := by
    intro b
    constructor
    · rintro (⟨m, hm, he⟩ | ⟨b', hb', he⟩)
      · obtain ⟨z, -, hz⟩ := hcl b m he.symm
        exact absurd ⟨z, hz⟩ hm.2
      · rwa [← hcellinj he]
    · intro hb
      exact Or.inr ⟨b, hb, rfl⟩
  ext x
  rcases hcover x with ⟨b, rfl⟩ | ⟨m, rfl⟩
  · rw [hcellmem]
    exact (hcellcase b).symm
  · by_cases hm : m ∈ range ψ
    · obtain ⟨z, rfl⟩ := hm
      rw [← adjunction_coherence i ψ z, hcellmem]
      exact (hcellcase (i z)).symm
    · have h := hbd m hm
      change _ ↔ (𝓡∂ 3).IsBoundaryPoint (adjunctionLower ψ m)
      rw [h]
      constructor
      · rintro (⟨m', hm', he⟩ | ⟨b, -, he⟩)
        · rw [← hlowinj he]
          exact hm'.1
        · obtain ⟨z, -, hz⟩ := hcl b m he
          exact absurd ⟨z, hz⟩ hm
      · intro hb
        exact Or.inl ⟨m, ⟨hb, hm⟩, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SmoothHandleModelAttachment.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HandleModelCharts.lean ======
section


open Set Complex
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def slabChartVec (σ c : ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ * p.2 + c, p.1 0, p.1 1]

noncomputable def slabChartInv (σ c : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  (cornerChartPlane y, σ * (y 0 - c))

def slabChartTarget (σ c : ℝ) (D : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    Set (EuclideanHalfSpace 3) :=
  {y | slabChartInv σ c y.val ∈ D}

theorem slabChartVec_zero_coord (σ c : ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    slabChartVec σ c p 0 = σ * p.2 + c := rfl

theorem slabChartInv_vec {σ : ℝ} (hσ : σ * σ = 1) (c : ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    slabChartInv σ c (slabChartVec σ c p) = p := by
  have h1 : cornerChartPlane (slabChartVec σ c p) = p.1 := by
    ext i
    fin_cases i <;> simp [cornerChartPlane, slabChartVec]
  have h2 : σ * (slabChartVec σ c p 0 - c) = p.2 := by
    rw [slabChartVec_zero_coord, add_sub_cancel_right, ← mul_assoc, hσ, one_mul]
  exact Prod.ext h1 h2

theorem slabChartVec_inv {σ : ℝ} (hσ : σ * σ = 1) (c : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    slabChartVec σ c (slabChartInv σ c y) = y := by
  ext i
  fin_cases i
  · change σ * (σ * (y 0 - c)) + c = y 0
    rw [← mul_assoc, hσ, one_mul, sub_add_cancel]
  · simp [cornerChartPlane, slabChartVec, slabChartInv]
  · simp [cornerChartPlane, slabChartVec, slabChartInv]

theorem contDiff_cornerChartPlane : ContDiff ℝ ∞ cornerChartPlane := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 1).contDiff
  · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).contDiff

theorem contDiff_slabChartVec (σ c : ℝ) : ContDiff ℝ ∞ (slabChartVec σ c) := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × ℝ => σ * p.2 + c
    exact (contDiff_const.mul contDiff_snd).add contDiff_const
  · change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 0
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff.comp contDiff_fst
  · change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 1
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).contDiff.comp contDiff_fst

theorem contDiff_slabChartInv (σ c : ℝ) : ContDiff ℝ ∞ (slabChartInv σ c) :=
  contDiff_cornerChartPlane.prodMk (contDiff_const.mul
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0).contDiff.sub contDiff_const))

theorem isOpen_slabChartTarget (σ c : ℝ) {D : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hD : IsOpen D) : IsOpen (slabChartTarget σ c D) :=
  hD.preimage ((contDiff_slabChartInv σ c).continuous.comp continuous_subtype_val)

theorem slabChart_mem {σ c : ℝ} (hσ : σ * σ = 1) {D W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hW : ∀ p ∈ D, (p ∈ W ↔ 0 ≤ σ * p.2 + c)) :
    ∀ p ∈ D, p ∈ W → 0 ≤ slabChartVec σ c p 0 ∧
      toHalfSpace (slabChartVec σ c p) ∈ slabChartTarget σ c D := by
  intro p hp hpW
  have h0 : 0 ≤ slabChartVec σ c p 0 := (hW p hp).mp hpW
  refine ⟨h0, ?_⟩
  change slabChartInv σ c (toHalfSpace (slabChartVec σ c p)).val ∈ D
  rw [toHalfSpace_val h0, slabChartInv_vec hσ]
  exact hp

theorem slabChart_inv_mem {σ c : ℝ} (hσ : σ * σ = 1)
    {D W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hW : ∀ p ∈ D, (p ∈ W ↔ 0 ≤ σ * p.2 + c)) :
    ∀ y ∈ slabChartTarget σ c D, slabChartInv σ c y.val ∈ D ∧ slabChartInv σ c y.val ∈ W := by
  intro y hy
  refine ⟨hy, (hW _ hy).mpr ?_⟩
  change 0 ≤ σ * (σ * (y.val 0 - c)) + c
  rw [← mul_assoc, hσ, one_mul, sub_add_cancel]
  exact y.2

theorem contMDiffAt_slabChartInv (σ c : ℝ) (y : EuclideanHalfSpace 3) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
      (fun y : EuclideanHalfSpace 3 => slabChartInv σ c y.val) y :=
  contMDiffAt_comp_val_of_contDiffWithinAt
    (contDiff_slabChartInv σ c).contDiffAt.contDiffWithinAt

noncomputable def cornerModelVec (L : ℝ × ℝ → ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  cornerChartVec (L (‖p.1‖, p.2)).1 (L (‖p.1‖, p.2)).2 (‖p.1‖⁻¹ • p.1)

noncomputable def cornerModelInv (Linv : ℝ × ℝ → ℝ × ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  ((Linv ((cornerChartInvZ y).re, (cornerChartInvZ y).im)).1 •
      (‖cornerChartPlane y‖⁻¹ • cornerChartPlane y),
    (Linv ((cornerChartInvZ y).re, (cornerChartInvZ y).im)).2)

def cornerModelSource (L : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) :
    Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | p.1 ≠ 0 ∧ L (‖p.1‖, p.2) ∈ Ω}

def cornerModelTarget (Ω : Set (ℝ × ℝ)) : Set (EuclideanHalfSpace 3) :=
  {y | cornerChartPlane y.val ≠ 0 ∧
    ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im) ∈ Ω}

theorem isOpen_cornerModelSource {L : ℝ × ℝ → ℝ × ℝ} (hL : Continuous L) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) : IsOpen (cornerModelSource L Ω) :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (hΩ.preimage (hL.comp ((continuous_norm.comp continuous_fst).prodMk continuous_snd)))

theorem isOpen_cornerModelTarget {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    IsOpen (cornerModelTarget Ω) := by
  have hS : IsOpen {y : EuclideanHalfSpace 3 | cornerChartPlane y.val ≠ 0} :=
    isOpen_ne_fun (contDiff_cornerChartPlane.continuous.comp continuous_subtype_val)
      continuous_const
  have hc : ContinuousOn (fun y : EuclideanHalfSpace 3 =>
      ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im))
      {y : EuclideanHalfSpace 3 | cornerChartPlane y.val ≠ 0} :=
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).comp_continuousOn
      continuousOn_cornerChartInv).comp continuous_subtype_val.continuousOn
      fun y hy => ⟨y.2, hy⟩
  exact hc.isOpen_inter_preimage hS hΩ

theorem cornerChartVec_facts {a b : ℝ} (hab : (a : ℂ) + b * I ∈ concaveQuadrant)
    (hab1 : ‖(a : ℂ) + b * I‖ < 1) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    cornerChartInvZ (cornerChartVec a b (‖w‖⁻¹ • w)) = a + b * I ∧
      cornerChartPlane (cornerChartVec a b (‖w‖⁻¹ • w)) ≠ 0 ∧
      ‖cornerChartPlane (cornerChartVec a b (‖w‖⁻¹ • w))‖⁻¹ •
        cornerChartPlane (cornerChartVec a b (‖w‖⁻¹ • w)) = ‖w‖⁻¹ • w := by
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := norm_smul_inv_norm hw
  refine ⟨cornerChartInvZ_cornerChartVec hab hab1 hu, ?_,
    cornerChartPlane_normalize hab hab1 hu⟩
  intro h0
  have hn := norm_cornerChartPlane_cornerChartVec hab hab1 hu
  rw [h0, norm_zero] at hn
  have h := abs_im_concaveCornerMap_lt hab hab1
  linarith [(abs_lt.mp h).1]

theorem cornerModelInv_facts {Linv : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩr : ∀ q ∈ Ω, 0 < (Linv q).1) {y : EuclideanHalfSpace 3} (hy : y ∈ cornerModelTarget Ω) :
    (cornerModelInv Linv y.val).1 ≠ 0 ∧
      (‖(cornerModelInv Linv y.val).1‖, (cornerModelInv Linv y.val).2) =
        Linv ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im) ∧
      ‖(cornerModelInv Linv y.val).1‖⁻¹ • (cornerModelInv Linv y.val).1 =
        ‖cornerChartPlane y.val‖⁻¹ • cornerChartPlane y.val := by
  obtain ⟨hP, hq⟩ := hy
  have hr := hΩr _ hq
  have hu : ‖‖cornerChartPlane y.val‖⁻¹ • cornerChartPlane y.val‖ = 1 := norm_smul_inv_norm hP
  have hn : ‖(cornerModelInv Linv y.val).1‖ =
      (Linv ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im)).1 := by
    change ‖(Linv ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im)).1 •
      (‖cornerChartPlane y.val‖⁻¹ • cornerChartPlane y.val)‖ = _
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hn
    linarith
  · rw [hn]
    rfl
  · rw [hn]
    change (Linv ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im)).1⁻¹ •
      (Linv ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im)).1 •
        (‖cornerChartPlane y.val‖⁻¹ • cornerChartPlane y.val) = _
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem cornerModel_mem {L : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ1 : ∀ q ∈ Ω, ‖((q.1 : ℂ) + q.2 * I)‖ < 1) {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hW : ∀ p ∈ cornerModelSource L Ω, (p ∈ W ↔
      ((L (‖p.1‖, p.2)).1 : ℂ) + (L (‖p.1‖, p.2)).2 * I ∈ concaveQuadrant)) :
    ∀ p ∈ cornerModelSource L Ω, p ∈ W → 0 ≤ cornerModelVec L p 0 ∧
      toHalfSpace (cornerModelVec L p) ∈ cornerModelTarget Ω := by
  intro p hp hpW
  have hQ := (hW p hp).mp hpW
  obtain ⟨hZ, hP, -⟩ := cornerChartVec_facts hQ (hΩ1 _ hp.2) hp.1
  have h0 : 0 ≤ cornerModelVec L p 0 := cornerChartVec_nonneg hQ _
  refine ⟨h0, ?_⟩
  change cornerChartPlane (toHalfSpace (cornerModelVec L p)).val ≠ 0 ∧
    ((cornerChartInvZ (toHalfSpace (cornerModelVec L p)).val).re,
      (cornerChartInvZ (toHalfSpace (cornerModelVec L p)).val).im) ∈ Ω
  rw [toHalfSpace_val h0]
  refine ⟨hP, ?_⟩
  change ((cornerChartInvZ (cornerChartVec (L (‖p.1‖, p.2)).1 (L (‖p.1‖, p.2)).2
      (‖p.1‖⁻¹ • p.1))).re, (cornerChartInvZ (cornerChartVec (L (‖p.1‖, p.2)).1
      (L (‖p.1‖, p.2)).2 (‖p.1‖⁻¹ • p.1))).im) ∈ Ω
  rw [hZ]
  simpa using hp.2

theorem cornerModel_inv_mem {L Linv : ℝ × ℝ → ℝ × ℝ} (hLL : ∀ q, L (Linv q) = q)
    {Ω : Set (ℝ × ℝ)} (hΩr : ∀ q ∈ Ω, 0 < (Linv q).1) {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hW : ∀ p ∈ cornerModelSource L Ω, (p ∈ W ↔
      ((L (‖p.1‖, p.2)).1 : ℂ) + (L (‖p.1‖, p.2)).2 * I ∈ concaveQuadrant)) :
    ∀ y ∈ cornerModelTarget Ω, cornerModelInv Linv y.val ∈ cornerModelSource L Ω ∧
      cornerModelInv Linv y.val ∈ W := by
  intro y hy
  obtain ⟨hne, hpair, -⟩ := cornerModelInv_facts hΩr hy
  have hLq : L (‖(cornerModelInv Linv y.val).1‖, (cornerModelInv Linv y.val).2) =
      ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im) := by
    rw [hpair, hLL]
  have hsrc : cornerModelInv Linv y.val ∈ cornerModelSource L Ω := by
    refine ⟨hne, ?_⟩
    rw [hLq]
    exact hy.2
  refine ⟨hsrc, (hW _ hsrc).mpr ?_⟩
  rw [hLq]
  simp only [Complex.re_add_im]
  exact cornerChartInvZ_mem y.2

theorem cornerModel_left {L Linv : ℝ × ℝ → ℝ × ℝ} (hLinvL : ∀ q, Linv (L q) = q)
    {Ω : Set (ℝ × ℝ)} (hΩ1 : ∀ q ∈ Ω, ‖((q.1 : ℂ) + q.2 * I)‖ < 1)
    {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hW : ∀ p ∈ cornerModelSource L Ω, (p ∈ W ↔
      ((L (‖p.1‖, p.2)).1 : ℂ) + (L (‖p.1‖, p.2)).2 * I ∈ concaveQuadrant)) :
    ∀ p ∈ cornerModelSource L Ω, p ∈ W → cornerModelInv Linv (cornerModelVec L p) = p := by
  intro p hp hpW
  have hQ := (hW p hp).mp hpW
  obtain ⟨hZ, -, hN⟩ := cornerChartVec_facts hQ (hΩ1 _ hp.2) hp.1
  have hq : ((cornerChartInvZ (cornerModelVec L p)).re,
      (cornerChartInvZ (cornerModelVec L p)).im) = L (‖p.1‖, p.2) := by
    change ((cornerChartInvZ (cornerChartVec (L (‖p.1‖, p.2)).1 (L (‖p.1‖, p.2)).2
      (‖p.1‖⁻¹ • p.1))).re, (cornerChartInvZ (cornerChartVec (L (‖p.1‖, p.2)).1
      (L (‖p.1‖, p.2)).2 (‖p.1‖⁻¹ • p.1))).im) = _
    rw [hZ]
    simp
  have hu : ‖cornerChartPlane (cornerModelVec L p)‖⁻¹ • cornerChartPlane (cornerModelVec L p) =
      ‖p.1‖⁻¹ • p.1 := hN
  have hn : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.mpr hp.1
  unfold cornerModelInv
  rw [hq, hu, hLinvL]
  refine Prod.ext ?_ rfl
  change ‖p.1‖ • ‖p.1‖⁻¹ • p.1 = p.1
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem cornerModel_right {L Linv : ℝ × ℝ → ℝ × ℝ} (hLL : ∀ q, L (Linv q) = q)
    {Ω : Set (ℝ × ℝ)} (hΩr : ∀ q ∈ Ω, 0 < (Linv q).1) :
    ∀ y ∈ cornerModelTarget Ω, cornerModelVec L (cornerModelInv Linv y.val) = y.val := by
  intro y hy
  obtain ⟨-, hpair, hdir⟩ := cornerModelInv_facts hΩr hy
  unfold cornerModelVec
  rw [hpair, hdir, hLL]
  exact cornerChartVec_inv y.2 hy.1

theorem continuousOn_cornerModelVec {L : ℝ × ℝ → ℝ × ℝ} (hL : Continuous L) {Ω : Set (ℝ × ℝ)}
    {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hW : ∀ p ∈ cornerModelSource L Ω, (p ∈ W ↔
      ((L (‖p.1‖, p.2)).1 : ℂ) + (L (‖p.1‖, p.2)).2 * I ∈ concaveQuadrant)) :
    ContinuousOn (cornerModelVec L) (cornerModelSource L Ω ∩ W) := by
  have hLp : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => L (‖p.1‖, p.2)) :=
    hL.comp ((continuous_norm.comp continuous_fst).prodMk continuous_snd)
  have hdir : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖⁻¹ • p.1)
      (cornerModelSource L Ω ∩ W) :=
    ((continuous_norm.comp continuous_fst).continuousOn.inv₀
      fun p (hp : p ∈ cornerModelSource L Ω ∩ W) => norm_ne_zero_iff.mpr hp.1.1).smul continuous_fst.continuousOn
  have hg : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      ((L (‖p.1‖, p.2)).1, (L (‖p.1‖, p.2)).2, ‖p.1‖⁻¹ • p.1)) (cornerModelSource L Ω ∩ W) :=
    (continuous_fst.comp hLp).continuousOn.prodMk
      ((continuous_snd.comp hLp).continuousOn.prodMk hdir)
  have hmaps : MapsTo (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      ((L (‖p.1‖, p.2)).1, (L (‖p.1‖, p.2)).2, ‖p.1‖⁻¹ • p.1)) (cornerModelSource L Ω ∩ W)
      {q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) | (q.1 : ℂ) + q.2.1 * I ∈ concaveQuadrant} :=
    fun p hp => (hW p hp.1).mp hp.2
  have hc := continuousOn_cornerChartVec.comp hg hmaps
  exact hc

theorem continuousOn_cornerModelInv {Linv : ℝ × ℝ → ℝ × ℝ} (hLinv : Continuous Linv)
    (Ω : Set (ℝ × ℝ)) :
    ContinuousOn (fun y : EuclideanHalfSpace 3 => cornerModelInv Linv y.val)
      (cornerModelTarget Ω) := by
  have hG : ContinuousOn (fun y : EuclideanHalfSpace 3 =>
      ((cornerChartInvZ y.val).re, (cornerChartInvZ y.val).im,
        ‖cornerChartPlane y.val‖⁻¹ • cornerChartPlane y.val)) (cornerModelTarget Ω) :=
    continuousOn_cornerChartInv.comp continuous_subtype_val.continuousOn
      fun y hy => ⟨y.2, hy.1⟩
  have hF : Continuous (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) =>
      ((Linv (t.1, t.2.1)).1 • t.2.2, (Linv (t.1, t.2.1)).2)) := by
    have h1 : Continuous (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => Linv (t.1, t.2.1)) :=
      hLinv.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact ((continuous_fst.comp h1).smul (continuous_snd.comp continuous_snd)).prodMk
      (continuous_snd.comp h1)
  have h := hF.comp_continuousOn hG
  exact h

theorem contMDiffAt_cornerModelInv {Linv : ℝ × ℝ → ℝ × ℝ} (hLinv : ContDiff ℝ ∞ Linv)
    {Ω : Set (ℝ × ℝ)} (hΩr : ∀ q ∈ Ω, 0 < (Linv q).1) :
    ∀ y ∈ cornerModelTarget Ω,
      (‖(cornerModelInv Linv y.val).1‖, (cornerModelInv Linv y.val).2) ≠ Linv 0 →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
        (fun y : EuclideanHalfSpace 3 => cornerModelInv Linv y.val) y := by
  intro y hy hne
  obtain ⟨-, hpair, -⟩ := cornerModelInv_facts hΩr hy
  have hZ : cornerChartInvZ y.val ≠ 0 := by
    intro h0
    apply hne
    rw [hpair, h0]
    rfl
  have hG := contDiffAt_cornerChartInv y.2 hy.1 hZ
  have hF : ContDiff ℝ ∞ (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) =>
      ((Linv (t.1, t.2.1)).1 • t.2.2, (Linv (t.1, t.2.1)).2)) := by
    have h1 : ContDiff ℝ ∞ (fun t : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => Linv (t.1, t.2.1)) :=
      hLinv.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    exact ((contDiff_fst.comp h1).smul (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_snd.comp h1)
  have h := hF.contDiffAt.comp y.val hG
  exact contMDiffAt_comp_val_of_contDiffWithinAt h.contDiffWithinAt

theorem contDiffAt_cornerModelVec {L Linv : ℝ × ℝ → ℝ × ℝ} (hL : ContDiff ℝ ∞ L)
    (hLinvL : ∀ q, Linv (L q) = q) {Ω : Set (ℝ × ℝ)} {W : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hW : ∀ p ∈ cornerModelSource L Ω, (p ∈ W ↔
      ((L (‖p.1‖, p.2)).1 : ℂ) + (L (‖p.1‖, p.2)).2 * I ∈ concaveQuadrant)) :
    ∀ p ∈ cornerModelSource L Ω, p ∈ W → (‖p.1‖, p.2) ≠ Linv 0 →
      ContDiffAt ℝ ∞ (cornerModelVec L) p := by
  intro p hp hpW hne
  have hQ := (hW p hp).mp hpW
  have hq0 : ((L (‖p.1‖, p.2)).1 : ℂ) + (L (‖p.1‖, p.2)).2 * I ≠ 0 := by
    intro h0
    apply hne
    have h1 : (L (‖p.1‖, p.2)).1 = 0 := by simpa using congrArg Complex.re h0
    have h2 : (L (‖p.1‖, p.2)).2 = 0 := by simpa using congrArg Complex.im h0
    have h3 : L (‖p.1‖, p.2) = 0 := Prod.ext h1 h2
    rw [← h3, hLinvL]
  have hN : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖) p :=
    (contDiffAt_norm ℝ hp.1).comp p contDiffAt_fst
  have hLp : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => L (‖p.1‖, p.2)) p :=
    hL.contDiffAt.comp p (hN.prodMk contDiffAt_snd)
  have hdir : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖⁻¹ • p.1) p :=
    (hN.inv (norm_ne_zero_iff.mpr hp.1)).smul contDiffAt_fst
  have hg : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      ((L (‖p.1‖, p.2)).1, (L (‖p.1‖, p.2)).2, ‖p.1‖⁻¹ • p.1)) p :=
    (contDiffAt_fst.comp p hLp).prodMk ((contDiffAt_snd.comp p hLp).prodMk hdir)
  have hc := (contDiffAt_cornerChartVec hQ hq0 (‖p.1‖⁻¹ • p.1)).comp p hg
  exact hc

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HandleModelCharts.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TwoHandleModelAttachment.lean ======
section


open Set Complex Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem mem_closedBall_zero_prod_iff {p : EuclideanSpace ℝ (Fin 2) × ℝ} :
    p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 ↔ ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]

theorem ofReal_add_mul_I_mem_concaveQuadrant_iff (x y : ℝ) :
    (x : ℂ) + y * I ∈ concaveQuadrant ↔ 0 ≤ x ∨ 0 ≤ y := by
  simp [concaveQuadrant]

theorem norm_ofReal_add_mul_I_lt_one {x y : ℝ} (h : |x| + |y| < 1) : ‖(x : ℂ) + y * I‖ < 1 := by
  calc ‖(x : ℂ) + y * I‖ ≤ |((x : ℂ) + y * I).re| + |((x : ℂ) + y * I).im| :=
        norm_le_abs_re_add_abs_im _
    _ = |x| + |y| := by simp
    _ < 1 := h

def twoHandleCollar (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | 1 ≤ ‖p.1‖ ∧ ‖p.1‖ < 1 + a ∧ |p.2| < 3 / 2}

def twoHandleInterior (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | (‖p.1‖ < 1 + a ∧ |p.2| < 1) ∨ (1 < ‖p.1‖ ∧ ‖p.1‖ < 1 + a ∧ |p.2| < 3 / 2)}

def twoHandleFaceBottom : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | ‖p.1‖ < 3 / 4 ∧ p.2 < 0}

def twoHandleFaceTop : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | ‖p.1‖ < 3 / 4 ∧ 0 < p.2}

noncomputable def twoHandleCornerDomain (a : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-(1 / 2)) a ×ˢ Ioo (-(1 / 2)) (1 / 2)

def twoHandleBottomL (q : ℝ × ℝ) : ℝ × ℝ := (q.1 - 1, q.2 + 1)

def twoHandleBottomLinv (q : ℝ × ℝ) : ℝ × ℝ := (q.1 + 1, q.2 - 1)

def twoHandleTopL (q : ℝ × ℝ) : ℝ × ℝ := (q.1 - 1, 1 - q.2)

def twoHandleTopLinv (q : ℝ × ℝ) : ℝ × ℝ := (q.1 + 1, 1 - q.2)

def twoHandleRim : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {p | ‖p.1‖ = 1 ∧ |p.2| = 1}

noncomputable def twoHandleRimIndex (p : EuclideanSpace ℝ (Fin 2) × ℝ) : Fin 5 :=
  if p.2 < 0 then 3 else 4

noncomputable def twoHandleChartSource (a : ℝ) : Fin 5 → Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  ![twoHandleInterior a, twoHandleFaceBottom, twoHandleFaceTop,
    cornerModelSource twoHandleBottomL (twoHandleCornerDomain a),
    cornerModelSource twoHandleTopL (twoHandleCornerDomain a)]

noncomputable def twoHandleChartTarget (a : ℝ) : Fin 5 → Set (EuclideanHalfSpace 3) :=
  ![slabChartTarget 1 2 (twoHandleInterior a), slabChartTarget 1 1 twoHandleFaceBottom,
    slabChartTarget (-1) 1 twoHandleFaceTop, cornerModelTarget (twoHandleCornerDomain a),
    cornerModelTarget (twoHandleCornerDomain a)]

noncomputable def twoHandleChartVec :
    Fin 5 → EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![slabChartVec 1 2, slabChartVec 1 1, slabChartVec (-1) 1, cornerModelVec twoHandleBottomL,
    cornerModelVec twoHandleTopL]

noncomputable def twoHandleChartInv :
    Fin 5 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ :=
  ![slabChartInv 1 2, slabChartInv 1 1, slabChartInv (-1) 1, cornerModelInv twoHandleBottomLinv,
    cornerModelInv twoHandleTopLinv]

theorem contDiff_twoHandleBottomL : ContDiff ℝ ∞ twoHandleBottomL :=
  (contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.add contDiff_const)

theorem contDiff_twoHandleBottomLinv : ContDiff ℝ ∞ twoHandleBottomLinv :=
  (contDiff_fst.add contDiff_const).prodMk (contDiff_snd.sub contDiff_const)

theorem contDiff_twoHandleTopL : ContDiff ℝ ∞ twoHandleTopL :=
  (contDiff_fst.sub contDiff_const).prodMk (contDiff_const.sub contDiff_snd)

theorem contDiff_twoHandleTopLinv : ContDiff ℝ ∞ twoHandleTopLinv :=
  (contDiff_fst.add contDiff_const).prodMk (contDiff_const.sub contDiff_snd)

theorem twoHandleBottomL_Linv (q : ℝ × ℝ) : twoHandleBottomL (twoHandleBottomLinv q) = q := by
  simp [twoHandleBottomL, twoHandleBottomLinv]

theorem twoHandleBottomLinv_L (q : ℝ × ℝ) : twoHandleBottomLinv (twoHandleBottomL q) = q := by
  simp [twoHandleBottomL, twoHandleBottomLinv]

theorem twoHandleTopL_Linv (q : ℝ × ℝ) : twoHandleTopL (twoHandleTopLinv q) = q := by
  simp [twoHandleTopL, twoHandleTopLinv]

theorem twoHandleTopLinv_L (q : ℝ × ℝ) : twoHandleTopLinv (twoHandleTopL q) = q := by
  simp [twoHandleTopL, twoHandleTopLinv]

theorem twoHandleCornerDomain_norm_lt {a : ℝ} (ha2 : a ≤ 1 / 2) :
    ∀ q ∈ twoHandleCornerDomain a, ‖((q.1 : ℂ) + q.2 * I)‖ < 1 := by
  rintro q ⟨⟨h1, h2⟩, h3, h4⟩
  apply norm_ofReal_add_mul_I_lt_one
  have e1 : |q.1| < 1 / 2 := abs_lt.mpr ⟨h1, by linarith⟩
  have e2 : |q.2| < 1 / 2 := abs_lt.mpr ⟨h3, h4⟩
  linarith

theorem twoHandleCornerDomain_bottom_pos (a : ℝ) :
    ∀ q ∈ twoHandleCornerDomain a, 0 < (twoHandleBottomLinv q).1 := by
  rintro q ⟨⟨h1, -⟩, -⟩
  change 0 < q.1 + 1
  linarith

theorem twoHandleCornerDomain_top_pos (a : ℝ) :
    ∀ q ∈ twoHandleCornerDomain a, 0 < (twoHandleTopLinv q).1 := by
  rintro q ⟨⟨h1, -⟩, -⟩
  change 0 < q.1 + 1
  linarith

theorem isOpen_twoHandleCornerDomain (a : ℝ) : IsOpen (twoHandleCornerDomain a) :=
  isOpen_Ioo.prod isOpen_Ioo

theorem twoHandleInterior_mem_iff {a : ℝ} :
    ∀ p ∈ twoHandleInterior a, (p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a ↔
      0 ≤ 1 * p.2 + 2) := by
  intro p hp
  constructor
  · intro _
    rcases hp with ⟨-, h2⟩ | ⟨-, -, h3⟩
    · linarith [(abs_lt.mp h2).1]
    · linarith [(abs_lt.mp h3).1]
  · intro _
    rw [mem_union, mem_closedBall_zero_prod_iff]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · by_cases hw : ‖p.1‖ ≤ 1
      · exact Or.inl ⟨hw, h2.le⟩
      · refine Or.inr ⟨(not_le.mp hw).le, h1, ?_⟩
        linarith
    · exact Or.inr ⟨h1.le, h2, h3⟩

theorem twoHandleFaceBottom_mem_iff (a : ℝ) :
    ∀ p ∈ twoHandleFaceBottom, (p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a ↔
      0 ≤ 1 * p.2 + 1) := by
  rintro p ⟨h1, h2⟩
  rw [mem_union, mem_closedBall_zero_prod_iff]
  constructor
  · rintro (⟨-, h3⟩ | ⟨h3, -⟩)
    · linarith [(abs_le.mp h3).1]
    · linarith
  · intro h3
    refine Or.inl ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem twoHandleFaceTop_mem_iff (a : ℝ) :
    ∀ p ∈ twoHandleFaceTop, (p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a ↔
      0 ≤ -1 * p.2 + 1) := by
  rintro p ⟨h1, h2⟩
  rw [mem_union, mem_closedBall_zero_prod_iff]
  constructor
  · rintro (⟨-, h3⟩ | ⟨h3, -⟩)
    · linarith [(abs_le.mp h3).2]
    · linarith
  · intro h3
    refine Or.inl ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem twoHandleBottom_mem_iff {a : ℝ} (ha2 : a ≤ 1 / 2) :
    ∀ p ∈ cornerModelSource twoHandleBottomL (twoHandleCornerDomain a),
      (p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a ↔
        ((twoHandleBottomL (‖p.1‖, p.2)).1 : ℂ) + (twoHandleBottomL (‖p.1‖, p.2)).2 * I ∈
          concaveQuadrant) := by
  rintro p ⟨-, ⟨h1, h2⟩, h3, h4⟩
  simp only [twoHandleBottomL] at h1 h2 h3 h4
  rw [ofReal_add_mul_I_mem_concaveQuadrant_iff, mem_union, mem_closedBall_zero_prod_iff]
  simp only [twoHandleBottomL]
  constructor
  · rintro (⟨-, h5⟩ | ⟨h5, -⟩)
    · right
      linarith [(abs_le.mp h5).1]
    · left
      linarith
  · rintro (h5 | h5)
    · exact Or.inr ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · by_cases hw : ‖p.1‖ ≤ 1
      · exact Or.inl ⟨hw, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · exact Or.inr ⟨(not_le.mp hw).le, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem twoHandleTop_mem_iff {a : ℝ} (ha2 : a ≤ 1 / 2) :
    ∀ p ∈ cornerModelSource twoHandleTopL (twoHandleCornerDomain a),
      (p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a ↔
        ((twoHandleTopL (‖p.1‖, p.2)).1 : ℂ) + (twoHandleTopL (‖p.1‖, p.2)).2 * I ∈
          concaveQuadrant) := by
  rintro p ⟨-, ⟨h1, h2⟩, h3, h4⟩
  simp only [twoHandleTopL] at h1 h2 h3 h4
  rw [ofReal_add_mul_I_mem_concaveQuadrant_iff, mem_union, mem_closedBall_zero_prod_iff]
  simp only [twoHandleTopL]
  constructor
  · rintro (⟨-, h5⟩ | ⟨h5, -⟩)
    · right
      linarith [(abs_le.mp h5).2]
    · left
      linarith
  · rintro (h5 | h5)
    · exact Or.inr ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · by_cases hw : ‖p.1‖ ≤ 1
      · exact Or.inl ⟨hw, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · exact Or.inr ⟨(not_le.mp hw).le, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem isOpen_twoHandleChartSource (a : ℝ) (j : Fin 5) : IsOpen (twoHandleChartSource a j) := by
  have hn : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖) :=
    continuous_norm.comp continuous_fst
  have hs : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => |p.2|) :=
    continuous_abs.comp continuous_snd
  fin_cases j
  · exact ((isOpen_lt hn (continuous_const (y := 1 + a))).inter
        (isOpen_lt hs (continuous_const (y := (1 : ℝ))))).union
      ((isOpen_lt (continuous_const (y := (1 : ℝ))) hn).inter
        ((isOpen_lt hn (continuous_const (y := 1 + a))).inter
          (isOpen_lt hs (continuous_const (y := (3 / 2 : ℝ))))))
  · exact (isOpen_lt hn continuous_const).inter (isOpen_lt continuous_snd continuous_const)
  · exact (isOpen_lt hn (continuous_const (y := (3 / 4 : ℝ)))).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_snd)
  · exact isOpen_cornerModelSource contDiff_twoHandleBottomL.continuous
      (isOpen_twoHandleCornerDomain a)
  · exact isOpen_cornerModelSource contDiff_twoHandleTopL.continuous
      (isOpen_twoHandleCornerDomain a)

theorem isOpen_twoHandleChartTarget (a : ℝ) (j : Fin 5) : IsOpen (twoHandleChartTarget a j) := by
  fin_cases j
  · exact isOpen_slabChartTarget 1 2 (isOpen_twoHandleChartSource a 0)
  · exact isOpen_slabChartTarget 1 1 (isOpen_twoHandleChartSource a 1)
  · exact isOpen_slabChartTarget (-1) 1 (isOpen_twoHandleChartSource a 2)
  · exact isOpen_cornerModelTarget (isOpen_twoHandleCornerDomain a)
  · exact isOpen_cornerModelTarget (isOpen_twoHandleCornerDomain a)

theorem twoHandleChart_mem {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 5) :
    ∀ p ∈ twoHandleChartSource a j, p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a →
      0 ≤ twoHandleChartVec j p 0 ∧
        toHalfSpace (twoHandleChartVec j p) ∈ twoHandleChartTarget a j := by
  fin_cases j
  · exact slabChart_mem (by norm_num) twoHandleInterior_mem_iff
  · exact slabChart_mem (by norm_num) (twoHandleFaceBottom_mem_iff a)
  · exact slabChart_mem (by norm_num) (twoHandleFaceTop_mem_iff a)
  · exact cornerModel_mem (twoHandleCornerDomain_norm_lt ha2) (twoHandleBottom_mem_iff ha2)
  · exact cornerModel_mem (twoHandleCornerDomain_norm_lt ha2) (twoHandleTop_mem_iff ha2)

theorem twoHandleChart_inv_mem {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 5) :
    ∀ y ∈ twoHandleChartTarget a j, twoHandleChartInv j y.val ∈ twoHandleChartSource a j ∧
      twoHandleChartInv j y.val ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a := by
  fin_cases j
  · exact slabChart_inv_mem (by norm_num) twoHandleInterior_mem_iff
  · exact slabChart_inv_mem (by norm_num) (twoHandleFaceBottom_mem_iff a)
  · exact slabChart_inv_mem (by norm_num) (twoHandleFaceTop_mem_iff a)
  · exact cornerModel_inv_mem twoHandleBottomL_Linv (twoHandleCornerDomain_bottom_pos a)
      (twoHandleBottom_mem_iff ha2)
  · exact cornerModel_inv_mem twoHandleTopL_Linv (twoHandleCornerDomain_top_pos a)
      (twoHandleTop_mem_iff ha2)

theorem twoHandleChart_left {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 5) :
    ∀ p ∈ twoHandleChartSource a j, p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a →
      twoHandleChartInv j (twoHandleChartVec j p) = p := by
  fin_cases j
  · exact fun p _ _ => slabChartInv_vec (by norm_num) 2 p
  · exact fun p _ _ => slabChartInv_vec (by norm_num) 1 p
  · exact fun p _ _ => slabChartInv_vec (by norm_num) 1 p
  · exact cornerModel_left twoHandleBottomLinv_L (twoHandleCornerDomain_norm_lt ha2)
      (twoHandleBottom_mem_iff ha2)
  · exact cornerModel_left twoHandleTopLinv_L (twoHandleCornerDomain_norm_lt ha2)
      (twoHandleTop_mem_iff ha2)

theorem twoHandleChart_right (a : ℝ) (j : Fin 5) :
    ∀ y ∈ twoHandleChartTarget a j, twoHandleChartVec j (twoHandleChartInv j y.val) = y.val := by
  fin_cases j
  · exact fun y _ => slabChartVec_inv (by norm_num) 2 y.val
  · exact fun y _ => slabChartVec_inv (by norm_num) 1 y.val
  · exact fun y _ => slabChartVec_inv (by norm_num) 1 y.val
  · exact cornerModel_right twoHandleBottomL_Linv (twoHandleCornerDomain_bottom_pos a)
  · exact cornerModel_right twoHandleTopL_Linv (twoHandleCornerDomain_top_pos a)

theorem continuousOn_twoHandleChartVec {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 5) :
    ContinuousOn (twoHandleChartVec j)
      (twoHandleChartSource a j ∩ (Metric.closedBall 0 1 ∪ twoHandleCollar a)) := by
  fin_cases j
  · exact (contDiff_slabChartVec 1 2).continuous.continuousOn
  · exact (contDiff_slabChartVec 1 1).continuous.continuousOn
  · exact (contDiff_slabChartVec (-1) 1).continuous.continuousOn
  · exact continuousOn_cornerModelVec contDiff_twoHandleBottomL.continuous
      (twoHandleBottom_mem_iff ha2)
  · exact continuousOn_cornerModelVec contDiff_twoHandleTopL.continuous
      (twoHandleTop_mem_iff ha2)

theorem continuousOn_twoHandleChartInv (a : ℝ) (j : Fin 5) :
    ContinuousOn (fun y : EuclideanHalfSpace 3 => twoHandleChartInv j y.val)
      (twoHandleChartTarget a j) := by
  fin_cases j
  · exact ((contDiff_slabChartInv 1 2).continuous.comp continuous_subtype_val).continuousOn
  · exact ((contDiff_slabChartInv 1 1).continuous.comp continuous_subtype_val).continuousOn
  · exact ((contDiff_slabChartInv (-1) 1).continuous.comp continuous_subtype_val).continuousOn
  · exact continuousOn_cornerModelInv contDiff_twoHandleBottomLinv.continuous _
  · exact continuousOn_cornerModelInv contDiff_twoHandleTopLinv.continuous _

theorem mem_twoHandleRim_of_eq_bottomLinv {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : (‖p.1‖, p.2) = twoHandleBottomLinv 0) : p ∈ twoHandleRim := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [twoHandleBottomLinv, Prod.fst_zero, Prod.snd_zero] at h1 h2
  refine ⟨by linarith, ?_⟩
  rw [h2]
  norm_num

theorem mem_twoHandleRim_of_eq_topLinv {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : (‖p.1‖, p.2) = twoHandleTopLinv 0) : p ∈ twoHandleRim := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [twoHandleTopLinv, Prod.fst_zero, Prod.snd_zero] at h1 h2
  refine ⟨by linarith, ?_⟩
  rw [h2]
  norm_num

theorem contMDiffAt_twoHandleChartInv (a : ℝ) (j : Fin 5) :
    ∀ y ∈ twoHandleChartTarget a j, twoHandleChartInv j y.val ∉ twoHandleRim →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
        (fun y : EuclideanHalfSpace 3 => twoHandleChartInv j y.val) y := by
  fin_cases j
  · exact fun y _ _ => contMDiffAt_slabChartInv 1 2 y
  · exact fun y _ _ => contMDiffAt_slabChartInv 1 1 y
  · exact fun y _ _ => contMDiffAt_slabChartInv (-1) 1 y
  · intro y hy hne
    exact contMDiffAt_cornerModelInv contDiff_twoHandleBottomLinv
      (twoHandleCornerDomain_bottom_pos a) y hy fun h => hne (mem_twoHandleRim_of_eq_bottomLinv h)
  · intro y hy hne
    exact contMDiffAt_cornerModelInv contDiff_twoHandleTopLinv
      (twoHandleCornerDomain_top_pos a) y hy fun h => hne (mem_twoHandleRim_of_eq_topLinv h)

theorem contDiffAt_twoHandleChartVec {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 5) :
    ∀ p ∈ twoHandleChartSource a j, p ∈ Metric.closedBall 0 1 ∪ twoHandleCollar a →
      p ∉ twoHandleRim → ContDiffAt ℝ ∞ (twoHandleChartVec j) p := by
  fin_cases j
  · exact fun p _ _ _ => (contDiff_slabChartVec 1 2).contDiffAt
  · exact fun p _ _ _ => (contDiff_slabChartVec 1 1).contDiffAt
  · exact fun p _ _ _ => (contDiff_slabChartVec (-1) 1).contDiffAt
  · intro p hp hW hne
    exact contDiffAt_cornerModelVec contDiff_twoHandleBottomL twoHandleBottomLinv_L
      (twoHandleBottom_mem_iff ha2) p hp hW fun h => hne (mem_twoHandleRim_of_eq_bottomLinv h)
  · intro p hp hW hne
    exact contDiffAt_cornerModelVec contDiff_twoHandleTopL twoHandleTopLinv_L
      (twoHandleTop_mem_iff ha2) p hp hW fun h => hne (mem_twoHandleRim_of_eq_topLinv h)

theorem twoHandleChart_rim (a : ℝ) (j : Fin 5) :
    ∀ p ∈ twoHandleChartSource a j, p ∈ twoHandleRim → j = twoHandleRimIndex p := by
  fin_cases j
  · rintro p (⟨-, h2⟩ | ⟨h1, -⟩) ⟨h3, h4⟩
    · rw [h4] at h2
      norm_num at h2
    · rw [h3] at h1
      norm_num at h1
  · rintro p ⟨h1, -⟩ ⟨h3, -⟩
    rw [h3] at h1
    norm_num at h1
  · rintro p ⟨h1, -⟩ ⟨h3, -⟩
    rw [h3] at h1
    norm_num at h1
  · rintro p ⟨-, -, -, h2⟩ -
    simp only [twoHandleBottomL] at h2
    have hs : p.2 < 0 := by linarith
    exact (ite_eq_left hs).symm
  · rintro p ⟨-, -, -, h1⟩ -
    simp only [twoHandleTopL] at h1
    have hs : ¬ p.2 < 0 := by linarith
    exact (ite_eq_right hs).symm

theorem twoHandleChart_cover {a : ℝ} (ha : 0 < a) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : p ∈ Metric.closedBall 0 1) : ∃ j, p ∈ twoHandleChartSource a j := by
  obtain ⟨hw, hs⟩ := mem_closedBall_zero_prod_iff.mp hp
  by_cases hs1 : |p.2| < 1
  · exact ⟨0, Or.inl ⟨by linarith, hs1⟩⟩
  have hs2 : |p.2| = 1 := le_antisymm hs (not_lt.mp hs1)
  rcases (abs_eq (zero_le_one' ℝ)).mp hs2 with h | h
  · by_cases hw3 : ‖p.1‖ < 3 / 4
    · exact ⟨2, hw3, by linarith⟩
    · have hne : p.1 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hw3
        norm_num at hw3
      refine ⟨4, hne, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [twoHandleTopL, h] <;> linarith
  · by_cases hw3 : ‖p.1‖ < 3 / 4
    · exact ⟨1, hw3, by linarith⟩
    · have hne : p.1 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hw3
        norm_num at hw3
      refine ⟨3, hne, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [twoHandleBottomL, h] <;> linarith

theorem twoHandleChart_zero_coord_eq_zero_iff {a : ℝ} (ha2 : a ≤ 1 / 2) (j : Fin 5) :
    ∀ p ∈ twoHandleChartSource a j, p ∈ Metric.closedBall 0 1 →
      (twoHandleChartVec j p 0 = 0 ↔ |p.2| = 1) := by
  fin_cases j
  · rintro p (⟨-, h2⟩ | ⟨h1, -⟩) hp
    · obtain ⟨h3, -⟩ := abs_lt.mp h2
      change 1 * p.2 + 2 = 0 ↔ _
      constructor
      · intro h
        linarith
      · intro h
        rw [h] at h2
        norm_num at h2
    · have := (mem_closedBall_zero_prod_iff.mp hp).1
      exfalso
      linarith
  · rintro p ⟨-, h2⟩ hp
    have h3 := (mem_closedBall_zero_prod_iff.mp hp).2
    change 1 * p.2 + 1 = 0 ↔ _
    rw [abs_of_neg h2]
    constructor <;> intro h <;> linarith
  · rintro p ⟨-, h2⟩ hp
    have h3 := (mem_closedBall_zero_prod_iff.mp hp).2
    change -1 * p.2 + 1 = 0 ↔ _
    rw [abs_of_pos h2]
    constructor <;> intro h <;> linarith
  · intro p hp hpb
    have hQ := (twoHandleBottom_mem_iff ha2 p hp).mp (Or.inl hpb)
    obtain ⟨hw, hs⟩ := mem_closedBall_zero_prod_iff.mp hpb
    obtain ⟨-, -, h3, h4⟩ := hp
    simp only [twoHandleBottomL] at h3 h4
    change cornerChartVec (twoHandleBottomL (‖p.1‖, p.2)).1 (twoHandleBottomL (‖p.1‖, p.2)).2
      (‖p.1‖⁻¹ • p.1) 0 = 0 ↔ _
    rw [cornerChartVec_zero_coord_eq_zero_iff hQ]
    simp only [twoHandleBottomL]
    obtain ⟨hs1, -⟩ := abs_le.mp hs
    rw [abs_of_neg (by linarith : p.2 < 0)]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith
    · intro h
      exact Or.inr ⟨by linarith, by linarith⟩
  · intro p hp hpb
    have hQ := (twoHandleTop_mem_iff ha2 p hp).mp (Or.inl hpb)
    obtain ⟨hw, hs⟩ := mem_closedBall_zero_prod_iff.mp hpb
    obtain ⟨-, -, h3, h4⟩ := hp
    simp only [twoHandleTopL] at h3 h4
    change cornerChartVec (twoHandleTopL (‖p.1‖, p.2)).1 (twoHandleTopL (‖p.1‖, p.2)).2
      (‖p.1‖⁻¹ • p.1) 0 = 0 ↔ _
    rw [cornerChartVec_zero_coord_eq_zero_iff hQ]
    simp only [twoHandleTopL]
    obtain ⟨-, hs2⟩ := abs_le.mp hs
    rw [abs_of_pos (by linarith : 0 < p.2)]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith
    · intro h
      exact Or.inr ⟨by linarith, by linarith⟩

theorem isSmoothHandleStage_adjunction_of_twoHandleCollar
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    {A P : Type} [TopologicalSpace A] [TopologicalSpace P] [CompactSpace A] [CompactSpace P]
    [T2Space P] {i : A → P} (hi : IsClosedEmbedding i) {ψ : A → M} (hψ : IsClosedEmbedding ψ)
    {Ext : P → EuclideanSpace ℝ (Fin 2) × ℝ} (hExt : IsClosedEmbedding Ext)
    (hExtr : range Ext = Metric.closedBall 0 1) (hExti : ∀ b, ‖(Ext b).1‖ = 1 ↔ b ∈ range i)
    {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2) {V : Set M} (hV : IsOpen V)
    {θ : M → EuclideanSpace ℝ (Fin 2) × ℝ} {Θ : EuclideanSpace ℝ (Fin 2) × ℝ → M}
    (hθV : MapsTo θ V (twoHandleCollar a)) (hΘO : MapsTo Θ (twoHandleCollar a) V)
    (hΘθ : ∀ m ∈ V, Θ (θ m) = m) (hθΘ : ∀ p ∈ twoHandleCollar a, θ (Θ p) = p)
    (hΘi : ∀ z, Θ (Ext (i z)) = ψ z)
    (hθs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ θ V)
    (hΘs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 3) ∞ Θ (twoHandleCollar a)) :
    IsSmoothHandleStage (AdjunctionSpace i ψ)
      (adjunctionLower ψ '' ((𝓡∂ 3).boundary M \ range ψ) ∪
        adjunctionCell i ψ '' {b | |(Ext b).2| = 1}) := by
  have hExtball : ∀ b, Ext b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 1 :=
    fun b => hExtr ▸ mem_range_self b
  have hWeq : range Ext ∪ twoHandleCollar a = Metric.closedBall 0 1 ∪ twoHandleCollar a := by
    rw [hExtr]
  refine isSmoothHandleStage_adjunction_of_modelCharts hi hψ hExt ?_ ?_ ?_ hV hθV hΘO hΘθ hθΘ
    hΘi hθs hΘs (twoHandleChartSource a) (isOpen_twoHandleChartSource a)
    (twoHandleChartTarget a) (isOpen_twoHandleChartTarget a) twoHandleChartVec twoHandleChartInv
    ?_ ?_ ?_ (twoHandleChart_right a) ?_ (continuousOn_twoHandleChartInv a) (Rim := twoHandleRim)
    ?_ (contMDiffAt_twoHandleChartInv a) ?_ twoHandleRimIndex (twoHandleChart_rim a) ?_ ?_
  · rintro p hp ⟨b, rfl⟩
    have h1 : ‖(Ext b).1‖ = 1 :=
      le_antisymm (mem_closedBall_zero_prod_iff.mp (hExtball b)).1 hp.1
    obtain ⟨z, rfl⟩ := (hExti b).mp h1
    exact ⟨z, rfl⟩
  · intro z
    have h1 : ‖(Ext (i z)).1‖ = 1 := (hExti _).mpr ⟨z, rfl⟩
    have h2 := (mem_closedBall_zero_prod_iff.mp (hExtball (i z))).2
    exact ⟨h1.ge, by linarith, by linarith⟩
  · rw [hExtr]
    rintro p ⟨hpc, hpb⟩
    have hn : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖) :=
      continuous_norm.comp continuous_fst
    have hs : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => |p.2|) :=
      continuous_abs.comp continuous_snd
    have hcl : IsClosed {p : EuclideanSpace ℝ (Fin 2) × ℝ |
        1 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 1 + a ∧ |p.2| ≤ 3 / 2} :=
      (isClosed_le continuous_const hn).inter
        ((isClosed_le hn continuous_const).inter (isClosed_le hs continuous_const))
    have hsub : closure (twoHandleCollar a) ⊆ {p : EuclideanSpace ℝ (Fin 2) × ℝ |
        1 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 1 + a ∧ |p.2| ≤ 3 / 2} :=
      closure_minimal (fun q hq => ⟨hq.1, hq.2.1.le, hq.2.2.le⟩) hcl
    obtain ⟨h1, -, -⟩ := hsub hpc
    obtain ⟨h3, h4⟩ := mem_closedBall_zero_prod_iff.mp hpb
    exact ⟨h1, by linarith, by linarith⟩
  · rw [hWeq]
    exact twoHandleChart_mem ha2
  · rw [hWeq]
    exact twoHandleChart_inv_mem ha2
  · rw [hWeq]
    exact twoHandleChart_left ha2
  · rw [hWeq]
    exact continuousOn_twoHandleChartVec ha2
  · rw [hExtr]
    intro p hp
    exact mem_closedBall_zero_prod_iff.mpr ⟨hp.1.le, hp.2.le⟩
  · rw [hWeq]
    exact contDiffAt_twoHandleChartVec ha2
  · intro b
    exact twoHandleChart_cover ha (hExtball b)
  · intro j b hj
    exact twoHandleChart_zero_coord_eq_zero_iff ha2 j (Ext b) hj (hExtball b)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TwoHandleModelAttachment.lean ======
