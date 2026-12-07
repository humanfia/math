-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChartTailHornBridge.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornNeckCoordinates.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.NeckTubeIndexBridge
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.RecenterAux
import Submission.DG.Topology.Manifold.OpenEmbedding
import Submission.DG.Topology.Manifold.SmoothEmbeddingOpenTarget
import Submission.DG.Topology.Manifold.SmoothEmbeddingComposition
import Submission.DG.Topology.Embedding.Diffeomorph
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Embedding
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Contract.TerminalCoreTruncation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChartTailHornBridge.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry.Geometry.Curvature

open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem abs_ratio_sub_one_le_of_common_scale
    (R Q₀ Q₁ η : ℝ) (hQ₀ : 0 < Q₀) (hQ₁ : 0 < Q₁) (hη : η ≤ 1 / 2)
    (h₀ : |R / Q₀ - 1| ≤ η) (h₁ : |R / Q₁ - 1| ≤ η) :
    |Q₀ / Q₁ - 1| ≤ 4 * η := by
  have hlow : 1 / 2 ≤ R / Q₀ := by
    have h := (abs_le.mp h₀).1
    linarith only [h, hη]
  have hid : (R / Q₀) * (Q₀ / Q₁ - 1) = (R / Q₁ - 1) - (R / Q₀ - 1) := by
    field_simp
    ring
  have hdiff : |(R / Q₀) * (Q₀ / Q₁ - 1)| ≤ 2 * η := by
    rw [hid]
    exact (abs_sub _ _).trans (by linarith only [h₀, h₁])
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hlow)] at hdiff
  have hprod := mul_le_mul_of_nonneg_right hlow (abs_nonneg (Q₀ / Q₁ - 1))
  linarith only [hdiff, hprod]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

omit [T2Space M] in
theorem NormalizedNeck.scale_eq_of_center_eq {g : SmoothRiemannianMetric ThreeModel M}
    {δ₁ δ₂ : ℝ} {k₁ k₂ : ℕ} (N₁ : NormalizedNeck g δ₁ k₁)
    (N₂ : NormalizedNeck g δ₂ k₂)
    (h : N₁.center = N₂.center) : N₁.scale = N₂.scale := by
  rw [N₁.scale_scalar, N₂.scale_scalar, h]

theorem NormalizedNeck.scale_ratio_of_common_point {g : SmoothRiemannianMetric ThreeModel M}
    {δ₁ δ₂ : ℝ} {k₁ k₂ : ℕ} (N₁ : NormalizedNeck g δ₁ k₁)
    (N₂ : NormalizedNeck g δ₂ k₂)
    (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) (hd₁ : δ₁ ≤ 1 / 2) (hd₂ : δ₂ ≤ 1 / 2)
    {x₁ : neckBuffer δ₁} {x₂ : neckBuffer δ₂} (hx₁ : x₁ ∈ neckClosedTest δ₁)
    (hx₂ : x₂ ∈ neckClosedTest δ₂) (hcommon : N₁.chart x₁ = N₂.chart x₂)
    (hsmall : 4323 * max δ₁ δ₂ ≤ 1 / 2) :
    |N₁.scale / N₂.scale - 1| ≤ 17292 * max δ₁ δ₂ := by
  have e₁ := N₁.abs_scalar_ratio_sub_one_le hk₁ hd₁ x₁ hx₁
  have e₂ := N₂.abs_scalar_ratio_sub_one_le hk₂ hd₂ x₂ hx₂
  rw [hcommon] at e₁
  have h₁ : |metricScalarAt g (N₂.chart x₂) / N₁.scale - 1| ≤ 4323 * max δ₁ δ₂ :=
    e₁.trans (mul_le_mul_of_nonneg_left (le_max_left δ₁ δ₂) (by norm_num))
  have h₂ : |metricScalarAt g (N₂.chart x₂) / N₂.scale - 1| ≤ 4323 * max δ₁ δ₂ :=
    e₂.trans (mul_le_mul_of_nonneg_left (le_max_right δ₁ δ₂) (by norm_num))
  have h := abs_ratio_sub_one_le_of_common_scale (metricScalarAt g (N₂.chart x₂))
    N₁.scale N₂.scale (4323 * max δ₁ δ₂) N₁.scale_pos N₂.scale_pos hsmall h₁ h₂
  have h4 : 4 * (4323 * max δ₁ δ₂) = 17292 * max δ₁ δ₂ := by ring
  linarith only [h, h4]

theorem isPreconnected_sphereTwo_univ : IsPreconnected (Set.univ : Set (Sphere 2)) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Set.image_univ, Subtype.range_val]
  exact isPreconnected_sphere (E := EuclideanSpace ℝ (Fin 3))
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1

omit [T2Space M] in
theorem NormalizedNeck.isPreconnected_upperSide {g : SmoothRiemannianMetric ThreeModel M}
    {δ : ℝ} {k : ℕ} (N : NormalizedNeck g δ k) :
    IsPreconnected (N.chart '' {z : neckBuffer δ | 2 < z.1.2}) := by
  have hprod : IsPreconnected
      ((Set.univ : Set (Sphere 2)) ×ˢ Set.Ioo (2 : ℝ) (δ⁻¹ + 1)) :=
    isPreconnected_sphereTwo_univ.prod isPreconnected_Ioo
  have hset : Subtype.val '' {z : neckBuffer δ | 2 < z.1.2} =
      (Set.univ : Set (Sphere 2)) ×ˢ Set.Ioo (2 : ℝ) (δ⁻¹ + 1) := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨trivial, hz, z.2.2⟩
    · rintro ⟨-, h2, hlt⟩
      have hbuf : q ∈ neckBuffer δ := by
        change -δ⁻¹ - 1 < q.2 ∧ q.2 < δ⁻¹ + 1
        constructor <;> linarith
      exact ⟨⟨q, hbuf⟩, h2, rfl⟩
  have hamb : IsPreconnected (Subtype.val '' {z : neckBuffer δ | 2 < z.1.2}) := by
    rw [hset]
    exact hprod
  have hsub : IsPreconnected {z : neckBuffer δ | 2 < z.1.2} := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    exact hamb
  exact hsub.image (fun z : neckBuffer δ => N.chart z) N.chart.continuous.continuousOn

omit [T2Space M] in
theorem NormalizedNeck.isPreconnected_lowerSide {g : SmoothRiemannianMetric ThreeModel M}
    {δ : ℝ} {k : ℕ} (N : NormalizedNeck g δ k) :
    IsPreconnected (N.chart '' {z : neckBuffer δ | z.1.2 < -2}) := by
  have hprod : IsPreconnected
      ((Set.univ : Set (Sphere 2)) ×ˢ Set.Ioo (-δ⁻¹ - 1) (-2 : ℝ)) :=
    isPreconnected_sphereTwo_univ.prod isPreconnected_Ioo
  have hset : Subtype.val '' {z : neckBuffer δ | z.1.2 < -2} =
      (Set.univ : Set (Sphere 2)) ×ˢ Set.Ioo (-δ⁻¹ - 1) (-2 : ℝ) := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨trivial, z.2.1, hz⟩
    · rintro ⟨-, hgt, hlt⟩
      have hbuf : q ∈ neckBuffer δ := by
        change -δ⁻¹ - 1 < q.2 ∧ q.2 < δ⁻¹ + 1
        have h := inv_pos.mpr N.delta_pos
        constructor <;> linarith
      exact ⟨⟨q, hbuf⟩, hlt, rfl⟩
  have hamb : IsPreconnected (Subtype.val '' {z : neckBuffer δ | z.1.2 < -2}) := by
    rw [hset]
    exact hprod
  have hsub : IsPreconnected {z : neckBuffer δ | z.1.2 < -2} := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    exact hamb
  exact hsub.image (fun z : neckBuffer δ => N.chart z) N.chart.continuous.continuousOn

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}

theorem GeometricCutoffRecord.nominalRadius_ratio_of_common_point
    (G : GeometricCutoffRecord H i parameters)
    {α β : (H.event i).transition.trace.tubes.Index}
    (hk : 2 ≤ G.order α) (hk' : 2 ≤ G.order β)
    (hd : G.delta α ≤ 1 / 2) (hd' : G.delta β ≤ 1 / 2)
    {xα : neckBuffer (G.delta α)} {xβ : neckBuffer (G.delta β)}
    (hxα : xα ∈ neckClosedTest (G.delta α)) (hxβ : xβ ∈ neckClosedTest (G.delta β))
    (hcommon : (G.neck α).chart xα = (G.neck β).chart xβ)
    (hsmall : 4323 * max (G.delta α) (G.delta β) ≤ 1 / 2) :
    |(G.nominalRadius ⟨β⟩ / G.nominalRadius ⟨α⟩) ^ 2 - 1| ≤
      17292 * max (G.delta α) (G.delta β) := by
  have h := NormalizedNeck.scale_ratio_of_common_point (G.neck α) (G.neck β) hk hk' hd hd'
    hxα hxβ hcommon hsmall
  rw [G.scale_eq α, G.scale_eq β] at h
  have hα : G.nominalRadius ⟨α⟩ ≠ 0 := ne_of_gt (G.nominal_pos ⟨α⟩)
  have hβ : G.nominalRadius ⟨β⟩ ≠ 0 := ne_of_gt (G.nominal_pos ⟨β⟩)
  have hscale : (G.nominalRadius ⟨α⟩ ^ 2)⁻¹ / (G.nominalRadius ⟨β⟩ ^ 2)⁻¹ =
      (G.nominalRadius ⟨β⟩ / G.nominalRadius ⟨α⟩) ^ 2 := by
    field_simp
  rwa [hscale] at h

def neckChartSideOf (δ : (H.event i).transition.trace.tubes.Index → ℝ)
    (k : (H.event i).transition.trace.tubes.Index → ℕ)
    (neck : ∀ α, NormalizedNeck (H.event i).terminal.metric (δ α) (k α))
    (α : (H.event i).transition.trace.tubes.Index) (s : Bool) :
    Set ↥(H.event i).incoming.terminalRegularOpen :=
  (neck α).chart '' {z : neckBuffer (δ α) | if s then 2 < z.1.2 else z.1.2 < -2}

theorem neckChartTail_eq_union_sides_of
    (δ : (H.event i).transition.trace.tubes.Index → ℝ)
    (k : (H.event i).transition.trace.tubes.Index → ℕ)
    (neck : ∀ α, NormalizedNeck (H.event i).terminal.metric (δ α) (k α))
    (α : (H.event i).transition.trace.tubes.Index) :
    neckChartTailOf δ k neck α =
      neckChartSideOf δ k neck α true ∪ neckChartSideOf δ k neck α false := by
  have hset : {z : neckBuffer (δ α) | 2 < |z.1.2|} =
      {z : neckBuffer (δ α) | 2 < z.1.2} ∪ {z : neckBuffer (δ α) | z.1.2 < -2} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    have h1 : (2 : ℝ) < -z.1.2 ↔ z.1.2 < -2 := by
      constructor <;> intro h <;> linarith
    rw [lt_abs, h1]
  rw [neckChartTailOf, neckChartSideOf, neckChartSideOf, hset, Set.image_union]
  simp

theorem neckChartSide_nonempty_of
    (δ : (H.event i).transition.trace.tubes.Index → ℝ)
    (k : (H.event i).transition.trace.tubes.Index → ℕ)
    (neck : ∀ α, NormalizedNeck (H.event i).terminal.metric (δ α) (k α))
    (α : (H.event i).transition.trace.tubes.Index) (s : Bool) :
    (neckChartSideOf δ k neck α s).Nonempty := by
  have hinv : 1 < (δ α)⁻¹ := (one_lt_inv₀ (neck α).delta_pos).mpr (neck α).delta_lt_one
  have hb : -((δ α)⁻¹) - 1 < -2 := by linarith
  have hup : 2 < (δ α)⁻¹ + 1 := by linarith
  cases s
  · refine ⟨(neck α).chart ⟨(sphereNorth, -(2 + ((δ α)⁻¹ + 1)) / 2), ?_⟩,
      ⟨⟨(sphereNorth, -(2 + ((δ α)⁻¹ + 1)) / 2), ?_⟩, ?_, rfl⟩⟩
    · rw [mem_neckBuffer_iff]
      constructor <;> linarith
    · rw [mem_neckBuffer_iff]
      constructor <;> linarith
    · change -(2 + ((δ α)⁻¹ + 1)) / 2 < -2
      linarith
  · refine ⟨(neck α).chart ⟨(sphereNorth, (2 + ((δ α)⁻¹ + 1)) / 2), ?_⟩,
      ⟨⟨(sphereNorth, (2 + ((δ α)⁻¹ + 1)) / 2), ?_⟩, ?_, rfl⟩⟩
    · rw [mem_neckBuffer_iff]
      constructor <;> linarith
    · rw [mem_neckBuffer_iff]
      constructor <;> linarith
    · change 2 < (2 + ((δ α)⁻¹ + 1)) / 2
      linarith

namespace GeometricCutoffRecord

abbrev neckChartSide (G : GeometricCutoffRecord H i parameters)
    (α : (H.event i).transition.trace.tubes.Index) (s : Bool) :
    Set ↥(H.event i).incoming.terminalRegularOpen :=
  neckChartSideOf G.delta G.order G.neck α s

theorem neckChartTail_eq_union_sides (G : GeometricCutoffRecord H i parameters)
    (α : (H.event i).transition.trace.tubes.Index) :
    neckChartTail G α = neckChartSide G α true ∪ neckChartSide G α false :=
  neckChartTail_eq_union_sides_of G.delta G.order G.neck α

theorem neckChartSide_nonempty (G : GeometricCutoffRecord H i parameters)
    (α : (H.event i).transition.trace.tubes.Index) (s : Bool) :
    (neckChartSide G α s).Nonempty :=
  neckChartSide_nonempty_of G.delta G.order G.neck α s

theorem isPreconnected_neckChartSide (G : GeometricCutoffRecord H i parameters)
    (α : (H.event i).transition.trace.tubes.Index) (s : Bool) :
    IsPreconnected (neckChartSide G α s) := by
  cases s
  · exact (G.neck α).isPreconnected_lowerSide
  · exact (G.neck α).isPreconnected_upperSide

theorem neckChartSide_disjoint_upper_lower (G : GeometricCutoffRecord H i parameters)
    (α : (H.event i).transition.trace.tubes.Index) :
    Disjoint (neckChartSide G α true) (neckChartSide G α false) := by
  refine Set.disjoint_left.mpr fun y hy hy' => ?_
  obtain ⟨z, hz, hzy⟩ := hy
  obtain ⟨z', hz', hz'y⟩ := hy'
  have hzz : z = z' := (G.neck α).chart_smooth.isEmbedding.injective (hzy.trans hz'y.symm)
  subst hzz
  have h1 : 2 < z.1.2 := by simpa using hz
  have h2 : z.1.2 < -2 := by simpa using hz'
  linarith

theorem neckChartSide_disjoint_of_ne (G : GeometricCutoffRecord H i parameters)
    (α : (H.event i).transition.trace.tubes.Index) {s s' : Bool} (h : s ≠ s') :
    Disjoint (neckChartSide G α s) (neckChartSide G α s') := by
  cases s <;> cases s'
  · exact absurd rfl h
  · exact (neckChartSide_disjoint_upper_lower G α).symm
  · exact neckChartSide_disjoint_upper_lower G α
  · exact absurd rfl h

theorem neckChartTail_subset_iff_sides_subset (G : GeometricCutoffRecord H i parameters)
    {ε Λ : ℝ} {P : TerminalCorePresentation (OneStepIncoming.ofRecord G) ε Λ}
    {c : ConnectedComponents ↥(H.event i).incoming.terminalRegularOpen}
    {e : P.hornIndex c} (α : (H.event i).transition.trace.tubes.Index) :
    neckChartTail G α ⊆ TerminalCorePresentation.hornHalfRange P c e ↔
      neckChartSide G α true ⊆ TerminalCorePresentation.hornHalfRange P c e ∧
        neckChartSide G α false ⊆ TerminalCorePresentation.hornHalfRange P c e := by
  rw [neckChartTail_eq_union_sides G α]
  exact Set.union_subset_iff

end GeometricCutoffRecord

namespace TerminalCorePresentation

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ}

theorem exists_hornHalfRange_of_mem_component_not_mem_core (P : TerminalCorePresentation D ε Λ)
    {c : ConnectedComponents ↥D.slab.terminalRegularOpen} (hc : c ∈ P.component)
    {y : ↥D.slab.terminalRegularOpen} (hmk : ConnectedComponents.mk y = c)
    (hcore : y ∉ P.core c) :
    ∃ e : P.hornIndex c, y ∈ hornHalfRange P c e := by
  have hy : y ∈ ({x : ↥D.slab.terminalRegularOpen | ConnectedComponents.mk x = c} : Set _) :=
    hmk
  rw [P.horn_covers_component c hc] at hy
  rcases hy with hy | hy
  · exact absurd hy hcore
  · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hy
    exact ⟨e, he⟩

theorem hornHalfRange_unique (P : TerminalCorePresentation D ε Λ)
    {c : ConnectedComponents ↥D.slab.terminalRegularOpen} {y : ↥D.slab.terminalRegularOpen}
    {e e' : P.hornIndex c} (he : y ∈ hornHalfRange P c e) (he' : y ∈ hornHalfRange P c e') :
    e = e' := by
  by_contra hne
  exact Set.disjoint_left.mp (P.horn_range_disjoint c e e' hne) he he'

theorem exists_hornHalfRange_superset_of_isPreconnected (P : TerminalCorePresentation D ε Λ)
    {c : ConnectedComponents ↥D.slab.terminalRegularOpen} (hc : c ∈ P.component)
    {S : Set ↥D.slab.terminalRegularOpen} (hS : IsPreconnected S) (hne : S.Nonempty)
    (hcomp : ∀ y ∈ S, ConnectedComponents.mk y = c) (hcore : ∀ y ∈ S, y ∉ P.core c) :
    ∃ e : P.hornIndex c, S ⊆ hornHalfRange P c e := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨e₀, he₀⟩ :=
    exists_hornHalfRange_of_mem_component_not_mem_core P hc (hcomp y₀ hy₀) (hcore y₀ hy₀)
  refine ⟨e₀, fun y hy => ?_⟩
  by_contra hye
  obtain ⟨e₁, he₁⟩ :=
    exists_hornHalfRange_of_mem_component_not_mem_core P hc (hcomp y hy) (hcore y hy)
  have hne₁ : e₁ ≠ e₀ := fun h => hye (h ▸ he₁)
  have hu : IsClosed (hornHalfRange P c e₀) := by
    simpa only [hornHalfRange] using (P.horn_proper c e₀).isClosed_range
  have hv : IsClosed (⋃ e : {e : P.hornIndex c // e ≠ e₀}, hornHalfRange P c e.1) := by
    have hfin : ({e : P.hornIndex c | e ≠ e₀} : Set (P.hornIndex c)).Finite :=
      (Set.finite_univ_iff.mpr (P.hornIndex_finite c)).subset (Set.subset_univ _)
    rw [Set.iUnion_subtype]
    exact hfin.isClosed_biUnion fun e _ => by
      simpa only [hornHalfRange] using (P.horn_proper c e).isClosed_range
  have hsub : S ⊆ hornHalfRange P c e₀ ∪
      ⋃ e : {e : P.hornIndex c // e ≠ e₀}, hornHalfRange P c e.1 := by
    intro z hz
    by_cases hzu : z ∈ hornHalfRange P c e₀
    · exact Or.inl hzu
    · obtain ⟨e, he⟩ :=
        exists_hornHalfRange_of_mem_component_not_mem_core P hc (hcomp z hz) (hcore z hz)
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨e, fun h => hzu (h ▸ he)⟩, he⟩)
  have huinter : hornHalfRange P c e₀ ∩
      (⋃ e : {e : P.hornIndex c // e ≠ e₀}, hornHalfRange P c e.1) = ∅ := by
    refine Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr fun z hzu hzv => ?_)
    obtain ⟨⟨e, hene⟩, hez⟩ := Set.mem_iUnion.mp hzv
    exact Set.disjoint_left.mp (P.horn_range_disjoint c e e₀ hene) hez hzu
  have hinter : S ∩ (hornHalfRange P c e₀ ∩
      (⋃ e : {e : P.hornIndex c // e ≠ e₀}, hornHalfRange P c e.1)) = ∅ := by
    simp [huinter]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS _ _ hu hv hsub hinter with h | h
  · exact hye (h hy)
  · obtain ⟨⟨e₂, hene₂⟩, he₂⟩ := Set.mem_iUnion.mp (h hy₀)
    exact (Set.disjoint_left.mp (P.horn_range_disjoint c e₂ e₀ hene₂) he₂) he₀

end TerminalCorePresentation

namespace GeometricCutoffRecord

theorem exists_hornHalfRange_superset_neckChartTail {G : GeometricCutoffRecord H i parameters}
    {ε Λ : ℝ} {P : TerminalCorePresentation (OneStepIncoming.ofRecord G) ε Λ}
    (α : (H.event i).transition.trace.tubes.Index) (hpc : IsPreconnected (neckChartTail G α))
    (hne : (neckChartTail G α).Nonempty)
    (hcomp : ∃ c ∈ P.component,
      ∀ y ∈ neckChartTail G α, ConnectedComponents.mk y = c)
    (hcore : ∀ y ∈ neckChartTail G α, ∀ c ∈ P.component,
      ConnectedComponents.mk y = c → y ∉ P.core c) :
    ∃ c : ConnectedComponents ↥(H.event i).incoming.terminalRegularOpen,
      ∃ e : P.hornIndex c,
        neckChartTail G α ⊆ TerminalCorePresentation.hornHalfRange P c e := by
  obtain ⟨c, hc, hmk⟩ := hcomp
  exact ⟨c, TerminalCorePresentation.exists_hornHalfRange_superset_of_isPreconnected P hc hpc hne
    hmk fun y hy => hcore y hy c hc (hmk y hy)⟩

theorem chartTail_disjoint_central_of_mk_ne {G : GeometricCutoffRecord H i parameters}
    {ε Λ : ℝ} {P : TerminalCorePresentation (OneStepIncoming.ofRecord G) ε Λ}
    {α β : (H.event i).transition.trace.tubes.Index}
    {c : ConnectedComponents ↥(H.event i).incoming.terminalRegularOpen}
    {e : P.hornIndex c} (hsub : neckChartTail G α ⊆ TerminalCorePresentation.hornHalfRange P c e)
    (hne : ∀ y ∈ neckChartCentral G β, ConnectedComponents.mk y ≠ c) :
    Disjoint (neckChartTail G α) (neckChartCentral G β) := by
  refine Set.disjoint_left.mpr fun y hy hy' => hne y hy' ?_
  exact TerminalCorePresentation.hornHalfRange_mk_eq P c e (hsub hy)

theorem exists_hornHalfRange_superset_neckChartSide {G : GeometricCutoffRecord H i parameters}
    {ε Λ : ℝ} {P : TerminalCorePresentation (OneStepIncoming.ofRecord G) ε Λ}
    (α : (H.event i).transition.trace.tubes.Index) (s : Bool)
    (hcomp : ∃ c ∈ P.component,
      ∀ y ∈ neckChartSide G α s, ConnectedComponents.mk y = c)
    (hcore : ∀ y ∈ neckChartSide G α s, ∀ c ∈ P.component,
      ConnectedComponents.mk y = c → y ∉ P.core c) :
    ∃ c : ConnectedComponents ↥(H.event i).incoming.terminalRegularOpen,
      ∃ e : P.hornIndex c, neckChartSide G α s ⊆
        TerminalCorePresentation.hornHalfRange P c e := by
  obtain ⟨c, hc, hmk⟩ := hcomp
  exact ⟨c, TerminalCorePresentation.exists_hornHalfRange_superset_of_isPreconnected P hc
    (isPreconnected_neckChartSide G α s) (neckChartSide_nonempty G α s) hmk
    fun y hy => hcore y hy c hc (hmk y hy)⟩

theorem buffer_disjoint_of_injective_indexHorn {G : GeometricCutoffRecord H i parameters}
    {ε Λ : ℝ} {P : TerminalCorePresentation (OneStepIncoming.ofRecord G) ε Λ}
    (f : (H.event i).transition.trace.tubes.Index →
      (c : ConnectedComponents ↥(H.event i).incoming.terminalRegularOpen) × P.hornIndex c)
    (hf : Injective f)
    (hsub : ∀ α, neckChartTail G α ⊆
      TerminalCorePresentation.hornHalfRange P (f α).1 (f α).2)
    (hdis : ∀ α β, α ≠ β → Disjoint (neckChartTail G α) (neckChartCentral G β)) :
    Pairwise fun α β => Disjoint (Set.range (G.neck α).chart) (Set.range (G.neck β).chart) := by
  refine (buffer_disjoint_iff_neckChartTail_disjoint G).mpr fun α β hab => ?_
  rw [neckChart_eq_central_union_tail G β]
  refine disjoint_union_right.mpr ⟨hdis α β hab, ?_⟩
  exact (TerminalCorePresentation.hornHalfRange_pairwise_disjoint P (fun h => hab (hf h))).mono
    (hsub α) (hsub β)

theorem exists_injective_indexHorn_of_isEmpty {G : GeometricCutoffRecord H i parameters}
    {ε Λ : ℝ} {P : TerminalCorePresentation (OneStepIncoming.ofRecord G) ε Λ}
    [IsEmpty (H.event i).transition.trace.tubes.Index] :
    ∃ f : (H.event i).transition.trace.tubes.Index →
        (c : ConnectedComponents ↥(H.event i).incoming.terminalRegularOpen) × P.hornIndex c,
      Injective f ∧
        (∀ α, neckChartTail G α ⊆
          TerminalCorePresentation.hornHalfRange P (f α).1 (f α).2) ∧
        (∀ α β, α ≠ β → Disjoint (neckChartTail G α) (neckChartCentral G β)) :=
  ⟨fun α => isEmptyElim α, fun a => isEmptyElim a, fun α => isEmptyElim α,
    fun α => isEmptyElim α⟩

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChartTailHornBridge.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornNeckCoordinates.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

private local instance : ConnectedSpace (Sphere 2) :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num)
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))

theorem isPreconnected_neckCentralDomain (δ : ℝ) : IsPreconnected (neckCentralDomain δ) := by
  apply (_root_.Topology.IsInducing.subtypeVal.isPreconnected_image).mp
  have himage : (Subtype.val : neckBuffer δ → NeckCylinder) '' neckCentralDomain δ =
      (univ : Set (Sphere 2)) ×ˢ Ioo (-δ⁻¹) δ⁻¹ := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_univ _, hq⟩
    · rintro ⟨_, hp⟩
      refine ⟨⟨p, ?_⟩, hp, rfl⟩
      change -δ⁻¹ - 1 < p.2 ∧ p.2 < δ⁻¹ + 1
      constructor <;> linarith [hp.1, hp.2]
  erw [himage]
  exact isPreconnected_univ.prod isPreconnected_Ioo

namespace TerminalCorePresentation

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

theorem exists_scalar_upper_core
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component) :
    ∃ C : ℝ, ∀ x ∈ P.core c, metricScalarAt D.terminal.metric x ≤ C := by
  obtain ⟨C, hC⟩ := (P.core_isCompact c hc).bddAbove_image
    (metricScalar_smooth D.terminal.metric).continuous.continuousOn
  exact ⟨C, fun x hx => hC (mem_image_of_mem _ hx)⟩

theorem neckCentralDomain_subset_horn_of_scalar_high
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (e : P.hornIndex c) {δ : ℝ} {k : ℕ}
    (N : NormalizedNeck D.terminal.metric δ k)
    (hk : 2 ≤ k) (hδ : δ ≤ 1 / 2)
    (hcenter : N.center ∈ hornHalfRange P c e)
    (C : ℝ) (hC : ∀ x ∈ P.core c, metricScalarAt D.terminal.metric x ≤ C)
    (hhigh : C < (1 - 4323 * δ) * N.scale) :
    N.chart '' neckCentralDomain δ ⊆ hornHalfRange P c e := by
  let z : neckBuffer δ := ⟨(N.sphereMark, 0), by
    change -δ⁻¹ - 1 < 0 ∧ 0 < δ⁻¹ + 1
    constructor <;> linarith [inv_pos.mpr N.delta_pos]⟩
  have hz : z ∈ neckCentralDomain δ := by
    change -δ⁻¹ < 0 ∧ 0 < δ⁻¹
    constructor <;> linarith [inv_pos.mpr N.delta_pos]
  have hmark : N.chart z = N.center := N.marked
  let S := N.chart '' neckCentralDomain δ
  have hS : IsPreconnected S :=
    (isPreconnected_neckCentralDomain δ).image _ N.chart.continuous.continuousOn
  have hne : S.Nonempty := ⟨N.chart z, ⟨z, hz, rfl⟩⟩
  have hcenterS : N.center ∈ S := hmark ▸ mem_image_of_mem N.chart hz
  have hcenterc : ConnectedComponents.mk N.center = c := by
    have hmem : N.center ∈ P.core c ∪ ⋃ e, hornHalfRange P c e :=
      Or.inr (mem_iUnion.mpr ⟨e, hcenter⟩)
    change N.center ∈ P.core c ∪ ⋃ e, range (fun p : HalfNeckCylinder => P.horn c e p.val) at hmem
    rw [← P.horn_covers_component c hc] at hmem
    exact hmem
  have hcomp : ∀ y ∈ S, ConnectedComponents.mk y = c := by
    intro y hy
    exact (ConnectedComponents.coe_eq_coe'.mpr
      (hS.subset_connectedComponent hcenterS hy)).trans hcenterc
  have hcore : ∀ y ∈ S, y ∉ P.core c := by
    rintro y ⟨q, hq, rfl⟩ hy
    have hratio := (abs_le.mp (N.abs_scalar_ratio_sub_one_le hk hδ q ⟨hq.1.le, hq.2.le⟩)).1
    have hlower : (1 - 4323 * δ) * N.scale ≤ metricScalarAt D.terminal.metric (N.chart q) :=
      (le_div_iff₀ N.scale_pos).mp (by linarith)
    exact (not_lt_of_ge (hlower.trans (hC _ hy))) hhigh
  obtain ⟨e', he'⟩ := P.exists_hornHalfRange_superset_of_isPreconnected hc hS hne hcomp hcore
  have heq : e' = e := P.hornHalfRange_unique (he' hcenterS) hcenter
  exact heq ▸ he'

end TerminalCorePresentation

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

set_option autoImplicit false
noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

def positiveHornDomain : Opens NeckCylinder :=
  ⟨univ ×ˢ Ioi (0 : ℝ), isOpen_univ.prod isOpen_Ioi⟩

def neckCentralOpen (δ : ℝ) : Opens NeckCylinder :=
  ⟨univ ×ˢ Ioo (-δ⁻¹) δ⁻¹, isOpen_univ.prod isOpen_Ioo⟩

theorem neckCentralOpen_le_buffer (δ : ℝ) : neckCentralOpen δ ≤ neckBuffer δ := by
  rintro x ⟨_, hx⟩
  change -δ⁻¹ - 1 < x.2 ∧ x.2 < δ⁻¹ + 1
  constructor <;> linarith [hx.1, hx.2]

namespace TerminalCorePresentation

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

def positiveHornMap (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    positiveHornDomain → D.slab.terminalRegularOpen := fun q => P.horn c e q.val

theorem positiveHornMap_local (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ (P.positiveHornMap c e) :=
  isLocalDiffeomorph_of_injective_mfderiv _ (P.horn_interior_embedding c e).contMDiff
    (fun q => injective_mfderiv_of_isImmersionAt _ _ _ q
      ((P.horn_interior_embedding c e).isImmersion.isImmersionAt q)) (by simp [ThreeSpace])

def positiveHornDiffeomorph (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) :
    positiveHornDomain ≃ₘ⟮NeckCylinderModel, ThreeModel⟯ (P.positiveHornMap_local c e).image :=
  diffeomorphOntoImage (P.positiveHornMap c e) (P.positiveHornMap_local c e)
    (P.horn_interior_embedding c e).isEmbedding.injective

theorem neckCentralOpen_mem_positiveHorn_image
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (e : P.hornIndex c) {δ : ℝ} {k : ℕ}
    (N : NormalizedNeck D.terminal.metric δ k)
    (hk : 2 ≤ k) (hδ : δ ≤ 1 / 2) (hcenter : N.center ∈ hornHalfRange P c e)
    (C : ℝ) (hC : ∀ x ∈ P.core c, metricScalarAt D.terminal.metric x ≤ C)
    (hhigh : C < (1 - 4323 * δ) * N.scale) (q : neckCentralOpen δ) :
    N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q) ∈ (P.positiveHornMap_local c e).image := by
  let z := Opens.inclusion (neckCentralOpen_le_buffer δ) q
  have hz : z ∈ neckCentralDomain δ := q.property.2
  have hmem := P.neckCentralDomain_subset_horn_of_scalar_high c hc e N hk hδ hcenter C hC hhigh
    (mem_image_of_mem N.chart hz)
  obtain ⟨p, hp⟩ := hmem
  have hcore : N.chart z ∉ P.core c := by
    intro hcore
    have hratio := (abs_le.mp (N.abs_scalar_ratio_sub_one_le hk hδ z ⟨hz.1.le, hz.2.le⟩)).1
    have hlower : (1 - 4323 * δ) * N.scale ≤ metricScalarAt D.terminal.metric (N.chart z) :=
      (le_div_iff₀ N.scale_pos).mp (by linarith)
    exact (not_lt_of_ge (hlower.trans (hC _ hcore))) hhigh
  have hpos : 0 < p.val.2 := by
    by_contra hn
    have hzero : p.val.2 = 0 := le_antisymm (le_of_not_gt hn) p.property
    have hp0 : P.horn c e p.val ∈ P.core c := by
      convert P.horn_base_mem_core c e p.val.1 using 1
      exact congrArg (P.horn c e) (Prod.ext rfl hzero)
    exact hcore (hp ▸ hp0)
  exact ⟨⟨p.val, mem_univ _, hpos⟩, hp⟩

theorem exists_neck_coordinates_in_horn
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (e : P.hornIndex c) {δ : ℝ} {k : ℕ}
    (N : NormalizedNeck D.terminal.metric δ k)
    (hk : 2 ≤ k) (hδ : δ ≤ 1 / 2) (hcenter : N.center ∈ hornHalfRange P c e)
    (C : ℝ) (hC : ∀ x ∈ P.core c, metricScalarAt D.terminal.metric x ≤ C)
    (hhigh : C < (1 - 4323 * δ) * N.scale) :
    ∃ Θ : neckCentralOpen δ → positiveHornDomain,
      IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ ∧
      ∀ q : neckCentralOpen δ,
        P.horn c e (Θ q).val = N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q) := by
  let F : neckCentralOpen δ → (P.positiveHornMap_local c e).image :=
    fun q => ⟨N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q),
      P.neckCentralOpen_mem_positiveHorn_image c hc e N hk hδ hcenter C hC hhigh q⟩
  let Θ := (P.positiveHornDiffeomorph c e).symm ∘ F
  have hinc : IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞
      (Opens.inclusion (neckCentralOpen_le_buffer δ)) := by
    apply isSmoothEmbedding_intoOpen NeckCylinderModel NeckCylinderModel (neckBuffer δ)
    exact IsSmoothEmbedding.of_opens (I := NeckCylinderModel) (neckCentralOpen δ)
  have hcomp : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞
      ((N.chart : neckBuffer δ → D.slab.terminalRegularOpen) ∘ Opens.inclusion (neckCentralOpen_le_buffer δ)) :=
    IsSmoothEmbedding.comp N.chart_smooth hinc (by simp)
  have hF : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ F :=
    isSmoothEmbedding_intoOpen NeckCylinderModel ThreeModel _ F hcomp
  have hΘ : IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ :=
    IsSmoothEmbedding.comp (DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.diffeomorph_isSmoothEmbedding (P.positiveHornDiffeomorph c e).symm) hF (by simp)
  refine ⟨Θ, hΘ, ?_⟩
  intro q
  exact diffeomorphOntoImage_symm_apply (P.positiveHornMap c e) (P.positiveHornMap_local c e)
    (P.horn_interior_embedding c e).isEmbedding.injective (F q)

end TerminalCorePresentation

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

set_option autoImplicit false
noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation

universe u

variable {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)

theorem exists_scale_threshold_neck_coordinates_beyond_depth
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    (e : P.hornIndex c) (r : ℝ) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ {δ : ℝ} {k : ℕ}
      (N : NormalizedNeck D.terminal.metric δ k),
      2 ≤ k → δ ≤ 1 / 8646 → N.center ∈ hornHalfRange P c e → Q < N.scale →
      ∃ Θ : neckCentralOpen δ → positiveHornDomain,
        IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ ∧
        (∀ q : neckCentralOpen δ,
          P.horn c e (Θ q).val = N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q)) ∧
        ∀ q : neckCentralOpen δ, r < (Θ q).val.2 := by
  let K := P.truncatedCore c (fun _ => max r 0)
  obtain ⟨C, hC⟩ := (P.truncatedCore_isCompact c hc (fun _ => max r 0)).bddAbove_image
    (metricScalar_smooth D.terminal.metric).continuous.continuousOn
  let Q := 2 * (max C 0 + 1)
  refine ⟨Q, by dsimp only [Q]; positivity, ?_⟩
  intro δ k N hk hδ hcenter hscale
  have hδhalf : δ ≤ 1 / 2 := hδ.trans (by norm_num)
  have hfactor : (1 / 2 : ℝ) ≤ 1 - 4323 * δ := by linarith
  have hhigh : C < (1 - 4323 * δ) * N.scale := by
    have hC0 : C ≤ max C 0 := le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_right hfactor N.scale_pos.le
    change 2 * (max C 0 + 1) < N.scale at hscale
    linarith
  have hcore : ∀ x ∈ P.core c, metricScalarAt D.terminal.metric x ≤ C :=
    fun x hx => hC (mem_image_of_mem _ (Or.inl hx))
  obtain ⟨Θ, hΘ, heq⟩ := P.exists_neck_coordinates_in_horn c hc e N hk hδhalf hcenter C hcore hhigh
  refine ⟨Θ, hΘ, heq, ?_⟩
  intro q
  by_contra hnot
  have hqr : (Θ q).val.2 ≤ max r 0 := (le_of_not_gt hnot).trans (le_max_left _ _)
  have hxK : P.horn c e (Θ q).val ∈ K :=
    Or.inr (mem_iUnion.mpr ⟨e, (Θ q).val, ⟨mem_univ _, (Θ q).property.2.le, hqr⟩, rfl⟩)
  have hscalar : metricScalarAt D.terminal.metric
      (N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q)) ≤ C := by
    rw [← heq q]
    exact hC (mem_image_of_mem _ hxK)
  have hratio := (abs_le.mp (N.abs_scalar_ratio_sub_one_le hk hδhalf
    (Opens.inclusion (neckCentralOpen_le_buffer δ) q) ⟨q.property.2.1.le, q.property.2.2.le⟩)).1
  have hlower : (1 - 4323 * δ) * N.scale ≤ metricScalarAt D.terminal.metric
      (N.chart (Opens.inclusion (neckCentralOpen_le_buffer δ) q)) :=
    (le_div_iff₀ N.scale_pos).mp (by linarith)
  exact (not_lt_of_ge (hlower.trans hscalar)) hhigh

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.TerminalCorePresentation

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Contract/HornNeckCoordinates.lean ======
