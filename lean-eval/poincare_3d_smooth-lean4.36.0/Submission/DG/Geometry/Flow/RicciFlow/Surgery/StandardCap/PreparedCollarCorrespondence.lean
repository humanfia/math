-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/PreparedCapWidth.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/StaticCollarAdmitsC11PB.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/StaticPinchingInsertion.lean, DifferentialGeometry/Geometry/Neck/OrderReduction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/RecenteredStaticPreparation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/PreparedCollarCorrespondence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreCollar
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness
import Submission.DG.Geometry.Neck.InsertionOrientation
import Submission.DG.Geometry.Neck.Recentering
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.PositiveCuttingCoordinates

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/PreparedCapWidth.lean ======
section


set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

def preparedCapWidth (c δ : ℝ) : ℝ := (c * δ)⁻¹ / 2

theorem preparedCapWidth_bounds (c δ : ℝ) (hc : 4 ≤ c) (hδ : 0 < δ) :
    0 < preparedCapWidth c δ ∧ preparedCapWidth c δ ≤ cuttingCollarWidth δ ∧
      preparedCapWidth c δ < (c * δ)⁻¹ := by
  have hcpos : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hp : 0 < (c * δ)⁻¹ := inv_pos.mpr (mul_pos hcpos hδ)
  have hinv : (c * δ)⁻¹ ≤ δ⁻¹ := by
    apply (inv_le_inv₀ (mul_pos hcpos hδ) hδ).mpr
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ c from le_trans (by norm_num) hc) hδ.le
    simpa only [one_mul] using h
  change 0 < (c * δ)⁻¹ / 2 ∧ (c * δ)⁻¹ / 2 ≤ δ⁻¹ / 2 ∧ (c * δ)⁻¹ / 2 < (c * δ)⁻¹
  exact ⟨div_pos hp (by norm_num), div_le_div_of_nonneg_right hinv (by norm_num), by linarith⟩
end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/PreparedCapWidth.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/StaticCollarAdmitsC11PB.lean ======
section


set_option autoImplicit false

/-!
# S-CH11-PBASE (G1)：`StaticCollarAdmits`（后缀 `_C11PB`）

collar 长度 `A` 对所有 order `m + 4` 的 normalized datum 都容许 `CanonicalStaticInsertionWitness`
（`δ ≤ δ₀(D, m, ε)`）。体逐字是 `exists_canonicalStaticInsertionWitness`（`StaticWitness.lean:245`）的
结论，但**宇宙多态**（`E : Type ue`、`H : Type uh`、`M : Type um`）：这样可以沿
`exists_uniform_recentered_static_preparation.{u,v,w}` → `…family_volume_bound.{u,v,w,z}` 往上带，
到 `FiniteMetricEventVolume` 以上固定 `.{0, 0, u}`。

* 这是**结论**缩写（每处都由 `hmod` 证明，不是假设）。
* `Ch11` 的 `collarAdmitsAllOrders_C11E.{u} A hA`（`M : Type u`，`E = H = ThreeSpace`）是它在
  `.{0, 0, u}` 处的特例（去掉 `δ₀ < 1 / 2`）；adapter 放在 `Ch11/External/PBaseCollarC11PB.lean`
  （`EnhancedProfileDefsC11E` 在 Surgery 之上，这里不能 import）。
-/

noncomputable section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap

/-- `A` 的 collar 容许所有 order（宇宙多态版 `collarAdmitsAllOrders`）。 -/
def StaticCollarAdmits.{ue, uh, um} (A : ℝ) (hA : 0 < A) : Prop :=
  ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ {E : Type ue} {H : Type uh} {M : Type um} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ (m + 4)),
          Nonempty (CanonicalStaticInsertionWitness d A hA D m ε)

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/StaticCollarAdmitsC11PB.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/StaticPinchingInsertion.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Cap := {x : E3 // ‖x‖ ≤ transitionEnd}
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
private local instance : NeZero (Module.finrank ℝ E3) := ⟨by simp⟩
private local instance : ChartedSpace (EuclideanHalfSpace 3) Cap := closedBallChartedSpace transitionEnd_pos
private local instance : IsManifold (𝓡∂ 3) ∞ Cap := closedBall_isManifold transitionEnd_pos
private local instance quotientChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace E3 (InsertionQuotient hB) := radialCapAttachmentChartedSpace transitionEnd_pos hB
private local instance quotientIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold (𝓡 3) ∞ (InsertionQuotient hB) := radialCapAttachment_isManifold transitionEnd_pos hB
private local instance quotientT2Space {B : ℝ} {hB : 0 < B} :
    T2Space (InsertionQuotient hB) := radialCapAttachment_t2Space transitionEnd_pos hB
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

structure StaticInsertionAdditionalProperties (C : ℕ → ℝ)
    {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ} {m : ℕ} {ε : ℝ}
    (w : CanonicalStaticInsertionWitness d A hA D m ε) : Prop where
  deep_metric : ∀ (x : Cap), x.val ∈ deepRegion A → ∀ v u : TangentSpace (𝓡∂ 3) x,
    (scaleMetric (metricScalarAt g x₀) d.scalar_pos w.data.outMetric).inner (w.data.capMap x)
      (mfderiv (𝓡∂ 3) (𝓡 3) w.data.capMap x v) (mfderiv (𝓡∂ 3) (𝓡 3) w.data.capMap x u) =
    (1 - Real.sqrt δ) * metric.inner x.val
      (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : Cap → E3) x v)
      (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : Cap → E3) x u)
  positive_region : ∀ (x : Cap), x.val ∈ positiveRegion A →
    ∀ u v : TangentSpace (𝓡 3) (w.data.capMap x),
      w.data.outMetric.inner (w.data.capMap x) u u * w.data.outMetric.inner (w.data.capMap x) v v -
        w.data.outMetric.inner (w.data.capMap x) u v ^ 2 ≠ 0 →
      0 < sectionalCurvature w.data.outMetric (w.data.capMap x) u v
  hamiltonIvey : ∀ a : ℝ, 0 < a →
    (∀ q : openCylinder δ⁻¹,
      (metricScalarAt g (d.controlledMap q),
        2 * leastCurvatureOperatorEigenvalueAt g (d.controlledMap q)
          (metricAlgebraicCurvatureTensorAt g (d.controlledMap q))) ∈ fixedHamiltonIveyRegion a) →
    ∀ x, (metricScalarAt w.data.outMetric x,
      2 * leastCurvatureOperatorEigenvalueAt w.data.outMetric x
        (metricAlgebraicCurvatureTensorAt w.data.outMetric x)) ∈ fixedHamiltonIveyRegion a
  scalar_floor : ∀ L₀ : ℝ, L₀ ≤ 0 →
    (∀ q : openCylinder δ⁻¹, L₀ ≤ metricScalarAt g (d.controlledMap q)) →
    ∀ x, L₀ ≤ metricScalarAt w.data.outMetric x
  scalar_positive : ∀ x, 0 < metricScalarAt w.data.outMetric x
  cap_derivatives : ∀ x ∈ range w.data.capMap, ∀ j ≤ m,
    Real.sqrt (normSq0S w.data.outMetric x (4 + j) (iterCov w.data.outMetric 4 (metricRm04 w.data.outMetric) j x)) ≤
      C j * (metricScalarAt g x₀) ^ (1 + (j : ℝ) / 2)
  cap_scalar : ∀ x ∈ range w.data.capMap,
    0 < metricScalarAt w.data.outMetric x ∧ metricScalarAt w.data.outMetric x ≤ C 0 * metricScalarAt g x₀

theorem exists_staticInsertion_with_additional_properties :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧ ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ (m + 4)),
          ∃ w : CanonicalStaticInsertionWitness d A hA D m ε,
            StaticInsertionAdditionalProperties C w := by
  obtain ⟨C, hC, A, hA, hsmall, hmod⟩ := exists_uniform_positiveCoordinate_static_estimates
  refine ⟨C, hC, A, hA, hsmall, ?_⟩
  intro D hD m ε hε
  obtain ⟨δ₀, hδ₀, hhalf, hb⟩ := hmod D hD m ε hε
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hle
  obtain ⟨hAB, hfit, htip, hbound⟩ := hb δ hδ hle
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  obtain ⟨hclose, hR, hHI, hder⟩ := hbound g x₀ d.oriented
  let w := canonicalStaticInsertionWitness d A hA D hD m ε hAB hfit htip hclose
  refine ⟨w, ?_⟩
  refine
    { deep_metric := normalizedDatum_positiveSideInsertionMetric_fixed_deep d.oriented hA hAB
      positive_region := ?_
      hamiltonIvey := ?_
      scalar_floor := fun L₀ hL₀ _ x => hL₀.trans (hR x).le
      scalar_positive := hR
      cap_derivatives := fun x hx => (hder x hx).1
      cap_scalar := fun x hx => ⟨hR x, (le_abs_self _).trans (hder x hx).2⟩ }
  · intro x hx u v hplane
    have he := normalizedDatum_positiveSideInsertionMetric_fixed_positive_sectional d.oriented hA hAB x hx u v hplane
    exact (div_pos d.scalar_pos
      (mul_pos (by norm_num) d.oriented.controlledMetric_cylinder_lower.1)).trans_eq he.symm
  · intro a ha hin
    apply hHI a ha
    intro q
    have he := d.oriented_controlledMap q
    rw [he]
    exact hin _
end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/StaticPinchingInsertion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/OrderReduction.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Neck.normalizedDatum
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k j : ℕ}

def lowerOrder (d : normalizedDatum g x₀ δ k) (hjk : j ≤ k) : normalizedDatum g x₀ δ j where
  precision_pos := d.precision_pos
  precision_lt_one := d.precision_lt_one
  map := d.map
  smooth := d.smooth
  injective := d.injective
  immersion := d.immersion
  center_eq := d.center_eq
  scalar_pos := d.scalar_pos
  retainedSide := d.retainedSide
  error_lt := (metricDerivENormSupOn_mono (subset_refl _) hjk _ _ _).trans_lt d.error_lt

theorem lowerOrder_map (d : normalizedDatum g x₀ δ k) (hjk : j ≤ k) :
    (d.lowerOrder hjk).map = d.map := rfl

theorem lowerOrder_retainedSide (d : normalizedDatum g x₀ δ k) (hjk : j ≤ k) :
    (d.lowerOrder hjk).retainedSide = d.retainedSide := rfl

theorem lowerOrder_normalizedMetric (d : normalizedDatum g x₀ δ k) (hjk : j ≤ k) :
    (d.lowerOrder hjk).normalizedMetric = d.normalizedMetric := rfl

theorem lowerOrder_controlledMap (d : normalizedDatum g x₀ δ k) (hjk : j ≤ k) :
    (d.lowerOrder hjk).controlledMap = d.controlledMap := rfl

theorem lowerOrder_controlledImage (d : normalizedDatum g x₀ δ k) (hjk : j ≤ k) :
    (d.lowerOrder hjk).controlledImage = d.controlledImage := rfl

theorem lowerOrder_oriented (d : normalizedDatum g x₀ δ k) (hjk : j ≤ k) :
    (d.lowerOrder hjk).oriented = d.oriented.lowerOrder hjk := rfl

theorem lowerOrder_rescaled (d : normalizedDatum g x₀ δ k) (hjk : j ≤ k) (c : ℝ) (hc : 0 < c) :
    (d.lowerOrder hjk).rescaled c hc = (d.rescaled c hc).lowerOrder hjk := rfl

theorem lowerOrder_offsetPoint (d : normalizedDatum g x₀ δ k) (hjk : j ≤ k)
    {σ : ℝ} (hσ : σ ^ 2 = 1) :
    (d.lowerOrder hjk).offsetPoint hσ = d.offsetPoint hσ := rfl

end DifferentialGeometry.Geometry.Neck.normalizedDatum
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/OrderReduction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/RecenteredStaticPreparation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
universe u v w

theorem exists_uniform_recentered_static_preparation :
    ∃ c : ℝ, 4 ≤ c ∧ ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∃ (A : ℝ) (hA : 0 < A), (2 * A < 1 / 2 ∧ StaticCollarAdmits.{u, v, w} A hA) ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 4 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ {E : Type u} {H : Type v} {M : Type w}
        [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ (m + 6)),
        ∀ (σ : ℝ) (hσ : σ ^ 2 = 1),
          ∃ hfit : (c * δ)⁻¹ + 1 ≤ δ⁻¹,
          ∃ d' : normalizedDatum g (d.offsetPoint hσ) (c * δ) (m + 4),
            d'.map = d.recenteringMap hσ hfit ∧ d'.retainedSide = true ∧
            |metricScalarAt g (d.offsetPoint hσ) / metricScalarAt g x₀ - 1| ≤ c * δ ∧
            ∃ out : CanonicalStaticInsertionWitness d' A hA D m ε,
              StaticInsertionAdditionalProperties C out := by
  obtain ⟨c, δrec, hc, hδrec, hrec⟩ := exists_fixed_offset_recentering.{u, v, w}
  obtain ⟨C, hC, A, hA, hsmall, hmod⟩ := exists_staticInsertion_with_additional_properties.{u, v, w}
  have hcpos : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hcollar : StaticCollarAdmits.{u, v, w} A hA := by
    intro D hD m ε hε
    obtain ⟨δ₀, hδ₀, hhalf, hb⟩ := hmod D hD m ε hε
    refine ⟨δ₀, hδ₀, hhalf, ?_⟩
    intro δ hδ hle E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
    obtain ⟨w, -⟩ := hb δ hδ hle g x₀ d
    exact ⟨w⟩
  refine ⟨c, hc, C, hC, A, hA, ⟨hsmall, hcollar⟩, ?_⟩
  intro D hD m ε hε
  obtain ⟨δi, hδi, _, hinsert⟩ := hmod D hD m ε hε
  let δ₀ := min δrec (min (δi / c) (1 / 8))
  have hδ₀ : 0 < δ₀ := lt_min hδrec (lt_min (div_pos hδi hcpos) (by norm_num))
  refine ⟨δ₀, hδ₀, ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num), ?_⟩
  intro δ hδ hle E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d σ hσ
  have hrecSmall : δ ≤ δrec := hle.trans (min_le_left _ _)
  have hδiSmall : c * δ ≤ δi := by
    have he : δ ≤ δi / c := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (mul_comm c δ) ▸ (le_div_iff₀ hcpos).mp he
  obtain ⟨hfit, drec, hmap, hside, hratio⟩ :=
    hrec E H I M g x₀ δ (m + 6) d (by omega) hrecSmall σ hσ
  let d' := drec.lowerOrder (show m + 4 ≤ m + 6 by omega)
  obtain ⟨out, hout⟩ := hinsert (c * δ) (mul_pos hcpos hδ) hδiSmall g (d.offsetPoint hσ) d'
  exact ⟨hfit, d', hmap, hside, hratio, out, hout⟩
end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/RecenteredStaticPreparation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/PreparedCollarCorrespondence.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
universe u v w
private abbrev PreparedIC := (𝓡 2).prod 𝓘(ℝ)

theorem positiveCuttingCylinder_subset_controlled {B r : ℝ} (hfit : r ≤ B) :
    positiveCuttingCylinder r ≤ openCylinder B := by
  intro q hq
  change 0 < q.2 ∧ q.2 < r at hq
  change -B < q.2 ∧ q.2 < B
  exact ⟨by linarith [hq.1], hq.2.trans_le hfit⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ δ' r : ℝ} {k k' : ℕ}

theorem preparedDatum_positive_collar (d : normalizedDatum g x₀ δ k) (b : Bool)
    (hrec : δ'⁻¹ + 1 ≤ δ⁻¹)
    (d' : normalizedDatum g (d.offsetPoint (cuttingSign_sq b)) δ' k')
    (hmap : d'.map = d.recenteringMap (cuttingSign_sq b) hrec) (hside : d'.retainedSide = true)
    (hfit : r ≤ cuttingCollarWidth δ) (hstatic : r ≤ δ'⁻¹) (q : positiveCuttingCylinder r) :
    d'.oriented.controlledMap
      (Opens.inclusion (positiveCuttingCylinder_subset_controlled hstatic) q) =
        d.map (cuttingCollarCylinderMap d.precision_pos b
          (q.val.1, ⟨q.val.2, q.property.1.le, q.property.2.trans_le hfit⟩)) := by
  rw [normalizedDatum.controlledMap_apply, normalizedDatum.oriented_map_of_retainedSide_true d' hside,
    hmap, normalizedDatum.recenteringMap_apply]
  apply congrArg d.map
  apply Subtype.ext
  rw [cuttingCollarCylinderMap_val]
  change (q.val.1, cuttingSign b * (1 + q.val.2)) = (q.val.1, cuttingSign b + cuttingSign b * q.val.2)
  exact Prod.ext rfl (by ring)

theorem exists_uniform_prepared_collar_correspondence :
    ∃ c : ℝ, 4 ≤ c ∧ ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 4 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ {E : Type u} {H : Type v} {M : Type w}
        [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ (m + 6)),
        ∀ b : Bool, ∃ hrec : (c * δ)⁻¹ + 1 ≤ δ⁻¹,
          ∃ d' : normalizedDatum g (d.offsetPoint (cuttingSign_sq b)) (c * δ) (m + 4),
            d'.map = d.recenteringMap (cuttingSign_sq b) hrec ∧ d'.retainedSide = true ∧
            |metricScalarAt g (d.offsetPoint (cuttingSign_sq b)) / metricScalarAt g x₀ - 1| ≤ c * δ ∧
            ∃ out : CanonicalStaticInsertionWitness d' A hA D m ε,
              StaticInsertionAdditionalProperties C out ∧
              ∀ (q : positiveCuttingCylinder (preparedCapWidth c δ)),
                ∃ qorig : bufferedCylinder δ, qorig.val = (q.val.1, cuttingSign b + cuttingSign b * q.val.2) ∧
                  ∃ qnew : openCylinder (c * δ)⁻¹, qnew.val = q.val ∧
                    d'.oriented.controlledMap qnew = d.map qorig := by
  obtain ⟨c, hc, C, hC, A, hA, hsmall, hmod⟩ := exists_uniform_recentered_static_preparation.{u, v, w}
  refine ⟨c, hc, C, hC, A, hA, hsmall.1, ?_⟩
  intro D hD m ε hε
  obtain ⟨δ₀, hδ₀, hquarter, hprep⟩ := hmod D hD m ε hε
  refine ⟨δ₀, hδ₀, hquarter, ?_⟩
  intro δ hδ hle E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d b
  obtain ⟨hrec, d', hmap, hside, hratio, out, hout⟩ := hprep δ hδ hle g x₀ d (cuttingSign b) (cuttingSign_sq b)
  refine ⟨hrec, d', hmap, hside, hratio, out, hout, ?_⟩
  intro q
  have hwidth := preparedCapWidth_bounds c δ hc hδ
  let qorig := cuttingCollarCylinderMap hδ b
    (q.val.1, ⟨q.val.2, q.property.1.le, q.property.2.trans_le hwidth.2.1⟩)
  let qnew := Opens.inclusion (positiveCuttingCylinder_subset_controlled hwidth.2.2.le) q
  exact ⟨qorig, cuttingCollarCylinderMap_val hδ b _, qnew, rfl,
    preparedDatum_positive_collar d b hrec d' hmap hside hwidth.2.1 hwidth.2.2.le q⟩
end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/PreparedCollarCorrespondence.lean ======
