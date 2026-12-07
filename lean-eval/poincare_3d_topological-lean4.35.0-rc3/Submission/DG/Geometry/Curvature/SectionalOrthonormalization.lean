-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/ContinuousEvaluation.lean, DifferentialGeometry/Geometry/Metric/UnitTangentPair.lean, DifferentialGeometry/Geometry/Curvature/UniformSectionalBound.lean, DifferentialGeometry/Geometry/Curvature/SectionalHomogeneity.lean, DifferentialGeometry/Geometry/Curvature/SectionalOrthonormalization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.PositiveSectional
import Submission.DG.Tensor.Multilinear.Bundle.Evaluation
import Submission.DG.Geometry.Metric.QuadraticBounds.Unit
import Submission.DG.Geometry.Curvature.Algebraic.TensorMetric

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/ContinuousEvaluation.lean ======
section




noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem continuous_sectional_contraction {P : Type*} [TopologicalSpace P]
    (g : SmoothRiemannianMetric I M) (b : P → M) (hb : Continuous b)
    (v w : ∀ p, TangentSpace I (b p))
    (hv : Continuous (fun p => (⟨b p, v p⟩ : TangentBundle I M)))
    (hw : Continuous (fun p => (⟨b p, w p⟩ : TangentBundle I M))) :
    Continuous (fun p => metricRm04StandardAt g (b p) (v p) (w p) (w p) (v p)) := by
  let V : Fin 4 → ∀ p, TangentSpace I (b p) := ![v, w, w, v]
  have hV : ∀ i : Fin 4, Continuous (fun p => (⟨b p, V i p⟩ : TangentBundle I M)) := by
    intro i
    fin_cases i <;> assumption
  have hR : Continuous (fun p => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
      (E := fun x : M => Tensor0SSpace 4 I x) (b p) ((metricRm04 g) (b p))) :=
    (metricRm04 g).contMDiff.continuous.comp hb
  have he := TensorMultilinear.continuous_section_apply_base b hb
    (fun p => (metricRm04 g) (b p)) hR V hV
  apply he.congr
  intro p
  rw [metricRm04_apply]
  rfl

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/ContinuousEvaluation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/UnitTangentPair.lean ======
section


noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


abbrev SameBaseUnitTangentPair (g : SmoothRiemannianMetric I M) :=
  {p : MetricUnitTangent g × MetricUnitTangent g //
    MetricUnitTangent.base p.1 = MetricUnitTangent.base p.2}

namespace SameBaseUnitTangentPair

variable (g : SmoothRiemannianMetric I M)


def base (p : SameBaseUnitTangentPair g) : M := MetricUnitTangent.base p.val.1


def first (p : SameBaseUnitTangentPair g) : TangentSpace I (base g p) :=
  MetricUnitTangent.vec p.val.1


def second (p : SameBaseUnitTangentPair g) : TangentSpace I (base g p) :=
  (MetricUnitTangent.vec p.val.2 : E)

omit [FiniteDimensional ℝ E] in
theorem continuous_base : Continuous (base g) :=
  (FiberBundle.continuous_proj E (TangentSpace I)).comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

omit [FiniteDimensional ℝ E] in
theorem continuous_first : Continuous (fun p : SameBaseUnitTangentPair g =>
    (⟨base g p, first g p⟩ : TangentBundle I M)) :=
  continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)

omit [FiniteDimensional ℝ E] in
theorem continuous_second : Continuous (fun p : SameBaseUnitTangentPair g =>
    (⟨base g p, second g p⟩ : TangentBundle I M)) := by
  have h := continuous_subtype_val.comp (continuous_snd.comp
    (continuous_subtype_val : Continuous (Subtype.val : SameBaseUnitTangentPair g → _)))
  apply h.congr
  intro p
  apply TotalSpace.ext
  · exact p.property.symm
  · rfl

omit [FiniteDimensional ℝ E] in
theorem unit (p : SameBaseUnitTangentPair g) :
    g.inner (base g p) (first g p) (first g p) = 1 ∧
      g.inner (base g p) (second g p) (second g p) = 1 := by
  refine ⟨p.val.1.property, ?_⟩
  have h := p.val.2.property
  change g.inner (MetricUnitTangent.base p.val.2)
    (MetricUnitTangent.vec p.val.2) (MetricUnitTangent.vec p.val.2) = 1 at h
  unfold base second
  erw [p.property]
  exact h

theorem compactSpace [T2Space M] [CompactSpace M] : CompactSpace (SameBaseUnitTangentPair g) := by
  let : CompactSpace (MetricUnitTangent g) :=
    isCompact_univ_iff.mp (metricUnit_compact g)
  have hb : Continuous (MetricUnitTangent.base (g := g)) :=
    (FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_subtype_val
  exact isCompact_iff_compactSpace.mp
    (isClosed_eq (hb.comp continuous_fst) (hb.comp continuous_snd)).isCompact

omit [FiniteDimensional ℝ E] in
theorem continuous_inner : Continuous (fun p : SameBaseUnitTangentPair g =>
    g.inner (base g p) (first g p) (second g p)) := by
  have h := Continuous.clm_bundle_apply₂ (𝕜 := ℝ) (E₃ := fun _ : M => ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (g.contMDiff.continuous.comp (continuous_base g)) (continuous_first g) (continuous_second g)
  exact (continuous_snd.comp (Bundle.Trivial.homeomorphProd M ℝ).continuous).comp h

end SameBaseUnitTangentPair

abbrev OrthonormalTangentPair (g : SmoothRiemannianMetric I M) :=
  {p : SameBaseUnitTangentPair g //
    g.inner (SameBaseUnitTangentPair.base g p)
      (SameBaseUnitTangentPair.first g p) (SameBaseUnitTangentPair.second g p) = 0}


theorem orthonormalTangentPair_compactSpace [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) : CompactSpace (OrthonormalTangentPair g) := by
  let := SameBaseUnitTangentPair.compactSpace g
  exact isCompact_iff_compactSpace.mp
    (isClosed_eq (SameBaseUnitTangentPair.continuous_inner g) continuous_const).isCompact

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/UnitTangentPair.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/UniformSectionalBound.lean ======
section


noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]


def orthonormalPairCurvature (g : SmoothRiemannianMetric I M) (p : OrthonormalTangentPair g) : ℝ :=
  metricRm04StandardAt g (SameBaseUnitTangentPair.base g p.val)
    (SameBaseUnitTangentPair.first g p.val) (SameBaseUnitTangentPair.second g p.val)
    (SameBaseUnitTangentPair.second g p.val) (SameBaseUnitTangentPair.first g p.val)


theorem orthonormalPairCurvature_continuous (g : SmoothRiemannianMetric I M) :
    Continuous (orthonormalPairCurvature g) :=
  (continuous_sectional_contraction g (SameBaseUnitTangentPair.base g)
    (SameBaseUnitTangentPair.continuous_base g)
    (SameBaseUnitTangentPair.first g) (SameBaseUnitTangentPair.second g)
    (SameBaseUnitTangentPair.continuous_first g) (SameBaseUnitTangentPair.continuous_second g)).comp
      continuous_subtype_val

theorem HasPositiveSectionalCurvature.exists_uniform_orthonormal_bound [CompactSpace M]
    {g : SmoothRiemannianMetric I M} (hg : HasPositiveSectionalCurvature g) :
    ∃ k : ℝ, 0 < k ∧ ∀ (x : M) (v w : TangentSpace I x),
      g.inner x v v = 1 → g.inner x w w = 1 → g.inner x v w = 0 →
        k ≤ metricRm04StandardAt g x v w w v := by
  let := orthonormalTangentPair_compactSpace g
  have hpos (p : OrthonormalTangentPair g) : 0 < orthonormalPairCurvature g p :=
    hg _ _ _ (tangent_pair_linearIndependent_of_orthonormal g _ _ _
      (SameBaseUnitTangentPair.unit g p.val).1 (SameBaseUnitTangentPair.unit g p.val).2 p.property)
  by_cases hn : Nonempty (OrthonormalTangentPair g)
  · obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn
      (Set.nonempty_iff_univ_nonempty.mp hn) (orthonormalPairCurvature_continuous g).continuousOn
    refine ⟨orthonormalPairCurvature g p, hpos p, ?_⟩
    intro x v w hv hw hvw
    let q : OrthonormalTangentPair g :=
      ⟨⟨(⟨⟨x, v⟩, hv⟩, ⟨⟨x, w⟩, hw⟩), rfl⟩, hvw⟩
    exact (isMinOn_iff.mp hp) q (mem_univ q)
  · refine ⟨1, one_pos, ?_⟩
    intro x v w hv hw hvw
    exact False.elim (hn ⟨⟨⟨(⟨⟨x, v⟩, hv⟩, ⟨⟨x, w⟩, hw⟩), rfl⟩, hvw⟩⟩)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/UniformSectionalBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/SectionalHomogeneity.lean ======
section




noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


theorem sectional_contraction_smul_pair (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) (a b : ℝ) :
    metricRm04StandardAt g x (a • v) (b • w) (b • w) (a • v) =
      a ^ 2 * b ^ 2 * metricRm04StandardAt g x v w w v := by
  have h := (metricRm04At g x).map_smul_univ ![a, b, b, a] (vec4 v w w v)
  have hv : (fun i : Fin 4 => ![a, b, b, a] i • vec4 v w w v i) =
      vec4 (a • v) (b • w) (b • w) (a • v) := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at h
  change metricRm04StandardAt g x (a • v) (b • w) (b • w) (a • v) = _ at h
  rw [h]
  simp only [Fin.prod_univ_four]
  change (a * b * b * a) * metricRm04StandardAt g x v w w v = _
  ring

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/SectionalHomogeneity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/SectionalOrthonormalization.lean ======
section


noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry

theorem IsAlgCurvForm.pair_shear {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : V → V → V → V → ℝ} (hB : IsAlgCurvForm B) (v w : V) (a b : ℝ) :
    B v (a • w - b • v) (a • w - b • v) v = a ^ 2 * B v w w v := by
  have hsmul₂ (x y z t : V) (c : ℝ) : B x (c • y) z t = c * B x y z t := by
    rw [hB.anti_first, hB.smul_left, hB.anti_first y x z t]
    ring
  have hsmul₃ (x y z t : V) (c : ℝ) : B x y (c • z) t = c * B x y z t := by
    rw [hB.pair_swap, hB.smul_left, hB.pair_swap z t x y]
  have hzero₁ (z t : V) : B v v z t = 0 := by
    have h := hB.anti_first v v z t
    linarith
  have hzero₂ (x y : V) : B x y v v = 0 := by
    have h := hB.anti_last x y v v
    linarith
  rw [sub_eq_add_neg, ← neg_smul, hB.add_two, hsmul₂, hsmul₂, hzero₁, mul_zero, add_zero,
    hB.add_three, hsmul₃, hsmul₃, hzero₂, mul_zero, add_zero]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_orthonormal_pair_sectional_quotient (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    ∃ u q : TangentSpace I x,
      g.inner x u u = 1 ∧ g.inner x q q = 1 ∧ g.inner x u q = 0 ∧
      metricRm04StandardAt g x u q q u = metricRm04StandardAt g x v w w v /
        (g.inner x v v * g.inner x w w - g.inner x v w ^ 2) := by
  let a := g.inner x v v
  let b := g.inner x v w
  let Δ := a * g.inner x w w - b ^ 2
  let z : TangentSpace I x := a • w - b • v
  have ha : 0 < a := g.pos x v (hvw.ne_zero 0)
  have hΔ : 0 < Δ := gram_determinant_pos g x v w hvw
  have hzz : g.inner x z z = a * Δ := by
    dsimp only [z, Δ]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [g.symm x w v]
    dsimp only [a, b]
    ring
  have hvz : g.inner x v z = 0 := by
    dsimp only [z]
    simp only [map_sub, map_smul, smul_eq_mul]
    dsimp only [a, b]
    ring
  let r := Real.sqrt a
  let s := Real.sqrt (a * Δ)
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos ha hΔ)
  have hr2 : r ^ 2 = a := Real.sq_sqrt ha.le
  have hs2 : s ^ 2 = a * Δ := Real.sq_sqrt (mul_pos ha hΔ).le
  let u : TangentSpace I x := r⁻¹ • v
  let q : TangentSpace I x := s⁻¹ • z
  have hshear : metricRm04StandardAt g x v z z v = a ^ 2 * metricRm04StandardAt g x v w w v :=
    IsAlgCurvForm.pair_shear
      (mem_algebraicCurvatureTensorSubmodule.mp (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x))
      v w a b
  refine ⟨u, q, ?_, ?_, ?_, ?_⟩
  · dsimp only [u]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change r⁻¹ * (r⁻¹ * a) = 1
    rw [← hr2]
    field_simp
  · dsimp only [q]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hzz, ← hs2]
    field_simp
  · dsimp only [u, q]
    simp only [map_smul, smul_apply, smul_eq_mul, hvz, mul_zero]
  · dsimp only [u, q]
    rw [sectional_contraction_smul_pair, hshear, inv_pow, inv_pow, hr2, hs2]
    change a⁻¹ * (a * Δ)⁻¹ * (a ^ 2 * metricRm04StandardAt g x v w w v) =
      metricRm04StandardAt g x v w w v / Δ
    field_simp

theorem HasPositiveSectionalCurvature.exists_uniform_sectional_quotient_bound [CompactSpace M]
    {g : SmoothRiemannianMetric I M} (hg : HasPositiveSectionalCurvature g) :
    ∃ k : ℝ, 0 < k ∧ ∀ (x : M) (v w : TangentSpace I x),
      LinearIndependent ℝ ![v, w] → k ≤ metricRm04StandardAt g x v w w v /
        (g.inner x v v * g.inner x w w - g.inner x v w ^ 2) := by
  obtain ⟨k, hk, hbound⟩ := hg.exists_uniform_orthonormal_bound
  refine ⟨k, hk, ?_⟩
  intro x v w hvw
  obtain ⟨u, q, hu, hq, huq, heq⟩ := exists_orthonormal_pair_sectional_quotient g x v w hvw
  exact le_trans (hbound x u q hu hq huq) heq.le

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/SectionalOrthonormalization.lean ======
