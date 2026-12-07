-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Variation/Periodic.lean, DifferentialGeometry/Geometry/Metric/CurveLengthReparametrization.lean, DifferentialGeometry/Geometry/Metric/LoopLengthReparametrization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic
import Submission.DG.Geometry.Metric.CurveVariation
import Submission.DG.Geometry.Metric.LoopDistance
import Submission.DG.Topology.LoopSpace.AffineLift

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Variation/Periodic.lean ======
section








noncomputable section

open Set Function
open scoped ENNReal

namespace DifferentialGeometry.Analysis

variable {X : Type*} [PseudoEMetricSpace X]


theorem eVariationOn_comp_add (f : ℝ → X) {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    eVariationOn (fun x => f (x + c)) (Icc a b) = eVariationOn f (Icc (a + c) (b + c)) := by
  have hm : Monotone (fun x : ℝ => x + c) := monotone_id.add_const c
  have h := eVariationOn.comp_eq_of_monotoneOn f (fun x : ℝ => x + c) (hm.monotoneOn (Icc a b))
  have hi : (fun x : ℝ => x + c) '' Icc a b = Icc (a + c) (b + c) := by
    simpa only [id_eq] using (continuous_id.add_const c).continuousOn.image_Icc_of_monotoneOn hab (hm.monotoneOn _)
  rw [hi] at h
  exact h


theorem eVariationOn_add_period {f : ℝ → X} {c : ℝ} (hf : Periodic f c)
    {a b : ℝ} (hab : a ≤ b) :
    eVariationOn f (Icc (a + c) (b + c)) = eVariationOn f (Icc a b) := by
  rw [← eVariationOn_comp_add f hab c]
  congr 1
  exact funext hf



theorem eVariationOn_unit_period {f : ℝ → X} (hf : Periodic f 1) (a : ℝ) :
    eVariationOn f (Icc a (a + 1)) = eVariationOn f (Icc 0 1) := by
  have hbase (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      eVariationOn f (Icc r (r + 1)) = eVariationOn f (Icc 0 1) := by
    have h₁ := eVariationOn.Icc_add_Icc f (s := univ) hr.2
      (by linarith [hr.1] : (1 : ℝ) ≤ r + 1) (mem_univ 1)
    have h₂ := eVariationOn.Icc_add_Icc f (s := univ) hr.1 hr.2 (mem_univ r)
    simp only [univ_inter] at h₁ h₂
    have hp : eVariationOn f (Icc 1 (r + 1)) = eVariationOn f (Icc 0 r) := by
      simpa only [zero_add] using eVariationOn_add_period hf hr.1
    rw [← h₁, hp, add_comm, h₂]
  have hp : Periodic f (⌊a⌋ : ℝ) := by simpa only [mul_one] using hf.int_mul ⌊a⌋
  have h := eVariationOn_add_period hp (a := Int.fract a) (b := Int.fract a + 1)
    (by linarith)
  have ha : Int.fract a + (⌊a⌋ : ℝ) = a := Int.fract_add_floor a
  have hb : Int.fract a + 1 + (⌊a⌋ : ℝ) = a + 1 := by linarith
  rw [ha, hb] at h
  exact h.trans (hbase _ ⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩)



theorem eVariationOn_comp_monotone_lift {f : ℝ → X} (hf : Periodic f 1)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hm : Monotone ψ)
    (hp : ∀ t, ψ (t + 1) = ψ t + 1) :
    eVariationOn (f ∘ ψ) (Icc 0 1) = eVariationOn f (Icc 0 1) := by
  rw [eVariationOn.comp_eq_of_monotoneOn f ψ (hm.monotoneOn _),
    hψ.continuousOn.image_Icc_of_monotoneOn zero_le_one (hm.monotoneOn _)]
  have h := hp 0
  rw [zero_add] at h
  rw [h, eVariationOn_unit_period hf]

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Variation/Periodic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/CurveLengthReparametrization.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry Function
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M] [PreconnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace



theorem riemannianCurveLength_unit_period (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    (hp : Periodic γ 1) (a : ℝ) :
    riemannianCurveLength g γ a (a + 1) = riemannianCurveLength g γ 0 1 := by
  rw [riemannianCurveLength_eq_variation g hγ, riemannianCurveLength_eq_variation g hγ]
  apply congrArg ENNReal.toReal
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  exact DifferentialGeometry.Analysis.eVariationOn_unit_period hp a




theorem riemannianCurveLength_comp_monotone_lift (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} {C D : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    (hp : Periodic γ 1) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hm : Monotone ψ)
    (hdegree : ∀ t, ψ (t + 1) = ψ t + 1)
    (hcomp : ∀ x y, riemannianEDistOf g (γ (ψ x)) (γ (ψ y)) ≤ (D : ℝ≥0∞) * edist x y) :
    riemannianCurveLength g (γ ∘ ψ) 0 1 = riemannianCurveLength g γ 0 1 := by
  rw [riemannianCurveLength_eq_variation g (γ := γ ∘ ψ) hcomp, riemannianCurveLength_eq_variation g hγ]
  apply congrArg ENNReal.toReal
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  exact DifferentialGeometry.Analysis.eVariationOn_comp_monotone_lift hp hψ hm hdegree

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/CurveLengthReparametrization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/LoopLengthReparametrization.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry Function
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M] [PreconnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem loop_length_comp_affineCircleMap (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) {C D : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    {ψ : ℝ → ℝ} (hc : Continuous ψ) (hm : Monotone ψ) (hp : ∀ t, ψ (t + 1) = ψ t + 1)
    (hcomp : ∀ x y, riemannianEDistOf g (γ (affineCircleMap ψ hc hp x))
      (γ (affineCircleMap ψ hc hp y)) ≤ (D : ℝ≥0∞) * edist x y) :
    riemannianCurveLength g (fun t : ℝ => γ (affineCircleMap ψ hc hp (t : loopCircle))) 0 1 =
      riemannianCurveLength g (fun t : ℝ => γ (t : loopCircle)) 0 1 := by
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  have hγ' : LipschitzWith C γ := hγ
  have hcomp' : LipschitzWith D (γ ∘ affineCircleMap ψ hc hp) := hcomp
  have hγreal : LipschitzWith C (fun t : ℝ => γ (t : loopCircle)) := by
    simpa only [mul_one, Function.comp_def] using! hγ'.comp loopCircle_projection_lipschitz
  have hcompreal : LipschitzWith D (fun t : ℝ => γ (ψ t : loopCircle)) := by
    simpa only [mul_one, Function.comp_def, affineCircleMap_coe] using!
      hcomp'.comp loopCircle_projection_lipschitz
  have hperiod : Periodic (fun t : ℝ => γ (t : loopCircle)) 1 := by
    intro t
    simp only [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  exact riemannianCurveLength_comp_monotone_lift g hγreal hperiod hc hm hp hcompreal

omit [FiniteDimensional ℝ E] [CompactSpace M] in
theorem riemannianLoopDistance_le_of_pointwise (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ δ : freeLoop M) {B : ℝ≥0}
    (h : ∀ θ, riemannianEDistOf g (γ θ) (δ θ) ≤ (B : ℝ≥0∞)) :
    riemannianLoopDistance g γ δ ≤ B := by
  apply ENNReal.coe_le_coe.mp
  rw [riemannianLoopDistance_coe]
  exact iSup_le h

omit [FiniteDimensional ℝ E] [CompactSpace M] in
theorem loopDistance_precompose_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) {C B : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    (ψ φ : C(loopCircle, loopCircle)) (h : ∀ θ, dist (ψ θ) (φ θ) ≤ B) :
    riemannianLoopDistance g (γ.comp ψ) (γ.comp φ) ≤ C * B := by
  apply riemannianLoopDistance_le_of_pointwise
  intro θ
  apply (hγ (ψ θ) (φ θ)).trans
  rw [ENNReal.coe_mul]
  apply mul_le_mul' le_rfl
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (h θ)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/LoopLengthReparametrization.lean ======
