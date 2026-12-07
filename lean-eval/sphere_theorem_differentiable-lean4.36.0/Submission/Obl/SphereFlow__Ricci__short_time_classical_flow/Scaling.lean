import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Ricci
import Submission.Obl.SphereFlow__normalize_curvature

/-! Positive spatially constant metric scaling preserves the Levi-Civita
connection and its (1,3) curvature tensor. -/

open Bundle
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

open Submission.Obl.SphereFlow__normalize_curvature

section BundleScaling

variable {EN EB F : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HN HB : Type*} [TopologicalSpace HN] [TopologicalSpace HB]
  {IN : ModelWithCorners ℝ EN HN} {IB : ModelWithCorners ℝ EB HB}
  {N B : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  [TopologicalSpace B] [ChartedSpace HB B]
  {V : B → Type*} [∀ b, TopologicalSpace (V b)]
  [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- Smooth fiberwise scaling for maps into a vector bundle over an arbitrary base map. -/
lemma contMDiffWithinAt_smul_totalSpace
    {n : WithTop ℕ∞} {f : N → B} {v : ∀ x, V (f x)} {a : N → ℝ}
    {D : Set N} {x : N}
    (ha : ContMDiffWithinAt IN (modelWithCornersSelf ℝ ℝ) n a D x)
    (hv : ContMDiffWithinAt IN (IB.prod (modelWithCornersSelf ℝ F)) n
      (fun y => TotalSpace.mk' F (f y) (v y)) D x) :
    ContMDiffWithinAt IN (IB.prod (modelWithCornersSelf ℝ F)) n
      (fun y => TotalSpace.mk' F (f y) (a y • v y)) D x := by
  rw [contMDiffWithinAt_totalSpace] at hv ⊢
  refine ⟨hv.1, ?_⟩
  let e := trivializationAt F V (f x)
  apply (ha.smul hv.2).congr_of_eventuallyEq
  · have he : e.baseSet ∈ nhds (f x) :=
      e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)
    filter_upwards [hv.1.continuousWithinAt he] with y hy
    exact (e.linear ℝ hy).map_smul (a y) (v y)
  · exact (e.linear ℝ (mem_baseSet_trivializationAt _ _ _)).map_smul (a x) (v x)

end BundleScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Scale a Riemannian metric by a positive real constant. -/
noncomputable def scaleMetric
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (a : ℝ) (ha : 0 < a) :
    RiemannianMetric (TangentSpace I : M → Type _) :=
  rescaleMetric g (fun _ => a) (fun _ => ha)

@[simp] lemma scaleMetric_inner
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (a : ℝ) (ha : 0 < a)
    (x : M) (v w : TangentSpace I x) :
    (scaleMetric g a ha).inner x v w = a * g.inner x v w := rfl

@[simp] lemma scaleMetric_one
    (g : RiemannianMetric (TangentSpace I : M → Type _)) :
    scaleMetric g 1 zero_lt_one = g := by
  cases g
  simp [scaleMetric, rescaleMetric]

lemma SmoothMetric.scaleMetric
    {g : RiemannianMetric (TangentSpace I : M → Type _)} (hg : SmoothMetric g)
    (a : ℝ) (ha : 0 < a) : SmoothMetric (scaleMetric g a ha) := by
  exact hg.const_smul_section

lemma GeometryWitness.scaleMetric
    {g : RiemannianMetric (TangentSpace I : M → Type _)} (hg : SmoothMetric g)
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (h : GeometryWitness g c R) (a : ℝ) (ha : 0 < a) :
    GeometryWitness (scaleMetric g a ha) c R := by
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  intro Y Z hY hZ x v
  change mvfderiv I (fun y => a * g.inner y (Y y) (Z y)) x v =
    a * g.inner x (c Y x v) (Z x) + a * g.inner x (Y x) (c Z x v)
  have hYZ : MDifferentiableAt I (modelWithCornersSelf ℝ ℝ)
      (fun y => g.inner y (Y y) (Z y)) x :=
    ((contMDiffAt_totalSpace.mp (hg.clm_bundle_apply₂ hY hZ x)).2).mdifferentiableAt
      (by simp)
  rw [mvfderiv_fun_mul mdifferentiableAt_const hYZ, mvfderiv_const]
  simp only [smul_zero, add_zero, smul_apply, smul_eq_mul]
  have hmet : mvfderiv I (fun y => g.inner y (Y y) (Z y)) x v =
      g.inner x (c Y x v) (Z x) + g.inner x (Y x) (c Z x v) :=
    h.2.2.1 Y Z hY hZ x v
  rw [hmet]
  ring

/-- Joint smoothness is preserved under a smooth positive factor depending only on time. -/
lemma JointlySmooth.scaleMetric
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)} {D : Set ℝ}
    (hg : JointlySmooth g D) (a : ℝ → ℝ) (ha : ∀ t, 0 < a t)
    (ha_smooth : ContDiffOn ℝ ∞ a D) :
    JointlySmooth (fun t => scaleMetric (g t) (a t) (ha t)) D := by
  intro p hp
  have hda : ContMDiffWithinAt ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ ℝ) ∞ (fun q : ℝ × M => a q.1)
      (D ×ˢ Set.univ) p :=
    ((ha_smooth.contMDiffOn.comp (contMDiffOn_fst (s := D ×ˢ Set.univ)) (fun _ hq => hq.1)) p hp)
  exact contMDiffWithinAt_smul_totalSpace hda (hg p hp)

variable [I.Boundaryless] [CompactSpace M]

/-- The Ricci tensor with both indices down is unchanged by constant metric scaling. -/
lemma ricciForm_scaleMetric
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g)
    (a : ℝ) (ha : 0 < a) (x : M) (v : TangentSpace I x) :
    ricciForm (scaleMetric g a ha) (hg.scaleMetric a ha) x v = ricciForm g hg x v := by
  exact ricciForm_eq _ _ ((metricGeometry g hg).property.scaleMetric hg a ha) x v

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
