import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.FrameConnection

open Set Filter Bundle CovariantDerivative
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (SurfaceFrame)

open Submission.Obl.SphereFlow__PoissonSurface__green_identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable {U : Set M} (s : SurfaceFrame (I := I) U)

theorem SurfaceFrame.expand (hdim : Module.finrank ℝ E = 2)
    {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    v = inner ℝ (s.first x) v • s.first x + inner ℝ (s.second x) v • s.second x := by
  have hon : IsON (innerSL ℝ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (s.first x) (s.second x) := s.orthonormal x hx
  have h := hon.expand (show Module.finrank ℝ (TangentSpace I x) = 2 from hdim)
    (fun a b => real_inner_comm b a) v
  change v = inner ℝ v (s.first x) • s.first x + inner ℝ v (s.second x) • s.second x at h
  simpa only [real_inner_comm (s.first x) v, real_inner_comm (s.second x) v] using h

theorem SurfaceFrame.inner_eq (hdim : Module.finrank ℝ E = 2)
    {x : M} (hx : x ∈ U) (v w : TangentSpace I x) :
    inner ℝ v w = inner ℝ (s.first x) v * inner ℝ (s.first x) w +
      inner ℝ (s.second x) v * inner ℝ (s.second x) w := by
  calc
    _ = inner ℝ (inner ℝ (s.first x) v • s.first x +
        inner ℝ (s.second x) v • s.second x) w := congrArg (fun a => inner ℝ a w) ((SurfaceFrame.expand (s := s)) hdim hx v)
    _ = _ := by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]

lemma oriented_normal_coordinates {a b x y l : ℝ}
    (hl : 0 < l) (hab : a ^ 2 + b ^ 2 = l ^ 2)
    (hort : x * a + y * b = 0) (hdet : x * b - y * a = l) :
    x = b / l ∧ y = -a / l := by
  have hx : x * l ^ 2 = b * l := by
    calc
      _ = x * (a ^ 2 + b ^ 2) := by rw [hab]
      _ = (x * a + y * b) * a + (x * b - y * a) * b := by ring
      _ = b * l := by rw [hort, hdet]; ring
  have hy : y * l ^ 2 = -a * l := by
    calc
      _ = y * (a ^ 2 + b ^ 2) := by rw [hab]
      _ = (x * a + y * b) * b - (x * b - y * a) * a := by ring
      _ = -a * l := by rw [hort, hdet]; ring
  constructor
  · apply (eq_div_iff hl.ne').mpr
    exact (mul_right_cancel₀ hl.ne') (by nlinarith [hx])
  · apply (eq_div_iff hl.ne').mpr
    exact (mul_right_cancel₀ hl.ne') (by nlinarith [hy])

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
