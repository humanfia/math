import Submission.Obl.SphereFlow__quarter_pinched_pic2
import Submission.Seed.SphereBridge

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open Bundle
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__PIC2__curvature_compact

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [Nontrivial E]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (htor : cov.torsion = 0)
  (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)

include htor hmet

lemma curvatureForm_last' (x : M) (X Y Z W : Fields I M) :
    curvatureForm cov x X Y Z W = -curvatureForm cov x X Y W Z := by
  let : Nontrivial (TangentSpace I x) := inferInstanceAs (Nontrivial E)
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
  obtain ⟨U, hU, hUx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq v
  exact curvatureForm_last cov htor hmet ⟨U, hU⟩ x (by simpa [hUx] using hv) X Y Z W

lemma curvatureForm_pair (x : M) (X Y Z W : Fields I M) :
    curvatureForm cov x X Y Z W = curvatureForm cov x Z W X Y :=
  pair_exchange _ (curvatureForm_first cov x) (curvatureForm_last' cov htor hmet x)
    (curvatureForm_cyclic cov htor x) X Y Z W

/-- Curvature on smooth fields depends only on their values at the base point. -/
lemma curvatureForm_congr (x : M) {X Y Z W X' Y' Z' W' : Fields I M}
    (hX : X x = X' x) (hY : Y x = Y' x) (hZ : Z x = Z' x) (hW : W x = W' x) :
    curvatureForm cov x X Y Z W = curvatureForm cov x X' Y' Z' W' := by
  have last (A B C D D' : Fields I M) (hD : D x = D' x) :
      curvatureForm cov x A B C D = curvatureForm cov x A B C D' := by
    simp only [curvatureForm_apply, hD]
  have third (A B C C' D : Fields I M) (hC : C x = C' x) :
      curvatureForm cov x A B C D = curvatureForm cov x A B C' D := by
    rw [curvatureForm_last' cov htor hmet x A B C D,
      curvatureForm_last' cov htor hmet x A B C' D, last A B D C C' hC]
  calc
    _ = curvatureForm cov x Z W X Y := curvatureForm_pair cov htor hmet x ..
    _ = curvatureForm cov x Z W X' Y' := (third Z W X X' Y hX).trans (last Z W X' Y Y' hY)
    _ = curvatureForm cov x X' Y' Z W := curvatureForm_pair cov htor hmet x ..
    _ = _ := (third X' Y' Z Z' W hZ).trans (last X' Y' Z' W W' hW)

variable {ι : Type*} [Fintype ι]

noncomputable def frameTensor (X : ι → Fields I M) (x : M) : ι → ι → ι → ι → ℝ :=
  fun i j k l ↦ curvatureForm cov x (X i) (X j) (X l) (X k)

lemma frameTensor_congr {X Y : ι → Fields I M} {x : M} (h : ∀ i, X i x = Y i x) :
    frameTensor cov X x = frameTensor cov Y x := by
  funext i j k l
  exact curvatureForm_congr cov htor hmet x (h i) (h j) (h l) (h k)

lemma frameTensor_algebraic (X : ι → Fields I M) (x : M) :
    (∀ i j k l, frameTensor cov X x i j k l = -frameTensor cov X x j i k l) ∧
    (∀ i j k l, frameTensor cov X x i j k l = frameTensor cov X x k l i j) ∧
    ∀ i j k l, frameTensor cov X x i j k l + frameTensor cov X x j k i l +
      frameTensor cov X x k i j l = 0 := by
  refine ⟨fun i j k l ↦ curvatureForm_first cov x .., ?_, ?_⟩
  · intro i j k l
    change curvatureForm cov x (X i) (X j) (X l) (X k) =
      curvatureForm cov x (X k) (X l) (X j) (X i)
    rw [curvatureForm_pair cov htor hmet x, curvatureForm_first cov x (X l) (X k),
      curvatureForm_last' cov htor hmet x (X k) (X l), neg_neg]
  · intro i j k l
    have h := curvatureForm_cyclic cov htor x (X i) (X j) (X k) (X l)
    simp only [frameTensor]
    rw [curvatureForm_last' cov htor hmet x (X i) (X j),
      curvatureForm_last' cov htor hmet x (X j) (X k),
      curvatureForm_last' cov htor hmet x (X k) (X i)]
    linarith

end Submission.Obl.SphereFlow__PIC2__curvature_compact
