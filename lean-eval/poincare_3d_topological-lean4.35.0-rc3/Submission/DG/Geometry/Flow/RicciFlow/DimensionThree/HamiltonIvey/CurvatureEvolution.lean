-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Convex/Componentwise.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorHeatReaction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/CurvatureEvolution.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.Convex.Semilinear
import Submission.DG.Geometry.Operator.LaplacianLinearity
import Submission.DG.Analysis.InnerProductSpace.MatrixEuclidean
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureOperator.LeastEigenvalue
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.Frame
import Submission.DG.Geometry.Curvature.DimensionThree.HamiltonIvey.Reaction
import Submission.DG.Geometry.Curvature.DimensionThree.Algebra.UhlenbeckReaction
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Curvature.NormHeatEquation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Convex/Componentwise.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators

universe u uE uH uι

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]
variable {ι : Type uι} [Fintype ι]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [Fintype ι] in
private lemma contMDiff_finsetSum_real
    {n : WithTop ℕ∞} {s : Finset ι} {f : ι → M → ℝ}
    (hs : ∀ i ∈ s, ContMDiff I 𝓘(Real, Real) n (f i)) :
    ContMDiff I 𝓘(Real, Real) n (fun x : M => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simpa using (contMDiff_const : ContMDiff I 𝓘(Real, Real) n (fun _ : M => (0 : ℝ)))
  | insert i s hi ih =>
      have hsum : ContMDiff I 𝓘(Real, Real) n (fun x : M => ∑ j ∈ s, f j x) :=
        ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
      have hi' : ContMDiff I 𝓘(Real, Real) n (f i) := hs i (Finset.mem_insert_self i s)
      have hadd := hi'.add hsum
      change ContMDiff I 𝓘(Real, Real) n (fun x : M => f i x + ∑ j ∈ s, f j x) at hadd
      simpa only [Finset.sum_insert hi] using hadd

omit [CompleteSpace E] [Fintype ι] in
private lemma laplacianAt_finset_sum_real
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {t : Real} {s : Finset ι} {f : ι → M → ℝ}
    (hsmooth : ∀ i ∈ s, ContMDiff I 𝓘(Real, Real) ∞ (f i)) :
    laplacianAt (I := I) G t (fun x : M => ∑ i ∈ s, f i x) =
      fun x : M => ∑ i ∈ s, laplacianAt (I := I) G t (f i) x := by
  funext x
  exact laplacian_finset_sum_at (G.connection t) (G.metric t) s
    (fun i hi => Filter.Eventually.of_forall fun y =>
      (hsmooth i hi).contMDiffAt.mdifferentiableAt (by simp))
    (fun i hi => gradientFun_mdiffAt (G.metric t) (hsmooth i hi) x)

omit [CompleteSpace E] in
theorem innerProductHeatReactionOn_of_componentwise
    (D : RealTimeInterval)
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (u : Real → M → EuclideanSpace ℝ ι)
    (reaction : Real → M → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hjoint : ContinuousOn (fun q : Real × M => u q.1 q.2)
      (D.carrier ×ˢ (Set.univ : Set M)))
    (hsmooth : ∀ i : ι, ∀ t : Real, t ∈ D.carrier →
      ContMDiff I 𝓘(Real, Real) ∞ (fun x : M => u t x i))
    (heq : ∀ i : ι, ∀ t : Real, t ∈ D.regular → ∀ x : M,
      HasDerivAt (fun s : Real => u s x i)
        (laplacianAt (I := I) G t (fun y : M => u t y i) x + reaction t x (u t x) i) t) :
    IsInnerProductHeatReactionOn (D := D) (G := G)
      (F := EuclideanSpace ℝ ι) reaction u := by
  refine ⟨hjoint, ?_, ?_⟩
  · intro y t ht
    have hsum : (fun x : M => inner ℝ (u t x) y) =
        fun x : M => ∑ i : ι, y i * u t x i := by
      funext x
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl ?_
      intro i hi
      change y i * u t x i = y i * u t x i
      rfl
    change ContMDiff I 𝓘(Real, Real) ∞ (fun x : M => inner ℝ (u t x) y)
    rw [hsum]
    apply contMDiff_finsetSum_real
    intro i hi
    exact (contMDiff_const.mul (hsmooth i t ht))
  · intro y t ht x
    have hsum_fun : (fun s : Real => inner ℝ (u s x) y) =
        fun s : Real => ∑ i : ι, y i * u s x i := by
      funext s
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl ?_
      intro i hi
      change y i * u s x i = y i * u s x i
      rfl
    change HasDerivAt (fun s : Real => inner ℝ (u s x) y)
      (laplacianAt (I := I) G t (fun x : M => inner ℝ (u t x) y) x +
        inner ℝ (reaction t x (u t x)) y) t
    rw [hsum_fun]
    have hderivs : ∀ i : ι, i ∈ Finset.univ → HasDerivAt (fun s : Real => y i * u s x i)
        (y i * (laplacianAt (I := I) G t (fun y : M => u t y i) x + reaction t x (u t x) i)) t := by
      intro i hi
      exact (heq i t ht x).const_mul (y i)
    have hsum_deriv := HasDerivAt.fun_sum (u := Finset.univ) hderivs
    have htarget :
        (∑ i : ι, y i * (laplacianAt (I := I) G t (fun y : M => u t y i) x + reaction t x (u t x) i)) =
          laplacianAt (I := I) G t (fun x : M => inner ℝ (u t x) y) x +
            inner ℝ (reaction t x (u t x)) y := by
      have hlap_sum : laplacianAt (I := I) G t (fun x : M => ∑ i : ι, y i * u t x i) x =
          ∑ i : ι, y i * laplacianAt (I := I) G t (fun y : M => u t y i) x := by
        have hsum_smooth : ∀ i : ι, i ∈ Finset.univ →
            ContMDiff I 𝓘(Real, Real) ∞ (fun x : M => y i * u t x i) := by
          intro i hi
          exact (contMDiff_const.mul (hsmooth i t (D.regular_subset ht)))
        have hlap := congrFun (laplacianAt_finset_sum_real (t := t) G (s := Finset.univ)
          (f := fun (i : ι) (x : M) => y i * u t x i) hsum_smooth) x
        have hsmul : ∀ i : ι, laplacianAt (I := I) G t (fun x : M => y i * u t x i) x =
            y i * laplacianAt (I := I) G t (fun y : M => u t y i) x := by
          intro i
          have hmdiff : ∀ z : M, MDifferentiableAt I 𝓘(Real, Real) (fun x : M => u t x i) z :=
            (hsmooth i t (D.regular_subset ht)).mdifferentiable (by simp)
          have hgrad : MDiffAt (T% fun y : M =>
              gradientFun (I := I) (G.metric t) (fun x : M => u t x i) y) x :=
            gradientFun_mdiffAt (I := I) (G.metric t) (hsmooth i t (D.regular_subset ht)) x
          have hsmul := laplacianAt_smul (I := I) G (t := t) (a := y i)
            (f := fun x : M => u t x i) (x := x) hmdiff hgrad
          have hfun : (y i) • (fun x : M => u t x i) =
              (fun x : M => y i * u t x i) := by
            funext z
            exact smul_eq_mul (y i) (u t z i)
          rw [hfun] at hsmul
          exact hsmul
        calc
          laplacianAt (I := I) G t (fun x : M => ∑ i : ι, y i * u t x i) x
              = ∑ i : ι, laplacianAt (I := I) G t (fun x : M => y i * u t x i) x := hlap
          _ = ∑ i : ι, y i * laplacianAt (I := I) G t (fun y : M => u t y i) x := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hsmul i
      have hsum_eq : (fun x : M => ∑ i : ι, y i * u t x i) =
          fun x : M => inner ℝ (u t x) y := by
        funext z
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl ?_
        intro i hi
        change y i * u t z i = y i * u t z i
        rfl
      rw [← hsum_eq]
      rw [hlap_sum]
      have hinner : inner ℝ (reaction t x (u t x)) y = ∑ i : ι, y i * reaction t x (u t x) i := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl ?_
        intro i hi
        change y i * reaction t x (u t x) i = y i * reaction t x (u t x) i
        rfl
      rw [hinner]
      simp [Finset.sum_add_distrib, mul_add]
    rw [htarget] at hsum_deriv
    exact hsum_deriv

end DifferentialGeometry.Analysis.Parabolic

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Convex/Componentwise.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorHeatReaction.lean ======
section



set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.InnerProductSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

noncomputable def uhlenbeckCurvatureOperatorMatrix
    (pulledRm : FourComp M (Fin 3)) : Real → M → EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  fun t x => WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
    pulledRm t x (bivectorIndex3 ij.1).1 (bivectorIndex3 ij.1).2
      (bivectorIndex3 ij.2).2 (bivectorIndex3 ij.2).1)

noncomputable def uhlenbeckCurvatureOperatorMatrixAsMatrix
    (pulledRm : FourComp M (Fin 3)) : Real → M → Matrix (Fin 3) (Fin 3) Real :=
  fun t x i j => uhlenbeckCurvatureOperatorMatrix pulledRm t x (i, j)

omit [TopologicalSpace M] in
@[simp] theorem uhlenbeckCurvatureOperatorMatrixAsMatrix_apply
    (pulledRm : FourComp M (Fin 3)) (t : Real) (x : M)
    (i j : Fin 3) :
    uhlenbeckCurvatureOperatorMatrixAsMatrix pulledRm t x i j =
      uhlenbeckCurvatureOperatorMatrix pulledRm t x (i, j) := by
  rfl


omit [FiniteDimensional Real E] [CompleteSpace E] in
theorem uhlenbeckCurvatureOperatorMatrixAsMatrix_eq_curvatureOperatorMatrixAt
    {x : M} {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    {A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x}
    {pulledRm : FourComp M (Fin 3)} {t : Real}
    (hpull : ∀ a b c d : Fin 3,
      pulledRm t x a b c d =
        tensor04StandardAt (I := I) (M := M) (A : Tensor04At (I := I) (M := M) x)
          (basis a) (basis b) (basis c) (basis d)) :
    uhlenbeckCurvatureOperatorMatrixAsMatrix pulledRm t x =
      curvatureOperatorMatrixAt (I := I) x basis A := by
  ext i j
  unfold uhlenbeckCurvatureOperatorMatrixAsMatrix uhlenbeckCurvatureOperatorMatrix
    curvatureOperatorMatrixAt
  simp [hpull]


omit [FiniteDimensional Real E] [CompleteSpace E] in
theorem uhlenbeckCurvatureOperatorMatrixAsMatrix_isHermitian
    {x : M} {basis : Module.Basis (Fin 3) Real (TangentSpace I x)}
    {A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x}
    {pulledRm : FourComp M (Fin 3)} {t : Real}
    (hpull : ∀ a b c d : Fin 3,
      pulledRm t x a b c d =
        tensor04StandardAt (I := I) (M := M) (A : Tensor04At (I := I) (M := M) x)
          (basis a) (basis b) (basis c) (basis d)) :
    (uhlenbeckCurvatureOperatorMatrixAsMatrix pulledRm t x).IsHermitian := by
  rw [uhlenbeckCurvatureOperatorMatrixAsMatrix_eq_curvatureOperatorMatrixAt
    (I := I) (M := M) (x := x) (basis := basis) (A := A) (pulledRm := pulledRm) (t := t) hpull]
  exact curvatureOperatorMatrixAt_isHermitian (I := I) x basis A


noncomputable def uhlenbeckCurvatureOperatorReaction
    (B : FourComp M (Fin 3)) :
    Real → M → EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  fun t x => WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
    let a := (bivectorIndex3 ij.1).1;
    let b := (bivectorIndex3 ij.1).2;
    let c := (bivectorIndex3 ij.2).2;
    let d := (bivectorIndex3 ij.2).1;
    -2 * (B t x a b c d - B t x a b d c + B t x a c b d - B t x a d b c))

omit [CompleteSpace E] [TopologicalSpace M] in
theorem uhlenbeckCurvatureOperatorReaction_lipschitz
    (B : FourComp M (Fin 3)) (t : Real) (x : M) :
    LipschitzWith 0 (fun _ : EuclideanSpace ℝ (Fin 3 × Fin 3) =>
      uhlenbeckCurvatureOperatorReaction B t x) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro a b
  simp [uhlenbeckCurvatureOperatorReaction, dist_eq_norm]


omit [CompleteSpace E] in
theorem innerProductHeatReactionOn_of_uhlenbeckCurvatureOperator
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (pulledRm roughLapD B : FourComp M (Fin 3))
    (hU : UhlenbeckCurvatureEvolutionInFrameOn (D := D) pulledRm roughLapD B)
    (hlap : ∀ t : Real, t ∈ D.carrier → ∀ x : M, ∀ ij : Fin 3 × Fin 3,
      roughLapD t x (bivectorIndex3 ij.1).1 (bivectorIndex3 ij.1).2
          (bivectorIndex3 ij.2).2 (bivectorIndex3 ij.2).1 =
        laplacianAt (I := I) G t
          (fun y : M => uhlenbeckCurvatureOperatorMatrix pulledRm t y ij) x)
    (hjoint : ContinuousOn (fun q : Real × M => uhlenbeckCurvatureOperatorMatrix pulledRm q.1 q.2)
      (D.carrier ×ˢ (Set.univ : Set M)))
    (hsmooth : ∀ ij : Fin 3 × Fin 3, ∀ t : Real, t ∈ D.carrier →
      ContMDiff I 𝓘(Real, Real) ∞
        (fun x : M => uhlenbeckCurvatureOperatorMatrix pulledRm t x ij)) :
    IsInnerProductHeatReactionOn (D := D) (G := G)
      (F := EuclideanSpace ℝ (Fin 3 × Fin 3))
      (fun t x _ => uhlenbeckCurvatureOperatorReaction B t x)
      (uhlenbeckCurvatureOperatorMatrix pulledRm) := by
  refine innerProductHeatReactionOn_of_componentwise (D := D) (G := G)
    (u := uhlenbeckCurvatureOperatorMatrix pulledRm)
    (reaction := fun t x _ => uhlenbeckCurvatureOperatorReaction B t x) hjoint hsmooth ?_
  intro ij t ht x
  let a := (bivectorIndex3 ij.1).1
  let b := (bivectorIndex3 ij.1).2
  let c := (bivectorIndex3 ij.2).2
  let d := (bivectorIndex3 ij.2).1
  have hU' := hU ⟨t, ht⟩ x a b c d
  have hderivAt : HasDerivAt (fun s : Real => pulledRm s x a b c d)
      (uhlenbeckCurvatureEvolutionRHSInFrame roughLapD B (t : Real) x a b c d) (t : Real) :=
    hU'.hasDerivAt (D.regular_mem_nhds ht)
  have hrhs : uhlenbeckCurvatureEvolutionRHSInFrame roughLapD B (t : Real) x a b c d =
      laplacianAt (I := I) G (t : Real)
          (fun y : M => uhlenbeckCurvatureOperatorMatrix pulledRm (t : Real) y ij) x +
        uhlenbeckCurvatureOperatorReaction B (t : Real) x ij := by
    unfold uhlenbeckCurvatureEvolutionRHSInFrame uhlenbeckCurvatureOperatorReaction
    rw [hlap (t : Real) (D.regular_subset ht) x ij]
    ring
  have hmain := hderivAt.congr_deriv hrhs
  simpa [uhlenbeckCurvatureOperatorMatrix, a, b, c, d] using hmain

omit [CompleteSpace E] in
omit [TopologicalSpace M] in
theorem uhlenbeckCurvatureOperatorMatrix_eq_matrixToEuclidean
    (pulledRm : FourComp M (Fin 3)) (t : Real) (x : M) :
    uhlenbeckCurvatureOperatorMatrix pulledRm t x =
      matrixToEuclidean (uhlenbeckCurvatureOperatorMatrixAsMatrix pulledRm t x) := by
  simp [uhlenbeckCurvatureOperatorMatrix, uhlenbeckCurvatureOperatorMatrixAsMatrix,
    matrixToEuclidean]

omit [TopologicalSpace M] in
theorem inner_uhlenbeckCurvatureOperatorMatrix_eq_matrix
    (ν : EuclideanSpace ℝ (Fin 3 × Fin 3))
    (pulledRm : FourComp M (Fin 3)) (t : Real) (x : M) :
    inner ℝ ν (uhlenbeckCurvatureOperatorMatrix pulledRm t x) =
      ∑ ij : Fin 3 × Fin 3,
        ν ij * uhlenbeckCurvatureOperatorMatrixAsMatrix pulledRm t x ij.1 ij.2 := by
  have hmatrix : uhlenbeckCurvatureOperatorMatrix pulledRm t x =
      matrixToEuclidean (uhlenbeckCurvatureOperatorMatrixAsMatrix pulledRm t x) := by
    ext ij
    rfl
  rw [hmatrix, inner_matrixToEuclidean]

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorHeatReaction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/CurvatureEvolution.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Set
open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Analysis.InnerProductSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Dim3Reaction
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators Matrix NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

private lemma bTensorDown_eq_Bt (R : Fin 3 → Fin 3 → ℝ) (a b c d : Fin 3) :
    bTensorDown (fun a' b' c' d' => rm R a' b' c' d') a b c d = Bt R a b c d := by
  unfold bTensorDown Bt
  rfl

omit [TopologicalSpace M] in
private lemma uhlenbeckCurvatureOperatorReaction_eq_reactionState
    (pulledRm : FourComp M (Fin 3)) (t : Real) (x : M)
    (R : Fin 3 → Fin 3 → ℝ) (hR : ∀ i j, R i j = R j i)
    (hrm : ∀ a b c d, pulledRm t x a b c d = rm R a b c d) :
    uhlenbeckCurvatureOperatorReaction
        (fun _ _ a b c d => bTensorDown (fun a' b' c' d' => pulledRm t x a' b' c' d') a b c d)
        t x =
      hamiltonIveyMatrixReactionEuclidean (uhlenbeckCurvatureOperatorMatrix pulledRm t x) := by
  unfold uhlenbeckCurvatureOperatorReaction hamiltonIveyMatrixReactionEuclidean
    uhlenbeckCurvatureOperatorMatrix
  apply congrArg (WithLp.toLp 2)
  funext ij
  let i : Fin 3 := ij.1
  let j : Fin 3 := ij.2
  let a : Fin 3 := (bivectorIndex3 i).1
  let b : Fin 3 := (bivectorIndex3 i).2
  let c : Fin 3 := (bivectorIndex3 j).2
  let d : Fin 3 := (bivectorIndex3 j).1
  have hB : ∀ p q r s : Fin 3,
      bTensorDown (fun a' b' c' d' => pulledRm t x a' b' c' d') p q r s = Bt R p q r s := by
    intro p q r s
    have h := bTensorDown_eq_Bt R p q r s
    convert h using 1
    · congr 1
      funext a' b' c' d'
      exact hrm a' b' c' d'
  change -2 * (bTensorDown (fun a' b' c' d' => pulledRm t x a' b' c' d') a b c d -
        bTensorDown (fun a' b' c' d' => pulledRm t x a' b' c' d') a b d c +
        bTensorDown (fun a' b' c' d' => pulledRm t x a' b' c' d') a c b d -
        bTensorDown (fun a' b' c' d' => pulledRm t x a' b' c' d') a d b c) =
    (hamiltonIveyMatrixReaction (euclideanToMatrix (uhlenbeckCurvatureOperatorMatrix pulledRm t x))) i j
  rw [hB a b c d, hB a b d c, hB a c b d, hB a d b c]
  have hmain := curvatureOperatorReactionMatrix_eq_hamiltonIveyMatrixReaction R hR
  have hentry : -2 * Bsharp R a b c d =
      (hamiltonIveyMatrixReaction (curvatureOperatorMatrixOfRicci R)) i j := by
    have h := congrFun (congrFun hmain i) j
    simpa [a, b, c, d, bivectorIndex3] using h
  have hA : euclideanToMatrix (uhlenbeckCurvatureOperatorMatrix pulledRm t x) =
      curvatureOperatorMatrixOfRicci R := by
    ext p q
    dsimp [euclideanToMatrix, uhlenbeckCurvatureOperatorMatrix, curvatureOperatorMatrixOfRicci]
    rw [hrm (bivectorIndex3 p).1 (bivectorIndex3 p).2 (bivectorIndex3 q).2 (bivectorIndex3 q).1]
  have hrhs : (hamiltonIveyMatrixReaction
      (euclideanToMatrix (uhlenbeckCurvatureOperatorMatrix pulledRm t x))) i j =
      (hamiltonIveyMatrixReaction (curvatureOperatorMatrixOfRicci R)) i j := by
    rw [hA]
  have hlhs : -2 * (Bt R a b c d - Bt R a b d c + Bt R a c b d - Bt R a d b c) =
      -2 * Bsharp R a b c d := by
    unfold Bsharp
    ring
  rw [hlhs]
  calc
    -2 * Bsharp R a b c d =
      (hamiltonIveyMatrixReaction (curvatureOperatorMatrixOfRicci R)) i j := hentry
    _ = (hamiltonIveyMatrixReaction
        (euclideanToMatrix (uhlenbeckCurvatureOperatorMatrix pulledRm t x))) i j := hrhs.symm

omit [TopologicalSpace M] in
lemma uhlenbeckReaction_eq_reactionState_at
    {pulledRm B : FourComp M (Fin 3)} (t : Real) (x : M)
    (R : Fin 3 → Fin 3 → ℝ) (hR : ∀ i j, R i j = R j i)
    (hrm : ∀ a b c d, pulledRm t x a b c d = rm R a b c d)
    (hB : ∀ a b c d, B t x a b c d = bTensorDown (fun a' b' c' d' => pulledRm t x a' b' c' d') a b c d) :
    uhlenbeckCurvatureOperatorReaction B t x =
      hamiltonIveyMatrixReactionEuclidean (uhlenbeckCurvatureOperatorMatrix pulledRm t x) := by
  have h := uhlenbeckCurvatureOperatorReaction_eq_reactionState pulledRm t x R hR hrm
  have hB' : uhlenbeckCurvatureOperatorReaction B t x =
      uhlenbeckCurvatureOperatorReaction
        (fun _ _ a b c d => bTensorDown (fun a' b' c' d' => pulledRm t x a' b' c' d') a b c d)
        t x := by
    unfold uhlenbeckCurvatureOperatorReaction
    apply congrArg (WithLp.toLp 2)
    funext ij
    let a : Fin 3 := (bivectorIndex3 ij.1).1
    let b : Fin 3 := (bivectorIndex3 ij.1).2
    let c : Fin 3 := (bivectorIndex3 ij.2).2
    let d : Fin 3 := (bivectorIndex3 ij.2).1
    change -2 * (B t x a b c d - B t x a b d c + B t x a c b d - B t x a d b c) =
      -2 * (bTensorDown (fun a' b' c' d' => pulledRm t x a' b' c' d') a b c d -
            bTensorDown (fun a' b' c' d' => pulledRm t x a' b' c' d') a b d c +
            bTensorDown (fun a' b' c' d' => pulledRm t x a' b' c' d') a c b d -
            bTensorDown (fun a' b' c' d' => pulledRm t x a' b' c' d') a d b c)
    rw [hB a b c d, hB a b d c, hB a c b d, hB a d b c]
  exact hB'.trans h

omit [CompleteSpace E] in
theorem innerProductHeatReactionOn_of_uhlenbeckCurvatureOperator_quadratic
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (pulledRm roughLapD B : FourComp M (Fin 3))
    (hU : UhlenbeckCurvatureEvolutionInFrameOn (D := D) pulledRm roughLapD B)
    (hlap : ∀ t : Real, t ∈ D.carrier → ∀ x : M, ∀ ij : Fin 3 × Fin 3,
      roughLapD t x (bivectorIndex3 ij.1).1 (bivectorIndex3 ij.1).2
          (bivectorIndex3 ij.2).2 (bivectorIndex3 ij.2).1 =
        laplacianAt (I := I) G t
          (fun y : M => uhlenbeckCurvatureOperatorMatrix pulledRm t y ij) x)
    (hjoint : ContinuousOn (fun q : Real × M => uhlenbeckCurvatureOperatorMatrix pulledRm q.1 q.2)
      (D.carrier ×ˢ (Set.univ : Set M)))
    (hsmooth : ∀ ij : Fin 3 × Fin 3, ∀ t : Real, t ∈ D.carrier →
      ContMDiff I 𝓘(Real, Real) ∞
        (fun x : M => uhlenbeckCurvatureOperatorMatrix pulledRm t x ij))
    (R : Real → M → Fin 3 → Fin 3 → ℝ)
    (hR : ∀ t x i j, R t x i j = R t x j i)
    (hrm : ∀ t x a b c d, pulledRm t x a b c d = rm (R t x) a b c d)
    (hB : ∀ t x a b c d, B t x a b c d = bTensorDown (fun a' b' c' d' => pulledRm t x a' b' c' d') a b c d) :
    IsInnerProductHeatReactionOn (D := D) (G := G)
      (F := EuclideanSpace ℝ (Fin 3 × Fin 3))
      (fun _t _x A => hamiltonIveyMatrixReactionEuclidean A)
      (uhlenbeckCurvatureOperatorMatrix pulledRm) := by
  have hsolB : IsInnerProductHeatReactionOn (D := D) (G := G)
      (F := EuclideanSpace ℝ (Fin 3 × Fin 3))
      (fun t x _ => uhlenbeckCurvatureOperatorReaction B t x)
      (uhlenbeckCurvatureOperatorMatrix pulledRm) :=
    innerProductHeatReactionOn_of_uhlenbeckCurvatureOperator (I := I) (M := M)
      G pulledRm roughLapD B hU hlap hjoint hsmooth
  refine ⟨hsolB.jointCont, ?_, ?_⟩
  · intro y t ht
    exact hsolB.scalarSliceSmooth y t ht
  · intro y t ht x
    have hderiv := hsolB.equation y t ht x
    have hre := uhlenbeckReaction_eq_reactionState_at (pulledRm := pulledRm) (B := B)
      t x (R t x) (hR t x) (hrm t x) (hB t x)
    have hinner : inner ℝ (uhlenbeckCurvatureOperatorReaction B t x) y =
        inner ℝ (hamiltonIveyMatrixReactionEuclidean
          (uhlenbeckCurvatureOperatorMatrix pulledRm t x)) y := by
      rw [hre]
    have hderiv' : HasDerivAt (fun s : Real => innerScalarization
        (uhlenbeckCurvatureOperatorMatrix pulledRm) y s x)
        (laplacianAt (I := I) G t (innerScalarization
          (uhlenbeckCurvatureOperatorMatrix pulledRm) y t) x +
          inner ℝ (hamiltonIveyMatrixReactionEuclidean
            (uhlenbeckCurvatureOperatorMatrix pulledRm t x)) y) t := by
      exact hderiv.congr_deriv (by rw [hinner])
    simpa using hderiv'

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/HamiltonIvey/CurvatureEvolution.lean ======
