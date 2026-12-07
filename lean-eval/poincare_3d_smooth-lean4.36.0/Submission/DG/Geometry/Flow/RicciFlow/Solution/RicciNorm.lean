-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/Components.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/RicciNorm.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/Components.lean ======
section



open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section Components

variable {Idx : Type*} [Fintype Idx]

private def raise2By
    (G A : Idx -> Idx -> Real) (i j : Idx) : Real :=
  ∑ a : Idx, ∑ b : Idx, G i a * G j b * A a b

private def oneUpBy
    (G A : Idx -> Idx -> Real) (i k : Idx) : Real :=
  ∑ a : Idx, G k a * A i a

private def quadraticBy
    (G A : Idx -> Idx -> Real) (i j : Idx) : Real :=
  ∑ k : Idx, oneUpBy G A i k * A k j

private theorem split_raise2By_tail
    (G B : Idx -> Idx -> Real) (c : Real) (i j : Idx)
    (P Q : Idx -> Idx -> Real) :
    c * (∑ a : Idx, ∑ b : Idx,
        (P a b + Q a b + G i a * G j b * B a b)) =
      c * (∑ a : Idx, ∑ b : Idx, (P a b + Q a b)) +
        c * raise2By G B i j := by
  classical
  unfold raise2By
  simp [Finset.sum_add_distrib, Finset.mul_sum, mul_add,
    add_assoc, mul_left_comm, mul_comm]

private theorem sum_two_sub_cancel_scaled
    (L C Q R : Idx -> Idx -> Real) :
    (∑ i : Idx, ∑ j : Idx, (L i j - 2 * C i j - 2 * Q i j) * R i j) +
        4 * (∑ i : Idx, ∑ j : Idx, Q i j * R i j) +
        (∑ i : Idx, ∑ j : Idx, (L i j - 2 * C i j - 2 * Q i j) * R i j) =
      2 * (∑ i : Idx, ∑ j : Idx, L i j * R i j) +
        4 * (-(∑ i : Idx, ∑ j : Idx, C i j * R i j)) := by
  classical
  let LS : Real := ∑ i : Idx, ∑ j : Idx, L i j * R i j
  let CS : Real := ∑ i : Idx, ∑ j : Idx, C i j * R i j
  let QS : Real := ∑ i : Idx, ∑ j : Idx, Q i j * R i j
  have hpoint (i j : Idx) :
      (L i j - 2 * C i j - 2 * Q i j) * R i j =
        L i j * R i j - (C i j * R i j) * 2 - (Q i j * R i j) * 2 := by
    ring
  have hsum :
      (∑ i : Idx, ∑ j : Idx, (L i j - 2 * C i j - 2 * Q i j) * R i j) =
        LS - 2 * CS - 2 * QS := by
    calc
      (∑ i : Idx, ∑ j : Idx, (L i j - 2 * C i j - 2 * Q i j) * R i j)
          =
        ∑ i : Idx, ∑ j : Idx,
          (L i j * R i j - (C i j * R i j) * 2 - (Q i j * R i j) * 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          exact hpoint i j
      _ =
        (∑ i : Idx, ∑ j : Idx, L i j * R i j) -
          (∑ i : Idx, ∑ j : Idx, (C i j * R i j) * 2) -
            (∑ i : Idx, ∑ j : Idx, (Q i j * R i j) * 2) := by
          simp only [Finset.sum_sub_distrib]
      _ =
        LS - CS * 2 - QS * 2 := by
          simp only [LS, CS, QS, Finset.sum_mul]
      _ =
        LS - 2 * CS - 2 * QS := by
          ring
  rw [hsum]
  change (LS - 2 * CS - 2 * QS) + 4 * QS + (LS - 2 * CS - 2 * QS) =
    2 * LS + 4 * (-CS)
  ring

private theorem sum_mul_raise2By_comm
    (G A B : Idx -> Idx -> Real)
    (hG : forall i j, G i j = G j i) :
    (∑ i : Idx, ∑ j : Idx, A i j * raise2By G B i j) =
      ∑ i : Idx, ∑ j : Idx, B i j * raise2By G A i j := by
  classical
  unfold raise2By
  calc
    (∑ i : Idx, ∑ j : Idx,
        A i j * (∑ a : Idx, ∑ b : Idx, G i a * G j b * B a b))
        =
      ∑ i : Idx, ∑ j : Idx, ∑ a : Idx, ∑ b : Idx,
        A i j * (G i a * G j b * B a b) := by
          simp [Finset.mul_sum]
    _ =
      ∑ a : Idx, ∑ b : Idx, ∑ i : Idx, ∑ j : Idx,
        A i j * (G i a * G j b * B a b) := by
          calc
            (∑ i : Idx, ∑ j : Idx, ∑ a : Idx, ∑ b : Idx,
              A i j * (G i a * G j b * B a b))
                =
              ∑ i : Idx, ∑ a : Idx, ∑ j : Idx, ∑ b : Idx,
                A i j * (G i a * G j b * B a b) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_comm]
            _ =
              ∑ a : Idx, ∑ i : Idx, ∑ j : Idx, ∑ b : Idx,
                A i j * (G i a * G j b * B a b) := by
                  rw [Finset.sum_comm]
            _ =
              ∑ a : Idx, ∑ b : Idx, ∑ i : Idx, ∑ j : Idx,
                A i j * (G i a * G j b * B a b) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  calc
                    (∑ i : Idx, ∑ j : Idx, ∑ b : Idx,
                      A i j * (G i a * G j b * B a b))
                        =
                      ∑ i : Idx, ∑ b : Idx, ∑ j : Idx,
                        A i j * (G i a * G j b * B a b) := by
                          refine Finset.sum_congr rfl fun i _ => ?_
                          rw [Finset.sum_comm]
                    _ =
                      ∑ b : Idx, ∑ i : Idx, ∑ j : Idx,
                        A i j * (G i a * G j b * B a b) := by
                          rw [Finset.sum_comm]
    _ =
      ∑ a : Idx, ∑ b : Idx, ∑ i : Idx, ∑ j : Idx,
        B a b * (G a i * G b j * A i j) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hG i a, hG j b]
          ring
    _ =
      ∑ a : Idx, ∑ b : Idx,
        B a b * (∑ i : Idx, ∑ j : Idx, G a i * G b j * A i j) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [Finset.mul_sum, mul_left_comm, mul_comm]

private theorem sum_contraction_mul_eq_four_sum
    (R4 : Idx -> Idx -> Idx -> Idx -> Real)
    (A : Idx -> Idx -> Real) :
    (∑ i : Idx, ∑ j : Idx,
      (∑ k : Idx, ∑ l : Idx, R4 i k j l * A k l) * A i j) =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        R4 i k j l * A i j * A k l := by
  classical
  calc
    (∑ i : Idx, ∑ j : Idx,
      (∑ k : Idx, ∑ l : Idx, R4 i k j l * A k l) * A i j)
        =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        (R4 i k j l * A k l) * A i j := by
        simp [Finset.sum_mul]
    _ =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        R4 i k j l * A i j * A k l := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun l _ => ?_
        ring

private theorem quadraticBy_eq_sum_right
    (G A : Idx -> Idx -> Real)
    (hG : forall i j, G i j = G j i)
    (hA : forall i j, A i j = A j i)
    (i j : Idx) :
    quadraticBy G A i j =
      ∑ a : Idx, ∑ b : Idx, G a b * A i a * A j b := by
  classical
  unfold quadraticBy oneUpBy
  calc
    (∑ k : Idx, (∑ a : Idx, G k a * A i a) * A k j)
        =
      ∑ k : Idx, ∑ a : Idx, G k a * A i a * A k j := by
        simp [Finset.sum_mul, mul_assoc]
    _ =
      ∑ k : Idx, ∑ a : Idx, G k a * A i a * A j k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hA k j]
    _ =
      ∑ a : Idx, ∑ k : Idx, G k a * A i a * A j k := by
        rw [Finset.sum_comm]
    _ =
      ∑ a : Idx, ∑ b : Idx, G a b * A i a * A j b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hG b a]

private theorem quadraticBy_eq_sum_left
    (G A : Idx -> Idx -> Real)
    (hG : forall i j, G i j = G j i)
    (hA : forall i j, A i j = A j i)
    (i j : Idx) :
    quadraticBy G A i j =
      ∑ a : Idx, ∑ b : Idx, G a b * A a i * A b j := by
  classical
  calc
    quadraticBy G A i j =
      ∑ a : Idx, ∑ b : Idx, G a b * A i a * A j b := by
        exact quadraticBy_eq_sum_right G A hG hA i j
    _ =
      ∑ a : Idx, ∑ b : Idx, G a b * A a i * A b j := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hA i a, hA j b]

private theorem metricDerivativeQuadraticTerms_eq_four
    (G A : Idx -> Idx -> Real)
    (hG : forall i j, G i j = G j i)
    (hA : forall i j, A i j = A j i) :
    (∑ i : Idx, ∑ j : Idx,
      A i j *
        (∑ a : Idx, ∑ b : Idx,
          (2 * raise2By G A i a * G j b * A a b +
            G i a * (2 * raise2By G A j b) * A a b))) =
      4 * (∑ i : Idx, ∑ j : Idx,
        quadraticBy G A i j * raise2By G A i j) := by
  classical
  have hright :
      (∑ i : Idx, ∑ j : Idx,
        A i j * (∑ a : Idx, ∑ b : Idx,
          2 * raise2By G A i a * G j b * A a b)) =
        2 * (∑ i : Idx, ∑ a : Idx,
          quadraticBy G A i a * raise2By G A i a) := by
    calc
      (∑ i : Idx, ∑ j : Idx,
        A i j * (∑ a : Idx, ∑ b : Idx,
          2 * raise2By G A i a * G j b * A a b))
          =
        ∑ i : Idx, ∑ j : Idx, ∑ a : Idx, ∑ b : Idx,
          A i j * (2 * raise2By G A i a * G j b * A a b) := by
            simp [Finset.mul_sum]
      _ =
        ∑ i : Idx, ∑ a : Idx, ∑ j : Idx, ∑ b : Idx,
          A i j * (2 * raise2By G A i a * G j b * A a b) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
      _ =
        ∑ i : Idx, ∑ a : Idx,
          2 * raise2By G A i a *
            (∑ j : Idx, ∑ b : Idx, G j b * A i j * A a b) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      _ =
        ∑ i : Idx, ∑ a : Idx,
          2 * raise2By G A i a * quadraticBy G A i a := by
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← quadraticBy_eq_sum_right G A hG hA i a]
      _ =
        2 * (∑ i : Idx, ∑ a : Idx,
          quadraticBy G A i a * raise2By G A i a) := by
            simp [Finset.mul_sum, mul_left_comm, mul_comm]
  have hleft :
      (∑ i : Idx, ∑ j : Idx,
        A i j * (∑ a : Idx, ∑ b : Idx,
          G i a * (2 * raise2By G A j b) * A a b)) =
        2 * (∑ j : Idx, ∑ b : Idx,
          quadraticBy G A j b * raise2By G A j b) := by
    calc
      (∑ i : Idx, ∑ j : Idx,
        A i j * (∑ a : Idx, ∑ b : Idx,
          G i a * (2 * raise2By G A j b) * A a b))
          =
        ∑ i : Idx, ∑ j : Idx, ∑ a : Idx, ∑ b : Idx,
          A i j * (G i a * (2 * raise2By G A j b) * A a b) := by
            simp [Finset.mul_sum]
      _ =
        ∑ j : Idx, ∑ b : Idx, ∑ i : Idx, ∑ a : Idx,
          A i j * (G i a * (2 * raise2By G A j b) * A a b) := by
            calc
              (∑ i : Idx, ∑ j : Idx, ∑ a : Idx, ∑ b : Idx,
                A i j * (G i a * (2 * raise2By G A j b) * A a b))
                  =
                ∑ j : Idx, ∑ i : Idx, ∑ a : Idx, ∑ b : Idx,
                  A i j * (G i a * (2 * raise2By G A j b) * A a b) := by
                    rw [Finset.sum_comm]
              _ =
                ∑ j : Idx, ∑ i : Idx, ∑ b : Idx, ∑ a : Idx,
                  A i j * (G i a * (2 * raise2By G A j b) * A a b) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [Finset.sum_comm]
              _ =
                ∑ j : Idx, ∑ b : Idx, ∑ i : Idx, ∑ a : Idx,
                  A i j * (G i a * (2 * raise2By G A j b) * A a b) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.sum_comm]
      _ =
        ∑ j : Idx, ∑ b : Idx,
          2 * raise2By G A j b *
            (∑ i : Idx, ∑ a : Idx, G i a * A i j * A a b) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun b _ => ?_
            simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      _ =
        ∑ j : Idx, ∑ b : Idx,
          2 * raise2By G A j b * quadraticBy G A j b := by
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← quadraticBy_eq_sum_left G A hG hA j b]
      _ =
        2 * (∑ j : Idx, ∑ b : Idx,
          quadraticBy G A j b * raise2By G A j b) := by
            simp [Finset.mul_sum, mul_left_comm, mul_comm]
  calc
    (∑ i : Idx, ∑ j : Idx,
      A i j *
        (∑ a : Idx, ∑ b : Idx,
          (2 * raise2By G A i a * G j b * A a b +
            G i a * (2 * raise2By G A j b) * A a b)))
        =
      (∑ i : Idx, ∑ j : Idx,
        A i j * (∑ a : Idx, ∑ b : Idx,
          2 * raise2By G A i a * G j b * A a b)) +
      (∑ i : Idx, ∑ j : Idx,
        A i j * (∑ a : Idx, ∑ b : Idx,
          G i a * (2 * raise2By G A j b) * A a b)) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum, mul_add,
            mul_left_comm, mul_comm]
    _ =
      2 * (∑ i : Idx, ∑ j : Idx,
        quadraticBy G A i j * raise2By G A i j) +
      2 * (∑ i : Idx, ∑ j : Idx,
        quadraticBy G A i j * raise2By G A i j) := by
          rw [hright, hleft]
    _ =
      4 * (∑ i : Idx, ∑ j : Idx,
        quadraticBy G A i j * raise2By G A i j) := by
          ring

private theorem ricciNormDerivativeSimplifies_pure
    (G A L C : Idx -> Idx -> Real)
    (hG : forall i j, G i j = G j i)
    (hA : forall i j, A i j = A j i) :
    (∑ i : Idx, ∑ j : Idx,
      ((L i j - 2 * C i j - 2 * quadraticBy G A i j) *
          raise2By G A i j +
        A i j *
          (∑ a : Idx, ∑ b : Idx,
            (2 * raise2By G A i a * G j b * A a b +
              G i a * (2 * raise2By G A j b) * A a b +
                G i a * G j b *
                  (L a b - 2 * C a b - 2 * quadraticBy G A a b))))) =
      2 * (∑ i : Idx, ∑ j : Idx, L i j * raise2By G A i j) +
        4 * (-(∑ i : Idx, ∑ j : Idx, C i j * raise2By G A i j)) := by
  classical
  let B : Idx -> Idx -> Real :=
    fun i j => L i j - 2 * C i j - 2 * quadraticBy G A i j
  have hpair :
      (∑ i : Idx, ∑ j : Idx, A i j * raise2By G B i j) =
        ∑ i : Idx, ∑ j : Idx, B i j * raise2By G A i j :=
    sum_mul_raise2By_comm G A B hG
  have hmetric := metricDerivativeQuadraticTerms_eq_four G A hG hA
  calc
    (∑ i : Idx, ∑ j : Idx,
      ((L i j - 2 * C i j - 2 * quadraticBy G A i j) *
          raise2By G A i j +
        A i j *
          (∑ a : Idx, ∑ b : Idx,
            (2 * raise2By G A i a * G j b * A a b +
              G i a * (2 * raise2By G A j b) * A a b +
                G i a * G j b *
                  (L a b - 2 * C a b - 2 * quadraticBy G A a b)))))
        =
      ∑ i : Idx, ∑ j : Idx,
        (B i j * raise2By G A i j +
          A i j *
            (∑ a : Idx, ∑ b : Idx,
              (2 * raise2By G A i a * G j b * A a b +
                G i a * (2 * raise2By G A j b) * A a b)) +
          A i j * raise2By G B i j) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          let P : Idx -> Idx -> Real :=
            fun a b => 2 * raise2By G A i a * G j b * A a b
          let Q : Idx -> Idx -> Real :=
            fun a b => G i a * (2 * raise2By G A j b) * A a b
          change
            B i j * raise2By G A i j +
                A i j * (∑ a : Idx, ∑ b : Idx,
                  (P a b + Q a b + G i a * G j b * B a b)) =
              B i j * raise2By G A i j +
                A i j * (∑ a : Idx, ∑ b : Idx, (P a b + Q a b)) +
                  A i j * raise2By G B i j
          rw [split_raise2By_tail]
          ring
    _ =
      (∑ i : Idx, ∑ j : Idx,
        B i j * raise2By G A i j) +
      (∑ i : Idx, ∑ j : Idx,
        A i j *
          (∑ a : Idx, ∑ b : Idx,
            (2 * raise2By G A i a * G j b * A a b +
              G i a * (2 * raise2By G A j b) * A a b))) +
      (∑ i : Idx, ∑ j : Idx,
        A i j * raise2By G B i j) := by
          simp [Finset.sum_add_distrib, add_assoc]
    _ =
      (∑ i : Idx, ∑ j : Idx,
        B i j * raise2By G A i j) +
      4 * (∑ i : Idx, ∑ j : Idx,
        quadraticBy G A i j * raise2By G A i j) +
      (∑ i : Idx, ∑ j : Idx,
        B i j * raise2By G A i j) := by
          rw [hmetric, hpair]
    _ =
      2 * (∑ i : Idx, ∑ j : Idx, L i j * raise2By G A i j) +
        4 * (-(∑ i : Idx, ∑ j : Idx, C i j * raise2By G A i j)) := by
          simpa [B, sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm] using
            sum_two_sub_cancel_scaled
              (Idx := Idx)
              (L := L)
              (C := C)
              (Q := quadraticBy G A)
              (R := raise2By G A)

def ricciTwoTensorField
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    Real -> DifferentialGeometry.Geometry.Curvature.RawTwoTensorField (I := I) (M := M) :=
  fun t x X Y => S.ricciAt t x (DifferentialGeometry.Geometry.Curvature.vec2 X Y)

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem ricciTwoTensorField_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : Real) (x : M) (X Y : TangentSpace I x) :
    ricciTwoTensorField (I := I) S t x X Y =
      S.ricciAt t x (DifferentialGeometry.Geometry.Curvature.vec2 X Y) := by
  rfl

def ricciCompInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) (i j : Idx) : Real :=
  S.ricciAt t x (DifferentialGeometry.Geometry.Curvature.vec2 (frame i x) (frame j x))

omit [Fintype Idx] in
omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem ricciCompInFrame_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) (i j : Idx) :
    ricciCompInFrame (I := I) S frame t x i j =
      S.ricciAt t x (DifferentialGeometry.Geometry.Curvature.vec2 (frame i x) (frame j x)) := by
  rfl

abbrev raisedRicciCompInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) (i j : Idx) : Real :=
  DifferentialGeometry.Geometry.Curvature.raisedRicciComponentsInFrame (I := I) (M := M)
    (Time := Real)
    (ricciTwoTensorField (I := I) S) gInv frame t x i j

omit [SigmaCompactSpace M] [T2Space M] in
theorem raisedRicciCompInFrame_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) (i j : Idx) :
    raisedRicciCompInFrame (I := I) S gInv frame t x i j =
      ∑ a : Idx, ∑ b : Idx,
        gInv t x i a * gInv t x j b *
          ricciCompInFrame (I := I) S frame t x a b := by
  rfl

def ricciOneUpCompInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) (i k : Idx) : Real :=
  ∑ a : Idx, gInv t x k a * ricciCompInFrame (I := I) S frame t x i a

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem ricciOneUpCompInFrame_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) (i k : Idx) :
    ricciOneUpCompInFrame (I := I) S gInv frame t x i k =
      ∑ a : Idx, gInv t x k a * ricciCompInFrame (I := I) S frame t x i a := by
  rfl

def ricciQuadraticCompInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) (i j : Idx) : Real :=
  ∑ k : Idx,
    ricciOneUpCompInFrame (I := I) S gInv frame t x i k *
      ricciCompInFrame (I := I) S frame t x k j

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem ricciQuadraticCompInFrame_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) (i j : Idx) :
    ricciQuadraticCompInFrame (I := I) S gInv frame t x i j =
      ∑ k : Idx,
        ricciOneUpCompInFrame (I := I) S gInv frame t x i k *
          ricciCompInFrame (I := I) S frame t x k j := by
  rfl

def rmRicciContractionCompInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) (i j : Idx) : Real :=
  ∑ k : Idx, ∑ l : Idx,
    DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 t) frame x i k j l *
      raisedRicciCompInFrame (I := I) S gInv frame t x k l

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem rmRicciContractionCompInFrame_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) (i j : Idx) :
    rmRicciContractionCompInFrame (I := I) S Rm04 gInv frame t x i j =
      ∑ k : Idx, ∑ l : Idx,
        DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 t) frame x i k j l *
          raisedRicciCompInFrame (I := I) S gInv frame t x k l := by
  rfl

def ricciEvolutionRHSInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (t : Real) (x : M) (i j : Idx) : Real :=
  roughLapRic t x i j -
    2 * rmRicciContractionCompInFrame (I := I) S Rm04 gInv frame t x i j -
      2 * ricciQuadraticCompInFrame (I := I) S gInv frame t x i j

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem ricciEvolutionRHSInFrame_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (t : Real) (x : M) (i j : Idx) :
    ricciEvolutionRHSInFrame (I := I) S Rm04 gInv frame roughLapRic t x i j =
      roughLapRic t x i j -
        2 * rmRicciContractionCompInFrame (I := I) S Rm04 gInv frame t x i j -
          2 * ricciQuadraticCompInFrame (I := I) S gInv frame t x i j := by
  rfl

abbrev ricciNormSqInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) :
    Real -> M -> Real :=
  DifferentialGeometry.Geometry.Curvature.ricciNormSqInFrame (I := I) (M := M) (Time := Real)
    (ricciTwoTensorField (I := I) S) gInv frame

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormSqInFrame_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) :
    ricciNormSqInFrame (I := I) S gInv frame t x =
      ∑ i : Idx, ∑ j : Idx,
        ricciCompInFrame (I := I) S frame t x i j *
          raisedRicciCompInFrame (I := I) S gInv frame t x i j := by
  rfl

omit [SigmaCompactSpace M] in
theorem ricciNormSq_basis
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    {t : Real} {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : MetricInverseInBasis
      (I := I) (M := M) (S.family.metric t) x basis
      (fun i j : Idx => gInv t x i j))
    (hbasis : ∀ i : Idx, basis i = frame i x) :
    ricciNormSqInFrame (I := I) S gInv frame t x =
      normSq0S (I := I) (S.family.metric t) x 2 (S.ricci t x) := by
  classical
  rw [normSq0S_eq_inner]
  rw [inner0S_two_eq_coord
    (I := I) (S.family.metric t) x basis
    (fun i j : Idx => gInv t x i j) hinv (S.ricci t x) (S.ricci t x)]
  simp only [ricciNormSqInFrame, DifferentialGeometry.Geometry.Curvature.ricciNormSqInFrame_apply,
    ricciTwoTensorField_apply, SolutionOn.ricciAt_eq,
    DifferentialGeometry.Geometry.Curvature.raisedRicciComponentsInFrame_apply,
      SolutionOn.ricci_eq,
    SolutionFamily.ricci_apply, hbasis, Fin.isValue,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  have hij :
      DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame i x) (frame j x) =
        (fun a : Fin 2 => if a = 0 then frame i x else frame j x) := by
    funext a
    fin_cases a <;> simp [DifferentialGeometry.Geometry.Curvature.vec2]
  have hkl :
      DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame k x) (frame l x) =
        (fun a : Fin 2 => if a = 0 then frame k x else frame l x) := by
    funext a
    fin_cases a <;> simp [DifferentialGeometry.Geometry.Curvature.vec2]
  rw [hij, hkl]

abbrev roughLapRicciInnerInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) :
    Real -> M -> Real :=
  DifferentialGeometry.Geometry.Curvature.roughLapRicciInnerInFrame (I := I) (M := M)
    (Time := Real)
    roughLapRic (ricciTwoTensorField (I := I) S) gInv frame

omit [SigmaCompactSpace M] [T2Space M] in
theorem roughLapRicciInnerInFrame_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) :
    roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame t x =
      ∑ i : Idx, ∑ j : Idx,
        roughLapRic t x i j *
          raisedRicciCompInFrame (I := I) S gInv frame t x i j := by
  rfl

def nablaRicComp
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x) :
    Real -> M -> Idx -> Idx -> Idx -> Real :=
  fun t x a i j =>
    totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 (S.family.connection t) (S.ricci t) x
        (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a x) (frame i x) (frame j x))

omit [Fintype Idx] in
omit [SigmaCompactSpace M] in
@[simp] theorem nablaRicComp_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) (a i j : Idx) :
    nablaRicComp (I := I) S frame t x a i j =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 (S.family.connection t) (S.ricci t) x
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a x) (frame i x)
            (frame j x)) := by
  rfl

abbrev nablaRicciNormSqInFrame
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx) :
    Real -> M -> Real :=
  DifferentialGeometry.Geometry.Curvature.nablaRicciNormSqInFrame (M := M) nablaRic gInv

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem nablaRicciNormSqInFrame_apply
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (t : Real) (x : M) :
    nablaRicciNormSqInFrame (M := M) nablaRic gInv t x =
      ∑ a : Idx, ∑ b : Idx, ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        gInv t x a b * gInv t x i k * gInv t x j l *
          nablaRic t x a i j * nablaRic t x b k l := by
  rfl

private def fin3Slots (a b c : Idx) : Fin 3 -> Idx :=
  fun q => if q = 0 then a else if q = 1 then b else c

omit [Fintype Idx] in
@[simp] private theorem fin3Slots_zero (a b c : Idx) :
    fin3Slots (Idx := Idx) a b c 0 = a := by
  simp [fin3Slots]

omit [Fintype Idx] in
@[simp] private theorem fin3Slots_one (a b c : Idx) :
    fin3Slots (Idx := Idx) a b c 1 = b := by
  simp [fin3Slots]

omit [Fintype Idx] in
@[simp] private theorem fin3Slots_two (a b c : Idx) :
    fin3Slots (Idx := Idx) a b c 2 = c := by
  simp [fin3Slots]

private def fin3PairEquiv :
    ((Fin 3 -> Idx) × (Fin 3 -> Idx)) ≃
      (((((Idx × Idx) × Idx) × Idx) × Idx) × Idx) where
  toFun p := (((((p.1 0, p.2 0), p.1 1), p.1 2), p.2 1), p.2 2)
  invFun p :=
    (fin3Slots (Idx := Idx) p.1.1.1.1.1 p.1.1.1.2 p.1.1.2,
      fin3Slots (Idx := Idx) p.1.1.1.1.2 p.1.2 p.2)
  left_inv p := by
    ext q <;> fin_cases q <;> simp
  right_inv p := by
    rcases p with ⟨⟨⟨⟨⟨a, b⟩, i⟩, j⟩, k⟩, l⟩
    simp

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem coordInner3_eq
    {x : M}
    (gInv : Idx -> Idx -> Real)
    (A B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (basis : Module.Basis Idx Real (TangentSpace I x)) :
    coordInner0S (I := I) (x := x) 3 gInv A B basis =
      ∑ a : Idx, ∑ b : Idx, ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        gInv a b * gInv i k * gInv j l *
          A (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (basis a) (basis i) (basis j)) *
            B (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (basis b) (basis k)
              (basis l)) := by
  classical
  unfold coordInner0S tensor0SComponent
  rw [← Fintype.sum_prod_type']
  rw [Fintype.sum_equiv (fin3PairEquiv (Idx := Idx))
    (fun p : (Fin 3 -> Idx) × (Fin 3 -> Idx) =>
      ((∏ q : Fin 3, gInv (p.1 q) (p.2 q)) *
        A (fun q : Fin 3 => basis (p.1 q))) *
          B (fun q : Fin 3 => basis (p.2 q)))
    (fun p : (((((Idx × Idx) × Idx) × Idx) × Idx) × Idx) =>
      ((∏ q : Fin 3,
          gInv (((fin3PairEquiv (Idx := Idx)).symm p).1 q)
            (((fin3PairEquiv (Idx := Idx)).symm p).2 q)) *
        A (fun q : Fin 3 => basis (((fin3PairEquiv (Idx := Idx)).symm p).1 q))) *
          B (fun q : Fin 3 => basis (((fin3PairEquiv (Idx := Idx)).symm p).2 q)))]
  · repeat rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    change
      ((∏ q : Fin 3,
          gInv (fin3Slots (Idx := Idx) a i j q)
            (fin3Slots (Idx := Idx) b k l q)) *
        A (fun q : Fin 3 => basis (fin3Slots (Idx := Idx) a i j q))) *
          B (fun q : Fin 3 => basis (fin3Slots (Idx := Idx) b k l q)) =
        gInv a b * gInv i k * gInv j l *
          A (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (basis a) (basis i) (basis j)) *
            B (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (basis b) (basis k) (basis l))
    rw [Fin.prod_univ_three]
    have hA :
        (fun q : Fin 3 => basis (fin3Slots (Idx := Idx) a i j q)) =
          DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (basis a) (basis i) (basis j) := by
      funext q
      fin_cases q <;> simp [DifferentialGeometry.Geometry.Curvature.vec3,
        DifferentialGeometry.Geometry.Curvature.vec3]
    have hB :
        (fun q : Fin 3 => basis (fin3Slots (Idx := Idx) b k l q)) =
          DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (basis b) (basis k) (basis l) := by
      funext q
      fin_cases q <;> simp [DifferentialGeometry.Geometry.Curvature.vec3,
        DifferentialGeometry.Geometry.Curvature.vec3]
    rw [hA, hB]
    simp [fin3Slots]
  · intro p
    have h1 :
        fin3Slots (Idx := Idx) (p.1 0) (p.1 1) (p.1 2) = p.1 := by
      funext q
      fin_cases q <;> simp
    have h2 :
        fin3Slots (Idx := Idx) (p.2 0) (p.2 1) (p.2 2) = p.2 := by
      funext q
      fin_cases q <;> simp
    simp [fin3PairEquiv, h1, h2]

omit [SigmaCompactSpace M] in
private theorem nablaRicciNorm_basis
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    {t : Real} {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : MetricInverseInBasis
      (I := I) (M := M) (S.family.metric t) x basis
      (fun i j : Idx => gInv t x i j))
    (hbasis : ∀ i : Idx, basis i = frame i x)
    (hnabla : ∀ a i j : Idx,
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 (S.family.connection t) (S.ricci t) x
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a x) (frame i x)
            (frame j x)) =
        nablaRic t x a i j) :
    nablaRicciNormSqInFrame (M := M) nablaRic gInv t x =
      ricciGradSq (I := I) S t x := by
  classical
  rw [ricciGradSq]
  rw [normSq0S_eq_coord
    (I := I) (S.family.metric t) x 3 basis
    (fun i j : Idx => gInv t x i j) hinv]
  rw [coordInner3_eq (I := I) (x := x)
    (fun i j : Idx => gInv t x i j)
    (totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 (S.family.connection t) (S.ricci t) x)
    (totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 (S.family.connection t) (S.ricci t) x)
    basis]
  have hnabla' : ∀ a i j : Idx,
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 (S.base.connection t) (S.base.ricci t) x
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a x) (frame i x)
            (frame j x)) =
        nablaRic t x a i j := by
    intro a i j
    simpa [SolutionOn.family, SolutionOn.ricci] using hnabla a i j
  simp [nablaRicciNormSqInFrame, hbasis, hnabla', mul_left_comm, mul_comm]

omit [SigmaCompactSpace M] in
theorem nabla_ricci_norm_sq_in_frame_eq_gradient_norm_sq
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    {t : Real} {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : MetricInverseInBasis
      (I := I) (M := M) (S.family.metric t) x basis
      (fun i j : Idx => gInv t x i j))
    (hbasis : ∀ i : Idx, basis i = frame i x) :
    nablaRicciNormSqInFrame (M := M) (nablaRicComp (I := I) S frame) gInv t x =
      ricciGradSq (I := I) S t x :=
  nablaRicciNorm_basis (I := I) S (nablaRicComp (I := I) S frame) gInv frame
    basis hinv hbasis (by intro a i j; rfl)

def curvRicciRicciInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) :
    Real -> M -> Real :=
  fun t x =>
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 t) frame x i k j l *
        raisedRicciCompInFrame (I := I) S gInv frame t x i j *
          raisedRicciCompInFrame (I := I) S gInv frame t x k l

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem curvRicciRicciInFrame_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) :
    curvRicciRicciInFrame (I := I) S Rm04 gInv frame t x =
      ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
        DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 t) frame x i k j l *
          raisedRicciCompInFrame (I := I) S gInv frame t x i j *
            raisedRicciCompInFrame (I := I) S gInv frame t x k l := by
  rfl

def ricciNormCurvatureReactionInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x) :
    Real -> M -> Real :=
  fun t x => -curvRicciRicciInFrame (I := I) S Rm04 gInv frame t x

omit [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem ricciNormCurvatureReactionInFrame_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) :
    ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame t x =
      -curvRicciRicciInFrame (I := I) S Rm04 gInv frame t x := by
  rfl

def inverseMetricEvolutionRHSInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (t : Real) (x : M) (i j : Idx) : Real :=
  2 * raisedRicciCompInFrame (I := I) S gInv frame t x i j

def InverseMetricEvolutionEquationInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M), x ∈ u ->
    ∀ (i j : Idx),
    HasDerivWithinAt
      (fun s : Real => gInv s x i j)
      (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
        (t : Real) x i j)
      D.carrier
      (t : Real)

def raisedRicciDerivRHSInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (t : Real) (x : M) (i j : Idx) : Real :=
  ∑ a : Idx, ∑ b : Idx,
    (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame t x i a *
        gInv t x j b * ricciCompInFrame (I := I) S frame t x a b +
      gInv t x i a *
        inverseMetricEvolutionRHSInFrame (I := I) S gInv frame t x j b *
          ricciCompInFrame (I := I) S frame t x a b +
        gInv t x i a * gInv t x j b *
          ricciEvolutionRHSInFrame (I := I) S Rm04 gInv frame roughLapRic t x a b)

def ricciNormDerivRHSInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (t : Real) (x : M) : Real :=
  ∑ i : Idx, ∑ j : Idx,
    (ricciEvolutionRHSInFrame (I := I) S Rm04 gInv frame roughLapRic t x i j *
        raisedRicciCompInFrame (I := I) S gInv frame t x i j +
      ricciCompInFrame (I := I) S frame t x i j *
        raisedRicciDerivRHSInFrame (I := I) S Rm04 gInv frame roughLapRic t x i j)

def RicciNormDerivativeSimplifiesInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (roughLapInner reaction : Real -> M -> Real) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
    ricciNormDerivRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
        (t : Real) x =
      2 * roughLapInner (t : Real) x + 4 * reaction (t : Real) x

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciDerivSimpAt
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (hInvSym : forall i j, gInv (t : Real) x i j = gInv (t : Real) x j i)
    (hRicSym : forall i j,
      ricciCompInFrame (I := I) S frame (t : Real) x i j =
        ricciCompInFrame (I := I) S frame (t : Real) x j i) :
    ricciNormDerivRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
        (t : Real) x =
      2 * roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame
          (t : Real) x +
        4 * ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame
          (t : Real) x := by
  classical
  let G : Idx -> Idx -> Real := fun i j => gInv (t : Real) x i j
  let A : Idx -> Idx -> Real :=
    fun i j => ricciCompInFrame (I := I) S frame (t : Real) x i j
  let L : Idx -> Idx -> Real := fun i j => roughLapRic (t : Real) x i j
  let C : Idx -> Idx -> Real :=
    fun i j =>
      rmRicciContractionCompInFrame (I := I) S Rm04 gInv frame (t : Real) x i j
  have hG : forall i j, G i j = G j i := by
    intro i j
    exact hInvSym i j
  have hA : forall i j, A i j = A j i := by
    intro i j
    exact hRicSym i j
  have hpure := ricciNormDerivativeSimplifies_pure (Idx := Idx) G A L C hG hA
  have hderiv :
      ricciNormDerivRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
          (t : Real) x =
        2 * (∑ i : Idx, ∑ j : Idx, L i j * raise2By G A i j) +
          4 * (-(∑ i : Idx, ∑ j : Idx, C i j * raise2By G A i j)) := by
    change
      (∑ i : Idx, ∑ j : Idx,
        ((L i j - 2 * C i j - 2 * quadraticBy G A i j) *
            raise2By G A i j +
          A i j *
            (∑ a : Idx, ∑ b : Idx,
              (2 * raise2By G A i a * G j b * A a b +
                G i a * (2 * raise2By G A j b) * A a b +
                  G i a * G j b *
                    (L a b - 2 * C a b - 2 * quadraticBy G A a b))))) =
        2 * (∑ i : Idx, ∑ j : Idx, L i j * raise2By G A i j) +
          4 * (-(∑ i : Idx, ∑ j : Idx, C i j * raise2By G A i j))
    exact hpure
  have hrough :
      roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame (t : Real) x =
        ∑ i : Idx, ∑ j : Idx, L i j * raise2By G A i j := by
    simp [G, A, L, roughLapRicciInnerInFrame, raise2By]
  let R4 : Idx -> Idx -> Idx -> Idx -> Real :=
    fun i k j l => DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 (t : Real))
                     frame x i k j l
  let AR : Idx -> Idx -> Real := fun i j => raise2By G A i j
  have hcurv :
      (∑ i : Idx, ∑ j : Idx, C i j * raise2By G A i j) =
        curvRicciRicciInFrame (I := I) S Rm04 gInv frame (t : Real) x := by
    change
      (∑ i : Idx, ∑ j : Idx,
        (∑ k : Idx, ∑ l : Idx, R4 i k j l * AR k l) * AR i j) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          R4 i k j l * AR i j * AR k l
    exact sum_contraction_mul_eq_four_sum (Idx := Idx) R4 AR
  have hreaction :
      ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame (t : Real) x =
        -(∑ i : Idx, ∑ j : Idx, C i j * raise2By G A i j) := by
    rw [ricciNormCurvatureReactionInFrame_apply, ← hcurv]
  calc
    ricciNormDerivRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
        (t : Real) x =
        2 * (∑ i : Idx, ∑ j : Idx, L i j * raise2By G A i j) +
          4 * (-(∑ i : Idx, ∑ j : Idx, C i j * raise2By G A i j)) := hderiv
    _ =
        2 * roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame (t : Real) x +
          4 * ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame
            (t : Real) x := by
          rw [hrough, hreaction]

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormDerivativeSimplifiesInFrame_canonical
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (hInvSym : forall t x i j, gInv t x i j = gInv t x j i)
    (hRicSym : forall t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i) :
    RicciNormDerivativeSimplifiesInFrame
      (I := I) S Rm04 gInv frame roughLapRic
      (roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame)
      (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame) := by
  classical
  intro t x
  let G : Idx -> Idx -> Real := fun i j => gInv (t : Real) x i j
  let A : Idx -> Idx -> Real :=
    fun i j => ricciCompInFrame (I := I) S frame (t : Real) x i j
  let L : Idx -> Idx -> Real := fun i j => roughLapRic (t : Real) x i j
  let C : Idx -> Idx -> Real :=
    fun i j =>
      rmRicciContractionCompInFrame (I := I) S Rm04 gInv frame (t : Real) x i j
  have hG : forall i j, G i j = G j i := by
    intro i j
    exact hInvSym (t : Real) x i j
  have hA : forall i j, A i j = A j i := by
    intro i j
    exact hRicSym (t : Real) x i j
  have hpure := ricciNormDerivativeSimplifies_pure (Idx := Idx) G A L C hG hA
  have hderiv :
      ricciNormDerivRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
          (t : Real) x =
        2 * (∑ i : Idx, ∑ j : Idx, L i j * raise2By G A i j) +
          4 * (-(∑ i : Idx, ∑ j : Idx, C i j * raise2By G A i j)) := by
    change
      (∑ i : Idx, ∑ j : Idx,
        ((L i j - 2 * C i j - 2 * quadraticBy G A i j) *
            raise2By G A i j +
          A i j *
            (∑ a : Idx, ∑ b : Idx,
              (2 * raise2By G A i a * G j b * A a b +
                G i a * (2 * raise2By G A j b) * A a b +
                  G i a * G j b *
                    (L a b - 2 * C a b - 2 * quadraticBy G A a b))))) =
        2 * (∑ i : Idx, ∑ j : Idx, L i j * raise2By G A i j) +
          4 * (-(∑ i : Idx, ∑ j : Idx, C i j * raise2By G A i j))
    exact hpure
  have hrough :
      roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame (t : Real) x =
        ∑ i : Idx, ∑ j : Idx, L i j * raise2By G A i j := by
    simp [G, A, L, roughLapRicciInnerInFrame, raise2By]
  let R4 : Idx -> Idx -> Idx -> Idx -> Real :=
    fun i k j l => DifferentialGeometry.Geometry.Curvature.rm04Comp (I := I) (Rm04 (t : Real))
                     frame x i k j l
  let AR : Idx -> Idx -> Real := fun i j => raise2By G A i j
  have hcurv :
      (∑ i : Idx, ∑ j : Idx, C i j * raise2By G A i j) =
        curvRicciRicciInFrame (I := I) S Rm04 gInv frame (t : Real) x := by
    change
      (∑ i : Idx, ∑ j : Idx,
        (∑ k : Idx, ∑ l : Idx, R4 i k j l * AR k l) * AR i j) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          R4 i k j l * AR i j * AR k l
    exact sum_contraction_mul_eq_four_sum (Idx := Idx) R4 AR
  have hreaction :
      ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame (t : Real) x =
        -(∑ i : Idx, ∑ j : Idx, C i j * raise2By G A i j) := by
    rw [ricciNormCurvatureReactionInFrame_apply, ← hcurv]
  calc
    ricciNormDerivRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
        (t : Real) x =
        2 * (∑ i : Idx, ∑ j : Idx, L i j * raise2By G A i j) +
          4 * (-(∑ i : Idx, ∑ j : Idx, C i j * raise2By G A i j)) := hderiv
    _ =
        2 * roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame (t : Real) x +
          4 * ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame
            (t : Real) x := by
          rw [hrough, hreaction]

def RicciEvolutionEquationInFrame
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
    (i j : Idx),
    HasDerivWithinAt
      (fun s : Real => ricciCompInFrame (I := I) S frame s x i j)
      (ricciEvolutionRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
        (t : Real) x i j)
      D.carrier
      (t : Real)

omit [SigmaCompactSpace M] [T2Space M] in
theorem inverseMetricEvolutionEquationInFrame_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx}
    {frame : Idx -> (x : M) -> TangentSpace I x}
    {u : Set M}
    (h : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame u)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (hx : x ∈ u) (i j : Idx) :
    HasDerivWithinAt
      (fun s : Real => gInv s x i j)
      (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
        (t : Real) x i j)
      D.carrier
      (t : Real) :=
  h t x hx i j

omit [SigmaCompactSpace M] [T2Space M] in
theorem inverseMetricEvolutionEquationInFrame_of_components
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (u : Set M)
    (h : ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M), x
      ∈ u ->
      ∀ (i j : Idx),
      HasDerivWithinAt
        (fun s : Real => gInv s x i j)
        (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
          (t : Real) x i j)
        D.carrier
        (t : Real)) :
    InverseMetricEvolutionEquationInFrame (I := I) S gInv frame u :=
  h

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciEvolutionEquationInFrame_apply
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    {Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M)}
    {gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx}
    {frame : Idx -> (x : M) -> TangentSpace I x}
    {roughLapRic : Real -> M -> Idx -> Idx -> Real}
    (h : RicciEvolutionEquationInFrame (I := I) S Rm04 gInv frame roughLapRic)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (i j : Idx) :
    HasDerivWithinAt
      (fun s : Real => ricciCompInFrame (I := I) S frame s x i j)
      (ricciEvolutionRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
        (t : Real) x i j)
      D.carrier
      (t : Real) :=
  h t x i j

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciEvolutionEquationInFrame_of_components
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (h : ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M)
      (i j : Idx),
      HasDerivWithinAt
        (fun s : Real => ricciCompInFrame (I := I) S frame s x i j)
        (ricciEvolutionRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
          (t : Real) x i j)
        D.carrier
        (t : Real)) :
    RicciEvolutionEquationInFrame (I := I) S Rm04 gInv frame roughLapRic :=
  h

omit [SigmaCompactSpace M] [T2Space M] in
theorem raisedRicciCompInFrame_hasDerivWithinAt
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    {u : Set M}
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame u)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S Rm04 gInv frame roughLapRic)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (hx : x ∈ u) (i j : Idx) :
    HasDerivWithinAt
      (fun s : Real => raisedRicciCompInFrame (I := I) S gInv frame s x i j)
      (raisedRicciDerivRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
        (t : Real) x i j)
      D.carrier
      (t : Real) := by
  simpa [raisedRicciCompInFrame, raisedRicciDerivRHSInFrame, Finset.sum_apply] using
    (HasDerivWithinAt.fun_sum
      (u := (Finset.univ : Finset Idx))
      (A := fun a s =>
        ∑ b : Idx,
          gInv s x i a * gInv s x j b *
            ricciCompInFrame (I := I) S frame s x a b)
      (A' := fun a =>
        ∑ b : Idx,
          (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
                (t : Real) x i a *
              gInv (t : Real) x j b *
                ricciCompInFrame (I := I) S frame (t : Real) x a b +
            gInv (t : Real) x i a *
              inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
                (t : Real) x j b *
                ricciCompInFrame (I := I) S frame (t : Real) x a b +
              gInv (t : Real) x i a * gInv (t : Real) x j b *
                ricciEvolutionRHSInFrame
                  (I := I) S Rm04 gInv frame roughLapRic (t : Real) x a b))
      (s := D.carrier) (x := (t : Real))
      (fun a _ha =>
        by
          simpa [Finset.sum_apply] using
            (HasDerivWithinAt.fun_sum
              (u := (Finset.univ : Finset Idx))
              (A := fun b s =>
                gInv s x i a * gInv s x j b *
                  ricciCompInFrame (I := I) S frame s x a b)
              (A' := fun b =>
                (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
                      (t : Real) x i a *
                    gInv (t : Real) x j b *
                      ricciCompInFrame (I := I) S frame (t : Real) x a b +
                  gInv (t : Real) x i a *
                    inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
                      (t : Real) x j b *
                      ricciCompInFrame (I := I) S frame (t : Real) x a b +
                    gInv (t : Real) x i a * gInv (t : Real) x j b *
                      ricciEvolutionRHSInFrame
                        (I := I) S Rm04 gInv frame roughLapRic (t : Real) x a b))
              (s := D.carrier) (x := (t : Real))
              (fun b _hb =>
                by
                  have hia := h_inv t x hx i a
                  have hjb := h_inv t x hx j b
                  have hrab := h_ricci t x a b
                  have hprod := hia.smul (hjb.smul hrab)
                  convert hprod using 1
                  · funext s
                    change gInv s x i a * gInv s x j b *
                      ricciCompInFrame (I := I) S frame s x a b =
                        gInv s x i a * (gInv s x j b *
                          ricciCompInFrame (I := I) S frame s x a b)
                    ring
                  · simp [smul_eq_mul]
                    ring))))

omit [SigmaCompactSpace M] [T2Space M] in
theorem raisedRicciDerivAt
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    {u : Set M}
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame u)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (hx : x ∈ u)
    (h_ricci : ∀ a b : Idx,
      HasDerivWithinAt
        (fun s : Real => ricciCompInFrame (I := I) S frame s x a b)
        (ricciEvolutionRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
          (t : Real) x a b)
        D.carrier
        (t : Real))
    (i j : Idx) :
    HasDerivWithinAt
      (fun s : Real => raisedRicciCompInFrame (I := I) S gInv frame s x i j)
      (raisedRicciDerivRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
        (t : Real) x i j)
      D.carrier
      (t : Real) := by
  simpa [raisedRicciCompInFrame, raisedRicciDerivRHSInFrame, Finset.sum_apply] using
    (HasDerivWithinAt.fun_sum
      (u := (Finset.univ : Finset Idx))
      (A := fun a s =>
        ∑ b : Idx,
          gInv s x i a * gInv s x j b *
            ricciCompInFrame (I := I) S frame s x a b)
      (A' := fun a =>
        ∑ b : Idx,
          (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
                (t : Real) x i a *
              gInv (t : Real) x j b *
                ricciCompInFrame (I := I) S frame (t : Real) x a b +
            gInv (t : Real) x i a *
              inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
                (t : Real) x j b *
                ricciCompInFrame (I := I) S frame (t : Real) x a b +
              gInv (t : Real) x i a * gInv (t : Real) x j b *
                ricciEvolutionRHSInFrame
                  (I := I) S Rm04 gInv frame roughLapRic (t : Real) x a b))
      (s := D.carrier) (x := (t : Real))
      (fun a _ha =>
        by
          simpa [Finset.sum_apply] using
            (HasDerivWithinAt.fun_sum
              (u := (Finset.univ : Finset Idx))
              (A := fun b s =>
                gInv s x i a * gInv s x j b *
                  ricciCompInFrame (I := I) S frame s x a b)
              (A' := fun b =>
                (inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
                      (t : Real) x i a *
                    gInv (t : Real) x j b *
                      ricciCompInFrame (I := I) S frame (t : Real) x a b +
                  gInv (t : Real) x i a *
                    inverseMetricEvolutionRHSInFrame (I := I) S gInv frame
                      (t : Real) x j b *
                      ricciCompInFrame (I := I) S frame (t : Real) x a b +
                    gInv (t : Real) x i a * gInv (t : Real) x j b *
                      ricciEvolutionRHSInFrame
                        (I := I) S Rm04 gInv frame roughLapRic (t : Real) x a b))
              (s := D.carrier) (x := (t : Real))
              (fun b _hb =>
                by
                  have hia := h_inv t x hx i a
                  have hjb := h_inv t x hx j b
                  have hrab := h_ricci a b
                  have hprod := hia.smul (hjb.smul hrab)
                  convert hprod using 1
                  · funext s
                    change gInv s x i a * gInv s x j b *
                      ricciCompInFrame (I := I) S frame s x a b =
                        gInv s x i a * (gInv s x j b *
                          ricciCompInFrame (I := I) S frame s x a b)
                    ring
                  · simp [smul_eq_mul]
                    ring))))

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormSqInFrame_hasDerivWithinAt
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    {u : Set M}
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame u)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S Rm04 gInv frame roughLapRic)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (hx : x ∈ u) :
    HasDerivWithinAt
      (fun s : Real => ricciNormSqInFrame (I := I) S gInv frame s x)
      (ricciNormDerivRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
        (t : Real) x)
      D.carrier
      (t : Real) := by
  simpa [ricciNormSqInFrame, ricciNormDerivRHSInFrame, Finset.sum_apply] using
    (HasDerivWithinAt.fun_sum
      (u := (Finset.univ : Finset Idx))
      (A := fun i s =>
        ∑ j : Idx,
          ricciCompInFrame (I := I) S frame s x i j *
            raisedRicciCompInFrame (I := I) S gInv frame s x i j)
      (A' := fun i =>
        ∑ j : Idx,
          (ricciEvolutionRHSInFrame
                (I := I) S Rm04 gInv frame roughLapRic (t : Real) x i j *
              raisedRicciCompInFrame (I := I) S gInv frame (t : Real) x i j +
            ricciCompInFrame (I := I) S frame (t : Real) x i j *
              raisedRicciDerivRHSInFrame
                (I := I) S Rm04 gInv frame roughLapRic (t : Real) x i j))
      (s := D.carrier) (x := (t : Real))
      (fun i _hi =>
        by
          simpa [Finset.sum_apply] using
            (HasDerivWithinAt.fun_sum
              (u := (Finset.univ : Finset Idx))
              (A := fun j s =>
                ricciCompInFrame (I := I) S frame s x i j *
                  raisedRicciCompInFrame (I := I) S gInv frame s x i j)
              (A' := fun j =>
                (ricciEvolutionRHSInFrame
                      (I := I) S Rm04 gInv frame roughLapRic (t : Real) x i j *
                    raisedRicciCompInFrame (I := I) S gInv frame (t : Real) x i j +
                  ricciCompInFrame (I := I) S frame (t : Real) x i j *
                    raisedRicciDerivRHSInFrame
                      (I := I) S Rm04 gInv frame roughLapRic (t : Real) x i j))
              (s := D.carrier) (x := (t : Real))
              (fun j _hj =>
                by
                  have hRic := h_ricci t x i j
                  have hRaised :=
                    raisedRicciCompInFrame_hasDerivWithinAt
                      (I := I) S Rm04 gInv frame roughLapRic h_inv h_ricci t x hx i j
                  have hprod := hRic.smul hRaised
                  convert hprod using 1
                  simp only [smul_eq_mul, add_comm]))))

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormSqDerivAt
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    {u : Set M}
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame u)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (hx : x ∈ u)
    (h_ricci : ∀ i j : Idx,
      HasDerivWithinAt
        (fun s : Real => ricciCompInFrame (I := I) S frame s x i j)
        (ricciEvolutionRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
          (t : Real) x i j)
        D.carrier
        (t : Real)) :
    HasDerivWithinAt
      (fun s : Real => ricciNormSqInFrame (I := I) S gInv frame s x)
      (ricciNormDerivRHSInFrame (I := I) S Rm04 gInv frame roughLapRic
        (t : Real) x)
      D.carrier
      (t : Real) := by
  simpa [ricciNormSqInFrame, ricciNormDerivRHSInFrame, Finset.sum_apply] using
    (HasDerivWithinAt.fun_sum
      (u := (Finset.univ : Finset Idx))
      (A := fun i s =>
        ∑ j : Idx,
          ricciCompInFrame (I := I) S frame s x i j *
            raisedRicciCompInFrame (I := I) S gInv frame s x i j)
      (A' := fun i =>
        ∑ j : Idx,
          (ricciEvolutionRHSInFrame
                (I := I) S Rm04 gInv frame roughLapRic (t : Real) x i j *
              raisedRicciCompInFrame (I := I) S gInv frame (t : Real) x i j +
            ricciCompInFrame (I := I) S frame (t : Real) x i j *
              raisedRicciDerivRHSInFrame
                (I := I) S Rm04 gInv frame roughLapRic (t : Real) x i j))
      (s := D.carrier) (x := (t : Real))
      (fun i _hi =>
        by
          simpa [Finset.sum_apply] using
            (HasDerivWithinAt.fun_sum
              (u := (Finset.univ : Finset Idx))
              (A := fun j s =>
                ricciCompInFrame (I := I) S frame s x i j *
                  raisedRicciCompInFrame (I := I) S gInv frame s x i j)
              (A' := fun j =>
                (ricciEvolutionRHSInFrame
                      (I := I) S Rm04 gInv frame roughLapRic (t : Real) x i j *
                    raisedRicciCompInFrame (I := I) S gInv frame (t : Real) x i j +
                  ricciCompInFrame (I := I) S frame (t : Real) x i j *
                    raisedRicciDerivRHSInFrame
                      (I := I) S Rm04 gInv frame roughLapRic (t : Real) x i j))
              (s := D.carrier) (x := (t : Real))
              (fun j _hj =>
                by
                  have hRic := h_ricci i j
                  have hRaised :=
                    raisedRicciDerivAt
                      (I := I) S Rm04 gInv frame roughLapRic h_inv t x hx
                      h_ricci i j
                  have hprod := hRic.smul hRaised
                  convert hprod using 1
                  simp only [smul_eq_mul, add_comm]))))

end Components

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/Components.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/RicciNorm.lean ======
section

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

def ScalarEvolutionEquationOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (scalar scalarLap ricciNormSq : Real -> M -> Real) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
    HasDerivWithinAt
      (fun s : Real => scalar s x)
      (scalarLap (t : Real) x + 2 * ricciNormSq (t : Real) x)
      D.carrier
      (t : Real)

def RicciNormTimeDerivativeComponentsOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (ricciNormSq roughLapInner reaction : Real -> M -> Real) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
    HasDerivWithinAt
      (fun s : Real => ricciNormSq s x)
      (2 * roughLapInner (t : Real) x + 4 * reaction (t : Real) x)
      D.carrier
      (t : Real)

section RicciNormDerivative

variable {Idx : Type*} [Fintype Idx]

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormTimeDerivativeComponentsOn_of_ricciEvolution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (roughLapInner reaction : Real -> M -> Real)
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S Rm04 gInv frame roughLapRic)
    (h_simplify : RicciNormDerivativeSimplifiesInFrame
      (I := I) S Rm04 gInv frame roughLapRic roughLapInner reaction) :
    RicciNormTimeDerivativeComponentsOn
      (D := D) (ricciNormSqInFrame (I := I) S gInv frame)
      roughLapInner reaction := by
  intro t x
  have hnorm :=
    ricciNormSqInFrame_hasDerivWithinAt
      (I := I) S Rm04 gInv frame roughLapRic h_inv h_ricci t x (by simp)
  simpa [h_simplify t x] using hnorm

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormTimeDerivativeComponentsOn_of_ricciEvolution_canonical
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S Rm04 gInv frame roughLapRic)
    (hInvSym : forall t x i j, gInv t x i j = gInv t x j i)
    (hRicSym : forall t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i) :
    RicciNormTimeDerivativeComponentsOn
      (D := D) (ricciNormSqInFrame (I := I) S gInv frame)
      (roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame)
      (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame) :=
  ricciNormTimeDerivativeComponentsOn_of_ricciEvolution
    (I := I) S Rm04 gInv frame roughLapRic
    (roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame)
    (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame)
    h_inv h_ricci
    (ricciNormDerivativeSimplifiesInFrame_canonical
      (I := I) S Rm04 gInv frame roughLapRic hInvSym hRicSym)

end RicciNormDerivative

def RicciNormLaplacianComponentsOn
    (ricciNormLap roughLapInner nablaRicNormSq : Real -> M -> Real) : Prop :=
  ∀ (t : Real) (x : M),
    ricciNormLap t x = 2 * roughLapInner t x + 2 * nablaRicNormSq t x

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormLaplacianComponentsOn_of_bochner
    (ricciNormLap roughLapInner nablaRicNormSq : Real -> M -> Real)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormLaplacianComponentsInFrame
      (M := M) (Time := Real) ricciNormLap roughLapInner nablaRicNormSq) :
    RicciNormLaplacianComponentsOn ricciNormLap roughLapInner nablaRicNormSq :=
  h_lap

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormLaplacianComponentsOn_of_normSq_laplacian_expansion
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {Idx : Type*} [Fintype Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
      (I := I) (M := M) (Time := Real) ricciNormLap roughLapRic
      (ricciTwoTensorField (I := I) S) gInv frame nablaRic) :
    RicciNormLaplacianComponentsOn
      ricciNormLap
      (roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame)
      (nablaRicciNormSqInFrame (M := M) nablaRic gInv) := by
  have hrealized :=
    DifferentialGeometry.Geometry.Curvature.ricciNormLaplacianComponentsInFrame_of_normSq_laplacian_expansion
      (I := I) (M := M) (Time := Real) ricciNormLap roughLapRic
      (ricciTwoTensorField (I := I) S) gInv frame nablaRic h_lap
  intro t x
  simpa [roughLapRicciInnerInFrame, nablaRicciNormSqInFrame] using hrealized t x

noncomputable def coordInv
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (x0 : M) :
    Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M
      (DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E) :=
  fun t x i j =>
    DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
      (I := I) (S.family.metric t) x0 i j (extChartAt I x0 x)

omit [SigmaCompactSpace M] [T2Space M] in
theorem coordInvReal
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (x0 : M) (t : Real) :
    Tensor0SBundle.MetricInverseInBasis
      (I := I) (M := M) (S.family.metric t) x0
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x0)
      (fun i j => coordInv (I := I) S x0 t x0 i j) := by
  simpa [coordInv] using
    Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center
      (I := I) (S.family.metric t) x0

noncomputable def coordRoughRic
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (x0 : M)
    (nabla2Ric : Real -> M ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real) :
    Real -> M ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real :=
  fun t x i j =>
    ∑ a : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E,
      ∑ b : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E,
        coordInv (I := I) S x0 t x a b * nabla2Ric t x a b i j

noncomputable def coordNab2Ric
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (x0 : M) :
    Real -> M ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real :=
  fun t x d a i j =>
    mvfderiv (I := I)
        (fun y : M =>
          nablaRicComp (I := I) S (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt
            (I := I) x0)
            t y a i j)
        x
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0 d x) -
      (∑ p : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E,
        DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
            (S.family.connection t)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I) x0)
            x d a p *
          nablaRicComp (I := I) S (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt
            (I := I) x0)
            t x p i j) -
      (∑ p : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E,
        DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
            (S.family.connection t)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I) x0)
            x d i p *
          nablaRicComp (I := I) S (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt
            (I := I) x0)
            t x a p j) -
      (∑ p : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E,
        DifferentialGeometry.Tensor.Coordinates.christoffelSymbolInFrame
            (S.family.connection t)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0)
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I) x0)
            x d j p *
          nablaRicComp (I := I) S (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt
            (I := I) x0)
            t x a i p)

def RicciNormHeatEquationOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (ricciNormSq ricciNormLap nablaRicNormSq reaction : Real -> M -> Real) : Prop :=
  ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
    HasDerivWithinAt
      (fun s : Real => ricciNormSq s x)
      (ricciNormLap (t : Real) x +
        (-2 * nablaRicNormSq (t : Real) x + 4 * reaction (t : Real) x))
      D.carrier
      (t : Real)

omit [TopologicalSpace M] [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormHeatEquationOn_of_components
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (ricciNormSq ricciNormLap roughLapInner nablaRicNormSq reaction : Real -> M -> Real)
    (h_dt : RicciNormTimeDerivativeComponentsOn
      (D := D) ricciNormSq roughLapInner reaction)
    (h_lap : RicciNormLaplacianComponentsOn
      ricciNormLap roughLapInner nablaRicNormSq) :
    RicciNormHeatEquationOn
      (D := D) ricciNormSq ricciNormLap nablaRicNormSq reaction := by
  intro t x
  have hvalue :
      ricciNormLap (t : Real) x +
          (-2 * nablaRicNormSq (t : Real) x + 4 * reaction (t : Real) x) =
        2 * roughLapInner (t : Real) x + 4 * reaction (t : Real) x := by
    rw [h_lap (t : Real) x]
    ring
  rw [hvalue]
  exact h_dt t x

structure IsSmoothSolutionOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop where
  isSolution : IsSolutionOn (I := I) S
  scalarSTCont : ScalarSTContOn (I := I) (M := M) S
  scalarRegular : CanonicalScalarRegularOn (I := I) (M := M) S
  ricciRegular : CanonicalRicciRegularOn (I := I) (M := M) S
  scalarEvolution : ∀
    (G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real),
      (∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
        G.metric (t : Real) = S.family.metric (t : Real)) ->
      (∀ t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D,
        G.connection (t : Real) = S.family.connection (t : Real)) ->
      ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (x : M),
        HasDerivWithinAt
          (fun s : Real => S.scalar s x)
          (DifferentialGeometry.Geometry.Curvature.laplacianAt (I := I) G (t : Real)
              (S.scalar (t : Real)) x +
            2 * normSq0S (I := I) (S.family.metric (t : Real)) x 2
              (S.ricci (t : Real) x))
          D.carrier
          (t : Real)
  invEvolution :
    ∀ x0 : M,
      InverseMetricEvolutionEquationInFrame
        (I := I) S (coordInv (I := I) S x0)
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0)
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x0)
  ricciEvolution :
    ∀ x0 : M, ∀ (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
      (i j : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E),
      HasDerivWithinAt
        (fun s : Real =>
          ricciCompInFrame (I := I) S
            (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0) s x0 i j)
        (ricciEvolutionRHSInFrame
          (I := I) S S.base.rm04 (coordInv (I := I) S x0)
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0)
          (coordRoughRic (I := I) S x0 (coordNab2Ric (I := I) S x0))
          (t : Real) x0 i j)
        D.carrier
        (t : Real)
  invSymm :
    ∀ x0 : M, ∀ t i j,
      coordInv (I := I) S x0 t x0 i j =
        coordInv (I := I) S x0 t x0 j i
  ricciSymm :
    ∀ x0 : M, ∀ t i j,
      ricciCompInFrame (I := I) S
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0) t x0 i j =
        ricciCompInFrame (I := I) S
          (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x0) t x0 j i
  ricciLap :
    ∀ t x,
      ricciNormLap (I := I) S t x =
        2 *
            roughLapRicciInnerInFrame
              (I := I) S (coordRoughRic (I := I) S x (coordNab2Ric (I := I) S x))
              (coordInv (I := I) S x)
              (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x) t x +
          2 * ricciGradSq (I := I) S t x

namespace IsSmoothSolutionOn

omit [SigmaCompactSpace M] in
theorem toIsSolutionOn
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSmoothSolutionOn (I := I) (M := M) S) :
    IsSolutionOn (I := I) S :=
  hS.isSolution

omit [SigmaCompactSpace M] in
theorem scalarCont
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSmoothSolutionOn (I := I) (M := M) S) :
    ScalarSTContOn (I := I) (M := M) S :=
  hS.scalarSTCont

omit [SigmaCompactSpace M] in
theorem scalarRegularity
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSmoothSolutionOn (I := I) (M := M) S) :
    CanonicalScalarRegularOn (I := I) (M := M) S :=
  hS.scalarRegular

end IsSmoothSolutionOn

section RicciNormAssembly

variable {Idx : Type*} [Fintype Idx]

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormHeatEquationOn_of_solution
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (ricciNormLap nablaRicNormSq : Real -> M -> Real)
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S Rm04 gInv frame roughLapRic)
    (hInvSym : forall t x i j, gInv t x i j = gInv t x j i)
    (hRicSym : forall t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i)
    (h_lap : RicciNormLaplacianComponentsOn
      ricciNormLap
      (roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame)
      nablaRicNormSq) :
    RicciNormHeatEquationOn
      (D := D) (ricciNormSqInFrame (I := I) S gInv frame)
      ricciNormLap nablaRicNormSq
      (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame) := by
  exact
    ricciNormHeatEquationOn_of_components
      (D := D)
      (ricciNormSqInFrame (I := I) S gInv frame)
      ricciNormLap
      (roughLapRicciInnerInFrame (I := I) S roughLapRic gInv frame)
      nablaRicNormSq
      (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame)
      (ricciNormTimeDerivativeComponentsOn_of_ricciEvolution_canonical
        (I := I) S Rm04 gInv frame roughLapRic
        h_inv h_ricci hInvSym hRicSym)
      h_lap

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciNormHeatEquationOn_of_solution_canonical_laplacian
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S Rm04 gInv frame roughLapRic)
    (hInvSym : forall t x i j, gInv t x i j = gInv t x j i)
    (hRicSym : forall t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i)
    (h_lap : DifferentialGeometry.Geometry.Curvature.RicciNormScalarLaplacianExpansionInFrame
      (I := I) (M := M) (Time := Real) ricciNormLap roughLapRic
      (ricciTwoTensorField (I := I) S) gInv frame nablaRic) :
    RicciNormHeatEquationOn
      (D := D) (ricciNormSqInFrame (I := I) S gInv frame)
      ricciNormLap (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
      (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame) := by
  exact
    ricciNormHeatEquationOn_of_solution
      (I := I) S Rm04 gInv frame roughLapRic ricciNormLap
      (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
      h_inv h_ricci hInvSym hRicSym
      (ricciNormLaplacianComponentsOn_of_normSq_laplacian_expansion
        (I := I) S gInv frame roughLapRic ricciNormLap nablaRic h_lap)

omit [SigmaCompactSpace M] in
theorem ricci_heat_mc
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (Rm04 : Real -> DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M))
    (gInv : Real -> DifferentialGeometry.Geometry.Curvature.InverseMetricComponents M Idx)
    (frame : Idx -> (x : M) -> TangentSpace I x)
    (roughLapRic : Real -> M -> Idx -> Idx -> Real)
    (ricciNormLap : Real -> M -> Real)
    (nablaRic : Real -> M -> Idx -> Idx -> Idx -> Real)
    (basis : (x : M) -> Module.Basis Idx Real (TangentSpace I x))
    (X : (x : M) -> Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (A : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2)
    (roughA : Real -> (x : M) -> DifferentialGeometry.Geometry.Curvature.Tensor02At (I := I) x)
    (nablaA : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 3)
    (nabla2A : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 4)
    (du : Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 1)
    (normSecond : Real -> (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (h_inv : InverseMetricEvolutionEquationInFrame (I := I) S gInv frame Set.univ)
    (h_ricci : RicciEvolutionEquationInFrame (I := I) S Rm04 gInv frame roughLapRic)
    (hInvSym : forall t x i j, gInv t x i j = gInv t x j i)
    (hRicSym : forall t x i j,
      ricciCompInFrame (I := I) S frame t x i j =
        ricciCompInFrame (I := I) S frame t x j i)
    (hframe : forall x i, basis x i = frame i x)
    (hinv : forall t x,
      Tensor0SBundle.MetricInverseInBasis (I := I) (M := M) (S.base.metric t) x
        (basis x) (gInv t x))
    (hfields : forall x, DifferentialGeometry.Geometry.Operator.SmoothBasisFieldsAt (I := I)
      (basis x) (X x))
    (hlapTrace : forall t x,
      ricciNormLap t x =
        DifferentialGeometry.Geometry.Operator.metricTrace0S2InBasis (I := I) (basis x) (gInv t x)
          (normSecond t x) Fin.elim0)
    (hA : forall t,
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) 2 (S.base.connection t) (A t) (nablaA t))
    (h2 : forall t,
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) 3 (S.base.connection t) (nablaA t) (nabla2A t))
    (hdu : forall t,
      DifferentialGeometry.Geometry.Operator.DuFieldRealizes (I := I)
        (fun y : M => DifferentialGeometry.Geometry.Curvature.normSq02 (I := I) (S.base.metric t) y
          (A t y))
        (du t))
    (hHess : forall t x,
      DifferentialGeometry.Geometry.Operator.HessianRealizesNablaDuAt (I := I)
        (S.base.connection t) (du t)
        (normSecond t) x)
    (hrough : forall t x,
      DifferentialGeometry.Geometry.Operator.RoughLap0SRealizesMetricTraceInBasis (I := I)
        (basis x) (gInv t x) (s := 2) (roughA t x) (nabla2A t x))
    (hAComp : forall t x i j,
      A t x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame i x) (frame j x)) =
        ricciTwoTensorField (I := I) S t x (frame i x) (frame j x))
    (hroughComp : forall t x i j,
      roughA t x (DifferentialGeometry.Geometry.Curvature.vec2 (I := I) (frame i x) (frame j x)) =
        roughLapRic t x i j)
    (hnablaComp : forall t x a i j,
      nablaA t x (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) (frame a x) (frame i x)
        (frame j x)) =
        nablaRic t x a i j) :
    RicciNormHeatEquationOn
      (D := D) (ricciNormSqInFrame (I := I) S gInv frame)
      ricciNormLap (nablaRicciNormSqInFrame (M := M) nablaRic gInv)
      (ricciNormCurvatureReactionInFrame (I := I) S Rm04 gInv frame) := by
  let G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamily (I := I) (M := M) Real :=
    { metric := S.base.metric
      connection := S.base.connection
      metricCompatible := by
        intro t
        simpa [SolutionFamily.connection] using
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible
            (I := I) (S.base.metric t)) }
  exact
    ricciNormHeatEquationOn_of_solution_canonical_laplacian
      (I := I) S Rm04 gInv frame roughLapRic ricciNormLap nablaRic
      h_inv h_ricci hInvSym hRicSym
      (DifferentialGeometry.Geometry.Curvature.ricci_lap_mc (I := I) (Time := Real) G
        ricciNormLap roughLapRic (ricciTwoTensorField (I := I) S)
        gInv frame nablaRic basis X A roughA nablaA nabla2A du normSecond
        hframe hinv hfields hlapTrace hA h2 hdu hHess hrough
        hAComp hroughComp hnablaComp)

end RicciNormAssembly

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/RicciNorm.lean ======
