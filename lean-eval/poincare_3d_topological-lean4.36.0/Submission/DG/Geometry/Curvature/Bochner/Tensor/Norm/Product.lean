-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/TensorInner/FiberMetric/Tensor0SInnerLeibniz.lean, DifferentialGeometry/Geometry/Curvature/Bochner/Tensor/Norm/Decomposition.lean, DifferentialGeometry/Geometry/Curvature/Bochner/Tensor/Norm/Product.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Calculus.CovariantDerivative
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv
import Submission.DG.Geometry.Operator.Laplacian.Rough
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import Submission.DG.Geometry.Connection.TensorNabla.Tensor0S.PartialEvaluation
import Submission.DG.Geometry.Operator.Hessian.Trace.Realization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/TensorInner/FiberMetric/Tensor0SInnerLeibniz.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

namespace DifferentialGeometry
namespace Tensor0SBundle

noncomputable section

open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section CoordAlgebra

variable {Idx : Type*} [Fintype Idx]

private theorem sum_reorder_b_out {s : Nat} {α : Type*} [AddCommMonoid α]
    (F : (Fin s -> Idx) -> (Fin s -> Idx) -> Fin s -> α) :
    (∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx, ∑ b : Fin s, F I0 J0 b) =
      ∑ b : Fin s, ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx, F I0 J0 b := by
  classical
  rw [show
      (∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx, ∑ b : Fin s, F I0 J0 b) =
        ∑ I0 : Fin s -> Idx, ∑ b : Fin s, ∑ J0 : Fin s -> Idx, F I0 J0 b from by
    refine Finset.sum_congr rfl fun I0 _ => ?_
    rw [Finset.sum_comm (f := fun J0 b : _ => F I0 J0 b)]]
  rw [Finset.sum_comm
    (f := fun I0 b : _ => ∑ J0 : Fin s -> Idx, F I0 J0 b)]

def christoffelCorrectionComp {s : Nat}
    (Γ : Idx -> Idx -> Real)
    (cA : (Fin s -> Idx) -> Real) :
    (Fin s -> Idx) -> Real :=
  fun I0 =>
    ∑ b : Fin s, ∑ a : Idx, Γ (I0 b) a * cA (Function.update I0 b a)

theorem coordContract_sub_left {s : Nat}
    (gInv : Idx -> Idx -> Real)
    (cA cA' cB : (Fin s -> Idx) -> Real) :
    coordContract gInv (fun I0 => cA I0 - cA' I0) cB =
      coordContract gInv cA cB - coordContract gInv cA' cB := by
  classical
  unfold coordContract
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I0 _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J0 _ => ?_
  ring

theorem coordContract_sub_right {s : Nat}
    (gInv : Idx -> Idx -> Real)
    (cA cB cB' : (Fin s -> Idx) -> Real) :
    coordContract gInv cA (fun J0 => cB J0 - cB' J0) =
      coordContract gInv cA cB - coordContract gInv cA cB' := by
  classical
  unfold coordContract
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I0 _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J0 _ => ?_
  ring

def slotSwap {s : Nat} [DecidableEq (Fin s)] (b : Fin s) :
    ((Fin s -> Idx) × Idx) ≃ ((Fin s -> Idx) × Idx) where
  toFun p := (Function.update p.1 b p.2, p.1 b)
  invFun p := (Function.update p.1 b p.2, p.1 b)
  left_inv p := by
    obtain ⟨I0, c⟩ := p
    simp only [Function.update_idem, Function.update_self, Function.update_eq_self]
  right_inv p := by
    obtain ⟨I0, c⟩ := p
    simp only [Function.update_idem, Function.update_self, Function.update_eq_self]

theorem coordContractDt_firstPart_slot {s : Nat}
    (gInv Γ : Idx -> Idx -> Real)
    (cA cB : (Fin s -> Idx) -> Real) (b : Fin s) :
    (∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
        (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
          (∑ c : Idx, Γ c (I0 b) * gInv c (J0 b)) * cA I0 * cB J0) =
      ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
        (∏ a : Fin s, gInv (I0 a) (J0 a)) *
          (∑ c : Idx, Γ (I0 b) c * cA (Function.update I0 b c)) * cB J0 := by
  classical
  rw [Finset.sum_comm
    (f := fun I0 J0 : Fin s -> Idx =>
      (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
        (∑ c : Idx, Γ c (I0 b) * gInv c (J0 b)) * cA I0 * cB J0)]
  rw [Finset.sum_comm
    (f := fun I0 J0 : Fin s -> Idx =>
      (∏ a : Fin s, gInv (I0 a) (J0 a)) *
        (∑ c : Idx, Γ (I0 b) c * cA (Function.update I0 b c)) * cB J0)]
  refine Finset.sum_congr rfl fun J0 _ => ?_
  have hL :
      (∑ I0 : Fin s -> Idx,
          (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
            (∑ c : Idx, Γ c (I0 b) * gInv c (J0 b)) * cA I0 * cB J0) =
        ∑ p : (Fin s -> Idx) × Idx,
          (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (p.1 a) (J0 a)) *
            (Γ p.2 (p.1 b) * gInv p.2 (J0 b)) * cA p.1 * cB J0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I0 _ => ?_
    have hexp :
        ∀ c : Idx,
          (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
            (Γ c (I0 b) * gInv c (J0 b)) * cA I0 * cB J0 =
          ((∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
            cA I0 * cB J0) * (Γ c (I0 b) * gInv c (J0 b)) := fun c => by ring
    rw [show
        (∑ c : Idx,
            (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
              (Γ c (I0 b) * gInv c (J0 b)) * cA I0 * cB J0) =
          ((∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
            cA I0 * cB J0) *
            (∑ c : Idx, Γ c (I0 b) * gInv c (J0 b)) from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => hexp c]
    ring
  have hR :
      (∑ I0 : Fin s -> Idx,
          (∏ a : Fin s, gInv (I0 a) (J0 a)) *
            (∑ c : Idx, Γ (I0 b) c * cA (Function.update I0 b c)) * cB J0) =
        ∑ p : (Fin s -> Idx) × Idx,
          (∏ a : Fin s, gInv (p.1 a) (J0 a)) *
            (Γ (p.1 b) p.2 * cA (Function.update p.1 b p.2)) * cB J0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I0 _ => ?_
    have hexp :
        ∀ c : Idx,
          (∏ a : Fin s, gInv (I0 a) (J0 a)) *
            (Γ (I0 b) c * cA (Function.update I0 b c)) * cB J0 =
          ((∏ a : Fin s, gInv (I0 a) (J0 a)) * cB J0) *
            (Γ (I0 b) c * cA (Function.update I0 b c)) := fun c => by ring
    rw [show
        (∑ c : Idx,
            (∏ a : Fin s, gInv (I0 a) (J0 a)) *
              (Γ (I0 b) c * cA (Function.update I0 b c)) * cB J0) =
          ((∏ a : Fin s, gInv (I0 a) (J0 a)) * cB J0) *
            (∑ c : Idx, Γ (I0 b) c * cA (Function.update I0 b c)) from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => hexp c]
    ring
  rw [hL, hR]
  rw [← Equiv.sum_comp (slotSwap (Idx := Idx) (s := s) b)
    (fun p : (Fin s -> Idx) × Idx =>
      (∏ a : Fin s, gInv (p.1 a) (J0 a)) *
        (Γ (p.1 b) p.2 * cA (Function.update p.1 b p.2)) * cB J0)]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨I0, c⟩ := p
  simp only [slotSwap, Equiv.coe_fn_mk]
  rw [Function.update_self, Function.update_idem]
  rw [Function.update_eq_self]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin s)) _ (Finset.mem_univ b)]
  rw [Function.update_self]
  have hprod :
      (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b,
          gInv (Function.update I0 b c a) (J0 a)) =
        ∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  rw [hprod]
  ring

theorem coordContractDt_secondPart_slot {s : Nat}
    (gInv Γ : Idx -> Idx -> Real)
    (cA cB : (Fin s -> Idx) -> Real) (b : Fin s) :
    (∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
        (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
          (∑ c : Idx, Γ c (J0 b) * gInv (I0 b) c) * cA I0 * cB J0) =
      ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
        (∏ a : Fin s, gInv (I0 a) (J0 a)) *
          cA I0 * (∑ c : Idx, Γ (J0 b) c * cB (Function.update J0 b c)) := by
  classical
  refine Finset.sum_congr rfl fun I0 _ => ?_
  have hL :
      (∑ J0 : Fin s -> Idx,
          (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
            (∑ c : Idx, Γ c (J0 b) * gInv (I0 b) c) * cA I0 * cB J0) =
        ∑ p : (Fin s -> Idx) × Idx,
          (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (p.1 a)) *
            (Γ p.2 (p.1 b) * gInv (I0 b) p.2) * cA I0 * cB p.1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun J0 _ => ?_
    rw [show
        (∑ c : Idx,
            (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
              (Γ c (J0 b) * gInv (I0 b) c) * cA I0 * cB J0) =
          ((∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
            cA I0 * cB J0) *
            (∑ c : Idx, Γ c (J0 b) * gInv (I0 b) c) from by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring]
    ring
  have hR :
      (∑ J0 : Fin s -> Idx,
          (∏ a : Fin s, gInv (I0 a) (J0 a)) *
            cA I0 * (∑ c : Idx, Γ (J0 b) c * cB (Function.update J0 b c))) =
        ∑ p : (Fin s -> Idx) × Idx,
          (∏ a : Fin s, gInv (I0 a) (p.1 a)) *
            cA I0 * (Γ (p.1 b) p.2 * cB (Function.update p.1 b p.2)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun J0 _ => ?_
    rw [show
        (∑ c : Idx,
            (∏ a : Fin s, gInv (I0 a) (J0 a)) *
              cA I0 * (Γ (J0 b) c * cB (Function.update J0 b c))) =
          ((∏ a : Fin s, gInv (I0 a) (J0 a)) * cA I0) *
            (∑ c : Idx, Γ (J0 b) c * cB (Function.update J0 b c)) from by
        rw [Finset.mul_sum]]
  rw [hL, hR]
  rw [← Equiv.sum_comp (slotSwap (Idx := Idx) (s := s) b)
    (fun p : (Fin s -> Idx) × Idx =>
      (∏ a : Fin s, gInv (I0 a) (p.1 a)) *
        cA I0 * (Γ (p.1 b) p.2 * cB (Function.update p.1 b p.2)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨J0, c⟩ := p
  simp only [slotSwap, Equiv.coe_fn_mk]
  rw [Function.update_self, Function.update_idem]
  rw [Function.update_eq_self]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin s)) _ (Finset.mem_univ b)]
  rw [Function.update_self]
  have hprod :
      (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b,
          gInv (I0 a) (Function.update J0 b c a)) =
        ∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  rw [hprod]
  ring

theorem coordContractDt_eq_neg_christoffelCorrection {s : Nat}
    (gInv Γ : Idx -> Idx -> Real)
    (DU : Idx -> Idx -> Real)
    (cA cB : (Fin s -> Idx) -> Real)
    (hDU : ∀ p q : Idx,
      DU p q =
        - ((∑ c : Idx, Γ c p * gInv c q) + (∑ c : Idx, Γ c q * gInv p c))) :
    coordContractDt gInv DU cA cB =
      - coordContract gInv (christoffelCorrectionComp Γ cA) cB
        - coordContract gInv cA (christoffelCorrectionComp Γ cB) := by
  classical
  have hStep1 :
      coordContractDt gInv DU cA cB =
        - (∑ b : Fin s, ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
            (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
              (∑ c : Idx, Γ c (I0 b) * gInv c (J0 b)) * cA I0 * cB J0) -
          (∑ b : Fin s, ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
            (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
              (∑ c : Idx, Γ c (J0 b) * gInv (I0 b) c) * cA I0 * cB J0) := by
    unfold coordContractDt
    rw [show
        (∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
            (∑ b : Fin s,
                (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
                  DU (I0 b) (J0 b)) * cA I0 * cB J0) =
          ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx, ∑ b : Fin s,
            (- ((∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
                  (∑ c : Idx, Γ c (I0 b) * gInv c (J0 b)) * cA I0 * cB J0) -
              (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
                  (∑ c : Idx, Γ c (J0 b) * gInv (I0 b) c) * cA I0 * cB J0) from by
      refine Finset.sum_congr rfl fun I0 _ => Finset.sum_congr rfl fun J0 _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hDU (I0 b) (J0 b)]
      ring]
    rw [sum_reorder_b_out (fun I0 J0 b =>
      (- ((∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
            (∑ c : Idx, Γ c (I0 b) * gInv c (J0 b)) * cA I0 * cB J0) -
        (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
            (∑ c : Idx, Γ c (J0 b) * gInv (I0 b) c) * cA I0 * cB J0))]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I0 _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  rw [hStep1]
  rw [show
      (∑ b : Fin s, ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
          (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
            (∑ c : Idx, Γ c (I0 b) * gInv c (J0 b)) * cA I0 * cB J0) =
        ∑ b : Fin s, ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
          (∏ a : Fin s, gInv (I0 a) (J0 a)) *
            (∑ c : Idx, Γ (I0 b) c * cA (Function.update I0 b c)) * cB J0 from by
    refine Finset.sum_congr rfl fun b _ => ?_
    exact coordContractDt_firstPart_slot gInv Γ cA cB b]
  rw [show
      (∑ b : Fin s, ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
          (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, gInv (I0 a) (J0 a)) *
            (∑ c : Idx, Γ c (J0 b) * gInv (I0 b) c) * cA I0 * cB J0) =
        ∑ b : Fin s, ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
          (∏ a : Fin s, gInv (I0 a) (J0 a)) *
            cA I0 * (∑ c : Idx, Γ (J0 b) c * cB (Function.update J0 b c)) from by
    refine Finset.sum_congr rfl fun b _ => ?_
    exact coordContractDt_secondPart_slot gInv Γ cA cB b]
  have hContrA :
      coordContract gInv (christoffelCorrectionComp Γ cA) cB =
        ∑ b : Fin s, ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
          (∏ a : Fin s, gInv (I0 a) (J0 a)) *
            (∑ c : Idx, Γ (I0 b) c * cA (Function.update I0 b c)) * cB J0 := by
    unfold coordContract christoffelCorrectionComp
    rw [show
        (∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
            (∏ a : Fin s, gInv (I0 a) (J0 a)) *
              (∑ b : Fin s, ∑ c : Idx, Γ (I0 b) c * cA (Function.update I0 b c)) *
                cB J0) =
          ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx, ∑ b : Fin s,
            (∏ a : Fin s, gInv (I0 a) (J0 a)) *
              (∑ c : Idx, Γ (I0 b) c * cA (Function.update I0 b c)) * cB J0 from by
      refine Finset.sum_congr rfl fun I0 _ => Finset.sum_congr rfl fun J0 _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]]
    rw [sum_reorder_b_out (fun I0 J0 b =>
      (∏ a : Fin s, gInv (I0 a) (J0 a)) *
        (∑ c : Idx, Γ (I0 b) c * cA (Function.update I0 b c)) * cB J0)]
  have hContrB :
      coordContract gInv cA (christoffelCorrectionComp Γ cB) =
        ∑ b : Fin s, ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
          (∏ a : Fin s, gInv (I0 a) (J0 a)) *
            cA I0 * (∑ c : Idx, Γ (J0 b) c * cB (Function.update J0 b c)) := by
    unfold coordContract christoffelCorrectionComp
    rw [show
        (∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
            (∏ a : Fin s, gInv (I0 a) (J0 a)) * cA I0 *
              (∑ b : Fin s, ∑ c : Idx, Γ (J0 b) c * cB (Function.update J0 b c))) =
          ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx, ∑ b : Fin s,
            (∏ a : Fin s, gInv (I0 a) (J0 a)) * cA I0 *
              (∑ c : Idx, Γ (J0 b) c * cB (Function.update J0 b c)) from by
      refine Finset.sum_congr rfl fun I0 _ => Finset.sum_congr rfl fun J0 _ => ?_
      rw [Finset.mul_sum]]
    rw [sum_reorder_b_out (fun I0 J0 b =>
      (∏ a : Fin s, gInv (I0 a) (J0 a)) * cA I0 *
        (∑ c : Idx, Γ (J0 b) c * cB (Function.update J0 b c)))]
  rw [hContrA, hContrB]

end CoordAlgebra

section DirectionalDeriv

variable {Idx : Type*} [Fintype Idx]

open DifferentialGeometry.Tensor.Coordinates (mvfderiv_mul_real
  mvfderiv_finset_sum_real)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem mvfderiv_finset_prod_real
    {ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι -> M -> Real)
    {x : M} (v : TangentSpace I x)
    (hf : ∀ i ∈ t, MDifferentiableAt I 𝓘(Real, Real) (f i) x) :
    mvfderiv (I := I) (fun y : M => ∏ i ∈ t, f i y) x v =
      ∑ i ∈ t, (∏ j ∈ t.erase i, f j x) * mvfderiv (I := I) (f i) x v := by
  classical
  have hmdiff : ∀ t : Finset ι,
      (∀ i ∈ t, MDifferentiableAt I 𝓘(Real, Real) (f i) x) →
        MDifferentiableAt I 𝓘(Real, Real) (fun y : M => ∏ i ∈ t, f i y) x := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        intro _
        simp only [Finset.prod_empty]
        exact mdifferentiableAt_const
    | insert i t hit ih =>
        intro ht
        have hsplit : (fun y : M => ∏ j ∈ insert i t, f j y) =
            fun y : M => f i y * ∏ j ∈ t, f j y := by
          funext y; rw [Finset.prod_insert hit]
        rw [hsplit]
        exact (ht i (Finset.mem_insert_self i t)).mul
          (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      rw [mvfderiv_const]
      rfl
  | insert i t hit ih =>
      have hfi : MDifferentiableAt I 𝓘(Real, Real) (f i) x :=
        hf i (Finset.mem_insert_self i t)
      have hft : ∀ j ∈ t, MDifferentiableAt I 𝓘(Real, Real) (f j) x :=
        fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hprodt : MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => ∏ j ∈ t, f j y) x := hmdiff t hft
      have hsplit :
          (fun y : M => ∏ j ∈ insert i t, f j y) =
            fun y : M => f i y * ∏ j ∈ t, f j y := by
        funext y; rw [Finset.prod_insert hit]
      rw [hsplit, mvfderiv_mul_real (I := I) v hfi hprodt, ih hft]
      rw [Finset.sum_insert hit]
      rw [Finset.erase_insert hit]
      have hother :
          (∑ j ∈ t, (∏ k ∈ (insert i t).erase j, f k x) *
              mvfderiv (I := I) (f j) x v) =
            f i x *
              ∑ j ∈ t, (∏ k ∈ t.erase j, f k x) * mvfderiv (I := I) (f j) x v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := fun h => hit (h ▸ hj)
        rw [Finset.erase_insert_of_ne hji.symm, Finset.prod_insert]
        · ring
        · exact fun h => hit (Finset.mem_of_mem_erase h)
      rw [hother]
      ring

omit [Fintype Idx] in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem mvfderiv_coordContract_summand {s : Nat}
    (U : M -> Idx -> Idx -> Real)
    (cA cB : M -> (Fin s -> Idx) -> Real)
    {x : M} (v : TangentSpace I x) (I0 J0 : Fin s -> Idx)
    (hU : ∀ i j : Idx, MDifferentiableAt I 𝓘(Real, Real) (fun y : M => U y i j) x)
    (hcA : MDifferentiableAt I 𝓘(Real, Real) (fun y : M => cA y I0) x)
    (hcB : MDifferentiableAt I 𝓘(Real, Real) (fun y : M => cB y J0) x) :
    mvfderiv (I := I)
        (fun y : M => (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) x v =
      (∑ b : Fin s,
          (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, U x (I0 a) (J0 a)) *
            mvfderiv (I := I) (fun y => U y (I0 b) (J0 b)) x v) *
          cA x I0 * cB x J0 +
        ((∏ a : Fin s, U x (I0 a) (J0 a)) *
            mvfderiv (I := I) (fun y => cA y I0) x v * cB x J0 +
          (∏ a : Fin s, U x (I0 a) (J0 a)) * cA x I0 *
            mvfderiv (I := I) (fun y => cB y J0) x v) := by
  classical
  have hprodU : MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => ∏ a : Fin s, U y (I0 a) (J0 a)) x := by
    have := MDifferentiableAt.prod (I := I) (𝕜 := Real)
      (f := fun a => fun y : M => U y (I0 a) (J0 a))
      (t := (Finset.univ : Finset (Fin s))) (z := x)
      (fun a _ => hU (I0 a) (J0 a))
    simpa [Finset.prod_fn] using this
  have hAB : MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0) x := hprodU.mul hcA
  rw [mvfderiv_mul_real (I := I) v hAB hcB]
  rw [mvfderiv_mul_real (I := I) v hprodU hcA]
  rw [mvfderiv_finset_prod_real (Finset.univ : Finset (Fin s))
    (fun a y => U y (I0 a) (J0 a)) v (fun a _ => hU (I0 a) (J0 a))]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem mvfderiv_coordContract {s : Nat}
    (U : M -> Idx -> Idx -> Real)
    (cA cB : M -> (Fin s -> Idx) -> Real)
    {x : M} (v : TangentSpace I x)
    (hU : ∀ i j : Idx, MDifferentiableAt I 𝓘(Real, Real) (fun y : M => U y i j) x)
    (hcA : ∀ I0 : Fin s -> Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => cA y I0) x)
    (hcB : ∀ J0 : Fin s -> Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => cB y J0) x) :
    mvfderiv (I := I)
        (fun y : M => coordContract (U y) (cA y) (cB y)) x v =
      coordContractDt (U x) (fun i j => mvfderiv (I := I) (fun y => U y i j) x v)
          (cA x) (cB x) +
        coordContract (U x)
          (fun I0 => mvfderiv (I := I) (fun y => cA y I0) x v) (cB x) +
        coordContract (U x) (cA x)
          (fun J0 => mvfderiv (I := I) (fun y => cB y J0) x v) := by
  classical
  have hprodU : ∀ (I0 J0 : Fin s -> Idx),
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => ∏ a : Fin s, U y (I0 a) (J0 a)) x := by
    intro I0 J0
    have := MDifferentiableAt.prod (I := I) (𝕜 := Real)
      (f := fun a => fun y : M => U y (I0 a) (J0 a))
      (t := (Finset.univ : Finset (Fin s))) (z := x)
      (fun a _ => hU (I0 a) (J0 a))
    simpa [Finset.prod_fn] using this
  have hGmdiff : ∀ I0 J0 : Fin s -> Idx,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) x :=
    fun I0 J0 => ((hprodU I0 J0).mul (hcA I0)).mul (hcB J0)
  have hG1mdiff : ∀ I0 : Fin s -> Idx,
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => ∑ J0 : Fin s -> Idx,
          (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) x := by
    intro I0
    have hsum := DifferentialGeometry.Tensor.Coordinates.mdiffAt_finset_sum_real
      (I := I) (x := x) (t := (Finset.univ : Finset (Fin s -> Idx)))
      (fun J0 => fun y : M => (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0)
      (fun J0 _ => hGmdiff I0 J0)
    have heqfun :
        (Finset.univ : Finset (Fin s -> Idx)).sum
            (fun J0 => fun y : M =>
              (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) =
          fun y : M => ∑ J0 : Fin s -> Idx,
            (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0 := by
      funext y; rw [Finset.sum_apply]
    rwa [heqfun] at hsum
  rw [show
      (fun y : M => coordContract (U y) (cA y) (cB y)) =
        fun y : M => ∑ I0 : Fin s -> Idx,
          (∑ J0 : Fin s -> Idx,
            (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) from by
    funext y; rfl]
  rw [DifferentialGeometry.mvfderiv_finset_sum_apply
    (I := I) (Finset.univ : Finset (Fin s -> Idx))
    (fun I0 y => ∑ J0 : Fin s -> Idx,
      (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) v
    (fun I0 _ => hG1mdiff I0)]
  rw [show
      (∑ I0 : Fin s -> Idx,
          mvfderiv (I := I)
            (fun y : M => ∑ J0 : Fin s -> Idx,
              (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) x v) =
        ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
          ((∑ b : Fin s,
              (∏ a ∈ (Finset.univ : Finset (Fin s)).erase b, U x (I0 a) (J0 a)) *
                mvfderiv (I := I) (fun y => U y (I0 b) (J0 b)) x v) *
              cA x I0 * cB x J0 +
            ((∏ a : Fin s, U x (I0 a) (J0 a)) *
                mvfderiv (I := I) (fun y => cA y I0) x v * cB x J0 +
              (∏ a : Fin s, U x (I0 a) (J0 a)) * cA x I0 *
                mvfderiv (I := I) (fun y => cB y J0) x v)) from by
    refine Finset.sum_congr rfl fun I0 _ => ?_
    rw [DifferentialGeometry.mvfderiv_finset_sum_apply
      (I := I) (Finset.univ : Finset (Fin s -> Idx))
      (fun J0 y => (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) v
      (fun J0 _ => hGmdiff I0 J0)]
    refine Finset.sum_congr rfl fun J0 _ => ?_
    exact mvfderiv_coordContract_summand U cA cB v I0 J0 hU (hcA I0) (hcB J0)]
  unfold coordContractDt coordContract
  simp only [Finset.sum_add_distrib]
  rw [← add_assoc]

end DirectionalDeriv

section Leibniz

open DifferentialGeometry.Tensor.Coordinates

theorem inner0S_nabla {s : Nat}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) :
    mvfderiv (I := I)
        (fun y : M => inner0S (I := I) g y s (A y) (B y)) x (X x) =
      inner0S (I := I) g x s
        (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X A x) (B x) +
        inner0S (I := I) g x s (A x)
          (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X B x) := by
  classical
  set Idx : Type := DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E
    with hIdx
  set frame : Idx -> (y : M) -> TangentSpace I y :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x with hframe
  set U : M -> Idx -> Idx -> Real :=
    fun y i j =>
      DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
        (I := I) g x i j (extChartAt I x y) with hU
  set cA : M -> (Fin s -> Idx) -> Real :=
    fun y I0 => A y (fun a => frame (I0 a) y) with hcAdef
  set cB : M -> (Fin s -> Idx) -> Real :=
    fun y J0 => B y (fun a => frame (J0 a) y) with hcBdef
  have hx : x ∈ DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_mem (I := I) x
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    simpa using (inferInstance : IsManifold I (∞ : WithTop ℕ∞) M)
  have hUmdiff : ∀ i j : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => U y i j) x := by
    intro i j
    simpa [U, Idx] using
      DifferentialGeometry.Tensor.Coordinates.gInvComp_mdiffAt (I := I) g x i j
  have hcAmdiff : ∀ I0 : Fin s -> Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => cA y I0) x := by
    intro I0
    have h := DifferentialGeometry.Tensor.Coordinates.tensor0S_eval_coordinateFrame_contMDiffAt
      (I := I) (𝕜 := Real) A x I0
    exact h.mdifferentiableAt (by simp)
  have hcBmdiff : ∀ J0 : Fin s -> Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => cB y J0) x := by
    intro J0
    have h := DifferentialGeometry.Tensor.Coordinates.tensor0S_eval_coordinateFrame_contMDiffAt
      (I := I) (𝕜 := Real) B x J0
    exact h.mdifferentiableAt (by simp)
  set Γ : Idx -> Idx -> Real :=
    fun p q =>
      DifferentialGeometry.Tensor.Coordinates.christoffelAlongInFrame cov
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x)
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_isLocalFrame_one (I := I) x)
        x (X x) p q with hΓ
  have hDU : ∀ p q : Idx,
      mvfderiv (I := I) (fun y => U y p q) x (X x) =
        - ((∑ c : Idx, Γ c p * U x c q) + (∑ c : Idx, Γ c q * U x p c)) := by
    intro p q
    have hzero := DifferentialGeometry.Tensor.Coordinates.gInvCovZeroAt
      (I := I) g cov X hmc x p q
    unfold DifferentialGeometry.Tensor.Coordinates.inverseMetricCovDerivForMetricCompAlongInFrame
      at hzero
    have hzero' :
        mvfderiv (I := I) (fun y => U y p q) x (X x) +
          (∑ c : Idx, Γ c p * U x c q) +
          (∑ c : Idx, Γ c q * U x p c) = 0 := by
      simpa [U, Γ, hframe, Idx] using hzero
    linarith
  have hlocal :
      (fun y : M => inner0S (I := I) g y s (A y) (B y)) =ᶠ[𝓝 x]
        fun y : M => coordContract (U y) (cA y) (cB y) := by
    filter_upwards
      [(DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet_open (I := I) x).mem_nhds hx]
      with y hy
    rw [inner0S_eq_coord (I := I) g y s
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x hy)
      (U y) (DifferentialGeometry.Tensor.Coordinates.gInvBasisAt (I := I) g x hy)
      (A y) (B y)]
    rw [← coordContract_eq_coordInner0S (I := I) (U y) (A y) (B y)
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x hy)]
    refine congrArg₂ (fun f h => coordContract (U y) f h) ?_ ?_
    · funext I0
      simp only [tensor0SComponent, cA, frame]
      refine congrArg (fun w => A y w) ?_
      funext a
      rw [DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply]
    · funext J0
      simp only [tensor0SComponent, cB, frame]
      refine congrArg (fun w => B y w) ?_
      funext a
      rw [DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply]
  rw [DifferentialGeometry.Tensor.Coordinates.deriv_congr_nhds (I := I) (x := x) (X x) hlocal]
  rw [mvfderiv_coordContract U cA cB (X x) hUmdiff hcAmdiff hcBmdiff]
  rw [show
      coordContractDt (U x) (fun i j => mvfderiv (I := I) (fun y => U y i j) x (X x))
          (cA x) (cB x) =
        coordContractDt (U x) (fun i j =>
            - ((∑ c : Idx, Γ c i * U x c j) + (∑ c : Idx, Γ c j * U x i c)))
          (cA x) (cB x) from by
    refine congrArg (fun D => coordContractDt (U x) D (cA x) (cB x)) ?_
    funext i j; exact hDU i j]
  rw [coordContractDt_eq_neg_christoffelCorrection (U x) Γ
    (fun i j => - ((∑ c : Idx, Γ c i * U x c j) + (∑ c : Idx, Γ c j * U x i c)))
    (cA x) (cB x) (fun p q => rfl)]
  have hcompA : ∀ I0 : Fin s -> Idx,
      mvfderiv (I := I) (fun y => cA y I0) x (X x) -
          christoffelCorrectionComp Γ (cA x) I0 =
        tensor0SComponent (I := I)
          (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X A x)
          (fun i => frame i x) I0 := by
    intro I0
    have hnab := DifferentialGeometry.Tensor.Coordinates.nabla0S_coordFrame_slots_of_smooth
      (I := I) (𝕜 := Real) cov X A x I0
    have hDcA :
        mvfderiv (I := I) (fun y => cA y I0) x (X x) =
          DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I)
            (fun y => X y) x (fun y => A y) I0 := by
      rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv]
      rfl
    have hRHS :
        tensor0SComponent (I := I)
            (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X A x)
            (fun i => frame i x) I0 =
          DifferentialGeometry.Tensor.Coordinates.coordComponent0SAt (I := I)
            (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X A x) I0 := by
      rw [DifferentialGeometry.Tensor.Coordinates.coordComponent0SAt_apply,
        tensor0SComponent]
      refine congrArg
        (fun w => (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X A x) w) ?_
      funext a
      rw [DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_toBasis_apply]
    rw [hRHS, hnab, hDcA]
    congr 1
    simp only [christoffelCorrectionComp, hΓ]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [DifferentialGeometry.Tensor.Coordinates.coordComponent0SAt_apply]
    refine congrArg (fun w => (A x) w) ?_
    funext c
    rw [DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_toBasis_apply]
  have hcompB : ∀ J0 : Fin s -> Idx,
      mvfderiv (I := I) (fun y => cB y J0) x (X x) -
          christoffelCorrectionComp Γ (cB x) J0 =
        tensor0SComponent (I := I)
          (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X B x)
          (fun i => frame i x) J0 := by
    intro J0
    have hnab := DifferentialGeometry.Tensor.Coordinates.nabla0S_coordFrame_slots_of_smooth
      (I := I) (𝕜 := Real) cov X B x J0
    have hDcB :
        mvfderiv (I := I) (fun y => cB y J0) x (X x) =
          DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I)
            (fun y => X y) x (fun y => B y) J0 := by
      rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv]
      rfl
    have hRHS :
        tensor0SComponent (I := I)
            (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X B x)
            (fun i => frame i x) J0 =
          DifferentialGeometry.Tensor.Coordinates.coordComponent0SAt (I := I)
            (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X B x) J0 := by
      rw [DifferentialGeometry.Tensor.Coordinates.coordComponent0SAt_apply,
        tensor0SComponent]
      refine congrArg
        (fun w => (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X B x) w) ?_
      funext a
      rw [DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_toBasis_apply]
    rw [hRHS, hnab, hDcB]
    congr 1
    simp only [christoffelCorrectionComp, hΓ]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [DifferentialGeometry.Tensor.Coordinates.coordComponent0SAt_apply]
    refine congrArg (fun w => (B x) w) ?_
    funext c
    rw [DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_toBasis_apply]
  have hbasis : ∀ (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
      (S : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x),
      coordContract (U x)
          (fun I0 => tensor0SComponent (I := I) T (fun i => frame i x) I0)
          (fun J0 => tensor0SComponent (I := I) S (fun i => frame i x) J0) =
        inner0S (I := I) g x s T S := by
    intro T S
    rw [show (fun i => frame i x) =
        ⇑(DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x hx) from by
      funext i
      rw [DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply]]
    rw [coordContract_eq_coordInner0S (I := I) (U x) T S
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x hx)]
    rw [← inner0S_eq_coord (I := I) g x s
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x hx)
      (U x) (DifferentialGeometry.Tensor.Coordinates.gInvBasisAt (I := I) g x hx) T S]
  have hgroupA :
      coordContract (U x)
            (fun I0 => mvfderiv (I := I) (fun y => cA y I0) x (X x)) (cB x) -
          coordContract (U x) (christoffelCorrectionComp Γ (cA x)) (cB x) =
        inner0S (I := I) g x s
          (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X A x) (B x) := by
    rw [← coordContract_sub_left]
    rw [show
        (fun I0 => mvfderiv (I := I) (fun y => cA y I0) x (X x) -
            christoffelCorrectionComp Γ (cA x) I0) =
          fun I0 => tensor0SComponent (I := I)
            (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X A x)
            (fun i => frame i x) I0 from funext hcompA]
    rw [show (cB x) =
        fun J0 => tensor0SComponent (I := I) (B x) (fun i => frame i x) J0 from rfl]
    exact hbasis (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X A x) (B x)
  have hgroupB :
      coordContract (U x) (cA x)
            (fun J0 => mvfderiv (I := I) (fun y => cB y J0) x (X x)) -
          coordContract (U x) (cA x) (christoffelCorrectionComp Γ (cB x)) =
        inner0S (I := I) g x s (A x)
          (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X B x) := by
    rw [← coordContract_sub_right]
    rw [show
        (fun J0 => mvfderiv (I := I) (fun y => cB y J0) x (X x) -
            christoffelCorrectionComp Γ (cB x) J0) =
          fun J0 => tensor0SComponent (I := I)
            (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X B x)
            (fun i => frame i x) J0 from funext hcompB]
    rw [show (cA x) =
        fun I0 => tensor0SComponent (I := I) (A x) (fun i => frame i x) I0 from rfl]
    exact hbasis (A x) (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X B x)
  linarith [hgroupA, hgroupB]

theorem normSq0S_nabla {s : Nat}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) :
    mvfderiv (I := I)
        (fun y : M => normSq0S (I := I) g y s (T y)) x (X x) =
      2 * inner0S (I := I) g x s
        (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X T x) (T x) := by
  have hL := inner0S_nabla (I := I) cov g hmc T T X x
  have hnorm :
      (fun y : M => normSq0S (I := I) g y s (T y)) =
        fun y : M => inner0S (I := I) g y s (T y) (T y) := by
    funext y; rw [normSq0S_eq_inner]
  rw [hnorm, hL]
  rw [inner0S_symm (I := I) g x (T x)
    (nabla0SFun (E := E) (H := H) (I := I) (M := M) s cov X T x)]
  ring

end Leibniz

end

end Tensor0SBundle
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Metric/TensorInner/FiberMetric/Tensor0SInnerLeibniz.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/Bochner/Tensor/Norm/Decomposition.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

namespace DifferentialGeometry
namespace Tensor0SBundle

noncomputable section

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Coord

variable {Idx : Type*} [Fintype Idx]

def freezeFirst2Comp {s : Nat}
    (H2 : (Fin (s + 2) -> Idx) -> Real) (i j : Idx) :
    (Fin s -> Idx) -> Real :=
  fun J0 => H2 (Fin.cons i (Fin.cons j J0))

def freezeFirst1Comp {s : Nat}
    (H1 : (Fin (s + 1) -> Idx) -> Real) (i : Idx) :
    (Fin s -> Idx) -> Real :=
  fun J0 => H1 (Fin.cons i J0)

def traceFirst2Comp {s : Nat}
    (gInv : Idx -> Idx -> Real)
    (H2 : (Fin (s + 2) -> Idx) -> Real) :
    (Fin s -> Idx) -> Real :=
  fun J0 => ∑ i : Idx, ∑ j : Idx, gInv i j * H2 (Fin.cons i (Fin.cons j J0))

theorem sum_fin_cons {s : Nat} {A : Type*} [AddCommMonoid A]
    (F : (Fin (s + 1) -> Idx) -> A) :
    (∑ K : Fin (s + 1) -> Idx, F K) =
      ∑ i : Idx, ∑ K' : Fin s -> Idx, F (Fin.cons i K') := by
  classical
  rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => Idx)).symm
      F (fun p : Idx × (Fin s -> Idx) => F (Fin.cons p.1 p.2))]
  · rw [Fintype.sum_prod_type]
  · intro K
    congr 1
    exact (Fin.cons_self_tail K).symm

theorem sum_comm_blocks {s : Nat} {A : Type*} [AddCommMonoid A]
    (F : Idx -> Idx -> (Fin s -> Idx) -> (Fin s -> Idx) -> A) :
    (∑ i : Idx, ∑ j : Idx, ∑ p : Fin s -> Idx, ∑ q : Fin s -> Idx, F i j p q) =
      ∑ p : Fin s -> Idx, ∑ q : Fin s -> Idx, ∑ i : Idx, ∑ j : Idx, F i j p q := by
  classical
  rw [show
      (∑ i : Idx, ∑ j : Idx, ∑ p : Fin s -> Idx, ∑ q : Fin s -> Idx, F i j p q) =
        ∑ ij : Idx × Idx, ∑ pq : (Fin s -> Idx) × (Fin s -> Idx),
          F ij.1 ij.2 pq.1 pq.2 from by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]]
  rw [Finset.sum_comm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type]

theorem sum_fin_cons2 {s : Nat} {A : Type*} [AddCommMonoid A]
    (F : (Fin (s + 1) -> Idx) -> (Fin (s + 1) -> Idx) -> A) :
    (∑ K : Fin (s + 1) -> Idx, ∑ L : Fin (s + 1) -> Idx, F K L) =
      ∑ i : Idx, ∑ K' : Fin s -> Idx, ∑ j : Idx, ∑ L' : Fin s -> Idx,
        F (Fin.cons i K') (Fin.cons j L') := by
  rw [sum_fin_cons (fun K : Fin (s + 1) -> Idx =>
    ∑ L : Fin (s + 1) -> Idx, F K L)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun K' _ => ?_
  rw [sum_fin_cons (fun L : Fin (s + 1) -> Idx => F (Fin.cons i K') L)]

theorem sum_trace_coordContract_rough {s : Nat}
    (gInv : Idx -> Idx -> Real)
    (H2 : (Fin (s + 2) -> Idx) -> Real)
    (cT : (Fin s -> Idx) -> Real) :
    (∑ i : Idx, ∑ j : Idx,
        gInv i j *
          coordContract (s := s) gInv (freezeFirst2Comp H2 i j) cT) =
      coordContract (s := s) gInv (traceFirst2Comp gInv H2) cT := by
  classical
  unfold coordContract traceFirst2Comp freezeFirst2Comp
  trans (∑ i : Idx, ∑ j : Idx, ∑ I0 : Fin s -> Idx, ∑ J0 : Fin s -> Idx,
      gInv i j *
        ((∏ a : Fin s, gInv (I0 a) (J0 a)) *
            H2 (Fin.cons i (Fin.cons j I0)) * cT J0))
  · simp_rw [Finset.mul_sum]
  · rw [sum_comm_blocks (fun i j I0 J0 =>
      gInv i j *
        ((∏ a : Fin s, gInv (I0 a) (J0 a)) *
            H2 (Fin.cons i (Fin.cons j I0)) * cT J0))]
    refine Finset.sum_congr rfl fun I0 _ => Finset.sum_congr rfl fun J0 _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem sum_trace_coordContract_nabla {s : Nat}
    (gInv : Idx -> Idx -> Real)
    (H1 : (Fin (s + 1) -> Idx) -> Real) :
    (∑ i : Idx, ∑ j : Idx,
        gInv i j *
          coordContract (s := s) gInv
            (freezeFirst1Comp H1 i) (freezeFirst1Comp H1 j)) =
      coordContract (s := s + 1) gInv H1 H1 := by
  classical
  symm
  unfold coordContract freezeFirst1Comp
  rw [sum_fin_cons2 (fun K L : Fin (s + 1) -> Idx =>
    (∏ a : Fin (s + 1), gInv (K a) (L a)) * H1 K * H1 L)]
  simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun K' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun L' _ => ?_
  ring

end Coord

section Intrinsic

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]



omit [Fintype Idx] [DecidableEq Idx] in
omit [FiniteDimensional ℝ E] in
private theorem tensor0S_curry_comp {s : Nat} {x : M}
    (nablaT : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (i : Idx) (J0 : Fin s -> Idx) :
    tensor0SComponent (I := I)
        (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x nablaT (basis i))
        (fun k => basis k) J0 =
      freezeFirst1Comp (s := s)
        (fun K0 => tensor0SComponent (I := I) nablaT (fun k => basis k) K0) i J0 := by
  unfold tensor0SComponent freezeFirst1Comp
  rw [tensor0S_curry_apply_cons (I := I) s nablaT (basis i) (fun a => basis (J0 a))]
  congr 1
  funext a
  refine Fin.cases ?_ (fun b => ?_) a
  · rfl
  · rfl

omit [Fintype Idx] [DecidableEq Idx] in
omit [FiniteDimensional ℝ E] in
private theorem freezeFirstTwoArgs0S_comp {s : Nat} {x : M}
    (nabla2T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (i j : Idx) (J0 : Fin s -> Idx) :
    tensor0SComponent (I := I)
        (freezeFirstTwoArgs0S (I := I) nabla2T (basis i) (basis j))
        (fun k => basis k) J0 =
      freezeFirst2Comp (s := s)
        (fun K0 => tensor0SComponent (I := I) nabla2T (fun k => basis k) K0)
        i j J0 := by
  unfold tensor0SComponent freezeFirst2Comp
  rw [freezeFirstTwoArgs0S_apply (I := I) nabla2T (basis i) (basis j)
    (fun a => basis (J0 a))]
  congr 1
  funext a
  refine Fin.cases ?_ (fun b => ?_) a
  · rfl
  · refine Fin.cases ?_ (fun c => ?_) b
    · rfl
    · rfl

omit [DecidableEq Idx] in
omit [FiniteDimensional ℝ E] in
private theorem metricTrace0S2TensorInBasis_comp {s : Nat} {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (nabla2T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (J0 : Fin s -> Idx) :
    tensor0SComponent (I := I)
        (metricTrace0S2TensorInBasis (I := I) basis gInv nabla2T)
        (fun k => basis k) J0 =
      traceFirst2Comp (s := s) gInv
        (fun K0 => tensor0SComponent (I := I) nabla2T (fun k => basis k) K0) J0 := by
  unfold tensor0SComponent traceFirst2Comp
  rw [metricTrace0S2TensorInBasis_apply (I := I) basis gInv nabla2T
    (fun k => basis (J0 k))]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  beta_reduce
  congr 1
  funext a
  refine Fin.cases ?_ (fun b => ?_) a
  · rfl
  · refine Fin.cases ?_ (fun c => ?_) b
    · rfl
    · rfl

def TensorNormHessianProductInBasis {s : Nat} {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (nablaT : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) x)
    (nabla2T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (normSecond : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 x) : Prop :=
  ∀ i j : Idx,
    normSecond (vec2 (I := I) (basis i) (basis j)) =
      (2 : Real) *
        (coordInner0S (I := I) (x := x) s gInv
            (freezeFirstTwoArgs0S (I := I) nabla2T (basis i) (basis j)) T basis +
          coordInner0S (I := I) (x := x) s gInv
            (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x nablaT (basis i))
            (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x nablaT (basis j))
            basis)

omit [DecidableEq Idx] in
omit [FiniteDimensional ℝ E] in
theorem tensorNormBochnerSplit_coord {s : Nat} {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (nablaT : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) x)
    (nabla2T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (normSecond : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 x)
    (hprod : TensorNormHessianProductInBasis (I := I) basis gInv T nablaT nabla2T
      normSecond) :
    metricTrace0S2InBasis (I := I) basis gInv normSecond Fin.elim0 =
      2 * coordInner0S (I := I) (x := x) s gInv
            (metricTrace0S2TensorInBasis (I := I) basis gInv nabla2T) T basis +
        2 * coordInner0S (I := I) (x := x) (s + 1) gInv nablaT nablaT basis := by
  classical
  set cT : (Fin s -> Idx) -> Real :=
    fun J0 => tensor0SComponent (I := I) T (fun k => basis k) J0 with hcT
  set cH1 : (Fin (s + 1) -> Idx) -> Real :=
    fun J0 => tensor0SComponent (I := I) nablaT (fun k => basis k) J0 with hcH1
  set cH2 : (Fin (s + 2) -> Idx) -> Real :=
    fun J0 => tensor0SComponent (I := I) nabla2T (fun k => basis k) J0 with hcH2
  have hexpand :
      metricTrace0S2InBasis (I := I) basis gInv normSecond Fin.elim0 =
        ∑ i : Idx, ∑ j : Idx,
          gInv i j *
            ((2 : Real) *
              (coordContract (s := s) gInv (freezeFirst2Comp cH2 i j) cT +
                coordContract (s := s) gInv
                  (freezeFirst1Comp cH1 i)
                  (freezeFirst1Comp cH1 j))) := by
    unfold metricTrace0S2InBasis
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hinput :
        normSecond (metricTraceInput (I := I) (basis i) (basis j) Fin.elim0) =
          normSecond (vec2 (I := I) (basis i) (basis j)) := by
      congr 1
      funext a
      fin_cases a
      · simp [metricTraceInput, vec2,
          DifferentialGeometry.Geometry.Curvature.vec2]
      · rfl
    rw [hinput, hprod i j]
    have hRough :
        coordInner0S (I := I) (x := x) s gInv
            (freezeFirstTwoArgs0S (I := I) nabla2T (basis i) (basis j)) T basis =
          coordContract (s := s) gInv (freezeFirst2Comp cH2 i j) cT := by
      rw [← coordContract_eq_coordInner0S (I := I) gInv
        (freezeFirstTwoArgs0S (I := I) nabla2T (basis i) (basis j)) T basis]
      refine congrArg (fun f => coordContract (s := s) gInv f cT) ?_
      funext K0
      rw [freezeFirstTwoArgs0S_comp (I := I) nabla2T basis i j K0]
    have hNab :
        coordInner0S (I := I) (x := x) s gInv
            (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x nablaT (basis i))
            (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x nablaT (basis j))
            basis =
          coordContract (s := s) gInv
            (freezeFirst1Comp cH1 i) (freezeFirst1Comp cH1 j) := by
      rw [← coordContract_eq_coordInner0S (I := I) gInv
        (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x nablaT (basis i))
        (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x nablaT (basis j)) basis]
      refine congrArg₂ (fun f g => coordContract (s := s) gInv f g) ?_ ?_
      · funext K0; rw [tensor0S_curry_comp (I := I) nablaT basis i K0]
      · funext K0; rw [tensor0S_curry_comp (I := I) nablaT basis j K0]
    rw [hRough, hNab]
  rw [hexpand]
  have hsplit :
      (∑ i : Idx, ∑ j : Idx,
          gInv i j *
            ((2 : Real) *
              (coordContract (s := s) gInv (freezeFirst2Comp cH2 i j) cT +
                coordContract (s := s) gInv
                  (freezeFirst1Comp cH1 i)
                  (freezeFirst1Comp cH1 j)))) =
        2 *
            (∑ i : Idx, ∑ j : Idx,
              gInv i j *
                coordContract (s := s) gInv (freezeFirst2Comp cH2 i j) cT) +
          2 *
            (∑ i : Idx, ∑ j : Idx,
              gInv i j *
                coordContract (s := s) gInv
                  (freezeFirst1Comp cH1 i)
                  (freezeFirst1Comp cH1 j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit]
  rw [sum_trace_coordContract_rough gInv cH2 cT]
  rw [sum_trace_coordContract_nabla gInv cH1]
  have hRL :
      coordContract (s := s) gInv (traceFirst2Comp gInv cH2) cT =
        coordInner0S (I := I) (x := x) s gInv
          (metricTrace0S2TensorInBasis (I := I) basis gInv nabla2T) T basis := by
    rw [← coordContract_eq_coordInner0S (I := I) gInv
      (metricTrace0S2TensorInBasis (I := I) basis gInv nabla2T) T basis]
    refine congrArg (fun f => coordContract (s := s) gInv f cT) ?_
    funext J0
    rw [metricTrace0S2TensorInBasis_comp (I := I) basis gInv nabla2T J0]
  have hNN :
      coordContract (s := s + 1) gInv cH1 cH1 =
        coordInner0S (I := I) (x := x) (s + 1) gInv nablaT nablaT basis := by
    rw [hcH1]
    exact coordContract_eq_coordInner0S (I := I) gInv nablaT nablaT basis
  rw [hRL, hNN]

theorem tensorNormBochnerSplit {s : Nat} {x : M}
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (nablaT : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) x)
    (nabla2T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (normSecond : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      2 x)
    (hprod : TensorNormHessianProductInBasis (I := I) basis gInv T nablaT nabla2T
      normSecond) :
    metricTrace0S2InBasis (I := I) basis gInv normSecond Fin.elim0 =
      2 * inner0S (I := I) g x s
            (metricTrace0S2TensorInBasis (I := I) basis gInv nabla2T) T +
        2 * normSq0S (I := I) g x (s + 1) nablaT := by
  rw [tensorNormBochnerSplit_coord (I := I) basis gInv T nablaT nabla2T normSecond
    hprod]
  rw [← inner0S_eq_coord (I := I) g x s basis gInv hinv
      (metricTrace0S2TensorInBasis (I := I) basis gInv nabla2T) T,
    ← normSq0S_eq_coord (I := I) g x (s + 1) basis gInv hinv nablaT]

end Intrinsic

end

end Tensor0SBundle
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Bochner/Tensor/Norm/Decomposition.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/Bochner/Tensor/Norm/Product.lean ======
section

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry
namespace Tensor0SBundle

noncomputable section

open scoped Manifold ContDiff BigOperators Topology

open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

private local instance tensor0SModelNormedSpace_local {s : ℕ} :
    NormedSpace ℝ (Tensor0SModel s ℝ E) :=
  Tensor0SBundle.tensor0SModelNormedSpace (𝕜 := Real) (E := E) s

private local instance tensor0SModelNormedAddCommGroup_local {s : ℕ} :
    NormedAddCommGroup (Tensor0SModel s ℝ E) := inferInstance

noncomputable def partialEval0SField {s : ℕ}
    (nablaT : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s :=
  (ContMDiffSection.mk
      (fun y : M => Tensor0SPartialEval.tensor0SPartialEval I M
        (fun b => nablaT b) (fun b => Y b) y)
      (Tensor0SPartialEval.contMDiff_tensor0SPartialEval (I := I) (M := M) (s := s)
        (T := fun b => nablaT b) nablaT.contMDiff (Y := fun b => Y b) Y.contMDiff) :
    letI := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s
    Cₛ^∞⟮I; Tensor0SModel s Real E, (fun x : M => Tensor0SSpace s I x)⟯)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem partialEval0SField_apply {s : ℕ}
    (nablaT : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (y : M) :
    partialEval0SField (I := I) nablaT Y y =
      tensor0SCurry (I := I) (𝕜 := Real) (M := M) s y (nablaT y) (Y y) := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem inner0S_mdiff {s : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x : M) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => inner0S (I := I) g y s (A y) (B y)) x := by
  classical
  set Idx : Type := DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E
    with hIdx
  set frame : Idx -> (y : M) -> TangentSpace I y :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt (I := I) x with hframe
  set U : M -> Idx -> Idx -> Real :=
    fun y i j =>
      DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
        (I := I) g x i j (extChartAt I x y) with hU
  set cA : M -> (Fin s -> Idx) -> Real :=
    fun y I0 => A y (fun a => frame (I0 a) y) with hcAdef
  set cB : M -> (Fin s -> Idx) -> Real :=
    fun y J0 => B y (fun a => frame (J0 a) y) with hcBdef
  have hx : x ∈ DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet (I := I) x :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_mem (I := I) x
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := inferInstance
  have hUmdiff : ∀ i j : Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => U y i j) x := by
    intro i j
    simpa [U, Idx] using
      DifferentialGeometry.Tensor.Coordinates.gInvComp_mdiffAt (I := I) g x i j
  have hcAmdiff : ∀ I0 : Fin s -> Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => cA y I0) x := by
    intro I0
    have h := DifferentialGeometry.Tensor.Coordinates.tensor0S_eval_coordinateFrame_contMDiffAt
      (I := I) (𝕜 := Real) A x I0
    exact h.mdifferentiableAt (by simp)
  have hcBmdiff : ∀ J0 : Fin s -> Idx,
      MDifferentiableAt I 𝓘(Real, Real) (fun y : M => cB y J0) x := by
    intro J0
    have h := DifferentialGeometry.Tensor.Coordinates.tensor0S_eval_coordinateFrame_contMDiffAt
      (I := I) (𝕜 := Real) B x J0
    exact h.mdifferentiableAt (by simp)
  have hlocal :
      (fun y : M => inner0S (I := I) g y s (A y) (B y)) =ᶠ[𝓝 x]
        fun y : M => coordContract (U y) (cA y) (cB y) := by
    filter_upwards
      [(DifferentialGeometry.Tensor.Coordinates.coordinateFrameSet_open (I := I) x).mem_nhds hx]
      with y hy
    rw [inner0S_eq_coord (I := I) g y s
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x hy)
      (U y) (DifferentialGeometry.Tensor.Coordinates.gInvBasisAt (I := I) g x hy)
      (A y) (B y)]
    rw [← coordContract_eq_coordInner0S (I := I) (U y) (A y) (B y)
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtBasis (I := I) x hy)]
    refine congrArg₂ (fun f h => coordContract (U y) f h) ?_ ?_
    · funext I0
      simp only [tensor0SComponent, cA, frame]
      refine congrArg (fun w => A y w) ?_
      funext a
      rw [DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply]
    · funext J0
      simp only [tensor0SComponent, cB, frame]
      refine congrArg (fun w => B y w) ?_
      funext a
      rw [DifferentialGeometry.Tensor.Coordinates.coordinateFrameAt_basis_apply]
  have hcontr :
      MDifferentiableAt I 𝓘(Real, Real)
        (fun y : M => coordContract (U y) (cA y) (cB y)) x := by
    have hprodU : ∀ (I0 J0 : Fin s -> Idx),
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => ∏ a : Fin s, U y (I0 a) (J0 a)) x := by
      intro I0 J0
      have := MDifferentiableAt.prod (I := I) (𝕜 := Real)
        (f := fun a => fun y : M => U y (I0 a) (J0 a))
        (t := (Finset.univ : Finset (Fin s))) (z := x)
        (fun a _ => hUmdiff (I0 a) (J0 a))
      simpa [Finset.prod_fn] using this
    have hsummand : ∀ I0 J0 : Fin s -> Idx,
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) x :=
      fun I0 J0 => ((hprodU I0 J0).mul (hcAmdiff I0)).mul (hcBmdiff J0)
    have hinner : ∀ I0 : Fin s -> Idx,
        MDifferentiableAt I 𝓘(Real, Real)
          (fun y : M => ∑ J0 : Fin s -> Idx,
            (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) x := by
      intro I0
      have hsum := DifferentialGeometry.Tensor.Coordinates.mdiffAt_finset_sum_real
        (I := I) (x := x) (t := (Finset.univ : Finset (Fin s -> Idx)))
        (fun J0 => fun y : M => (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0)
        (fun J0 _ => hsummand I0 J0)
      have heqfun :
          (Finset.univ : Finset (Fin s -> Idx)).sum
              (fun J0 => fun y : M =>
                (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) =
            fun y : M => ∑ J0 : Fin s -> Idx,
              (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0 := by
        funext y; rw [Finset.sum_apply]
      rwa [heqfun] at hsum
    have hsumI := DifferentialGeometry.Tensor.Coordinates.mdiffAt_finset_sum_real
      (I := I) (x := x) (t := (Finset.univ : Finset (Fin s -> Idx)))
      (fun I0 => fun y : M => ∑ J0 : Fin s -> Idx,
        (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0)
      (fun I0 _ => hinner I0)
    have heqfun :
        (Finset.univ : Finset (Fin s -> Idx)).sum
            (fun I0 => fun y : M => ∑ J0 : Fin s -> Idx,
              (∏ a : Fin s, U y (I0 a) (J0 a)) * cA y I0 * cB y J0) =
          fun y : M => coordContract (U y) (cA y) (cB y) := by
      funext y
      rw [Finset.sum_apply]
      rfl
    rwa [heqfun] at hsumI
  exact hcontr.congr_of_eventuallyEq hlocal

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem nabla_partialEval0S {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (nablaT : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (h2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) cov nablaT nabla2T)
    (X Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) :
    nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov X (partialEval0SField (I := I) nablaT Y) x =
      freezeFirstTwoArgs0S (I := I) (nabla2T x) (X x) (Y x) +
        tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x)
          ((cov (fun y : M => Y y) x) (X x)) := by
  classical
  set B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s := partialEval0SField (I := I) nablaT Y with hBdef
  ext v
  let V : Fin s -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    fun a =>
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (v a)).choose
  have hV : ∀ a : Fin s, V a x = v a := fun a =>
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (v a)).choose_spec
  have hVx : (fun a : Fin s => V a x) = v := funext hV
  let V3 : Fin (s + 1) -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) := Fin.cons Y V
  have hfree_raw :=
    Tensor0SBundle.nabla0SFun_eval_smooth_slots (I := I) cov X V B x
  have htot_raw :=
    TotalNabla0SRealizes.eval_smooth_slots (I := I) h2 X V3 x
  set D : Real :=
    mvfderiv (I := I)
      (fun p : M => nablaT p (fun a : Fin (s + 1) => V3 a p)) x (X x) with hDdef
  have hV30 : ∀ p : M, V3 0 p = Y p := fun p => by
    simp only [V3, Fin.cons_zero]
  have hV3succ : ∀ (b : Fin s) (p : M), V3 b.succ p = V b p := fun b p => by
    simp only [V3, Fin.cons_succ]
  have hBeval : ∀ (p : M) (w : Fin s -> TangentSpace I p),
      B p w = nablaT p (Fin.cons (Y p) w) := by
    intro p w
    rw [hBdef, partialEval0SField_apply]
    exact tensor0S_curry_apply_cons (I := I) s (nablaT p) (Y p) w
  have hDfree :
      mvfderiv (I := I)
          (fun p : M => B p (fun a : Fin s => V a p)) x (X x) = D := by
    rw [hDdef]
    refine DifferentialGeometry.Tensor.Coordinates.deriv_congr_nhds
      (I := I) (X x) ?_
    filter_upwards with p
    rw [hBeval p (fun a : Fin s => V a p)]
    congr 1
    funext a
    refine Fin.cases ?_ (fun b => ?_) a
    · rw [Fin.cons_zero, hV30 p]
    · rw [Fin.cons_succ, hV3succ b p]
  have hLHS :
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          s cov X B x v =
        D - ∑ b : Fin s,
          B x (Function.update (fun a : Fin s => V a x) b
            ((cov (fun p : M => V b p) x) (X x))) := by
    rw [← hVx]
    rw [hfree_raw, hDfree]
  have hV3x : (fun a : Fin (s + 1) => V3 a x) = Fin.cons (Y x) v := by
    funext a
    refine Fin.cases ?_ (fun b => ?_) a
    · rw [Fin.cons_zero]; exact hV30 x
    · rw [Fin.cons_succ, hV3succ b x]; exact hV b
  have hcorrSplit :
      (∑ a : Fin (s + 1),
          nablaT x (Function.update (fun a : Fin (s + 1) => V3 a x) a
            ((cov (fun p : M => V3 a p) x) (X x)))) =
        nablaT x (Fin.cons ((cov (fun p : M => Y p) x) (X x)) v) +
          ∑ b : Fin s,
            B x (Function.update (fun a : Fin s => V a x) b
              ((cov (fun p : M => V b p) x) (X x))) := by
    rw [Fin.sum_univ_succ]
    congr 1
    · rw [show (fun p : M => V3 0 p) = (fun p : M => Y p) from funext hV30]
      congr 1
      rw [hV3x]
      funext a
      refine Fin.cases ?_ (fun b => ?_) a
      · simp [Function.update]
      · simp [Function.update, Fin.cons_succ]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [show (fun p : M => V3 b.succ p) = (fun p : M => V b p) from funext (hV3succ b)]
      rw [hBeval x (Function.update (fun a : Fin s => V a x) b
        ((cov (fun p : M => V b p) x) (X x)))]
      congr 1
      rw [hV3x]
      rw [← Fin.cons_update]
      rw [hVx]
  have hRHStot :
      nabla2T x (Fin.cons (X x) (fun a : Fin (s + 1) => V3 a x)) =
        D - (nablaT x (Fin.cons ((cov (fun p : M => Y p) x) (X x)) v) +
          ∑ b : Fin s,
            B x (Function.update (fun a : Fin s => V a x) b
              ((cov (fun p : M => V b p) x) (X x)))) := by
    rw [htot_raw, hcorrSplit]
  have hfreeze :
      freezeFirstTwoArgs0S (I := I) (nabla2T x) (X x) (Y x) v =
        nabla2T x (Fin.cons (X x) (fun a : Fin (s + 1) => V3 a x)) := by
    rw [freezeFirstTwoArgs0S_apply, hV3x]
    congr 1
  have hcurry :
      tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x)
          ((cov (fun y : M => Y y) x) (X x)) v =
        nablaT x (Fin.cons ((cov (fun p : M => Y p) x) (X x)) v) :=
    tensor0S_curry_apply_cons (I := I) s (nablaT x)
      ((cov (fun p : M => Y p) x) (X x)) v
  change nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov X B x v =
    (freezeFirstTwoArgs0S (I := I) (nabla2T x) (X x) (Y x) +
        tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x)
          ((cov (fun y : M => Y y) x) (X x))) v
  rw [Tensor0SSpace.add_apply (I := I) s x]
  rw [hLHS, hfreeze, hcurry, hRHStot]
  ring

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem freeze0S_deriv {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaT : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (hA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov T nablaT)
    (h2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) cov nablaT nabla2T)
    (X Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) :
    mvfderiv (I := I)
        (fun y : M =>
          2 * inner0S (I := I) g y s (partialEval0SField (I := I) nablaT Y y) (T y))
        x (X x) =
      2 *
        (inner0S (I := I) g x s
            (freezeFirstTwoArgs0S (I := I) (nabla2T x) (X x) (Y x)) (T x) +
          inner0S (I := I) g x s
            (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x)
              ((cov (fun y : M => Y y) x) (X x))) (T x) +
          inner0S (I := I) g x s
            (partialEval0SField (I := I) nablaT Y x)
            (partialEval0SField (I := I) nablaT X x)) := by
  set B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s := partialEval0SField (I := I) nablaT Y with hBdef
  have hf : MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => inner0S (I := I) g y s (B y) (T y)) x :=
    inner0S_mdiff (I := I) g B T x
  have hscale := congrArg (fun L => L (X x))
    (DifferentialGeometry.mvfderiv_const_mul I (2 : Real) hf)
  have hinner := inner0S_nabla (I := I) cov g hmc B T X x
  have hAderiv :
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          s cov X T x =
        partialEval0SField (I := I) nablaT X x := by
    ext v
    rw [partialEval0SField_apply, tensor0S_curry_apply_cons]
    exact (TotalNabla0SRealizes.apply (I := I) hA X x v).symm
  have hBderiv := nabla_partialEval0S (I := I) cov nablaT nabla2T h2 X Y x
  have hadd : ∀ (P Q R : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) s x),
      inner0S (I := I) g x s (P + Q) R =
        inner0S (I := I) g x s P R + inner0S (I := I) g x s Q R := by
    intro P Q R
    simp only [inner0S, MetricFiberData.inner, map_add, LinearMap.add_apply]
  calc
    mvfderiv (I := I)
        (fun y : M =>
          2 * inner0S (I := I) g y s (B y) (T y)) x (X x)
        =
      2 * mvfderiv (I := I)
        (fun y : M => inner0S (I := I) g y s (B y) (T y)) x (X x) := by
        simpa [Pi.smul_apply, smul_eq_mul] using hscale
    _ =
      2 *
        (inner0S (I := I) g x s
            (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
              s cov X B x) (T x) +
          inner0S (I := I) g x s (B x)
            (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
              s cov X T x)) := by
        rw [hinner]
    _ =
      2 *
        (inner0S (I := I) g x s
            (freezeFirstTwoArgs0S (I := I) (nabla2T x) (X x) (Y x)) (T x) +
          inner0S (I := I) g x s
            (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x)
              ((cov (fun y : M => Y y) x) (X x))) (T x) +
          inner0S (I := I) g x s
            (partialEval0SField (I := I) nablaT Y x)
            (partialEval0SField (I := I) nablaT X x)) := by
        rw [hAderiv, hBderiv, hBdef, hadd]

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem du_norm0S {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaT : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (hA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov T nablaT)
    (du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1)
    (hdu : DuFieldRealizes (I := I)
      (fun y : M => normSq0S (I := I) g y s (T y)) du)
    {x : M} (W : TangentSpace I x) :
    du x (fun _ : Fin 1 => W) =
      2 * inner0S (I := I) g x s
        (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x) W) (T x) := by
  obtain ⟨Wsec, hWsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x W
  have hAderiv :
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          s cov Wsec T x =
        tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x) (Wsec x) := by
    ext v
    rw [tensor0S_curry_apply_cons]
    exact (TotalNabla0SRealizes.apply (I := I) hA Wsec x v).symm
  calc
    du x (fun _ : Fin 1 => W)
        = differential1FormFun (I := I)
            (fun y : M => normSq0S (I := I) g y s (T y)) x (fun _ : Fin 1 => W) := by
          rw [hdu x]; rfl
    _ = mvfderiv (I := I)
          (fun y : M => normSq0S (I := I) g y s (T y)) x W :=
          differential1FormFun_apply_eq_mvfderiv
            (I := I) (fun y : M => normSq0S (I := I) g y s (T y)) x W
    _ = mvfderiv (I := I)
          (fun y : M => normSq0S (I := I) g y s (T y)) x (Wsec x) := by
          rw [hWsec]
    _ = 2 * inner0S (I := I) g x s
          (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            s cov Wsec T x) (T x) :=
          normSq0S_nabla (I := I) cov g hmc T Wsec x
    _ = 2 * inner0S (I := I) g x s
          (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaT x) W) (T x) := by
          rw [hAderiv, hWsec]

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem normSq0S_du_le {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaT : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (hA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov T nablaT)
    (du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1)
    (hdu : DuFieldRealizes (I := I)
      (fun y : M => normSq0S (I := I) g y s (T y)) du)
    (x : M) :
    normSq0S (I := I) g x 1 (du x) <=
      4 * normSq0S (I := I) g x s (T x) *
        normSq0S (I := I) g x (s + 1) (nablaT x) := by
  classical
  obtain ⟨_mu, basis, hinv, _hinv', _hmu0, _hmu1⟩ :=
    exists_diagInv_of_equiv (I := I) g g x (C := 1) (by norm_num)
      (by intro v; simp)
  rw [normSq0S_identity_eq_sum_sq (I := I) g x 1 basis hinv]
  rw [sum_fin_one_fun]
  calc
    (∑ i,
        (component0S (I := I) basis (du x) (fun _ : Fin 1 => i)) ^ 2) =
        ∑ i,
          (2 * inner0S (I := I) g x s
            (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
              (nablaT x) (basis i)) (T x)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [component0S_apply,
            du_norm0S (I := I) cov g hmc T nablaT hA du hdu (basis i)]
    _ <= ∑ i,
          4 *
            (normSq0S (I := I) g x s
              (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                (nablaT x) (basis i)) *
              normSq0S (I := I) g x s (T x)) := by
          apply Finset.sum_le_sum
          intro i _
          calc
            (2 * inner0S (I := I) g x s
                (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                  (nablaT x) (basis i)) (T x)) ^ 2 =
                4 * (inner0S (I := I) g x s
                  (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                    (nablaT x) (basis i)) (T x)) ^ 2 := by ring
            _ <= 4 *
                (normSq0S (I := I) g x s
                    (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                      (nablaT x) (basis i)) *
                  normSq0S (I := I) g x s (T x)) :=
              mul_le_mul_of_nonneg_left
                (inner0S_sq_le_mul (I := I) g x s
                  (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                    (nablaT x) (basis i)) (T x)) (by norm_num)
    _ = 4 * normSq0S (I := I) g x s (T x) *
          ∑ i, normSq0S (I := I) g x s
            (tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
              (nablaT x) (basis i)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = 4 * normSq0S (I := I) g x s (T x) *
          normSq0S (I := I) g x (s + 1) (nablaT x) := by
          rw [normSq0S_curry_sum (I := I) g x s basis hinv]

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem hess_norm0S {s : ℕ}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (Xb : Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (hfields : SmoothBasisFieldsAt (I := I) basis Xb)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaT : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (hA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov T nablaT)
    (h2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) cov nablaT nabla2T)
    (du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1)
    (normSecond : (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (hdu : DuFieldRealizes (I := I)
      (fun y : M => normSq0S (I := I) g y s (T y)) du)
    (hHess : HessianRealizesNablaDuAt (I := I) cov du normSecond x) :
    TensorNormHessianProductInBasis (I := I) basis gInv (T x) (nablaT x)
      (nabla2T x) (normSecond x) := by
  classical
  intro i j
  have hfun :
      (fun y : M => du y (fun _ : Fin 1 => Xb j y)) =
        fun y : M =>
          2 * inner0S (I := I) g y s
            (partialEval0SField (I := I) nablaT (Xb j) y) (T y) := by
    funext y
    rw [du_norm0S (I := I) cov g hmc T nablaT hA du hdu (Xb j y)]
    rw [partialEval0SField_apply]
  have hnablaDu :
      nablaDuAt (I := I) cov (Xb i) du x (fun _ : Fin 1 => basis j) =
        mvfderiv (I := I) (fun y : M => du y (fun _ : Fin 1 => Xb j y))
          x (Xb i x) -
        du x (fun _ : Fin 1 => (cov (fun y : M => Xb j y) x) (Xb i x)) := by
    have h := DifferentialGeometry.Tensor.Coordinates.nabla0SFun_one_eval_smooth_slots
      (I := I) cov (Xb i) (Xb j) du x
    simpa [nablaDuAt, hfields j] using h
  have hder := freeze0S_deriv (I := I) cov g hmc T nablaT nabla2T hA h2
    (Xb i) (Xb j) x
  have hcorr := du_norm0S (I := I) cov g hmc T nablaT hA du hdu
    ((cov (fun y : M => Xb j y) x) (Xb i x))
  have hraw :
      normSecond x (vec2 (I := I) (basis i) (basis j)) =
        2 *
          (inner0S (I := I) g x s
              (freezeFirstTwoArgs0S (I := I) (nabla2T x) (basis i) (basis j))
              (T x) +
            inner0S (I := I) g x s
              (partialEval0SField (I := I) nablaT (Xb j) x)
              (partialEval0SField (I := I) nablaT (Xb i) x)) := by
    calc
      normSecond x (vec2 (I := I) (basis i) (basis j))
          = normSecond x (vec2 (I := I) (Xb i x) (basis j)) := by
              rw [hfields i]
      _ = nablaDuAt (I := I) cov (Xb i) du x (fun _ : Fin 1 => basis j) :=
              hHess (Xb i) (basis j)
      _ =
          mvfderiv (I := I) (fun y : M => du y (fun _ : Fin 1 => Xb j y))
            x (Xb i x) -
          du x (fun _ : Fin 1 => (cov (fun y : M => Xb j y) x) (Xb i x)) := hnablaDu
      _ =
          mvfderiv (I := I)
            (fun y : M =>
              2 * inner0S (I := I) g y s
                (partialEval0SField (I := I) nablaT (Xb j) y) (T y))
            x (Xb i x) -
          du x (fun _ : Fin 1 => (cov (fun y : M => Xb j y) x) (Xb i x)) := by
            rw [hfun]
      _ =
          2 *
            (inner0S (I := I) g x s
                (freezeFirstTwoArgs0S (I := I) (nabla2T x) (Xb i x) (Xb j x))
                (T x) +
              inner0S (I := I) g x s
                (partialEval0SField (I := I) nablaT (Xb j) x)
                (partialEval0SField (I := I) nablaT (Xb i) x)) := by
            rw [hder, hcorr]
            ring
      _ =
          2 *
            (inner0S (I := I) g x s
                (freezeFirstTwoArgs0S (I := I) (nabla2T x) (basis i) (basis j))
                (T x) +
              inner0S (I := I) g x s
                (partialEval0SField (I := I) nablaT (Xb j) x)
                (partialEval0SField (I := I) nablaT (Xb i) x)) := by
            rw [hfields i, hfields j]
  rw [hraw]
  rw [inner0S_eq_coord (I := I) g x s basis gInv hinv
    (freezeFirstTwoArgs0S (I := I) (nabla2T x) (basis i) (basis j)) (T x)]
  rw [inner0S_symm (I := I) g x
    (partialEval0SField (I := I) nablaT (Xb j) x)
    (partialEval0SField (I := I) nablaT (Xb i) x)]
  rw [inner0S_eq_coord (I := I) g x s basis gInv hinv
    (partialEval0SField (I := I) nablaT (Xb i) x)
    (partialEval0SField (I := I) nablaT (Xb j) x)]
  rw [partialEval0SField_apply, partialEval0SField_apply, hfields i, hfields j]
omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem tensorNormBochnerSplit_mc {s : ℕ}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : IsMetricCompatible (I := I) cov g)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (Xb : Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (hfields : SmoothBasisFieldsAt (I := I) basis Xb)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaT : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (hA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov T nablaT)
    (h2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) cov nablaT nabla2T)
    (du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1)
    (normSecond : (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (hdu : DuFieldRealizes (I := I)
      (fun y : M => normSq0S (I := I) g y s (T y)) du)
    (hHess : HessianRealizesNablaDuAt (I := I) cov du normSecond x) :
    metricTrace0S2InBasis (I := I) basis gInv (normSecond x) Fin.elim0 =
      2 * inner0S (I := I) g x s
            (metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2T x)) (T x) +
        2 * normSq0S (I := I) g x (s + 1) (nablaT x) :=
  tensorNormBochnerSplit (I := I) g basis gInv hinv (T x) (nablaT x) (nabla2T x)
    (normSecond x)
    (hess_norm0S (I := I) cov g hmc basis gInv hinv Xb hfields T nablaT nabla2T
      hA h2 du normSecond hdu hHess)

end

end Tensor0SBundle
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Bochner/Tensor/Norm/Product.lean ======
