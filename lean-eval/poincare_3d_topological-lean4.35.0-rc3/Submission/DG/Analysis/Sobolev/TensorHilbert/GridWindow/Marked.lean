-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/MarkedTupleGrid.lean, DifferentialGeometry/Analysis/Sobolev/TensorHilbert/Interpolation/GagliardoNirenbergTwoAnchor.lean, DifferentialGeometry/Analysis/Sobolev/TensorHilbert/GridWindow/ProductBounds.lean, DifferentialGeometry/Analysis/Sobolev/TensorHilbert/GridWindow/Marked.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.AntidiagonalTupleProductGrid
import Submission.DG.Analysis.Sobolev.TensorHilbert.CovariantJet.PointwiseBounds
import Submission.DG.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.Basic
import Submission.DG.Analysis.Integration.L2.Tensor.FiniteProductHolder
import Submission.DG.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion.Bounds
import Submission.DG.Analysis.Parabolic.RicciLinearization.Curvature.DecompositionMonomialBounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/MarkedTupleGrid.lean ======
section


open scoped BigOperators

namespace DifferentialGeometry
namespace Combinatorics

noncomputable def markGrid (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, w => antidiagonalTupleGridWindow b (w + 1)
  | u + 1, w => ∑ c ∈ Finset.range (w + 1), b (c + 1) * markGrid b u (w - c)

@[simp] lemma markGrid_zero (b : ℕ → ℝ) (w : ℕ) :
    markGrid b 0 w = antidiagonalTupleGridWindow b (w + 1) := rfl

lemma markGrid_succ (b : ℕ → ℝ) (u w : ℕ) :
    markGrid b (u + 1) w =
      ∑ c ∈ Finset.range (w + 1), b (c + 1) * markGrid b u (w - c) := rfl

lemma markGrid_nn (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (u w : ℕ) :
    0 ≤ markGrid b u w := by
  induction u generalizing w with
  | zero => exact antidiagonalTupleGridWindow_nonneg b hb _
  | succ u ih =>
      rw [markGrid_succ]
      exact Finset.sum_nonneg (fun c _ => mul_nonneg (hb _) (ih _))

lemma one_le_markGrid0 (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (w : ℕ) :
    (1 : ℝ) ≤ markGrid b 0 w :=
  one_le_antidiagonalTupleGridWindow b hb (by omega)

lemma markGrid_mono (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (u : ℕ) {w w' : ℕ} (h : w ≤ w') :
    markGrid b u w ≤ markGrid b u w' := by
  induction u generalizing w w' with
  | zero => exact antidiagonalTupleGridWindow_mono b hb (by omega)
  | succ u ih =>
      rw [markGrid_succ, markGrid_succ]
      have hstep : (∑ c ∈ Finset.range (w + 1), b (c + 1) * markGrid b u (w - c)) ≤
          ∑ c ∈ Finset.range (w + 1), b (c + 1) * markGrid b u (w' - c) := by
        refine Finset.sum_le_sum (fun c hc => ?_)
        rw [Finset.mem_range] at hc
        exact mul_le_mul_of_nonneg_left (ih (by omega)) (hb _)
      have hsub : (∑ c ∈ Finset.range (w + 1), b (c + 1) * markGrid b u (w' - c)) ≤
          ∑ c ∈ Finset.range (w' + 1), b (c + 1) * markGrid b u (w' - c) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun z hz => Finset.mem_range.mpr (by rw [Finset.mem_range] at hz; omega))
          (fun c _ _ => mul_nonneg (hb _) (markGrid_nn b hb u _))
      exact le_trans hstep hsub

lemma mulConst_mono {a c a' c' : ℕ} (ha : a ≤ a') (hc : c ≤ c') :
    antidiagonalTupleGridWindowMulConst a c ≤
      antidiagonalTupleGridWindowMulConst a' c' := by
  have hnn : ∀ j k : ℕ, (0 : ℝ) ≤
      antidiagonalTupleGridCount j * antidiagonalTupleGridCount k :=
    fun j k => mul_nonneg (antidiagonalTupleGridCount_nonneg j)
      (antidiagonalTupleGridCount_nonneg k)
  rw [antidiagonalTupleGridWindowMulConst, antidiagonalTupleGridWindowMulConst]
  have h1 : (∑ j ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (c + 1),
        antidiagonalTupleGridCount j * antidiagonalTupleGridCount k) ≤
      ∑ j ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (c' + 1),
        antidiagonalTupleGridCount j * antidiagonalTupleGridCount k := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun z hz => Finset.mem_range.mpr (by rw [Finset.mem_range] at hz; omega)) (fun k _ _ => hnn j k)
  have h2 : (∑ j ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (c' + 1),
        antidiagonalTupleGridCount j * antidiagonalTupleGridCount k) ≤
      ∑ j ∈ Finset.range (a' + 1), ∑ k ∈ Finset.range (c' + 1),
        antidiagonalTupleGridCount j * antidiagonalTupleGridCount k :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun z hz => Finset.mem_range.mpr (by rw [Finset.mem_range] at hz; omega))
      (fun j _ _ => Finset.sum_nonneg (fun k _ => hnn j k))
  exact le_trans h1 h2

lemma markGrid_shift (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (u w t : ℕ) :
    (∑ c ∈ Finset.range (w + 1), b (c + 1) * markGrid b u (w - c + t)) ≤
      markGrid b (u + 1) (w + t) := by
  rw [markGrid_succ]
  have hstep : (∑ c ∈ Finset.range (w + 1), b (c + 1) * markGrid b u (w - c + t)) ≤
      ∑ c ∈ Finset.range (w + 1), b (c + 1) * markGrid b u (w + t - c) := by
    refine Finset.sum_le_sum (fun c hc => ?_)
    rw [Finset.mem_range] at hc
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (hb _)
    congr 1
    omega
  have hsub : (∑ c ∈ Finset.range (w + 1), b (c + 1) * markGrid b u (w + t - c)) ≤
      ∑ c ∈ Finset.range (w + t + 1), b (c + 1) * markGrid b u (w + t - c) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun z hz => Finset.mem_range.mpr (by rw [Finset.mem_range] at hz; omega))
      (fun c _ _ => mul_nonneg (hb _) (markGrid_nn b hb u _))
  exact le_trans hstep hsub

theorem markGrid_mul (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (u₁ u₂ w₁ w₂ : ℕ) :
    markGrid b u₁ w₁ * markGrid b u₂ w₂ ≤
      antidiagonalTupleGridWindowMulConst w₁ w₂ *
        markGrid b (u₁ + u₂) (w₁ + w₂) := by
  induction u₁ generalizing u₂ w₁ w₂ with
  | zero =>
      simp only [Nat.zero_add]
      induction u₂ generalizing w₁ w₂ with
      | zero => exact antidiagonalTupleGridWindow_mul_le b hb w₁ w₂
      | succ v ihv =>
          rw [markGrid_succ, Finset.mul_sum]
          have hstep : ∀ d ∈ Finset.range (w₂ + 1),
              markGrid b 0 w₁ * (b (d + 1) * markGrid b v (w₂ - d)) ≤
                antidiagonalTupleGridWindowMulConst w₁ w₂ *
                  (b (d + 1) * markGrid b v (w₂ - d + w₁)) := by
            intro d hd
            rw [Finset.mem_range] at hd
            have hih := ihv w₁ (w₂ - d)
            have hmc : antidiagonalTupleGridWindowMulConst w₁ (w₂ - d) ≤
                antidiagonalTupleGridWindowMulConst w₁ w₂ :=
              mulConst_mono (le_refl _) (by omega)
            have hmg_nn : 0 ≤ markGrid b v (w₁ + (w₂ - d)) := markGrid_nn b hb v _
            have heq : w₁ + (w₂ - d) = w₂ - d + w₁ := by omega
            calc markGrid b 0 w₁ * (b (d + 1) * markGrid b v (w₂ - d))
                = b (d + 1) * (markGrid b 0 w₁ * markGrid b v (w₂ - d)) := by ring
              _ ≤ b (d + 1) * (antidiagonalTupleGridWindowMulConst w₁ (w₂ - d) *
                    markGrid b v (w₁ + (w₂ - d))) :=
                  mul_le_mul_of_nonneg_left hih (hb _)
              _ ≤ b (d + 1) * (antidiagonalTupleGridWindowMulConst w₁ w₂ *
                    markGrid b v (w₁ + (w₂ - d))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (hb _)
                  exact mul_le_mul_of_nonneg_right hmc hmg_nn
              _ = antidiagonalTupleGridWindowMulConst w₁ w₂ *
                    (b (d + 1) * markGrid b v (w₂ - d + w₁)) := by
                  rw [heq]; ring
          refine le_trans (Finset.sum_le_sum hstep) ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_
            (antidiagonalTupleGridWindowMulConst_nonneg _ _)
          have hsh := markGrid_shift b hb v w₂ w₁
          have hcomm : w₂ + w₁ = w₁ + w₂ := by omega
          rw [hcomm] at hsh
          exact hsh
  | succ u ihu =>
      rw [markGrid_succ, Finset.sum_mul]
      have hstep : ∀ c ∈ Finset.range (w₁ + 1),
          b (c + 1) * markGrid b u (w₁ - c) * markGrid b u₂ w₂ ≤
            antidiagonalTupleGridWindowMulConst w₁ w₂ *
              (b (c + 1) * markGrid b (u + u₂) (w₁ - c + w₂)) := by
        intro c hc
        rw [Finset.mem_range] at hc
        have hih := ihu u₂ (w₁ - c) w₂
        have hmc : antidiagonalTupleGridWindowMulConst (w₁ - c) w₂ ≤
            antidiagonalTupleGridWindowMulConst w₁ w₂ :=
          mulConst_mono (by omega) (le_refl _)
        have hmg_nn : 0 ≤ markGrid b (u + u₂) (w₁ - c + w₂) := markGrid_nn b hb _ _
        calc b (c + 1) * markGrid b u (w₁ - c) * markGrid b u₂ w₂
            = b (c + 1) * (markGrid b u (w₁ - c) * markGrid b u₂ w₂) := by ring
          _ ≤ b (c + 1) * (antidiagonalTupleGridWindowMulConst (w₁ - c) w₂ *
                markGrid b (u + u₂) (w₁ - c + w₂)) :=
              mul_le_mul_of_nonneg_left hih (hb _)
          _ ≤ b (c + 1) * (antidiagonalTupleGridWindowMulConst w₁ w₂ *
                markGrid b (u + u₂) (w₁ - c + w₂)) := by
              refine mul_le_mul_of_nonneg_left ?_ (hb _)
              exact mul_le_mul_of_nonneg_right hmc hmg_nn
          _ = antidiagonalTupleGridWindowMulConst w₁ w₂ *
                (b (c + 1) * markGrid b (u + u₂) (w₁ - c + w₂)) := by ring
      refine le_trans (Finset.sum_le_sum hstep) ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_
        (antidiagonalTupleGridWindowMulConst_nonneg _ _)
      have hidx : u + 1 + u₂ = (u + u₂) + 1 := by omega
      rw [hidx]
      exact markGrid_shift b hb (u + u₂) w₁ w₂

lemma markOne_of_term (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) {j c k : ℕ}
    (h : c + 1 + k ≤ j + 1) :
    b (c + 1) * antidiagonalTupleGrid b k ≤ markGrid b 1 j := by
  rw [markGrid_succ]
  have hc : c ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun c' => b (c' + 1) * markGrid b 0 (j - c'))
    (fun c' _ => mul_nonneg (hb _) (markGrid_nn b hb 0 _)) hc)
  refine mul_le_mul_of_nonneg_left ?_ (hb _)
  rw [markGrid_zero]
  exact antidiagonalTupleGrid_le_window b hb (by omega)

lemma prodLeGrid (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (hb0 : b 0 ≤ 1) :
    ∀ (n : ℕ) (e : Fin n → ℕ),
      (∏ m : Fin n, b (e m)) ≤ antidiagonalTupleGrid b (∑ m, e m)
  | 0, e => by
      rw [Fin.prod_univ_zero, Fin.sum_univ_zero, antidiagonalTupleGrid_zero]
  | (n + 1), e => by
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      have hih := prodLeGrid b hb hb0 n (fun m => e m.succ)
      have htail : (0 : ℝ) ≤ ∏ m : Fin n, b (e m.succ) :=
        Finset.prod_nonneg (fun m _ => hb _)
      match hq : e 0 with
      | 0 =>
          rw [Nat.zero_add]
          exact le_trans (mul_le_of_le_one_left htail hb0) hih
      | (q + 1) =>
          refine le_trans (mul_le_mul_of_nonneg_left hih (hb _)) ?_
          have h := single_factor_mul_antidiagonalTupleGrid_le b hb
            (∑ m : Fin n, e m.succ) (q + 1) (by omega)
          rwa [Nat.add_comm (∑ m : Fin n, e m.succ) (q + 1)] at h

lemma prodLeMark1 (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (hb0 : b 0 ≤ 1) (i : ℕ) :
    ∀ (n : ℕ) (e : Fin n → ℕ), (∑ m, e m) = i + 1 →
      (∏ m : Fin n, b (e m)) ≤ markGrid b 1 i
  | 0, e, he => by
      rw [Fin.sum_univ_zero] at he
      omega
  | (n + 1), e, he => by
      rw [Fin.sum_univ_succ] at he
      rw [Fin.prod_univ_succ]
      have htail : (0 : ℝ) ≤ ∏ m : Fin n, b (e m.succ) :=
        Finset.prod_nonneg (fun m _ => hb _)
      match hq : e 0 with
      | 0 =>
          have hih := prodLeMark1 b hb hb0 i n (fun m => e m.succ)
            (by rw [hq] at he; simpa using he)
          exact le_trans (mul_le_of_le_one_left htail hb0) hih
      | (c + 1) =>
          have hsum : (∑ m : Fin n, e m.succ) = i - c := by rw [hq] at he; omega
          refine le_trans (mul_le_mul_of_nonneg_left
            (prodLeGrid b hb hb0 n (fun m => e m.succ)) (hb _)) ?_
          rw [hsum]
          exact markOne_of_term b hb (by rw [hq] at he; omega)

lemma atgLeMark1 (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (hb0 : b 0 ≤ 1) (i : ℕ) :
    antidiagonalTupleGrid b (i + 1) ≤
      antidiagonalTupleGridCount (i + 1) * markGrid b 1 i := by
  classical
  rw [antidiagonalTupleGrid, antidiagonalTupleGridCount, Finset.sum_mul]
  refine Finset.sum_le_sum (fun n _ => ?_)
  calc (∑ e ∈ Finset.Nat.antidiagonalTuple n (i + 1), ∏ m : Fin n, b (e m))
      ≤ ∑ _e ∈ Finset.Nat.antidiagonalTuple n (i + 1), markGrid b 1 i := by
        refine Finset.sum_le_sum (fun e he => ?_)
        rw [Finset.Nat.mem_antidiagonalTuple] at he
        exact prodLeMark1 b hb hb0 i n e he
    _ = ((Finset.Nat.antidiagonalTuple n (i + 1)).card : ℝ) * markGrid b 1 i := by
        rw [Finset.sum_const, nsmul_eq_mul]

end Combinatorics
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/MarkedTupleGrid.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/TensorHilbert/Interpolation/GagliardoNirenbergTwoAnchor.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)

noncomputable section


open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Integral.Connection

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Spectral

private lemma rpowFlip {X Y a b : ℝ} (hX : 0 ≤ X) (hb : 0 ≤ b) (hab : a * b = 1)
    (h : X ^ a ≤ Y) : X ≤ Y ^ b := by
  have h1 : (0 : ℝ) ≤ X ^ a := Real.rpow_nonneg hX a
  calc X = (X ^ a) ^ b := by rw [← Real.rpow_mul hX, hab, Real.rpow_one]
    _ ≤ Y ^ b := Real.rpow_le_rpow h1 h hb

section RealCore

variable {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}

private lemma gnMixCore (F : α → ℝ) (hFnn : ∀ x, 0 ≤ F x)
    {pA pB θ lam Λ R KA KB : ℝ}
    (hpA : 0 < pA) (hpB : 0 < pB)
    (hIA : MeasureTheory.Integrable (fun x => F x ^ pA) μ)
    (hIB : MeasureTheory.Integrable (fun x => F x ^ pB) μ)
    (hθ0 : 0 < θ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hmix : 1 / θ = lam * pA + (1 - lam) * pB)
    (hθpA : θ * pA ≤ 1) (hθpB : θ * pB ≤ 2)
    (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hKA : 1 ≤ KA) (hKB : 1 ≤ KB)
    (hEA : ∫ x, F x ^ pA ∂μ ≤ KA ^ pA * R ^ (2 : ℝ))
    (hEB : ∫ x, F x ^ pB ∂μ ≤ KB ^ pB * Λ ^ (2 * (pB - 1)) * R ^ (2 : ℝ)) :
    (∫ x, F x ^ (1 / θ) ∂μ) ^ θ ≤
      KA * KB ^ (2 : ℝ) * Λ ^ (2 * (pB - 1) * (1 - lam) * θ) * R ^ (2 * θ) := by
  have hKA0 : (0 : ℝ) ≤ KA := le_trans zero_le_one hKA
  have hKB0 : (0 : ℝ) ≤ KB := le_trans zero_le_one hKB
  have hR2 : (0 : ℝ) ≤ R ^ (2 : ℝ) := Real.rpow_nonneg hR _
  have hΛe : (0 : ℝ) ≤ Λ ^ (2 * (pB - 1)) := Real.rpow_nonneg hΛ _
  have hlam1' : (0 : ℝ) ≤ 1 - lam := by linarith
  have hIAnn : 0 ≤ ∫ x, F x ^ pA ∂μ :=
    MeasureTheory.integral_nonneg (fun x => Real.rpow_nonneg (hFnn x) _)
  have hIBnn : 0 ≤ ∫ x, F x ^ pB ∂μ :=
    MeasureTheory.integral_nonneg (fun x => Real.rpow_nonneg (hFnn x) _)
  have hIθnn : 0 ≤ ∫ x, F x ^ (1 / θ) ∂μ :=
    MeasureTheory.integral_nonneg (fun x => Real.rpow_nonneg (hFnn x) _)
  have e3 : (R ^ (2 : ℝ)) ^ lam * (R ^ (2 : ℝ)) ^ (1 - lam) = R ^ (2 : ℝ) := by
    rw [← Real.rpow_add' hR2 (by intro hcon; linarith)]
    norm_num
  have key : ∫ x, F x ^ (1 / θ) ∂μ ≤
      KA ^ (pA * lam) * KB ^ (pB * (1 - lam)) * Λ ^ (2 * (pB - 1) * (1 - lam)) *
        R ^ (2 : ℝ) := by
    have h1 := lyapunov_pow_le (μ := μ) F (Filter.Eventually.of_forall hFnn) hpA hpB
      hlam0 hlam1 hmix hIA hIB
    have h2 : (∫ x, F x ^ pA ∂μ) ^ lam * (∫ x, F x ^ pB ∂μ) ^ (1 - lam) ≤
        (KA ^ pA * R ^ (2 : ℝ)) ^ lam *
          (KB ^ pB * Λ ^ (2 * (pB - 1)) * R ^ (2 : ℝ)) ^ (1 - lam) := by
      refine mul_le_mul (Real.rpow_le_rpow hIAnn hEA hlam0)
        (Real.rpow_le_rpow hIBnn hEB hlam1') (Real.rpow_nonneg hIBnn _)
        (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hKA0 _) hR2) _)
    have e1 : (KA ^ pA * R ^ (2 : ℝ)) ^ lam = KA ^ (pA * lam) * (R ^ (2 : ℝ)) ^ lam := by
      rw [Real.mul_rpow (Real.rpow_nonneg hKA0 _) hR2, ← Real.rpow_mul hKA0]
    have e2 : (KB ^ pB * Λ ^ (2 * (pB - 1)) * R ^ (2 : ℝ)) ^ (1 - lam) =
        KB ^ (pB * (1 - lam)) * Λ ^ (2 * (pB - 1) * (1 - lam)) *
          (R ^ (2 : ℝ)) ^ (1 - lam) := by
      rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hKB0 _) hΛe) hR2,
        Real.mul_rpow (Real.rpow_nonneg hKB0 _) hΛe, ← Real.rpow_mul hKB0,
        ← Real.rpow_mul hΛ]
    refine le_trans h1 (le_trans h2 (le_of_eq ?_))
    rw [e1, e2]
    calc KA ^ (pA * lam) * (R ^ (2 : ℝ)) ^ lam *
          (KB ^ (pB * (1 - lam)) * Λ ^ (2 * (pB - 1) * (1 - lam)) *
            (R ^ (2 : ℝ)) ^ (1 - lam))
        = KA ^ (pA * lam) * KB ^ (pB * (1 - lam)) * Λ ^ (2 * (pB - 1) * (1 - lam)) *
            ((R ^ (2 : ℝ)) ^ lam * (R ^ (2 : ℝ)) ^ (1 - lam)) := by ring
      _ = KA ^ (pA * lam) * KB ^ (pB * (1 - lam)) * Λ ^ (2 * (pB - 1) * (1 - lam)) *
            R ^ (2 : ℝ) := by rw [e3]
  have hZ0 : (0 : ℝ) ≤ KA ^ (pA * lam) * KB ^ (pB * (1 - lam)) *
      Λ ^ (2 * (pB - 1) * (1 - lam)) * R ^ (2 : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hKA0 _) (Real.rpow_nonneg hKB0 _))
      (Real.rpow_nonneg hΛ _)) hR2
  have h5 : (∫ x, F x ^ (1 / θ) ∂μ) ^ θ ≤
      (KA ^ (pA * lam) * KB ^ (pB * (1 - lam)) * Λ ^ (2 * (pB - 1) * (1 - lam)) *
        R ^ (2 : ℝ)) ^ θ := Real.rpow_le_rpow hIθnn key hθ0.le
  have h6 : (KA ^ (pA * lam) * KB ^ (pB * (1 - lam)) * Λ ^ (2 * (pB - 1) * (1 - lam)) *
        R ^ (2 : ℝ)) ^ θ =
      KA ^ (pA * lam * θ) * KB ^ (pB * (1 - lam) * θ) *
        Λ ^ (2 * (pB - 1) * (1 - lam) * θ) * R ^ (2 * θ) := by
    rw [Real.mul_rpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg hKA0 _)
        (Real.rpow_nonneg hKB0 _)) (Real.rpow_nonneg hΛ _)) hR2,
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hKA0 _) (Real.rpow_nonneg hKB0 _))
        (Real.rpow_nonneg hΛ _),
      Real.mul_rpow (Real.rpow_nonneg hKA0 _) (Real.rpow_nonneg hKB0 _),
      ← Real.rpow_mul hKA0, ← Real.rpow_mul hKB0, ← Real.rpow_mul hΛ, ← Real.rpow_mul hR]
  rw [h6] at h5
  refine le_trans h5 ?_
  have hcA : KA ^ (pA * lam * θ) ≤ KA := by
    have hθpA0 : 0 ≤ θ * pA := mul_nonneg hθ0.le hpA.le
    have hexp : pA * lam * θ ≤ 1 := by
      calc
        pA * lam * θ = lam * (θ * pA) := by ring
        _ ≤ 1 * (θ * pA) := mul_le_mul_of_nonneg_right hlam1 hθpA0
        _ ≤ 1 := by simpa using hθpA
    calc KA ^ (pA * lam * θ) ≤ KA ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hKA hexp
      _ = KA := Real.rpow_one KA
  have hcB : KB ^ (pB * (1 - lam) * θ) ≤ KB ^ (2 : ℝ) := by
    have hθpB0 : 0 ≤ θ * pB := mul_nonneg hθ0.le hpB.le
    have h1mlam_le : 1 - lam ≤ 1 := by linarith only [hlam0]
    have hexp : pB * (1 - lam) * θ ≤ 2 := by
      calc
        pB * (1 - lam) * θ = (1 - lam) * (θ * pB) := by ring
        _ ≤ 1 * (θ * pB) := mul_le_mul_of_nonneg_right h1mlam_le hθpB0
        _ ≤ 2 := by simpa using hθpB
    exact Real.rpow_le_rpow_of_exponent_le hKB hexp
  have hrest : (0 : ℝ) ≤ Λ ^ (2 * (pB - 1) * (1 - lam) * θ) * R ^ (2 * θ) :=
    mul_nonneg (Real.rpow_nonneg hΛ _) (Real.rpow_nonneg hR _)
  calc KA ^ (pA * lam * θ) * KB ^ (pB * (1 - lam) * θ) *
        Λ ^ (2 * (pB - 1) * (1 - lam) * θ) * R ^ (2 * θ)
      = (KA ^ (pA * lam * θ) * KB ^ (pB * (1 - lam) * θ)) *
          (Λ ^ (2 * (pB - 1) * (1 - lam) * θ) * R ^ (2 * θ)) := by ring
    _ ≤ (KA * KB ^ (2 : ℝ)) *
          (Λ ^ (2 * (pB - 1) * (1 - lam) * θ) * R ^ (2 * θ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hcA hcB (Real.rpow_nonneg hKB0 _) hKA0) hrest
    _ = KA * KB ^ (2 : ℝ) * Λ ^ (2 * (pB - 1) * (1 - lam) * θ) * R ^ (2 * θ) := by ring

end RealCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem gnFam (g₀ : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ A : ℕ → ℝ, (∀ k, 0 ≤ A k) ∧
      ∀ (u : SmoothCcTensor g₀ r s) (Λ : ℝ), 0 ≤ Λ →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (u.toSection x) ≤ Λ ^ 2) →
        ∀ k j : ℕ, 0 < j → j < k →
          (∫ x, (riemannianFiberNormSq (I := I) (M := M) g₀ r (s + j) x
                  ((iteratedCovGrad (I := I) g₀ r s j u).toSection x)) ^ ((k : ℝ) / (j : ℝ))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ ((j : ℝ) / (k : ℝ)) ≤
            A k * Λ ^ (2 * (1 - (j : ℝ) / (k : ℝ))) *
              tensorL2Norm (I := I) g₀ r (s + k)
                (iteratedCovGrad (I := I) g₀ r s k u).toFun ^ (2 * (j : ℝ) / (k : ℝ)) := by
  classical
  have h : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : SmoothCcTensor g₀ r s) (Λ : ℝ), 0 ≤ Λ →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (u.toSection x) ≤ Λ ^ 2) →
        ∀ j : ℕ, 0 < j → j < k →
          (∫ x, (riemannianFiberNormSq (I := I) (M := M) g₀ r (s + j) x
                  ((iteratedCovGrad (I := I) g₀ r s j u).toSection x)) ^ ((k : ℝ) / (j : ℝ))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ ((j : ℝ) / (k : ℝ)) ≤
            C * Λ ^ (2 * (1 - (j : ℝ) / (k : ℝ))) *
              tensorL2Norm (I := I) g₀ r (s + k)
                (iteratedCovGrad (I := I) g₀ r s k u).toFun ^ (2 * (j : ℝ) / (k : ℝ)) := by
    intro k
    by_cases hk : 1 ≤ k
    · exact exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
        (I := I) (M := M) g₀ r s k hk
    · exact ⟨0, le_refl 0, fun u Λ hΛ hsup j hj0 hjk => absurd hjk (by omega)⟩
  choose A hA0 hA using h
  exact ⟨A, hA0, fun u Λ hΛ hsup k j hj0 hjk => hA k u Λ hΛ hsup j hj0 hjk⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma gagliardoNirenbergTwoAnchor_EA
    (g₀ : SmoothRiemannianMetric I M) (F : M → ℝ) (hFnn : ∀ x, 0 ≤ F x)
    (pA tA R Λ₀ : ℝ) (A : ℕ → ℝ) (n : ℕ)
    (hpApos : 0 < pA) (htApA : tA * pA = 1) (htA1 : tA ≤ 1) (hRnn : 0 ≤ R)
    (hΛ₀0 : 0 ≤ Λ₀) (hΛ₀1 : Λ₀ ≤ 1) (hA0 : 0 ≤ A (1 + n))
    (hAraw : (∫ x, F x ^ pA ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ tA ≤
      A (1 + n) * Λ₀ ^ (2 * (1 - tA)) * R ^ (2 * tA)) :
    (∫ x, F x ^ pA ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
      max 1 (A (1 + n)) ^ pA * R ^ (2 : ℝ) := by
  have hΛ₀e : Λ₀ ^ (2 * (1 - tA)) ≤ 1 := Real.rpow_le_one hΛ₀0 hΛ₀1 (by nlinarith)
  have hEA1 : (∫ x, F x ^ pA ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ tA ≤
      max 1 (A (1 + n)) * R ^ (2 * tA) := by
    refine le_trans hAraw ?_
    have hstep : A (1 + n) * Λ₀ ^ (2 * (1 - tA)) * R ^ (2 * tA) ≤
        A (1 + n) * 1 * R ^ (2 * tA) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ₀e hA0)
        (Real.rpow_nonneg hRnn _)
    refine le_trans hstep ?_
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 (A (1 + n))) (Real.rpow_nonneg hRnn _)
  have hX : 0 ≤ ∫ x, F x ^ pA ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    MeasureTheory.integral_nonneg (fun x => Real.rpow_nonneg (hFnn x) _)
  refine le_trans (rpowFlip hX hpApos.le htApA hEA1) (le_of_eq ?_)
  rw [Real.mul_rpow (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg hRnn _),
    ← Real.rpow_mul hRnn, show (2 : ℝ) * tA * pA = 2 by rw [mul_assoc, htApA, mul_one]]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma gagliardoNirenbergTwoAnchor_EB
    (g₀ : SmoothRiemannianMetric I M) (F : M → ℝ) (hFnn : ∀ x, 0 ≤ F x)
    (pB tB R Λ₁ : ℝ) (B : ℕ → ℝ) (n : ℕ)
    (hpBpos : 0 < pB) (htBpB : tB * pB = 1) (hRnn : 0 ≤ R) (hΛ₁0 : 0 ≤ Λ₁)
    (hBraw : (∫ x, F x ^ pB ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ tB ≤
      B n * Λ₁ ^ (2 * (1 - tB)) * R ^ (2 * tB)) :
    (∫ x, F x ^ pB ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
      max 1 (B n) ^ pB * Λ₁ ^ (2 * (pB - 1)) * R ^ (2 : ℝ) := by
  have hEB1 : (∫ x, F x ^ pB ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ tB ≤
      max 1 (B n) * Λ₁ ^ (2 * (1 - tB)) * R ^ (2 * tB) := by
    refine le_trans hBraw ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 (B n)) (Real.rpow_nonneg hΛ₁0 _))
      (Real.rpow_nonneg hRnn _)
  have hX : 0 ≤ ∫ x, F x ^ pB ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    MeasureTheory.integral_nonneg (fun x => Real.rpow_nonneg (hFnn x) _)
  refine le_trans (rpowFlip hX hpBpos.le htBpB hEB1) (le_of_eq ?_)
  rw [Real.mul_rpow (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
        (Real.rpow_nonneg hΛ₁0 _)) (Real.rpow_nonneg hRnn _),
      Real.mul_rpow (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg hΛ₁0 _),
      ← Real.rpow_mul hΛ₁0, ← Real.rpow_mul hRnn,
      show (2 : ℝ) * tB * pB = 2 by rw [mul_assoc, htBpB, mul_one],
      show (2 : ℝ) * (1 - tB) * pB = 2 * (pB - 1) by
        nlinarith only [htBpB]]

theorem gagliardoNirenbergTwoAnchor (g₀ : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
      ∀ (Ψ : SmoothCcTensor g₀ r s) {Λ₀ Λ₁ : ℝ}, 0 ≤ Λ₀ → Λ₀ ≤ 1 → 0 ≤ Λ₁ →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (Ψ.toSection x) ≤ Λ₀ ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r (s + 1) x
            ((iteratedCovGrad (I := I) g₀ r s 1 Ψ).toSection x) ≤ Λ₁ ^ 2) →
        ∀ m c : ℕ, 2 ≤ c → c < m → ∀ θ : ℝ,
          ((c : ℝ) - 1) / ((m : ℝ) - 1) ≤ θ → θ ≤ (c : ℝ) / (m : ℝ) →
          (∫ x, (riemannianFiberNormSq (I := I) (M := M) g₀ r (s + c) x
                  ((iteratedCovGrad (I := I) g₀ r s c Ψ).toSection x)) ^ (1 / θ)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ θ ≤
            C m * Λ₁ ^ (2 * ((c : ℝ) - θ * (m : ℝ))) *
              ‖iteratedCovGrad (I := I) g₀ r s m Ψ‖ ^ (2 * θ) := by
  classical
  obtain ⟨A, hA0, hA⟩ := gnFam (I := I) (M := M) g₀ r s
  obtain ⟨B, hB0, hB⟩ := gnFam (I := I) (M := M) g₀ r (s + 1)
  refine ⟨fun m => max 1 (A m) * max 1 (B (m - 1)) ^ (2 : ℝ), fun m => ?_, ?_⟩
  · exact mul_nonneg (le_trans zero_le_one (le_max_left _ _))
      (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  intro Ψ Λ₀ Λ₁ hΛ₀0 hΛ₀1 hΛ₁0 hsup0 hsup1 m c hc2 hcm θ hθlo hθhi
  obtain ⟨d, rfl⟩ : ∃ d, c = 1 + d := ⟨c - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = 1 + n := ⟨m - 1, by omega⟩
  have hd1 : 1 ≤ d := by omega
  have hdn : d < n := by omega
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hdnR : (d : ℝ) < (n : ℝ) := by exact_mod_cast hdn
  have hdpos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le zero_lt_one hd1R
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans hdpos hdnR
  have hcast : ∀ k : ℕ, ((1 + k : ℕ) : ℝ) = 1 + (k : ℝ) := by intro k; push_cast; ring
  rw [hcast d, hcast n] at hθlo hθhi ⊢
  rw [show (1 + (d : ℝ)) - 1 = (d : ℝ) by ring, show (1 + (n : ℝ)) - 1 = (n : ℝ) by ring]
    at hθlo
  obtain ⟨F, hFapp⟩ : ∃ F : M → ℝ, ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ r (s + (1 + d)) x
        ((iteratedCovGrad (I := I) g₀ r s (1 + d) Ψ).toSection x) = F x := ⟨_, fun _ => rfl⟩
  have hAraw := hA Ψ Λ₀ hΛ₀0 hsup0 (1 + n) (1 + d) (by omega) (by omega)
  have hBraw := hB (iteratedCovGrad (I := I) g₀ r s 1 Ψ) Λ₁ hΛ₁0 hsup1 n d (by omega) (by omega)
  rw [hcast d, hcast n] at hAraw
  simp only [hFapp] at hAraw
  rw [← SmoothCcTensor.norm_def (I := I) (M := M)
    (iteratedCovGrad (I := I) g₀ r s (1 + n) Ψ), mul_div_assoc] at hAraw
  simp only [riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g₀ r s 1 d Ψ] at hBraw
  simp only [hFapp] at hBraw
  rw [← SmoothCcTensor.norm_def (I := I) (M := M)
      (iteratedCovGrad (I := I) g₀ r (s + 1) n (iteratedCovGrad (I := I) g₀ r s 1 Ψ)),
    iteratedCovGrad_norm_comp (I := I) (M := M) g₀ r s 1 n Ψ, mul_div_assoc] at hBraw
  have hFnn : ∀ x, 0 ≤ F x := by
    intro x
    rw [← hFapp x]
    exact riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ r (s + (1 + d)) x _
  have hFcont : Continuous F := by
    have hc := SmoothCcTensor.continuous_inner_self (I := I) (M := M)
      (iteratedCovGrad (I := I) g₀ r s (1 + d) Ψ)
    refine hc.congr (fun x => ?_)
    rw [← hFapp x, riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g₀ r
        (s + (1 + d)) x ((iteratedCovGrad (I := I) g₀ r s (1 + d) Ψ).toSection x),
      ← SmoothCcTensor.toFun_apply (I := I) (M := M)
        (iteratedCovGrad (I := I) g₀ r s (1 + d) Ψ) x]
  have : MeasureTheory.IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g₀
  have hint : ∀ p : ℝ, 0 ≤ p → MeasureTheory.Integrable (fun x => F x ^ p)
      (riemannianVolumeMeasure (I := I) (M := M) g₀) := by
    intro p hp
    exact (hFcont.rpow_const (fun _ => Or.inr hp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set R : ℝ := ‖iteratedCovGrad (I := I) g₀ r s (1 + n) Ψ‖ with hRdef
  set tA : ℝ := (1 + (d : ℝ)) / (1 + (n : ℝ)) with htAdef
  set pA : ℝ := (1 + (n : ℝ)) / (1 + (d : ℝ)) with hpAdef
  set tB : ℝ := (d : ℝ) / (n : ℝ) with htBdef
  set pB : ℝ := (n : ℝ) / (d : ℝ) with hpBdef
  have hRnn : (0 : ℝ) ≤ R := norm_nonneg _
  have h1dpos : (0 : ℝ) < 1 + (d : ℝ) := by linarith
  have h1npos : (0 : ℝ) < 1 + (n : ℝ) := by linarith
  have hpApos : 0 < pA := by rw [hpAdef]; exact div_pos h1npos h1dpos
  have htApos : 0 < tA := by rw [htAdef]; exact div_pos h1dpos h1npos
  have hpBpos : 0 < pB := by rw [hpBdef]; exact div_pos hnpos hdpos
  have htBpos : 0 < tB := by rw [htBdef]; exact div_pos hdpos hnpos
  have htApA : tA * pA = 1 := by rw [htAdef, hpAdef]; field_simp
  have htBpB : tB * pB = 1 := by rw [htBdef, hpBdef]; field_simp
  have htA1 : tA ≤ 1 := by rw [htAdef, div_le_one h1npos]; linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le htBpos hθlo
  have hθpA : θ * pA ≤ 1 := by
    calc θ * pA ≤ tA * pA := mul_le_mul_of_nonneg_right hθhi hpApos.le
      _ = 1 := htApA
  have htApB : tA * pB ≤ 2 := by
    rw [htAdef, hpBdef, div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd1R) hnpos.le]
  have hθpB : θ * pB ≤ 2 := by
    calc θ * pB ≤ tA * pB := mul_le_mul_of_nonneg_right hθhi hpBpos.le
      _ ≤ 2 := htApB
  have hpApB : pA < pB := by
    rw [hpAdef, hpBdef, div_lt_div_iff₀ h1dpos hdpos]
    nlinarith only [hdnR]
  have hden : 0 < pB - pA := by linarith
  have hden_ne : pB - pA ≠ 0 := ne_of_gt hden
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ0
  have hinvA : pA ≤ 1 / θ := by
    rw [le_div_iff₀ hθ0]; nlinarith only [hθpA]
  have hinvB : 1 / θ ≤ pB := by
    rw [div_le_iff₀ hθ0]
    nlinarith only [mul_le_mul_of_nonneg_left hθlo hpBpos.le, htBpB]
  set lam : ℝ := (pB - 1 / θ) / (pB - pA) with hlamdef
  have hlam0 : 0 ≤ lam := by
    rw [hlamdef]; exact div_nonneg (by linarith) hden.le
  have hlam1 : lam ≤ 1 := by
    rw [hlamdef, div_le_one hden]; linarith
  have hmix : 1 / θ = lam * pA + (1 - lam) * pB := by
    rw [hlamdef]; field_simp; ring
  have hEA := gagliardoNirenbergTwoAnchor_EA (I := I) (M := M) g₀ F hFnn pA tA R Λ₀ A n
    hpApos htApA htA1 hRnn hΛ₀0 hΛ₀1 (hA0 (1 + n)) hAraw
  have hEB := gagliardoNirenbergTwoAnchor_EB (I := I) (M := M) g₀ F hFnn pB tB R Λ₁ B n
    hpBpos htBpB hRnn hΛ₁0 hBraw
  have hnd_ne : ((n : ℝ) - (d : ℝ)) ≠ 0 := ne_of_gt (by linarith)
  have hlam' : 1 - lam = (1 / θ - pA) / (pB - pA) := by
    rw [hlamdef]; field_simp; ring
  have hq1 : pB - pA = ((n : ℝ) - (d : ℝ)) / ((d : ℝ) * (1 + (d : ℝ))) := by
    rw [hpAdef, hpBdef]; field_simp; ring
  have hq2 : pB - 1 = ((n : ℝ) - (d : ℝ)) / (d : ℝ) := by
    rw [hpBdef]; field_simp
  have hq3 : 1 / θ - pA = ((1 + (d : ℝ)) - θ * (1 + (n : ℝ))) / (θ * (1 + (d : ℝ))) := by
    rw [hpAdef]; field_simp
  have hexp : 2 * (pB - 1) * (1 - lam) * θ = 2 * ((1 + (d : ℝ)) - θ * (1 + (n : ℝ))) := by
    rw [hlam', hq1, hq2, hq3]
    field_simp
  have hcore := gnMixCore (μ := riemannianVolumeMeasure (I := I) (M := M) g₀) F hFnn
    hpApos hpBpos (hint pA hpApos.le) (hint pB hpBpos.le) hθ0 hlam0 hlam1 hmix hθpA hθpB
    hΛ₁0 hRnn (le_max_left 1 (A (1 + n))) (le_max_left 1 (B n)) hEA hEB
  simp only [hFapp]
  rw [show (1 + n) - 1 = n from by omega, ← hexp]
  exact hcore

private lemma gnExpSum {ι : Type*} (s : Finset ι) (cf θ : ι → ℝ) (mR : ℝ)
    (hsum : ∑ j ∈ s, cf j = mR + 1) (hθ : ∑ j ∈ s, θ j = 1) :
    ∑ j ∈ s, 2 * (cf j - θ j * mR) = 2 := by
  have h : ∑ j ∈ s, (cf j - θ j * mR) = 1 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hθ]
    ring
  rw [← Finset.mul_sum, h, mul_one]

private lemma gnFreeWt {ι : Type*} (s : Finset ι) (cf : ι → ℝ) (mR : ℝ)
    (hm1 : 1 < mR) (hcm : ∀ j ∈ s, cf j ≤ mR)
    (hQ : 2 ≤ (s.card : ℝ)) (hsum : ∑ j ∈ s, cf j = mR + 1) :
    ∃ θ : ι → ℝ, ∑ j ∈ s, θ j = 1 ∧
      ∀ j ∈ s, (cf j - 1) / (mR - 1) ≤ θ j ∧ θ j ≤ cf j / mR := by
  have hm0 : (0 : ℝ) < mR := lt_trans zero_lt_one hm1
  have hm10 : (0 : ℝ) < mR - 1 := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (mR + 1 - (s.card : ℝ)) / (mR - 1) := ⟨_, rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ, U = (mR + 1) / mR := ⟨_, rfl⟩
  have hLsum : ∑ j ∈ s, (cf j - 1) / (mR - 1) = L := by
    rw [hLdef, ← Finset.sum_div, Finset.sum_sub_distrib, hsum, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hUsum : ∑ j ∈ s, cf j / mR = U := by
    rw [hUdef, ← Finset.sum_div, hsum]
  have hL1 : L ≤ 1 := by
    rw [hLdef, div_le_one hm10]; linarith
  have hU1 : (1 : ℝ) < U := by
    rw [hUdef, lt_div_iff₀ hm0]; linarith
  have hUL : (0 : ℝ) < U - L := by linarith
  obtain ⟨tt, httdef⟩ : ∃ tt : ℝ, tt = (1 - L) / (U - L) := ⟨_, rfl⟩
  have htt0 : (0 : ℝ) ≤ tt := by rw [httdef]; exact div_nonneg (by linarith) hUL.le
  have htt1 : tt ≤ 1 := by rw [httdef, div_le_one hUL]; linarith
  have httUL : tt * (U - L) = 1 - L := by
    rw [httdef]; exact div_mul_cancel₀ _ (ne_of_gt hUL)
  refine ⟨fun j => (1 - tt) * ((cf j - 1) / (mR - 1)) + tt * (cf j / mR), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hLsum, hUsum]
    linear_combination httUL
  · intro j hj
    have hcj := hcm j hj
    have hab : (cf j - 1) / (mR - 1) ≤ cf j / mR := by
      rw [div_le_div_iff₀ hm10 hm0]
      nlinarith
    refine ⟨by nlinarith only [mul_nonneg htt0 (sub_nonneg.mpr hab)], ?_⟩
    nlinarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - tt) (sub_nonneg.mpr hab)]

theorem gnProdJet (g₀ : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ (Ψ : SmoothCcTensor g₀ r s) {Λ₀ Λ₁ : ℝ}, 0 ≤ Λ₀ → Λ₀ ≤ 1 → 0 ≤ Λ₁ →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (Ψ.toSection x) ≤ Λ₀ ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r (s + 1) x
            ((iteratedCovGrad (I := I) g₀ r s 1 Ψ).toSection x) ≤ Λ₁ ^ 2) →
        ∀ (m N : ℕ) (c : Fin N → ℕ) (t : Finset (Fin N)),
          (∀ j ∈ t, 2 ≤ c j) → (∀ j, j ∉ t → c j = 0) → 2 ≤ t.card →
          (∑ j ∈ t, c j) = m + 1 →
          (∫ x, ∏ j : Fin N, riemannianFiberNormSq (I := I) (M := M) g₀ r (s + c j) x
                  ((iteratedCovGrad (I := I) g₀ r s (c j) Ψ).toSection x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            K m * Λ₁ ^ 2 * ‖iteratedCovGrad (I := I) g₀ r s m Ψ‖ ^ 2 := by
  classical
  obtain ⟨C, hC0, hC⟩ := gagliardoNirenbergTwoAnchor (I := I) (M := M) g₀ r s
  refine ⟨fun m => max 1 (C m) ^ (m + 1),
    fun m => pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _, ?_⟩
  intro Ψ Λ₀ Λ₁ hΛ₀0 hΛ₀1 hΛ₁0 hsup0 hsup1 m N c t hc2 hc0 hQ2 hsum
  have hcard : 2 * t.card ≤ m + 1 := by
    have h1 : ∑ _j ∈ t, 2 ≤ ∑ j ∈ t, c j := Finset.sum_le_sum hc2
    rw [Finset.sum_const, smul_eq_mul, hsum] at h1
    omega
  have hcltm : ∀ j ∈ t, c j < m := by
    intro j hj
    have h1 : c j + ∑ i ∈ t.erase j, c i = m + 1 := by
      rw [Finset.add_sum_erase _ _ hj]; exact hsum
    have h2 : ∑ _i ∈ t.erase j, 2 ≤ ∑ i ∈ t.erase j, c i :=
      Finset.sum_le_sum (fun i hi => hc2 i (Finset.mem_of_mem_erase hi))
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 : (t.erase j).card = t.card - 1 := Finset.card_erase_of_mem hj
    omega
  have hm1 : 1 < m := by omega
  have hmR1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hmR0 : (0 : ℝ) < (m : ℝ) := lt_trans zero_lt_one hmR1
  have hcfsum : ∑ j ∈ t, ((c j : ℝ)) = (m : ℝ) + 1 := by
    rw [← Nat.cast_sum, hsum]; push_cast; ring
  obtain ⟨θ, hθsum, hθband⟩ := gnFreeWt t (fun j => (c j : ℝ)) (m : ℝ) hmR1
    (fun j hj => by exact_mod_cast (hcltm j hj).le)
    (by exact_mod_cast hQ2) hcfsum
  have hθpos : ∀ j ∈ t, 0 < θ j := by
    intro j hj
    have h2 : (2 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast hc2 j hj
    have hlo := (hθband j hj).1
    have hpos : (0 : ℝ) < ((c j : ℝ) - 1) / ((m : ℝ) - 1) :=
      div_pos (by linarith) (by linarith)
    linarith
  have hαnn : ∀ j ∈ t, 0 ≤ 2 * ((c j : ℝ) - θ j * (m : ℝ)) := by
    intro j hj
    have hhi := (le_div_iff₀ hmR0).mp (hθband j hj).2
    linarith
  have hθ2nn : ∀ j ∈ t, 0 ≤ 2 * θ j := fun j hj => by have := hθpos j hj; linarith
  have hΛone : ∀ j ∈ (Finset.univ : Finset (Fin N)) \ t, ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ r (s + c j) x
        ((iteratedCovGrad (I := I) g₀ r s (c j) Ψ).toSection x) ≤ 1 := by
    have hgen : ∀ k : ℕ, k = 0 → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ r (s + k) x
          ((iteratedCovGrad (I := I) g₀ r s k Ψ).toSection x) ≤ 1 := by
      rintro k rfl x
      have h2 : Λ₀ ^ 2 ≤ 1 := pow_le_one₀ hΛ₀0 hΛ₀1
      simpa using le_trans (hsup0 x) h2
    exact fun j hj x => hgen (c j) (hc0 j (Finset.mem_sdiff.mp hj).2) x
  have hsd : (Finset.univ : Finset (Fin N)) \ ((Finset.univ : Finset (Fin N)) \ t) = t :=
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ t)
  have hhold := holder_integral_prod_riemannianFiberNormSq_le_of_sup_bound
    (I := I) (M := M) g₀ (Finset.univ : Finset (Fin N))
    ((Finset.univ : Finset (Fin N)) \ t) Finset.sdiff_subset (fun _ => r) (fun j => s + c j)
    (fun j => iteratedCovGrad (I := I) g₀ r s (c j) Ψ) (fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) hΛone θ (by rw [hsd]; exact hθpos) (by rw [hsd]; exact hθsum)
  rw [hsd, Finset.prod_const_one, one_mul] at hhold
  refine le_trans hhold ?_
  have hfacnn : ∀ j ∈ t, (0 : ℝ) ≤
      (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ r (s + c j) x
          ((iteratedCovGrad (I := I) g₀ r s (c j) Ψ).toSection x) ^ (1 / θ j)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ θ j := fun j _ =>
    Real.rpow_nonneg (MeasureTheory.integral_nonneg (fun x => Real.rpow_nonneg
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ r (s + c j) x _) _)) _
  have hfac : ∀ j ∈ t,
      (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ r (s + c j) x
          ((iteratedCovGrad (I := I) g₀ r s (c j) Ψ).toSection x) ^ (1 / θ j)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ θ j ≤
        C m * Λ₁ ^ (2 * ((c j : ℝ) - θ j * (m : ℝ))) *
          ‖iteratedCovGrad (I := I) g₀ r s m Ψ‖ ^ (2 * θ j) := fun j hj =>
    hC Ψ hΛ₀0 hΛ₀1 hΛ₁0 hsup0 hsup1 m (c j) (hc2 j hj) (hcltm j hj) (θ j)
      (hθband j hj).1 (hθband j hj).2
  refine le_trans (Finset.prod_le_prod₀ hfacnn hfac) ?_
  have hαsum : ∑ j ∈ t, 2 * ((c j : ℝ) - θ j * (m : ℝ)) = 2 :=
    gnExpSum t (fun j => (c j : ℝ)) θ (m : ℝ) hcfsum hθsum
  have hθ2sum : ∑ j ∈ t, 2 * θ j = 2 := by rw [← Finset.mul_sum, hθsum, mul_one]
  have hR0 : (0 : ℝ) ≤ ‖iteratedCovGrad (I := I) g₀ r s m Ψ‖ := norm_nonneg _
  have hprodeq : ∏ j ∈ t, (C m * Λ₁ ^ (2 * ((c j : ℝ) - θ j * (m : ℝ))) *
        ‖iteratedCovGrad (I := I) g₀ r s m Ψ‖ ^ (2 * θ j)) =
      C m ^ t.card * Λ₁ ^ (2 : ℝ) *
        ‖iteratedCovGrad (I := I) g₀ r s m Ψ‖ ^ (2 : ℝ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      ← Real.rpow_sum_of_nonneg hΛ₁0 hαnn, ← Real.rpow_sum_of_nonneg hR0 hθ2nn,
      hαsum, hθ2sum]
  have hrp : ∀ y : ℝ, y ^ (2 : ℝ) = y ^ 2 := by
    intro y; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hprodeq, hrp, hrp]
  have hCle : C m ^ t.card ≤ max 1 (C m) ^ (m + 1) :=
    le_trans (pow_le_pow_left₀ (hC0 m) (le_max_right _ _) _)
      (pow_le_pow_right₀ (le_max_left _ _) (by omega))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCle (sq_nonneg Λ₁)) (sq_nonneg _)

end DifferentialGeometry.Integral.Connection
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/TensorHilbert/Interpolation/GagliardoNirenbergTwoAnchor.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/TensorHilbert/GridWindow/ProductBounds.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Integral.Connection

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem contRiemannianFiberNormSq (g₀ : SmoothRiemannianMetric I M) {r s : ℕ}
    (S : SmoothCcTensor g₀ r s) :
    Continuous (fun x : M => riemannianFiberNormSq (I := I) (M := M) g₀ r s x
      (S.toSection x)) := by
  have hc := Integral.L2.SmoothCcTensor.continuous_inner_self (I := I) (M := M) S
  refine hc.congr (fun x => ?_)
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g₀ r s x
      (S.toSection x),
    ← Integral.L2.SmoothCcTensor.toFun_apply (I := I) (M := M) S x]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem intCapMul (g₀ : SmoothRiemannianMetric I M) {r s t : ℕ}
    (A : SmoothCcTensor g₀ r s) (B : SmoothCcTensor g₀ r t) {Λ : ℝ}
    (hA : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ r s x
      (A.toSection x) ≤ Λ ^ 2) :
    (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (A.toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ r t x (B.toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤ Λ ^ 2 * ‖B‖ ^ 2 := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  set μ : MeasureTheory.Measure M := riemannianVolumeMeasure (I := I) (M := M) g₀ with hμ
  have : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have hBint : MeasureTheory.Integrable
      (fun x => riemannianFiberNormSq (I := I) (M := M) g₀ r t x (B.toSection x)) μ := by
    rw [hμ]
    exact integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ r t B
  have hprod : MeasureTheory.Integrable
      (fun x => riemannianFiberNormSq (I := I) (M := M) g₀ r s x (A.toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g₀ r t x (B.toSection x)) μ :=
    ((contRiemannianFiberNormSq (I := I) (M := M) g₀ A).mul
      (contRiemannianFiberNormSq (I := I) (M := M) g₀ B)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono : (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (A.toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g₀ r t x (B.toSection x) ∂μ) ≤
      ∫ x, Λ ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ r t x (B.toSection x) ∂μ := by
    refine MeasureTheory.integral_mono hprod (hBint.const_mul _) (fun x => ?_)
    exact mul_le_mul_of_nonneg_right (hA x)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ r t x _)
  refine hmono.trans ?_
  rw [MeasureTheory.integral_const_mul]
  have hnorm : ‖B‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ r t x (B.toSection x) ∂μ := by
    rw [SmoothCcTensor.norm_def, hμ]
    exact tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ r t B
  rw [hnorm]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem normSqSmul (g₀ : SmoothRiemannianMetric I M) {r s : ℕ} (c : ℝ)
    (S : SmoothCcTensor g₀ r s) :
    ‖(c • S : SmoothCcTensor g₀ r s)‖ ^ 2 = c ^ 2 * ‖S‖ ^ 2 := by
  classical
  have h1 : ‖(c • S : SmoothCcTensor g₀ r s)‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ r s x ((c • S).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) := by
    rw [SmoothCcTensor.norm_def]
    exact tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ r s _
  have h2 : ‖S‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ r s x (S.toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) := by
    rw [SmoothCcTensor.norm_def]
    exact tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ r s S
  rw [h1, h2, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  dsimp only
  rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
    DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ r s x c _]

theorem gridIntUnit (g₀ : SmoothRiemannianMetric I M) (rb sb : ℕ) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (P : SmoothCcTensor g₀ rb sb) {Λ₀ : ℝ}, 0 ≤ Λ₀ → Λ₀ ≤ 1 →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ rb sb x
          (P.toSection x) ≤ Λ₀ ^ 2) →
        ∀ (i : ℕ), 1 ≤ i → ∀ (n : ℕ), n ≤ i → ∀ (e : Fin n → ℕ), (∑ m, e m) = i →
          (∫ x, ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ rb (sb + e m) x
                  ((iteratedCovGrad (I := I) g₀ rb sb (e m) P).toSection x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            K i * ‖iteratedCovGrad (I := I) g₀ rb sb i P‖ ^ 2 := by
  classical
  set Cgn : ℕ → ℝ := fun k =>
    if h : 1 ≤ k then
      (DifferentialGeometry.Analysis.Sobolev.Tensor.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
        (I := I) (M := M) g₀ rb sb k h).choose
    else 0 with hCgn
  have hCgn_nn : ∀ k, 0 ≤ Cgn k := by
    intro k
    simp only [hCgn]
    split_ifs with h
    · exact (DifferentialGeometry.Analysis.Sobolev.Tensor.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
        (I := I) (M := M) g₀ rb sb k h).choose_spec.1
    · exact le_refl 0
  refine ⟨fun i => (i : ℝ) * (max (Cgn i) 1) ^ (7 * i), ?_, ?_⟩
  · intro i
    refine mul_nonneg (Nat.cast_nonneg i) (pow_nonneg ?_ _)
    exact le_trans zero_le_one (le_max_right _ _)
  · intro P Λ₀ hΛ₀0 hΛ₀1 hsup i hi1 n hn e he
    have hC_nn : 0 ≤ Cgn i := hCgn_nn i
    have hGN := (DifferentialGeometry.Analysis.Sobolev.Tensor.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
      (I := I) (M := M) g₀ rb sb i hi1).choose_spec.2 P Λ₀ hΛ₀0 hsup
    have hCeq : (DifferentialGeometry.Analysis.Sobolev.Tensor.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
        (I := I) (M := M) g₀ rb sb i hi1).choose = Cgn i := by
      simp only [hCgn, dite_eq_left hi1]
    rw [hCeq] at hGN
    have hmain := grid_prod_int_le (I := I) (M := M) g₀ P
      (R := ‖iteratedCovGrad (I := I) g₀ rb sb i P‖) (norm_nonneg _) i hi1 hΛ₀0 hsup
      (le_refl _) hC_nn hGN n hn e he
    refine hmain.2.trans ?_
    have hmax : max Λ₀ (max (Cgn i) 1) = max (Cgn i) 1 :=
      max_eq_right (le_trans hΛ₀1 (le_max_right _ _))
    rw [hmax]

theorem gridIntTwo (g₀ : SmoothRiemannianMetric I M) (rb sb : ℕ) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (P : SmoothCcTensor g₀ rb sb) {Λ₀ : ℝ}, 0 ≤ Λ₀ → Λ₀ ≤ 1 →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ rb sb x
          (P.toSection x) ≤ Λ₀ ^ 2) →
        ∀ (i d₁ d₂ : ℕ), 2 ≤ i → d₁ + d₂ = i →
          (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ rb (sb + d₁) x
                  ((iteratedCovGrad (I := I) g₀ rb sb d₁ P).toSection x) *
                riemannianFiberNormSq (I := I) (M := M) g₀ rb (sb + d₂) x
                  ((iteratedCovGrad (I := I) g₀ rb sb d₂ P).toSection x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            K i * ‖iteratedCovGrad (I := I) g₀ rb sb i P‖ ^ 2 := by
  classical
  obtain ⟨K, hK_nn, hK⟩ := gridIntUnit (I := I) (M := M) g₀ rb sb
  refine ⟨K, hK_nn, ?_⟩
  intro P Λ₀ hΛ₀0 hΛ₀1 hsup i d₁ d₂ hi2 hd
  have hi1 : 1 ≤ i := by omega
  have h := hK P hΛ₀0 hΛ₀1 hsup i hi1 2 hi2 ![d₁, d₂] (by
    rw [Fin.sum_univ_two]; exact hd)
  refine le_trans (le_of_eq ?_) h
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  dsimp only
  rw [Fin.prod_univ_two]
  rfl

private lemma gridIntGrad_high_tail (Λ₁ Rtop K : ℝ)
    (hRtop : 0 ≤ Rtop ^ 2) (hK : 0 ≤ K) :
    K * (max Λ₁ 1 ^ 2 * Rtop ^ 2) ≤ max K 1 * (1 + Λ₁ ^ 2) * Rtop ^ 2 := by
  have hΛsq : max Λ₁ 1 ^ 2 ≤ 1 + Λ₁ ^ 2 := by
    rcases le_total Λ₁ 1 with h | h
    · rw [max_eq_right h]; nlinarith only [sq_nonneg Λ₁]
    · rw [max_eq_left h]; nlinarith
  have hKmax : K ≤ max K 1 := le_max_left _ _
  have hstep : K * (max Λ₁ 1 ^ 2 * Rtop ^ 2) ≤ K * ((1 + Λ₁ ^ 2) * Rtop ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΛsq hRtop) hK
  refine hstep.trans ?_
  have hpos : 0 ≤ (1 + Λ₁ ^ 2) * Rtop ^ 2 := mul_nonneg (by positivity) hRtop
  nlinarith only [mul_le_mul_of_nonneg_right hKmax hpos]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private lemma gridIntGrad_low
    (g₀ : SmoothRiemannianMetric I M)
    (K2 : ℕ → ℝ)
    (P : SmoothCcTensor g₀ 0 2) {Λ₁ : ℝ}
    (hcap : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
      ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) ≤ Λ₁ ^ 2)
    (m d₁ d₂ : ℕ) (hm2 : ¬ 2 ≤ m) (hd : d₁ + d₂ = m) :
    (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (1 + d₁)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (1 + d₁) P).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (1 + d₂)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (1 + d₂) P).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
      max (K2 m) 1 * (1 + Λ₁ ^ 2) * ‖iteratedCovGrad (I := I) g₀ 0 2 (1 + m) P‖ ^ 2 := by
  classical
  set Rtop : ℝ := ‖iteratedCovGrad (I := I) g₀ 0 2 (1 + m) P‖ with hRtop
  have hRtop_nn : (0 : ℝ) ≤ Rtop ^ 2 := sq_nonneg _
  have hΛsq_nn : (0 : ℝ) ≤ Λ₁ ^ 2 := sq_nonneg _
  have hone_le : (1 : ℝ) ≤ max (K2 m) 1 := le_max_right _ _
  have hcase : (1 + d₁) = 1 ∧ (1 + d₂) = 1 + m ∨
      (1 + d₂) = 1 ∧ (1 + d₁) = 1 + m := by omega
  have hpos : (0 : ℝ) ≤ (1 + Λ₁ ^ 2) * Rtop ^ 2 :=
    mul_nonneg (by linarith [hΛsq_nn]) hRtop_nn
  have hfin : Λ₁ ^ 2 * Rtop ^ 2 ≤ max (K2 m) 1 * (1 + Λ₁ ^ 2) * Rtop ^ 2 := by
    calc Λ₁ ^ 2 * Rtop ^ 2 ≤ (1 + Λ₁ ^ 2) * Rtop ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) hRtop_nn
      _ ≤ max (K2 m) 1 * ((1 + Λ₁ ^ 2) * Rtop ^ 2) := le_mul_of_one_le_left hpos hone_le
      _ = max (K2 m) 1 * (1 + Λ₁ ^ 2) * Rtop ^ 2 := by ring
  rcases hcase with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
  · have hd1 : d₁ = 0 := by omega
    have hd2 : d₂ = m := by omega
    subst d₁; subst d₂
    exact le_trans (intCapMul (I := I) (M := M) g₀
      (iteratedCovGrad (I := I) g₀ 0 2 1 P)
      (iteratedCovGrad (I := I) g₀ 0 2 (1 + m) P) hcap) hfin
  · have hd1 : d₂ = 0 := by omega
    have hd2 : d₁ = m := by omega
    subst d₁; subst d₂
    have hcomm : (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (1 + m)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (1 + m) P).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
            ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) =
        ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
              ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (1 + m)) x
              ((iteratedCovGrad (I := I) g₀ 0 2 (1 + m) P).toSection x) ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      ring
    rw [hcomm]
    exact le_trans (intCapMul (I := I) (M := M) g₀
      (iteratedCovGrad (I := I) g₀ 0 2 1 P)
      (iteratedCovGrad (I := I) g₀ 0 2 (1 + m) P) hcap) hfin

theorem gridIntGrad (g₀ : SmoothRiemannianMetric I M) :
    ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2) {Λ₁ : ℝ}, 0 ≤ Λ₁ →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
          ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) ≤ Λ₁ ^ 2) →
        ∀ (k c₁ c₂ : ℕ), 1 ≤ c₁ → 1 ≤ c₂ → c₁ + c₂ = k + 1 →
          (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + c₁) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 c₁ P).toSection x) *
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + c₂) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 c₂ P).toSection x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            K k * (1 + Λ₁ ^ 2) * ‖iteratedCovGrad (I := I) g₀ 0 2 k P‖ ^ 2 := by
  classical
  obtain ⟨K2, hK2_nn, h2⟩ := gridIntTwo (I := I) (M := M) g₀ 0 (2 + 1)
  refine ⟨fun k => max (K2 (k - 1)) 1, fun k => le_trans zero_le_one (le_max_right _ _), ?_⟩
  intro P Λ₁ hΛ₁0 hcap k c₁ c₂ hc₁ hc₂ hsum
  obtain ⟨m, rfl⟩ : ∃ m, k = 1 + m := ⟨k - 1, by omega⟩
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  set μ : MeasureTheory.Measure M := riemannianVolumeMeasure (I := I) (M := M) g₀ with hμ
  have : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  set Rtop : ℝ := ‖iteratedCovGrad (I := I) g₀ 0 2 (1 + m) P‖ with hRtop
  have hRtop_nn : (0 : ℝ) ≤ Rtop ^ 2 := sq_nonneg _
  have hKidx : (1 + m) - 1 = m := by omega
  have hK2m_nn : 0 ≤ K2 m := hK2_nn m
  have hΛsq_nn : (0 : ℝ) ≤ Λ₁ ^ 2 := sq_nonneg _
  simp only [hKidx]
  have hKmax : K2 m ≤ max (K2 m) 1 := le_max_left _ _
  have hone_le : (1 : ℝ) ≤ max (K2 m) 1 := le_max_right _ _
  by_cases hm2 : 2 ≤ m
  · set Λ : ℝ := max Λ₁ 1 with hΛdef
    have hΛ1 : (1 : ℝ) ≤ Λ := le_max_right _ _
    have hΛ_pos : (0 : ℝ) < Λ := lt_of_lt_of_le zero_lt_one hΛ1
    have hΛ_ne : Λ ≠ 0 := ne_of_gt hΛ_pos
    set u : SmoothCcTensor g₀ 0 (2 + 1) := iteratedCovGrad (I := I) g₀ 0 2 1 P with hu
    set v : SmoothCcTensor g₀ 0 (2 + 1) := (Λ⁻¹ : ℝ) • u with hv
    have hvsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
        (v.toSection x) ≤ (1 : ℝ) ^ 2 := by
      intro x
      have hsm : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x (v.toSection x) =
          (Λ⁻¹) ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
            (u.toSection x) := by
        rw [hv, SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
          DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 (2 + 1) x (Λ⁻¹) _]
      rw [hsm]
      have hcapx : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x (u.toSection x) ≤
          Λ ^ 2 := by
        refine le_trans (hcap x) ?_
        have hle : Λ₁ ≤ Λ := le_max_left _ _
        nlinarith only [hΛ₁0, hle, hΛ1]
      have hinv_nn : (0 : ℝ) ≤ (Λ⁻¹) ^ 2 := sq_nonneg _
      have hmul : (Λ⁻¹) ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
          (u.toSection x) ≤ (Λ⁻¹) ^ 2 * Λ ^ 2 :=
        mul_le_mul_of_nonneg_left hcapx hinv_nn
      refine hmul.trans (le_of_eq ?_)
      field_simp
    have hjet : ∀ (d : ℕ) (x : M),
        Λ ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 1) + d) x
            ((iteratedCovGrad (I := I) g₀ 0 (2 + 1) d v).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (1 + d)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (1 + d) P).toSection x) := by
      intro d x
      rw [hv, DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad_smul_real
        (I := I) (M := M) g₀ 0 (2 + 1) d (Λ⁻¹) u,
        SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
        DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ 0 ((2 + 1) + d) x (Λ⁻¹) _, hu,
        riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g₀ 0 2 1 d P x]
      field_simp
    have htop : Λ ^ 2 * ‖iteratedCovGrad (I := I) g₀ 0 (2 + 1) m v‖ ^ 2 = Rtop ^ 2 := by
      rw [hv, DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad_smul_real
        (I := I) (M := M) g₀ 0 (2 + 1) m (Λ⁻¹) u,
        normSqSmul (I := I) (M := M) g₀ (Λ⁻¹) _, hu,
        iteratedCovGrad_norm_comp (I := I) (M := M) g₀ 0 2 1 m P, ← hRtop]
      field_simp
    obtain ⟨d₁, rfl⟩ : ∃ d, c₁ = 1 + d := ⟨c₁ - 1, by omega⟩
    obtain ⟨d₂, rfl⟩ : ∃ d, c₂ = 1 + d := ⟨c₂ - 1, by omega⟩
    have hdsum : d₁ + d₂ = m := by omega
    have hgrid := h2 v (Λ₀ := 1) zero_le_one (le_refl 1) hvsup m d₁ d₂ hm2 hdsum
    have hlhs : (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (1 + d₁)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (1 + d₁) P).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (1 + d₂)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (1 + d₂) P).toSection x) ∂μ) =
        Λ ^ 4 * ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 1) + d₁) x
              ((iteratedCovGrad (I := I) g₀ 0 (2 + 1) d₁ v).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 1) + d₂) x
              ((iteratedCovGrad (I := I) g₀ 0 (2 + 1) d₂ v).toSection x) ∂μ := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      dsimp only
      rw [← hjet d₁ x, ← hjet d₂ x]
      ring
    rw [hlhs]
    have hΛ4_nn : (0 : ℝ) ≤ Λ ^ 4 := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left hgrid hΛ4_nn) ?_
    have hcollapse : Λ ^ 4 * (K2 m * ‖iteratedCovGrad (I := I) g₀ 0 (2 + 1) m v‖ ^ 2) =
        K2 m * (Λ ^ 2 * (Λ ^ 2 * ‖iteratedCovGrad (I := I) g₀ 0 (2 + 1) m v‖ ^ 2)) := by
      ring
    rw [hcollapse, htop]
    exact gridIntGrad_high_tail Λ₁ Rtop (K2 m) hRtop_nn hK2m_nn
  · obtain ⟨d₁, rfl⟩ : ∃ d, c₁ = 1 + d := ⟨c₁ - 1, by omega⟩
    obtain ⟨d₂, rfl⟩ : ∃ d, c₂ = 1 + d := ⟨c₂ - 1, by omega⟩
    have hdsum : d₁ + d₂ = m := by omega
    exact gridIntGrad_low (I := I) (M := M) g₀ K2 P hcap m d₁ d₂ hm2 hdsum

theorem gridIntPull (g₀ : SmoothRiemannianMetric I M) :
    ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2) {Λ₀ Λ₁ : ℝ}, 0 ≤ Λ₀ → Λ₀ ≤ 1 →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
          (P.toSection x) ≤ Λ₀ ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
          ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) ≤ Λ₁ ^ 2) →
        ∀ (k : ℕ), 1 ≤ k → ∀ (n : ℕ), n ≤ k → ∀ (e : Fin n → ℕ), (∑ m, e m) = k →
          (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) *
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            Λ₁ ^ 2 * (K k * ‖iteratedCovGrad (I := I) g₀ 0 2 k P‖ ^ 2) := by
  classical
  obtain ⟨K, hK_nn, hK⟩ := gridIntUnit (I := I) (M := M) g₀ 0 2
  refine ⟨K, hK_nn, ?_⟩
  intro P Λ₀ Λ₁ hΛ₀0 hΛ₀1 hsup hcap k hk1 n hn e he
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  have hGcont : Continuous (fun x : M => ∏ m : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) :=
    continuous_finsetProd _ (fun m _ => contRiemannianFiberNormSq (I := I) (M := M) g₀ _)
  have hGint : MeasureTheory.Integrable (fun x : M => ∏ m : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
        ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    hGcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPint : MeasureTheory.Integrable (fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
          ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) *
        ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    ((contRiemannianFiberNormSq (I := I) (M := M) g₀ _).mul hGcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono := MeasureTheory.integral_mono hPint (hGint.const_mul (Λ₁ ^ 2)) (fun x => by
    exact mul_le_mul_of_nonneg_right (hcap x)
      (Finset.prod_nonneg (fun m _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + e m) x _)))
  rw [MeasureTheory.integral_const_mul] at hmono
  refine hmono.trans ?_
  exact mul_le_mul_of_nonneg_left (hK P hΛ₀0 hΛ₀1 hsup k hk1 n hn e he) (sq_nonneg Λ₁)

omit [BoundarylessManifold I M] in
theorem gradCapLin (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (T : SmoothCcTensor g₀ 0 2) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
            ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) ≤
          c * ∑ j ∈ Finset.range 3, ‖iteratedCovGrad (I := I) g₀ 0 2 (1 + j) T‖ ^ 2 := by
  classical
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g₀ 0 (2 + 1)
  have hw : Module.finrank ℝ E / 2 + 2 = 3 := by omega
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro T x
  refine le_trans (hC (iteratedCovGrad (I := I) g₀ 0 2 1 T) x) ?_
  rw [hw]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (sq_nonneg C)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [iteratedCovGrad_norm_comp (I := I) (M := M) g₀ 0 2 1 j T]

end DifferentialGeometry.Integral.Connection

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/TensorHilbert/GridWindow/ProductBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/TensorHilbert/GridWindow/Marked.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise
    riemannianFiberNormSq_nonneg)

noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Integral.Connection

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def HasMarkedGridWindow (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {r c : ℕ} (X : SmoothCcTensor g₀ r c) (u : ℕ) (K : ℕ → ℝ) : Prop :=
  ∀ (i : ℕ) (x : M),
    riemannianFiberNormSq (I := I) (M := M) g₀ r (c + i) x
        ((iteratedCovGrad (I := I) g₀ r c i X).toSection x) ≤
      K i * Combinatorics.markGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) u i

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private lemma mkWnn (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (x : M) (u i : ℕ) :
    (0 : ℝ) ≤ Combinatorics.markGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) u i :=
  Combinatorics.markGrid_nn _ (covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P x) u i

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private lemma mkW1 (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (x : M) (i : ℕ) :
    (1 : ℝ) ≤ Combinatorics.markGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) 0 i :=
  Combinatorics.one_le_markGrid0 _ (covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P x) i

omit [SigmaCompactSpace M] in
theorem markedGridWindow_operatorFieldComposition_bound (g₀ : SmoothRiemannianMetric I M) {p a b : ℕ} (u v : ℕ)
    (Φ : SmoothCcTensor g₀ a b) (W : SmoothCcTensor g₀ p a)
    (P : SmoothCcTensor g₀ 0 2) {KΦ KW : ℕ → ℝ}
    (hKΦ : ∀ i, 0 ≤ KΦ i) (hKW : ∀ l, 0 ≤ KW l)
    (hΦ : ∀ (i' : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ a (b + i') x
          ((iteratedCovGrad (I := I) g₀ a b i' Φ).toSection x) ≤
        KΦ i' * Combinatorics.markGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) u i')
    (hW : ∀ (l : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ p (a + l) x
          ((iteratedCovGrad (I := I) g₀ p a l W).toSection x) ≤
        KW l * Combinatorics.markGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) v l)
    (n : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ p (b + n) x
        ((iteratedCovGrad (I := I) g₀ p b n
          (ccOperatorFieldComp (I := I) (M := M) g₀ p a b Φ W)).toSection x) ≤
      operatorFieldCompositionGridConstant (E := E) 0 0 KΦ KW n *
        Combinatorics.markGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (u + v) n := by
  classical
  set bP : ℕ → ℝ := covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x with hbP_def
  have hbP : ∀ j, 0 ≤ bP j := covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P x
  have hmkn : 0 ≤ Combinatorics.markGrid bP (u + v) n :=
    Combinatorics.markGrid_nn bP hbP _ _
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ n p a b Φ W x) ?_
  rw [operatorFieldCompositionGridConstant, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) n)
  have hterm : ∀ i' ∈ Finset.range (n + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ a (b + i') x
          ((iteratedCovGrad (I := I) g₀ a b i' Φ).toSection x) *
        ∑ l ∈ Finset.range (n + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ p (a + l) x
            ((iteratedCovGrad (I := I) g₀ p a l W).toSection x) ≤
      ∑ l ∈ Finset.range (n + 1),
        (KΦ i' * KW l *
          Combinatorics.antidiagonalTupleGridWindowMulConst (i' + 0) (l + 0)) *
          Combinatorics.markGrid bP (u + v) n := by
    intro i' hi'
    have hi'n : i' ≤ n := by rw [Finset.mem_range] at hi'; omega
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (fun l hl => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun l _ _ => ?_))
    swap
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hKΦ i') (hKW l))
        (Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg _ _)) hmkn
    · have hln : l ≤ n - i' := by
        rw [Finset.mem_range] at hl; omega
      have hmul := Combinatorics.markGrid_mul bP hbP u v i' l
      have hmono := Combinatorics.markGrid_mono bP hbP (u + v)
        (show i' + l ≤ n by omega)
      have hwc_nn : 0 ≤ Combinatorics.antidiagonalTupleGridWindowMulConst i' l :=
        Combinatorics.antidiagonalTupleGridWindowMulConst_nonneg _ _
      have hprod :
          riemannianFiberNormSq (I := I) (M := M) g₀ a (b + i') x
              ((iteratedCovGrad (I := I) g₀ a b i' Φ).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g₀ p (a + l) x
              ((iteratedCovGrad (I := I) g₀ p a l W).toSection x) ≤
          (KΦ i' * Combinatorics.markGrid bP u i') *
            (KW l * Combinatorics.markGrid bP v l) :=
        mul_le_mul (hΦ i' x) (hW l x) (riemannianFiberNormSq_nonneg _ _ _ _ _)
          (mul_nonneg (hKΦ i') (Combinatorics.markGrid_nn bP hbP _ _))
      calc riemannianFiberNormSq (I := I) (M := M) g₀ a (b + i') x
              ((iteratedCovGrad (I := I) g₀ a b i' Φ).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g₀ p (a + l) x
              ((iteratedCovGrad (I := I) g₀ p a l W).toSection x)
          ≤ (KΦ i' * Combinatorics.markGrid bP u i') *
              (KW l * Combinatorics.markGrid bP v l) := hprod
        _ = KΦ i' * KW l *
              (Combinatorics.markGrid bP u i' * Combinatorics.markGrid bP v l) := by ring
        _ ≤ KΦ i' * KW l *
              (Combinatorics.antidiagonalTupleGridWindowMulConst i' l *
                Combinatorics.markGrid bP (u + v) (i' + l)) :=
            mul_le_mul_of_nonneg_left hmul (mul_nonneg (hKΦ i') (hKW l))
        _ ≤ KΦ i' * KW l *
              (Combinatorics.antidiagonalTupleGridWindowMulConst i' l *
                Combinatorics.markGrid bP (u + v) n) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hKΦ i') (hKW l))
            exact mul_le_mul_of_nonneg_left hmono hwc_nn
        _ = (KΦ i' * KW l *
              Combinatorics.antidiagonalTupleGridWindowMulConst (i' + 0) (l + 0)) *
              Combinatorics.markGrid bP (u + v) n := by
            simp only [Nat.add_zero]; ring
  calc ∑ i' ∈ Finset.range (n + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ a (b + i') x
            ((iteratedCovGrad (I := I) g₀ a b i' Φ).toSection x) *
          ∑ l ∈ Finset.range (n + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ p (a + l) x
              ((iteratedCovGrad (I := I) g₀ p a l W).toSection x)
      ≤ ∑ i' ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          (KΦ i' * KW l *
            Combinatorics.antidiagonalTupleGridWindowMulConst (i' + 0) (l + 0)) *
            Combinatorics.markGrid bP (u + v) n :=
        Finset.sum_le_sum hterm
    _ = (∑ i' ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
          KΦ i' * KW l *
            Combinatorics.antidiagonalTupleGridWindowMulConst (i' + 0) (l + 0)) *
          Combinatorics.markGrid bP (u + v) n := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i' _ => by rw [Finset.sum_mul])

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem hasMarkedGridWindow_of_pointwise_bound (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {r c : ℕ} (X : SmoothCcTensor g₀ r c) {S : ℕ → ℝ} (hS : ∀ i, 0 ≤ S i)
    (hX : ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ r (c + i) x
        ((iteratedCovGrad (I := I) g₀ r c i X).toSection x) ≤ S i) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P X 0 S := by
  intro i x
  exact le_trans (hX i x)
    (le_mul_of_one_le_right (hS i) (mkW1 (I := I) (M := M) g₀ P x i))

omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasMarkedGridWindow_of_antidiagonalTupleGridWindow_bound (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {r c : ℕ} (X : SmoothCcTensor g₀ r c) {K : ℕ → ℝ}
    (hX : ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ r (c + i) x
          ((iteratedCovGrad (I := I) g₀ r c i X).toSection x) ≤
        K i * Combinatorics.antidiagonalTupleGridWindow
          (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1)) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P X 0 K := hX

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasMarkedGridWindow_base (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (hP0 : ∀ x : M, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 0 ≤ 1) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P P 0 (fun _ => 1) := by
  intro i x
  set b : ℕ → ℝ := covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x with hb_def
  have hb : ∀ j, 0 ≤ b j := covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P x
  have hgoal : b i ≤ Combinatorics.markGrid b 0 i := by
    match i with
    | 0 =>
        rw [Combinatorics.markGrid_zero, Combinatorics.antidiagonalTupleGridWindow,
          Finset.sum_range_one, Combinatorics.antidiagonalTupleGrid_zero]
        exact hP0 x
    | (k + 1) =>
        refine le_trans ?_ (Combinatorics.antidiagonalTupleGrid_le_window b hb
          (k := k + 1) (w := k + 1 + 1) (by omega))
        have h := Combinatorics.single_factor_mul_antidiagonalTupleGrid_le b hb 0 (k + 1)
          (by omega)
        rwa [Combinatorics.antidiagonalTupleGrid_zero, mul_one, Nat.zero_add] at h
  rw [one_mul]
  exact hgoal

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem hasMarkedGridWindow_covariantDerivative_base (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P (covGrad (I := I) (M := M) g₀ 0 2 P) 1
      (fun _ => 1) := by
  intro i x
  set b : ℕ → ℝ := covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x with hb_def
  have hb : ∀ j, 0 ≤ b j := covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P x
  rw [riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs (I := I) (M := M) g₀ 0 2 i P x, one_mul]
  have h := Combinatorics.markOne_of_term b hb (j := i) (c := i) (k := 0) (by omega)
  rwa [Combinatorics.antidiagonalTupleGrid_zero, mul_one] at h

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasMarkedGridWindow_of_top_order_decomposition (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {r c : ℕ} (X : SmoothCcTensor g₀ r c) {Ktop : ℝ} (hKtop : 0 ≤ Ktop)
    {Kc : ℕ → ℝ} (hKc : ∀ i, 0 ≤ Kc i)
    (hX : ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ r (c + i) x
          ((iteratedCovGrad (I := I) g₀ r c i X).toSection x) ≤
        Ktop * covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (i + 1) +
          Kc i * ∑ k ∈ Finset.range i,
            covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (i - k) *
              Combinatorics.antidiagonalTupleGrid
                (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (k + 1)) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P X 1 (fun i => Ktop + Kc i * i) := by
  intro i x
  classical
  set b : ℕ → ℝ := covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x with hb_def
  have hb : ∀ j, 0 ≤ b j := covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P x
  set W : ℝ := Combinatorics.markGrid b 1 i with hW_def
  have hWnn : 0 ≤ W := Combinatorics.markGrid_nn b hb 1 i
  have htop : b (i + 1) ≤ W := by
    have h := Combinatorics.markOne_of_term b hb (j := i) (c := i) (k := 0) (by omega)
    rwa [Combinatorics.antidiagonalTupleGrid_zero, mul_one] at h
  have hres : ∀ k ∈ Finset.range i,
      b (i - k) * Combinatorics.antidiagonalTupleGrid b (k + 1) ≤ W := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hidx : i - k - 1 + 1 = i - k := by omega
    have h := Combinatorics.markOne_of_term b hb (j := i) (c := i - k - 1) (k := k + 1)
      (by omega)
    rwa [hidx] at h
  have hsum : (∑ k ∈ Finset.range i,
      b (i - k) * Combinatorics.antidiagonalTupleGrid b (k + 1)) ≤ (i : ℝ) * W := by
    calc (∑ k ∈ Finset.range i, b (i - k) * Combinatorics.antidiagonalTupleGrid b (k + 1))
        ≤ ∑ _k ∈ Finset.range i, W := Finset.sum_le_sum hres
      _ = (i : ℝ) * W := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine le_trans (hX i x) ?_
  have h1 : Ktop * b (i + 1) ≤ Ktop * W := mul_le_mul_of_nonneg_left htop hKtop
  have h2 : Kc i * (∑ k ∈ Finset.range i,
      b (i - k) * Combinatorics.antidiagonalTupleGrid b (k + 1)) ≤
      Kc i * ((i : ℝ) * W) := mul_le_mul_of_nonneg_left hsum (hKc i)
  have hgoal : Ktop * W + Kc i * ((i : ℝ) * W) = (Ktop + Kc i * i) * W := by ring
  linarith only [h1, h2, hgoal.le, hgoal.ge]

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasMarkedGridWindow_of_antidiagonalTupleGrid_bound (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (hP0 : ∀ x : M, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 0 ≤ 1)
    {r c : ℕ} (X : SmoothCcTensor g₀ r c) {K : ℕ → ℝ} (hK : ∀ i, 0 ≤ K i)
    (hX : ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ r (c + i) x
          ((iteratedCovGrad (I := I) g₀ r c i X).toSection x) ≤
        K i * Combinatorics.antidiagonalTupleGrid
          (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (i + 1)) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P X 1
      (fun i => K i * Combinatorics.antidiagonalTupleGridCount (i + 1)) := by
  intro i x
  set b : ℕ → ℝ := covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x with hb_def
  have hb : ∀ j, 0 ≤ b j := covariantJetFiberNormSqGrid_nonneg (I := I) (M := M) g₀ P x
  refine le_trans (hX i x) ?_
  have hstep := Combinatorics.atgLeMark1 b hb (hP0 x) i
  calc K i * Combinatorics.antidiagonalTupleGrid b (i + 1)
      ≤ K i * (Combinatorics.antidiagonalTupleGridCount (i + 1) *
          Combinatorics.markGrid b 1 i) := mul_le_mul_of_nonneg_left hstep (hK i)
    _ = (K i * Combinatorics.antidiagonalTupleGridCount (i + 1)) *
          Combinatorics.markGrid b 1 i := by ring

omit [SigmaCompactSpace M] in
theorem hasMarkedGridWindow_operatorFieldComp (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {p a b : ℕ} (Φ : SmoothCcTensor g₀ a b) (W : SmoothCcTensor g₀ p a)
    {u v : ℕ} {KΦ KW : ℕ → ℝ} (hKΦ : ∀ i, 0 ≤ KΦ i) (hKW : ∀ l, 0 ≤ KW l)
    (hΦ : HasMarkedGridWindow (I := I) (M := M) g₀ P Φ u KΦ)
    (hW : HasMarkedGridWindow (I := I) (M := M) g₀ P W v KW) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P (ccOperatorFieldComp (I := I) (M := M) g₀ p a b Φ W)
      (u + v) (operatorFieldCompositionGridConstant (E := E) 0 0 KΦ KW) := by
  intro n x
  exact markedGridWindow_operatorFieldComposition_bound (I := I) (M := M) g₀ u v Φ W P hKΦ hKW hΦ hW n x

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem hasMarkedGridWindow_mono (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {r c u : ℕ} {X : SmoothCcTensor g₀ r c} {K K' : ℕ → ℝ}
    (hKK : ∀ i, K i ≤ K' i) (hX : HasMarkedGridWindow (I := I) (M := M) g₀ P X u K) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P X u K' := by
  intro i x
  exact le_trans (hX i x)
    (mul_le_mul_of_nonneg_right (hKK i) (mkWnn (I := I) (M := M) g₀ P x u i))

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [CompactSpace M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem hasMarkedGridWindow_congr (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {r c u : ℕ} {X Y : SmoothCcTensor g₀ r c} {K : ℕ → ℝ} (hXY : Y = X)
    (hX : HasMarkedGridWindow (I := I) (M := M) g₀ P X u K) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P Y u K := by
  rw [hXY]; exact hX

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem hasMarkedGridWindow_add (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {r c u : ℕ} {X Y : SmoothCcTensor g₀ r c} {KX KY : ℕ → ℝ}
    (hX : HasMarkedGridWindow (I := I) (M := M) g₀ P X u KX)
    (hY : HasMarkedGridWindow (I := I) (M := M) g₀ P Y u KY) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P (X + Y) u (fun i => 2 * KX i + 2 * KY i) := by
  intro i x
  have hsplit : riemannianFiberNormSq (I := I) (M := M) g₀ r (c + i) x
        ((iteratedCovGrad (I := I) g₀ r c i (X + Y)).toSection x) ≤
      2 * riemannianFiberNormSq (I := I) (M := M) g₀ r (c + i) x
          ((iteratedCovGrad (I := I) g₀ r c i X).toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ r (c + i) x
          ((iteratedCovGrad (I := I) g₀ r c i Y).toSection x) := by
    rw [iteratedCovGrad_add (I := I) g₀ r c i X Y, SmoothCcTensor.toSection_add,
      ContMDiffSection.coe_add, Pi.add_apply]
    exact riemannianFiberNormSq_add_le (I := I) (M := M) g₀ r (c + i) x _ _
  refine hsplit.trans ?_
  have h1 := hX i x
  have h2 := hY i x
  nlinarith [h1, h2, mkWnn (I := I) (M := M) g₀ P x u i]

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem hasMarkedGridWindow_smul (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {r c u : ℕ} {X : SmoothCcTensor g₀ r c} {K : ℕ → ℝ} (t : ℝ)
    (hX : HasMarkedGridWindow (I := I) (M := M) g₀ P X u K) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P (t • X) u (fun i => t ^ 2 * K i) := by
  intro i x
  have heq : riemannianFiberNormSq (I := I) (M := M) g₀ r (c + i) x
        ((iteratedCovGrad (I := I) g₀ r c i (t • X)).toSection x) =
      t ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ r (c + i) x
        ((iteratedCovGrad (I := I) g₀ r c i X).toSection x) := by
    rw [DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad_smul_real
      (I := I) (M := M) g₀ r c i t X,
      SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul (I := I) (M := M) g₀ r (c + i) x t _]
  rw [heq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hX i x) (sq_nonneg t)

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem hasMarkedGridWindow_neg (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {r c u : ℕ} {X : SmoothCcTensor g₀ r c} {K : ℕ → ℝ}
    (hX : HasMarkedGridWindow (I := I) (M := M) g₀ P X u K) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P (-X) u K := by
  have hneg : (-X) = (-1 : ℝ) • X := by rw [neg_smul, one_smul]
  rw [hneg]
  refine hasMarkedGridWindow_mono (I := I) (M := M) g₀ P (fun i => ?_)
    (hasMarkedGridWindow_smul (I := I) (M := M) g₀ P (-1 : ℝ) hX)
  norm_num

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem hasMarkedGridWindow_sub (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {r c u : ℕ} {X Y : SmoothCcTensor g₀ r c} {KX KY : ℕ → ℝ}
    (hX : HasMarkedGridWindow (I := I) (M := M) g₀ P X u KX)
    (hY : HasMarkedGridWindow (I := I) (M := M) g₀ P Y u KY) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P (X - Y) u (fun i => 2 * KX i + 2 * KY i) := by
  have h := hasMarkedGridWindow_add (I := I) (M := M) g₀ P hX (hasMarkedGridWindow_neg (I := I) (M := M) g₀ P hY)
  rwa [← sub_eq_add_neg] at h

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasMarkedGridWindow_reindex (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {r c u : ℕ} {X : SmoothCcTensor g₀ r c} {K : ℕ → ℝ} (ρ : Equiv.Perm (Fin r))
    (hX : HasMarkedGridWindow (I := I) (M := M) g₀ P X u K) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ r c X ρ) u K := by
  intro i x
  rw [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ r c X ρ i x]
  exact hX i x

omit [SigmaCompactSpace M] in
theorem hasMarkedGridWindow_domainReindex (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {r c u : ℕ} {X : SmoothCcTensor g₀ r c} {K : ℕ → ℝ} (σ : Equiv.Perm (Fin c))
    (hX : HasMarkedGridWindow (I := I) (M := M) g₀ P X u K) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P
      (rsDomDomCongrSection (I := I) (M := M) g₀ r c σ X) u K := by
  intro i x
  rw [riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M) g₀ r c σ X
    (rsDomDomCongrSection (I := I) (M := M) g₀ r c σ X)
    (fun y d => by rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) i x]
  exact hX i x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem hasMarkedGridWindow_covariantDomainReindex (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {c u : ℕ} {X : SmoothCcTensor g₀ 0 c} {K : ℕ → ℝ} (σ : Equiv.Perm (Fin c))
    (hX : HasMarkedGridWindow (I := I) (M := M) g₀ P X u K) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P (domDomCongrSection (I := I) g₀ σ X) u K := by
  intro i x
  rw [riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀ σ X i x]
  exact hX i x

omit [SigmaCompactSpace M] in
theorem hasMarkedGridWindow_slotExtend (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {r c u : ℕ} {X : SmoothCcTensor g₀ r c} {K : ℕ → ℝ}
    (hX : HasMarkedGridWindow (I := I) (M := M) g₀ P X u K) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P (slotExtend (I := I) (M := M) g₀ r c X) u
      (fun i => (Module.finrank ℝ E : ℝ) * K i) := by
  intro i x
  have hfr : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ r c X i x) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hX i x) hfr

omit [SigmaCompactSpace M] in
theorem hasMarkedGridWindow_slotExtendIter (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {r c u : ℕ} {X : SmoothCcTensor g₀ r c} {K : ℕ → ℝ} (w : ℕ)
    (hX : HasMarkedGridWindow (I := I) (M := M) g₀ P X u K) :
    HasMarkedGridWindow (I := I) (M := M) g₀ P (slotExtendIter (I := I) (M := M) g₀ r c w X) u
      (fun i => (Module.finrank ℝ E : ℝ) ^ w * K i) := by
  induction w with
  | zero =>
      have hzero : slotExtendIter (I := I) (M := M) g₀ r c 0 X = X := by
        rfl
      rw [hzero]
      simpa only [pow_zero, one_mul] using hX
  | succ w ih =>
      have hrec : slotExtendIter (I := I) (M := M) g₀ r c (w + 1) X =
          slotExtend (I := I) (M := M) g₀ (r + w) (c + w)
            (slotExtendIter (I := I) (M := M) g₀ r c w X) := rfl
      have h := hasMarkedGridWindow_slotExtend (I := I) (M := M) g₀ P ih
      rw [← hrec] at h
      refine hasMarkedGridWindow_mono (I := I) (M := M) g₀ P (fun i => ?_) h
      simp only [pow_succ]
      ring_nf
      exact le_of_eq rfl

theorem exists_markedGridWindow_highOrder_integral_bound (g₀ : SmoothRiemannianMetric I M) :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2) {Λ₀ Λ₁ : ℝ}, 0 ≤ Λ₀ → Λ₀ ≤ 1 → 0 ≤ Λ₁ →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
          (P.toSection x) ≤ Λ₀ ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
          ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) ≤ Λ₁ ^ 2) →
        ∀ (m c₁ c₂ k n : ℕ) (e : Fin n → ℕ), 2 ≤ c₁ → 2 ≤ c₂ → 1 ≤ k → n ≤ k →
          (∑ q, e q) = k → (∀ q, e q ≠ 1) → c₁ + c₂ + k = m + 1 →
          (∫ x, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x c₁ *
                covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x c₂ *
                ∏ q : Fin n, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (e q)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            K m * (1 + Λ₁ ^ 2) * ‖iteratedCovGrad (I := I) g₀ 0 2 m P‖ ^ 2 := by
  classical
  obtain ⟨K, hK0, hK⟩ := Integral.Connection.gnProdJet (I := I) (M := M) g₀ 0 2
  refine ⟨K, hK0, ?_⟩
  intro P Λ₀ Λ₁ hΛ₀0 hΛ₀1 hΛ₁0 hsup0 hsup1 m c₁ c₂ k n e hc₁ hc₂ hk1 hnk he hne hsum
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin (n + 2) → ℕ, cc = Fin.cons c₁ (Fin.cons c₂ e) := ⟨_, rfl⟩
  have hcc0 : cc 0 = c₁ := by rw [hcc]; simp
  have hcc1 : cc (Fin.succ 0) = c₂ := by rw [hcc]; simp
  have hccne1 : ∀ j : Fin (n + 2), cc j ≠ 1 := by
    intro j
    rw [hcc]
    induction j using Fin.cases with
    | zero => simp only [Fin.cons_zero]; omega
    | succ i =>
        simp only [Fin.cons_succ]
        induction i using Fin.cases with
        | zero => simp only [Fin.cons_zero]; omega
        | succ q => simp only [Fin.cons_succ]; exact hne q
  have hccsum : ∑ j : Fin (n + 2), cc j = c₁ + c₂ + k := by
    simp only [hcc, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [he]; omega
  obtain ⟨t, htdef⟩ : ∃ t : Finset (Fin (n + 2)),
      t = Finset.univ.filter (fun j => cc j ≠ 0) := ⟨_, rfl⟩
  have hmemt : ∀ j : Fin (n + 2), j ∈ t ↔ cc j ≠ 0 := by
    intro j; rw [htdef]; simp
  have hc2t : ∀ j ∈ t, 2 ≤ cc j := by
    intro j hj
    have h0 := (hmemt j).mp hj
    have h1 := hccne1 j
    omega
  have hc0t : ∀ j : Fin (n + 2), j ∉ t → cc j = 0 := by
    intro j hj
    by_contra h
    exact hj ((hmemt j).mpr h)
  have hQ2 : 2 ≤ t.card := by
    have hsub : ({0, Fin.succ 0} : Finset (Fin (n + 2))) ⊆ t := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact (hmemt _).mpr (by rw [hcc0]; omega)
      · exact (hmemt _).mpr (by rw [hcc1]; omega)
    have hcard : ({0, Fin.succ 0} : Finset (Fin (n + 2))).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    calc (2 : ℕ) = ({0, Fin.succ 0} : Finset (Fin (n + 2))).card := hcard.symm
      _ ≤ t.card := Finset.card_le_card hsub
  have hsumt : ∑ j ∈ t, cc j = m + 1 := by
    rw [Finset.sum_subset (Finset.subset_univ t) (fun j _ hj => hc0t j hj), hccsum]
    exact hsum
  have hint : ∀ x : M,
      covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x c₁ * covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x c₂ *
          ∏ q : Fin n, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (e q) =
        ∏ j : Fin (n + 2), riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + cc j) x
          ((iteratedCovGrad (I := I) g₀ 0 2 (cc j) P).toSection x) := by
    intro x
    change _ = ∏ j : Fin (n + 2), covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (cc j)
    simp only [hcc, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  have hmain := hK P hΛ₀0 hΛ₀1 hΛ₁0 hsup0 hsup1 m (n + 2) cc t hc2t hc0t hQ2 hsumt
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hint)]
  refine hmain.trans ?_
  have h1 : Λ₁ ^ 2 ≤ 1 + Λ₁ ^ 2 := by nlinarith [sq_nonneg Λ₁]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (hK0 m)) (sq_nonneg _)

private lemma leTame {c R K L J : ℝ} (hcKL : c ≤ K * L) (hKL0 : 0 ≤ K * L)
    (hR0 : 0 ≤ R) (hRJ : R ≤ J) : c * R ≤ K * L * J := by
  calc c * R ≤ K * L * R := mul_le_mul_of_nonneg_right hcKL hR0
    _ ≤ K * L * J := mul_le_mul_of_nonneg_left hRJ hKL0

theorem markedGridWindow_monomial_bound (g₀ : SmoothRiemannianMetric I M) :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2) {Λ₀ Λ₁ : ℝ}, 0 ≤ Λ₀ → Λ₀ ≤ 1 → 0 ≤ Λ₁ →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
          (P.toSection x) ≤ Λ₀ ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
          ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) ≤ Λ₁ ^ 2) →
        ∀ (m c₁ c₂ k n : ℕ) (e : Fin n → ℕ), 1 ≤ c₁ → 1 ≤ c₂ → n ≤ k →
          (∑ q, e q) = k → c₁ + c₂ + k ≤ m + 1 →
          (∫ x, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x c₁ *
                covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x c₂ *
                ∏ q : Fin n, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (e q)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            K m * (1 + Λ₁ ^ 2) *
              (1 + ∑ j ∈ Finset.range (m + 1),
                ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨KU, hKU_nn, hU⟩ := gridIntUnit (I := I) (M := M) g₀ 0 2
  obtain ⟨KP, hKP_nn, hPull⟩ := gridIntPull (I := I) (M := M) g₀
  obtain ⟨KG, hKG_nn, hGrad⟩ := gridIntGrad (I := I) (M := M) g₀
  obtain ⟨KH, hKH_nn, hHigh⟩ := exists_markedGridWindow_highOrder_integral_bound (I := I) (M := M) g₀
  refine ⟨fun m => (∑ s ∈ Finset.range (m + 1), KU s) + KP m + KG m + KH m,
    fun m => by
      have h1 : (0 : ℝ) ≤ ∑ s ∈ Finset.range (m + 1), KU s :=
        Finset.sum_nonneg (fun s _ => hKU_nn s)
      have := hKP_nn m; have := hKG_nn m; have := hKH_nn m; linarith, ?_⟩
  intro P Λ₀ Λ₁ hΛ₀0 hΛ₀1 hΛ₁0 hsup hcap m c₁ c₂ k n e hc₁ hc₂ hnk he hsum
  set Kmon : ℝ := (∑ s ∈ Finset.range (m + 1), KU s) + KP m + KG m + KH m with hKmon_def
  set JS : ℝ := 1 + ∑ j ∈ Finset.range (m + 1),
    ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 with hJS_def
  have hKUsum_nn : (0 : ℝ) ≤ ∑ s ∈ Finset.range (m + 1), KU s :=
    Finset.sum_nonneg (fun s _ => hKU_nn s)
  have hKmon_nn : (0 : ℝ) ≤ Kmon := by
    have := hKP_nn m; have := hKG_nn m; have := hKH_nn m
    simp only [hKmon_def]; linarith
  have hL1 : (1 : ℝ) ≤ 1 + Λ₁ ^ 2 := by nlinarith [sq_nonneg Λ₁]
  have hKL0 : (0 : ℝ) ≤ Kmon * (1 + Λ₁ ^ 2) := mul_nonneg hKmon_nn (by linarith)
  have hjet : ∀ s : ℕ, s ≤ m →
      ‖iteratedCovGrad (I := I) g₀ 0 2 s P‖ ^ 2 ≤ JS := by
    intro s hs
    have hmem : s ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum
      (f := fun j => ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)
      (fun j _ => sq_nonneg _) hmem
    simp only [hJS_def]; linarith
  by_cases hlt : c₁ + c₂ + k ≤ m
  · set f : Fin (n + 2) → ℕ := Fin.cons c₁ (Fin.cons c₂ e) with hf_def
    have hfsum : (∑ q, f q) = c₁ + c₂ + k := by
      rw [hf_def, Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [he]
      omega
    have hpt : ∀ x : M,
        covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x c₁ * covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x c₂ *
            ∏ q : Fin n, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (e q) =
          ∏ q : Fin (n + 2), riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + f q) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (f q) P).toSection x) := by
      intro x
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_assoc]
      rfl
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
    have hres := hU P hΛ₀0 hΛ₀1 hsup (c₁ + c₂ + k) (by omega) (n + 2) (by omega) f hfsum
    refine le_trans hres (leTame ?_ hKL0 (sq_nonneg _) (hjet _ (by omega)))
    have hmem : c₁ + c₂ + k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := KU) (fun s _ => hKU_nn s) hmem
    have := hKP_nn m; have := hKG_nn m; have := hKH_nn m
    have hK : KU (c₁ + c₂ + k) ≤ Kmon := by simp only [hKmon_def]; linarith
    nlinarith [hK, hKmon_nn, hL1]
  · have htop : c₁ + c₂ + k = m + 1 := by omega
    have hm1 : 1 ≤ m := by omega
    by_cases h1 : c₁ = 1
    · subst h1
      set f : Fin (n + 1) → ℕ := Fin.cons c₂ e with hf_def
      have hfsum : (∑ q, f q) = m := by
        rw [hf_def, Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [he]; omega
      have hpt : ∀ x : M,
          covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 1 * covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x c₂ *
              ∏ q : Fin n, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (e q) =
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
                ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) *
              ∏ q : Fin (n + 1), riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + f q) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (f q) P).toSection x) := by
        intro x
        rw [Fin.prod_univ_succ, mul_assoc]
        rfl
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
      have hres := hPull P hΛ₀0 hΛ₀1 hsup hcap m hm1 (n + 1) (by omega) f hfsum
      refine le_trans hres ?_
      have hrw : Λ₁ ^ 2 * (KP m * ‖iteratedCovGrad (I := I) g₀ 0 2 m P‖ ^ 2) =
          (Λ₁ ^ 2 * KP m) * ‖iteratedCovGrad (I := I) g₀ 0 2 m P‖ ^ 2 := by ring
      rw [hrw]
      refine leTame ?_ hKL0 (sq_nonneg _) (hjet m (le_refl _))
      have hKP : KP m ≤ Kmon := by
        have := hKG_nn m; have := hKH_nn m; simp only [hKmon_def]; linarith
      nlinarith [hKP, hKP_nn m, hKmon_nn, sq_nonneg Λ₁]
    · by_cases h2 : c₂ = 1
      · subst h2
        set f : Fin (n + 1) → ℕ := Fin.cons c₁ e with hf_def
        have hfsum : (∑ q, f q) = m := by
          rw [hf_def, Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          rw [he]; omega
        have hpt : ∀ x : M,
            covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x c₁ * covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x 1 *
                ∏ q : Fin n, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (e q) =
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) *
                ∏ q : Fin (n + 1), riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + f q) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 (f q) P).toSection x) := by
          intro x
          have hring : ∀ A B C : ℝ, A * B * C = B * (A * C) := by intros; ring
          rw [Fin.prod_univ_succ, hring]
          rfl
        rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
        have hres := hPull P hΛ₀0 hΛ₀1 hsup hcap m hm1 (n + 1) (by omega) f hfsum
        refine le_trans hres ?_
        have hrw : Λ₁ ^ 2 * (KP m * ‖iteratedCovGrad (I := I) g₀ 0 2 m P‖ ^ 2) =
            (Λ₁ ^ 2 * KP m) * ‖iteratedCovGrad (I := I) g₀ 0 2 m P‖ ^ 2 := by ring
        rw [hrw]
        refine leTame ?_ hKL0 (sq_nonneg _) (hjet m (le_refl _))
        have hKP : KP m ≤ Kmon := by
          have := hKG_nn m; have := hKH_nn m; simp only [hKmon_def]; linarith
        nlinarith [hKP, hKP_nn m, hKmon_nn, sq_nonneg Λ₁]
      · have hc₁2 : 2 ≤ c₁ := by omega
        have hc₂2 : 2 ≤ c₂ := by omega
        by_cases hk0 : k = 0
        · subst hk0
          have hn0 : n = 0 := by omega
          subst hn0
          have hpt : ∀ x : M,
              covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x c₁ * covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x c₂ *
                  ∏ q : Fin 0, covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (e q) =
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + c₁) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 c₁ P).toSection x) *
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + c₂) x
                    ((iteratedCovGrad (I := I) g₀ 0 2 c₂ P).toSection x) := by
            intro x
            rw [Fin.prod_univ_zero, mul_one]
            rfl
          rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
          have hres := hGrad P hΛ₁0 hcap m c₁ c₂ (by omega) (by omega) (by omega)
          refine le_trans hres ?_
          refine leTame ?_ hKL0 (sq_nonneg _) (hjet m (le_refl _))
          have hKG : KG m ≤ Kmon := by
            have := hKP_nn m; have := hKH_nn m; simp only [hKmon_def]; linarith
          nlinarith [hKG, hKG_nn m, hKmon_nn, sq_nonneg Λ₁]
        · have hk1 : 1 ≤ k := by omega
          by_cases hone : ∃ q : Fin n, e q = 1
          · obtain ⟨q₀, hq₀⟩ := hone
            have hnpos : 0 < n := by
              rcases Nat.eq_zero_or_pos n with h | h
              · exact absurd (q₀.isLt) (by omega)
              · exact h
            obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
            set e' : Fin n' → ℕ := fun q => e (q₀.succAbove q) with he'_def
            have he'sum : (∑ q, e' q) = k - 1 := by
              have hs := Fin.sum_univ_succAbove e q₀
              rw [he, hq₀] at hs
              simp only [he'_def]
              omega
            set f : Fin (n' + 2) → ℕ := Fin.cons c₁ (Fin.cons c₂ e') with hf_def
            have hfsum : (∑ q, f q) = m := by
              rw [hf_def, Fin.sum_univ_succ, Fin.cons_zero]
              simp only [Fin.cons_succ]
              rw [Fin.sum_univ_succ, Fin.cons_zero]
              simp only [Fin.cons_succ]
              rw [he'sum]
              omega
            have hpt : ∀ x : M,
                covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x c₁ *
                    covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x c₂ *
                    ∏ q : Fin (n' + 1), covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (e q) =
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
                      ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) *
                    ∏ q : Fin (n' + 2),
                      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + f q) x
                        ((iteratedCovGrad (I := I) g₀ 0 2 (f q) P).toSection x) := by
              intro x
              have hsplit := Fin.prod_univ_succAbove
                (fun q => covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (e q)) q₀
              have hring : ∀ A B C D : ℝ, A * B * (C * D) = C * (A * (B * D)) := by
                intros; ring
              rw [hsplit, hq₀, Fin.prod_univ_succ, Fin.prod_univ_succ, hring]
              rfl
            rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
            have hres := hPull P hΛ₀0 hΛ₀1 hsup hcap m hm1 (n' + 2) (by omega) f hfsum
            refine le_trans hres ?_
            have hrw : Λ₁ ^ 2 * (KP m * ‖iteratedCovGrad (I := I) g₀ 0 2 m P‖ ^ 2) =
                (Λ₁ ^ 2 * KP m) * ‖iteratedCovGrad (I := I) g₀ 0 2 m P‖ ^ 2 := by ring
            rw [hrw]
            refine leTame ?_ hKL0 (sq_nonneg _) (hjet m (le_refl _))
            have hKP : KP m ≤ Kmon := by
              have := hKG_nn m; have := hKH_nn m; simp only [hKmon_def]; linarith
            nlinarith [hKP, hKP_nn m, hKmon_nn, sq_nonneg Λ₁]
          · simp only [not_exists] at hone
            have hres := hHigh P hΛ₀0 hΛ₀1 hΛ₁0 hsup hcap m c₁ c₂ k n e
              hc₁2 hc₂2 hk1 hnk he hone htop
            refine le_trans hres ?_
            refine leTame ?_ hKL0 (sq_nonneg _) (hjet m (le_refl _))
            have hKH : KH m ≤ Kmon := by
              have := hKP_nn m; have := hKG_nn m; simp only [hKmon_def]; linarith
            nlinarith [hKH, hKH_nn m, hKmon_nn, sq_nonneg Λ₁]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [CompactSpace M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private lemma contGB (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (j : ℕ) : Continuous (fun x : M => covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x j) := by
  have hc : Continuous (fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) := by
    have h := Integral.L2.SmoothCcTensor.continuous_inner_self (I := I) (M := M)
      (iteratedCovGrad (I := I) g₀ 0 2 j P)
    refine h.congr (fun x => ?_)
    rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g₀ 0 (2 + j) x
        ((iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x),
      ← Integral.L2.SmoothCcTensor.toFun_apply (I := I) (M := M)
        (iteratedCovGrad (I := I) g₀ 0 2 j P) x]
  exact hc

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [CompactSpace M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private lemma contGrid (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (k : ℕ) : Continuous (fun x : M =>
      Combinatorics.antidiagonalTupleGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) k) := by
  classical
  have heq : (fun x : M =>
        Combinatorics.antidiagonalTupleGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) k)
      = fun x : M => ∑ n' ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n' k,
            ∏ q : Fin n', covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (e q) := rfl
  rw [heq]
  exact continuous_finsetSum _ (fun n' _ => continuous_finsetSum _ (fun e _ =>
    continuous_finsetProd _ (fun q _ => contGB (I := I) (M := M) g₀ P (e q))))

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [CompactSpace M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private lemma contMk (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (u w : ℕ) : Continuous (fun x : M =>
      Combinatorics.markGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) u w) := by
  classical
  induction u generalizing w with
  | zero =>
      have heq : (fun x : M =>
            Combinatorics.markGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) 0 w)
          = fun x : M => ∑ k ∈ Finset.range (w + 1),
              Combinatorics.antidiagonalTupleGrid
                (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) k := rfl
      rw [heq]
      exact continuous_finsetSum _ (fun k _ => contGrid (I := I) (M := M) g₀ P k)
  | succ u ih =>
      have heq : (fun x : M =>
            Combinatorics.markGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (u + 1) w)
          = fun x : M => ∑ c ∈ Finset.range (w + 1),
              covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x (c + 1) *
                Combinatorics.markGrid (covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) u (w - c) := rfl
      rw [heq]
      exact continuous_finsetSum _ (fun c _ =>
        (contGB (I := I) (M := M) g₀ P (c + 1)).mul (ih (w - c)))

theorem markedGridWindow_zeroOrder_jet_bound (g₀ : SmoothRiemannianMetric I M) :
    ∃ K0 : ℕ → ℝ, (∀ n, 0 ≤ K0 n) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2),
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
          (P.toSection x) ≤ 1) →
        ∀ {r c : ℕ} (X : SmoothCcTensor g₀ r c) {K : ℕ → ℝ}, (∀ i, 0 ≤ K i) →
          HasMarkedGridWindow (I := I) (M := M) g₀ P X 0 K →
          ∀ n : ℕ,
            ‖iteratedCovGrad (I := I) g₀ r c n X‖ ^ 2 ≤
              K n * K0 n *
                (1 + ∑ j ∈ Finset.range (n + 2),
                  ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨Kint, hKint_nn, hint⟩ :=
    antidiagonalTupleGridWindow_bound_to_covariant_jet_bound (I := I) (M := M) g₀ (Λ₀ := (1 : ℝ)) zero_le_one
  refine ⟨fun n => ∑ k ∈ Finset.range (n + 1), Kint k,
    fun n => Finset.sum_nonneg (fun k _ => hKint_nn k), ?_⟩
  intro P hP0 r c X K hK hX n
  have hsup : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
      (P.toSection x) ≤ (1 : ℝ) ^ 2 := by
    intro x; rw [one_pow]; exact hP0 x
  have h := hint P hsup r c n 1 X (K n) (hK n)
    (fun x => by simpa using hX n x)
  refine h.trans ?_
  have hKK : 0 ≤ K n * ∑ k ∈ Finset.range (n + 1), Kint k :=
    mul_nonneg (hK n) (Finset.sum_nonneg (fun k _ => hKint_nn k))
  refine mul_le_mul_of_nonneg_left ?_ hKK
  have hmono : (∑ j ∈ Finset.range (n + 1),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤
      ∑ j ∈ Finset.range (n + 2), ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun z hz => Finset.mem_range.mpr (by rw [Finset.mem_range] at hz; omega))
      (fun j _ _ => sq_nonneg _)
  linarith

theorem markedGridWindow_jet_bound (g₀ : SmoothRiemannianMetric I M) :
    ∃ K0 : ℕ → ℝ, (∀ n, 0 ≤ K0 n) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2) {Λ₀ Λ₁ : ℝ}, 0 ≤ Λ₀ → Λ₀ ≤ 1 → 0 ≤ Λ₁ →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
          (P.toSection x) ≤ Λ₀ ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
          ((iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) ≤ Λ₁ ^ 2) →
        ∀ {r c : ℕ} (X : SmoothCcTensor g₀ r c) {K : ℕ → ℝ}, (∀ i, 0 ≤ K i) →
          HasMarkedGridWindow (I := I) (M := M) g₀ P X 2 K →
          ∀ n : ℕ,
            ‖iteratedCovGrad (I := I) g₀ r c n X‖ ^ 2 ≤
              K n * (K0 n * (1 + Λ₁ ^ 2)) *
                (1 + ∑ j ∈ Finset.range (n + 2),
                  ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨Kmon, hKmon_nn, hmon⟩ := markedGridWindow_monomial_bound (I := I) (M := M) g₀
  set CT : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (n + 2),
    Combinatorics.antidiagonalTupleGridCount k with hCT_def
  have hCT_nn : ∀ n, 0 ≤ CT n := fun n =>
    Finset.sum_nonneg (fun k _ => Combinatorics.antidiagonalTupleGridCount_nonneg k)
  refine ⟨fun n => ((n : ℝ) + 1) * (((n : ℝ) + 1) * (CT n * Kmon (n + 1))), fun n => by
    have := hCT_nn n; have := hKmon_nn (n + 1); positivity, ?_⟩
  intro P Λ₀ Λ₁ hΛ₀0 hΛ₀1 hΛ₁0 hsup hcap r c X K hK hX n
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  set μ : MeasureTheory.Measure M := riemannianVolumeMeasure (I := I) (M := M) g₀ with hμ
  have : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  set b : M → ℕ → ℝ := fun x => covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x with hb_def
  set JS : ℝ := 1 + ∑ j ∈ Finset.range (n + 2),
    ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 with hJS_def
  set Cmon : ℝ := Kmon (n + 1) * (1 + Λ₁ ^ 2) * JS with hCmon_def
  have hJS_nn : 0 ≤ JS := by
    have h : (0 : ℝ) ≤ ∑ j ∈ Finset.range (n + 2),
        ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simp only [hJS_def]; linarith
  have hL1 : (0 : ℝ) ≤ 1 + Λ₁ ^ 2 := by nlinarith [sq_nonneg Λ₁]
  have hCmon_nn : 0 ≤ Cmon := by
    have h1 := hKmon_nn (n + 1)
    simp only [hCmon_def]
    exact mul_nonneg (mul_nonneg h1 hL1) hJS_nn
  have hint : ∀ f : M → ℝ, Continuous f → MeasureTheory.Integrable f μ := by
    intro f hf
    rw [hμ]
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h3 : ∀ cc dd k : ℕ, cc + dd + k ≤ n →
      (∫ x, b x (cc + 1) * b x (dd + 1) *
          Combinatorics.antidiagonalTupleGrid (b x) k ∂μ) ≤
        Combinatorics.antidiagonalTupleGridCount k * Cmon := by
    intro cc dd k hk
    have hexp : (fun x : M => b x (cc + 1) * b x (dd + 1) *
          Combinatorics.antidiagonalTupleGrid (b x) k)
        = fun x : M => ∑ n' ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n' k,
              b x (cc + 1) * b x (dd + 1) * ∏ q : Fin n', b x (e q) := by
      funext x
      rw [show Combinatorics.antidiagonalTupleGrid (b x) k
            = ∑ n' ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n' k,
                ∏ q : Fin n', b x (e q) from rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun n' _ => by rw [Finset.mul_sum])
    have hIT : ∀ n' ∈ Finset.range (k + 1), MeasureTheory.Integrable
        (fun x : M => ∑ e ∈ Finset.Nat.antidiagonalTuple n' k,
          b x (cc + 1) * b x (dd + 1) * ∏ q : Fin n', b x (e q)) μ := by
      intro n' _
      refine hint _ (continuous_finsetSum _ (fun e _ => ?_))
      exact ((contGB (I := I) (M := M) g₀ P (cc + 1)).mul
        (contGB (I := I) (M := M) g₀ P (dd + 1))).mul
        (continuous_finsetProd _ (fun q _ => contGB (I := I) (M := M) g₀ P (e q)))
    rw [hexp, MeasureTheory.integral_finsetSum _ hIT]
    have hstep : ∀ n' ∈ Finset.range (k + 1),
        (∫ x, ∑ e ∈ Finset.Nat.antidiagonalTuple n' k,
            b x (cc + 1) * b x (dd + 1) * ∏ q : Fin n', b x (e q) ∂μ) ≤
          ((Finset.Nat.antidiagonalTuple n' k).card : ℝ) * Cmon := by
      intro n' hn'
      rw [Finset.mem_range] at hn'
      have hIT2 : ∀ e ∈ Finset.Nat.antidiagonalTuple n' k, MeasureTheory.Integrable
          (fun x : M => b x (cc + 1) * b x (dd + 1) * ∏ q : Fin n', b x (e q)) μ := by
        intro e _
        refine hint _ ?_
        exact ((contGB (I := I) (M := M) g₀ P (cc + 1)).mul
          (contGB (I := I) (M := M) g₀ P (dd + 1))).mul
          (continuous_finsetProd _ (fun q _ => contGB (I := I) (M := M) g₀ P (e q)))
      rw [MeasureTheory.integral_finsetSum _ hIT2]
      calc (∑ e ∈ Finset.Nat.antidiagonalTuple n' k,
            ∫ x, b x (cc + 1) * b x (dd + 1) * ∏ q : Fin n', b x (e q) ∂μ)
          ≤ ∑ _e ∈ Finset.Nat.antidiagonalTuple n' k, Cmon := by
            refine Finset.sum_le_sum (fun e he => ?_)
            exact hmon P hΛ₀0 hΛ₀1 hΛ₁0 hsup hcap (n + 1) (cc + 1) (dd + 1) k n' e
              (by omega) (by omega) (by omega)
              (Finset.Nat.mem_antidiagonalTuple.mp he) (by omega)
        _ = ((Finset.Nat.antidiagonalTuple n' k).card : ℝ) * Cmon := by
            rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans (Finset.sum_le_sum hstep) ?_
    rw [Combinatorics.antidiagonalTupleGridCount, Finset.sum_mul]
  have h2 : ∀ cc dd w : ℕ, cc + dd + w ≤ n + 1 →
      (∫ x, b x (cc + 1) * b x (dd + 1) *
          Combinatorics.antidiagonalTupleGridWindow (b x) w ∂μ) ≤ CT n * Cmon := by
    intro cc dd w hw
    have hexp : (fun x : M => b x (cc + 1) * b x (dd + 1) *
          Combinatorics.antidiagonalTupleGridWindow (b x) w)
        = fun x : M => ∑ k ∈ Finset.range w,
            b x (cc + 1) * b x (dd + 1) *
              Combinatorics.antidiagonalTupleGrid (b x) k := by
      funext x
      rw [Combinatorics.antidiagonalTupleGridWindow, Finset.mul_sum]
    have hIT : ∀ k ∈ Finset.range w, MeasureTheory.Integrable
        (fun x : M => b x (cc + 1) * b x (dd + 1) *
          Combinatorics.antidiagonalTupleGrid (b x) k) μ := by
      intro k _
      refine hint _ ?_
      exact ((contGB (I := I) (M := M) g₀ P (cc + 1)).mul
        (contGB (I := I) (M := M) g₀ P (dd + 1))).mul
        (contGrid (I := I) (M := M) g₀ P k)
    rw [hexp, MeasureTheory.integral_finsetSum _ hIT]
    calc (∑ k ∈ Finset.range w, ∫ x, b x (cc + 1) * b x (dd + 1) *
            Combinatorics.antidiagonalTupleGrid (b x) k ∂μ)
        ≤ ∑ k ∈ Finset.range w,
            Combinatorics.antidiagonalTupleGridCount k * Cmon := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          rw [Finset.mem_range] at hk
          exact h3 cc dd k (by omega)
      _ = (∑ k ∈ Finset.range w, Combinatorics.antidiagonalTupleGridCount k) * Cmon := by
          rw [Finset.sum_mul]
      _ ≤ CT n * Cmon := by
          refine mul_le_mul_of_nonneg_right ?_ hCmon_nn
          simp only [hCT_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun z hz => Finset.mem_range.mpr (by rw [Finset.mem_range] at hz; omega))
            (fun k _ _ => Combinatorics.antidiagonalTupleGridCount_nonneg k)
  have h1 : ∀ cc w : ℕ, cc + w ≤ n →
      (∫ x, b x (cc + 1) * Combinatorics.markGrid (b x) 1 w ∂μ) ≤
        ((n : ℝ) + 1) * (CT n * Cmon) := by
    intro cc w hw
    have hcwin : ∀ v : ℕ, Continuous (fun x : M =>
        Combinatorics.antidiagonalTupleGridWindow (b x) v) := by
      intro v
      have heq : (fun x : M => Combinatorics.antidiagonalTupleGridWindow (b x) v)
          = fun x : M => ∑ k ∈ Finset.range v,
              Combinatorics.antidiagonalTupleGrid (b x) k := rfl
      rw [heq]
      exact continuous_finsetSum _ (fun k _ => contGrid (I := I) (M := M) g₀ P k)
    have hexp : (fun x : M => b x (cc + 1) * Combinatorics.markGrid (b x) 1 w)
        = fun x : M => ∑ d ∈ Finset.range (w + 1),
            b x (cc + 1) * b x (d + 1) *
              Combinatorics.antidiagonalTupleGridWindow (b x) (w - d + 1) := by
      funext x
      rw [Combinatorics.markGrid_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Combinatorics.markGrid_zero, ← mul_assoc]
    have hIT : ∀ d ∈ Finset.range (w + 1), MeasureTheory.Integrable
        (fun x : M => b x (cc + 1) * b x (d + 1) *
          Combinatorics.antidiagonalTupleGridWindow (b x) (w - d + 1)) μ := by
      intro d _
      refine hint _ ?_
      exact ((contGB (I := I) (M := M) g₀ P (cc + 1)).mul
        (contGB (I := I) (M := M) g₀ P (d + 1))).mul (hcwin (w - d + 1))
    rw [hexp, MeasureTheory.integral_finsetSum _ hIT]
    calc (∑ d ∈ Finset.range (w + 1), ∫ x, b x (cc + 1) * b x (d + 1) *
            Combinatorics.antidiagonalTupleGridWindow (b x) (w - d + 1) ∂μ)
        ≤ ∑ _d ∈ Finset.range (w + 1), CT n * Cmon := by
          refine Finset.sum_le_sum (fun d hd => ?_)
          rw [Finset.mem_range] at hd
          exact h2 cc d (w - d + 1) (by omega)
      _ = ((w : ℝ) + 1) * (CT n * Cmon) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ((n : ℝ) + 1) * (CT n * Cmon) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hCT_nn n) hCmon_nn)
          have hwn : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : w ≤ n)
          linarith
  have h0 : (∫ x, Combinatorics.markGrid (b x) 2 n ∂μ) ≤
      ((n : ℝ) + 1) * (((n : ℝ) + 1) * (CT n * Cmon)) := by
    have hexp : (fun x : M => Combinatorics.markGrid (b x) 2 n)
        = fun x : M => ∑ cc ∈ Finset.range (n + 1),
            b x (cc + 1) * Combinatorics.markGrid (b x) 1 (n - cc) := rfl
    have hIT : ∀ cc ∈ Finset.range (n + 1), MeasureTheory.Integrable
        (fun x : M => b x (cc + 1) *
          Combinatorics.markGrid (b x) 1 (n - cc)) μ := by
      intro cc _
      refine hint _ ?_
      exact (contGB (I := I) (M := M) g₀ P (cc + 1)).mul
        (contMk (I := I) (M := M) g₀ P 1 (n - cc))
    rw [hexp, MeasureTheory.integral_finsetSum _ hIT]
    calc (∑ cc ∈ Finset.range (n + 1),
          ∫ x, b x (cc + 1) * Combinatorics.markGrid (b x) 1 (n - cc) ∂μ)
        ≤ ∑ _cc ∈ Finset.range (n + 1), ((n : ℝ) + 1) * (CT n * Cmon) := by
          refine Finset.sum_le_sum (fun cc hcc => ?_)
          rw [Finset.mem_range] at hcc
          exact h1 cc (n - cc) (by omega)
      _ = ((n : ℝ) + 1) * (((n : ℝ) + 1) * (CT n * Cmon)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hwinInt : MeasureTheory.Integrable
      (fun x => K n * Combinatorics.markGrid (b x) 2 n) μ :=
    hint _ ((contMk (I := I) (M := M) g₀ P 2 n).const_mul (K n))
  have hL2 := normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g₀ r (c + n) (iteratedCovGrad (I := I) g₀ r c n X)
    (fun x => K n * Combinatorics.markGrid (b x) 2 n) hwinInt (fun x => hX n x)
  refine hL2.trans ?_
  rw [MeasureTheory.integral_const_mul]
  have hstep : K n * (∫ x, Combinatorics.markGrid (b x) 2 n ∂μ) ≤
      K n * (((n : ℝ) + 1) * (((n : ℝ) + 1) * (CT n * Cmon))) :=
    mul_le_mul_of_nonneg_left h0 (hK n)
  refine hstep.trans (le_of_eq ?_)
  simp only [hCmon_def, hJS_def]
  ring

end DifferentialGeometry.Integral.Connection

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/TensorHilbert/GridWindow/Marked.lean ======
