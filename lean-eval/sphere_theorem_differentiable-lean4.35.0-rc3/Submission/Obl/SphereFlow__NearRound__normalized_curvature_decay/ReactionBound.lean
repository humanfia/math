import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.TensorPairing
import Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain.Matrix

open scoped BigOperators

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_pic2_defect_gain

theorem tensor_component_sq_le {n : ℕ} (R : CurvatureArray n) (i j k l : Fin n) :
    R i j k l * R i j k l ≤ tensorPair R R := by
  have h0 (i j k : Fin n) : 0 ≤ ∑ l, R i j k l * R i j k l :=
    Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have h1 (i j : Fin n) : 0 ≤ ∑ k, ∑ l, R i j k l * R i j k l :=
    Finset.sum_nonneg (fun k _ => h0 i j k)
  have h2 (i : Fin n) : 0 ≤ ∑ j, ∑ k, ∑ l, R i j k l * R i j k l :=
    Finset.sum_nonneg (fun j _ => h1 i j)
  exact (Finset.single_le_sum (fun a _ => mul_self_nonneg (R i j k a)) (Finset.mem_univ l)).trans
    ((Finset.single_le_sum (fun a _ => h0 i j a) (Finset.mem_univ k)).trans
      ((Finset.single_le_sum (fun a _ => h1 i a) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun a _ => h2 a) (Finset.mem_univ i))))

theorem tensor_component_abs_le {n : ℕ} (R : CurvatureArray n) (i j k l : Fin n) :
    |R i j k l| ≤ Real.sqrt (tensorPair R R) := by
  have hsq := tensor_component_sq_le R i j k l
  have hs := Real.sq_sqrt (tensorPair_self_nonneg R)
  have ha := abs_nonneg (R i j k l)
  have hb := Real.sqrt_nonneg (tensorPair R R)
  nlinarith only [hsq, hs, ha, hb, sq_abs (R i j k l)]

/-- A coarse quadratic reaction bound; its constant depends only on dimension. -/
theorem curvature_reaction_component_bound {n : ℕ} (R : CurvatureArray n)
    (i j k l : Fin n) :
    |Q R i j k l| ≤ 5 * (n : ℝ) ^ 2 * tensorPair R R := by
  have hprod (i j k l a b c d : Fin n) :
      |R i j k l| * |R a b c d| ≤ tensorPair R R := by
    exact (mul_le_mul (tensor_component_abs_le R i j k l)
      (tensor_component_abs_le R a b c d) (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (tensorPair_self_nonneg R))
  have hterm (p q : Fin n) :
      |R i j p q * R k l p q + 2 * R i p k q * R j p l q -
        2 * R i p l q * R j p k q| ≤ 5 * tensorPair R R := by
    have hs := abs_sub (R i j p q * R k l p q + 2 * R i p k q * R j p l q)
      (2 * R i p l q * R j p k q)
    have ha := abs_add_le (R i j p q * R k l p q) (2 * R i p k q * R j p l q)
    have h : |R i j p q * R k l p q + 2 * R i p k q * R j p l q -
        2 * R i p l q * R j p k q| ≤ |R i j p q * R k l p q| +
        |2 * R i p k q * R j p l q| + |2 * R i p l q * R j p k q| := by
      linarith only [hs, ha]
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    nlinarith only [h, hprod i j p q k l p q, hprod i p k q j p l q,
      hprod i p l q j p k q]
  calc
    |Q R i j k l| ≤ ∑ p, ∑ q,
        |R i j p q * R k l p q + 2 * R i p k q * R j p l q -
          2 * R i p l q * R j p k q| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _p : Fin n, ∑ _q : Fin n, 5 * tensorPair R R :=
      Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ => hterm p q))
    _ = _ := by simp; ring

/-- The nonlinear curvature reaction is cubic in the Hilbert--Schmidt norm. -/
theorem curvature_reaction_cubic_bound {n : ℕ} (R : CurvatureArray n) :
    tensorPair R (Q R) ≤
      5 * (n : ℝ) ^ 6 * tensorPair R R * Real.sqrt (tensorPair R R) := by
  have hterm (i j k l : Fin n) :
      R i j k l * Q R i j k l ≤
        Real.sqrt (tensorPair R R) * (5 * (n : ℝ) ^ 2 * tensorPair R R) := by
    calc
      _ ≤ |R i j k l * Q R i j k l| := le_abs_self _
      _ = |R i j k l| * |Q R i j k l| := abs_mul _ _
      _ ≤ _ := mul_le_mul (tensor_component_abs_le R i j k l)
        (curvature_reaction_component_bound R i j k l) (abs_nonneg _) (Real.sqrt_nonneg _)
  calc
    tensorPair R (Q R) ≤ ∑ _i : Fin n, ∑ _j : Fin n, ∑ _k : Fin n, ∑ _l : Fin n,
        Real.sqrt (tensorPair R R) * (5 * (n : ℝ) ^ 2 * tensorPair R R) := by
      exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => hterm i j k l))))
    _ = _ := by simp; ring

theorem tensorPair_round_of_tracefree {n : ℕ} (R : CurvatureArray n)
    (hfirst : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (htrace : ∑ i, ricciArray R i i = 0) : tensorPair R (round n) = 0 := by
  have h := tensorPair_metricWedge R hfirst hlast (ident n)
  have hident : metricWedge (ident n) = (2 : ℝ) • round n := kulkarni_ident
  rw [hident, tensorPair_smul_right] at h
  simp only [ident, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, htrace, mul_zero] at h
  linarith

/-- Quantitative reaction estimate for a scalar-free curvature defect around
a positive round curvature tensor. -/
theorem tracefree_round_reaction_bound {n : ℕ} (hn : 3 ≤ n)
    (R : CurvatureArray n) (hR : Alg R) (c : ℝ) (hc : 0 ≤ c)
    (htrace : ∑ i, ricciArray R i i = 0) :
    2 * tensorPair R (Q (R + c • round n)) ≤
      4 * ((n : ℝ) - 2) * c * tensorPair R R +
        10 * (n : ℝ) ^ 6 * tensorPair R R * Real.sqrt (tensorPair R R) := by
  have hlast := last_skew hR
  have hlin := tracefree_linear_reaction_bound hn R c hc hR.1 hlast htrace
  have hnonlin := curvature_reaction_cubic_bound R
  have hround := tensorPair_round_of_tracefree R hR.1 hlast htrace
  rw [Q_add_round hR c, tensorPair_add_right, tensorPair_add_right,
    tensorPair_smul_right, tensorPair_smul_right, hround, mul_zero, add_zero]
  change 2 * (tensorPair R (Q R) + (2 * c) * tensorPair R (metricWedge (ricciArray R))) ≤ _
  rw [tensorPair_smul_right] at hlin
  nlinarith only [hlin, hnonlin]

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
