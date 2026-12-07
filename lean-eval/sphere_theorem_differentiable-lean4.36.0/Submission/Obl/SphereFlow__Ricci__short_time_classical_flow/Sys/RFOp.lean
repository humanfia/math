import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.RFODE
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1M

/-!
# Regularized family: the nonlinearity `P (J ε ·)` on `Fin N → C(M, ℝ)` (dimension `d`)

Vector version of o071's `An/RegFamilyOp.lean`. For a tuple `v : Fin N → C(M, ℝ)`:

* `op_J_continuous`: `P.op (β ↦ J ε (v β)) α` is continuous (`J ε (v β)` is smooth, and the glued
  operator of a smooth tuple is smooth, `B1.op_cont`);
* `op_J_lip`: `v ↦ P.op (β ↦ J ε (v β)) α x` is Lipschitz on sup-norm balls, uniformly in `α`
  and `x`.

Proof of the Lipschitz bound: on the support of `σ i`, the chart expression of the operator is
`B1.Ff` of the chart representations (`B1.loc_eq_Ff`), whose differences are bounded by the
`C²` norms of the differences of the arguments as long as the `C²` norms of the arguments are
bounded (`B1.Fdiff_full_chart`; it uses the Lipschitz continuity of the coefficients `a`, `b` on
compact sets). The `C²` norms of the chart representations of `J ε f` are bounded by
`C_ε sup |f|` (`J_deriv_le'`), and `J ε` is linear. Gluing with `∑ σ i ^ 2 = 1` gives the bound.

`PhiJ` packages the nonlinearity as a map `(Fin N → C(M, ℝ)) → (Fin N → C(M, ℝ))`, with
`PhiJ_lipschitz` the hypothesis `hPhi` of `exists_vsol`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

namespace RF

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)
  {N : ℕ}

/-- The derivatives of order `≤ 2` of the chart representations of `J ε f` are bounded by the sup
norm of `f`, on the support of the partition function. -/
theorem Sd2_J_le {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : C(M, ℝ)) (i : A.ι),
    ∀ x ∈ tsupport (A.σ i), B1.Sd 2 (A.hat i (A.J ε f)) (A.ch i x) ≤ C * ‖f‖ := by
  obtain ⟨C0, hC00, hC0⟩ := J_deriv_le' A hε 0
  obtain ⟨C1, hC10, hC1⟩ := J_deriv_le' A hε 1
  obtain ⟨C2, hC20, hC2⟩ := J_deriv_le' A hε 2
  refine ⟨C0 + C1 + C2, by positivity, fun f i x hx => ?_⟩
  have h0 := hC0 f i x hx
  have h1 := hC1 f i x hx
  have h2 := hC2 f i x hx
  simp only [B1.Sd, B1.nD, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  calc ‖iteratedFDeriv ℝ 0 (A.hat i (A.J ε ⇑f)) (A.ch i x)‖ +
        ‖iteratedFDeriv ℝ 1 (A.hat i (A.J ε ⇑f)) (A.ch i x)‖ +
        ‖iteratedFDeriv ℝ 2 (A.hat i (A.J ε ⇑f)) (A.ch i x)‖
      ≤ C0 * ‖f‖ + C1 * ‖f‖ + C2 * ‖f‖ := by linarith
    _ = (C0 + C1 + C2) * ‖f‖ := by ring

/-- The chart representation of `J ε (f - g)` is the difference of the chart representations. -/
theorem hat_J_sub (ε : ℝ) (i : A.ι) (f g : C(M, ℝ)) :
    A.hat i (A.J ε ⇑(f - g)) = fun y => A.hat i (A.J ε f) y - A.hat i (A.J ε g) y := by
  rw [ContinuousMap.coe_sub, J_sub']
  rfl

/-- `P (J ε v)` is continuous, for a tuple `v` of continuous functions. -/
theorem op_J_continuous (P : QOp A N) (hP : P.Compatible) {ε : ℝ} (hε : 0 < ε)
    (v : Fin N → C(M, ℝ)) (α : Fin N) : Continuous (P.op (fun β => A.J ε ⇑(v β)) α) :=
  B1.op_cont A P hP (fun β => J_smooth A hε _ (v β).continuous) α

/-- `v ↦ P (J ε v)` is Lipschitz on sup-norm balls of `Fin N → C(M, ℝ)`, pointwise. -/
theorem op_J_lip (P : QOp A N) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : Fin N → C(M, ℝ), ‖u‖ ≤ R → ‖v‖ ≤ R → ∀ α x,
      |P.op (fun β => A.J ε ⇑(u β)) α x - P.op (fun β => A.J ε ⇑(v β)) α x| ≤ L * ‖u - v‖ := by
  classical
  obtain ⟨CJ, hCJ0, hCJ⟩ := Sd2_J_le A hε
  obtain ⟨CF, hCF0, hCF⟩ := B1.Fdiff_full_chart A P (N * (CJ * R))
  refine ⟨(Fintype.card A.ι : ℝ) * (CF * (N * CJ)), by positivity, fun u v hu hv α x => ?_⟩
  have hlow : ∀ (w : Fin N → C(M, ℝ)), ‖w‖ ≤ R → ∀ i, ∀ y ∈ tsupport (A.σ i),
      ∑ β, B1.Sd 2 (A.hat i (A.J ε ⇑(w β))) (A.ch i y) ≤ N * (CJ * R) := by
    intro w hw i y hy
    calc ∑ β, B1.Sd 2 (A.hat i (A.J ε ⇑(w β))) (A.ch i y) ≤ ∑ _β : Fin N, CJ * R :=
          Finset.sum_le_sum fun β _ => (hCJ (w β) i y hy).trans
            (mul_le_mul_of_nonneg_left ((norm_le_pi_norm w β).trans hw) hCJ0)
      _ = N * (CJ * R) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the bound chart by chart
  have key : ∀ i, |A.σ i x ^ 2 * P.loc i (fun β => A.J ε ⇑(u β)) α x -
      A.σ i x ^ 2 * P.loc i (fun β => A.J ε ⇑(v β)) α x| ≤ CF * (N * CJ) * ‖u - v‖ := by
    intro i
    by_cases hx : x ∈ tsupport (A.σ i)
    · have hxs : x ∈ (A.ch i).source := A.σ_supp i hx
      rw [B1.loc_eq_Ff A P i _ α hxs, B1.loc_eq_Ff A P i _ α hxs, ← mul_sub, abs_mul,
        abs_of_nonneg (sq_nonneg _)]
      have hdiff : ∑ β, B1.Sd 2 (fun y => A.hat i (A.J ε ⇑(u β)) y -
          A.hat i (A.J ε ⇑(v β)) y) (A.ch i x) ≤ N * CJ * ‖u - v‖ := by
        calc ∑ β, B1.Sd 2 (fun y => A.hat i (A.J ε ⇑(u β)) y -
              A.hat i (A.J ε ⇑(v β)) y) (A.ch i x) ≤ ∑ _β : Fin N, CJ * ‖u - v‖ := by
              refine Finset.sum_le_sum fun β _ => ?_
              rw [← hat_J_sub A ε i (u β) (v β)]
              refine (hCJ (u β - v β) i x hx).trans ?_
              exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) β) hCJ0
          _ = N * CJ * ‖u - v‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have h := hCF i (fun β => A.hat i (A.J ε ⇑(u β))) (fun β => A.hat i (A.J ε ⇑(v β)))
        (fun β => J_smooth A hε _ (u β).continuous i)
        (fun β => J_smooth A hε _ (v β).continuous i) (A.ch i x) (B1.mem_Kc A hx)
        (hlow u hu i x hx) (hlow v hv i x hx) α
      calc A.σ i x ^ 2 * |B1.Ff (P.a i) (P.b i) (fun β => A.hat i (A.J ε ⇑(u β))) α (A.ch i x) -
            B1.Ff (P.a i) (P.b i) (fun β => A.hat i (A.J ε ⇑(v β))) α (A.ch i x)|
          ≤ 1 * (CF * (N * CJ * ‖u - v‖)) :=
            mul_le_mul (sigma_sq_le_one A i x) (h.trans (mul_le_mul_of_nonneg_left hdiff hCF0))
              (abs_nonneg _) zero_le_one
        _ = CF * (N * CJ) * ‖u - v‖ := by ring
    · have h0 : A.σ i x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [h0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_self,
        abs_zero]
      positivity
  unfold QOp.op
  rw [← Finset.sum_sub_distrib]
  calc |∑ i, (A.σ i x ^ 2 * P.loc i (fun β => A.J ε ⇑(u β)) α x -
        A.σ i x ^ 2 * P.loc i (fun β => A.J ε ⇑(v β)) α x)|
      ≤ ∑ i, |A.σ i x ^ 2 * P.loc i (fun β => A.J ε ⇑(u β)) α x -
        A.σ i x ^ 2 * P.loc i (fun β => A.J ε ⇑(v β)) α x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : A.ι, CF * (N * CJ) * ‖u - v‖ := Finset.sum_le_sum fun i _ => key i
    _ = (Fintype.card A.ι : ℝ) * (CF * (N * CJ)) * ‖u - v‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- The nonlinearity `v ↦ (α ↦ P (J ε v) α)` on `Fin N → C(M, ℝ)`. -/
noncomputable def PhiJ (P : QOp A N) (hP : P.Compatible) {ε : ℝ} (hε : 0 < ε)
    (v : Fin N → C(M, ℝ)) : Fin N → C(M, ℝ) :=
  fun α => ⟨P.op (fun β => A.J ε ⇑(v β)) α, op_J_continuous A P hP hε v α⟩

theorem PhiJ_coe (P : QOp A N) (hP : P.Compatible) {ε : ℝ} (hε : 0 < ε)
    (v : Fin N → C(M, ℝ)) (α : Fin N) :
    ⇑(PhiJ A P hP hε v α) = P.op (fun β => A.J ε ⇑(v β)) α := rfl

/-- `PhiJ` is Lipschitz on sup-norm balls (the hypothesis `hPhi` of `exists_vsol`). -/
theorem PhiJ_lipschitz (P : QOp A N) (hP : P.Compatible) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : Fin N → C(M, ℝ), ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖PhiJ A P hP hε u - PhiJ A P hP hε v‖ ≤ L * ‖u - v‖ := by
  obtain ⟨L, hL0, hL⟩ := op_J_lip A P hε R
  refine ⟨L, hL0, fun u v hu hv => ?_⟩
  refine vnorm_le (by positivity) _ fun α x => ?_
  exact hL u v hu hv α x

end RF

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
