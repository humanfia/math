import Submission.Obl.Entropy__transport_finite_jacobian_energy.Algebra

open scoped BigOperators

namespace Submission.Obl.Root

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse-chain formula and the first logarithmic equation determine
its Gaussian drift without any classical differentiability assumption. -/
lemma weak_inverse_drift (J M : Matrix ι ι ℝ) (H R : ι → Matrix ι ι ℝ)
    (x score : ι → ℝ) (hJM : J*M=1)
    (hH : ∀ s a b, H s a b=H b a s)
    (hR : ∀ s, R s=-(M*H s*M))
    (hfirst : ∀ b, (M*H b).trace=∑ u, score u*J u b-x b) (r : ι) :
    (∑ s, R s s r)-(∑ s, x s*M s r)=-score r := by
  have hc := Submission.Obl.Entropy__transport_finite_jacobian_energy.inverse_derivative_contraction M H hH r
  have hf := Submission.Obl.Entropy__transport_finite_jacobian_energy.first_equation_contraction
    J M hJM score x (fun b => (M*H b).trace) hfirst r
  have he : (∑ s, R s s r)=-(∑ s, (M*H s*M) s r) := by simp only [hR,Matrix.neg_apply,Finset.sum_neg_distrib]
  rw [he,hc]
  linarith

/-- Pairing an inverse derivative with a symmetric Jacobian derivative yields
the negative quadratic trace in the differentiated Monge--Ampere equation. -/
lemma weak_inverse_pairing (M : Matrix ι ι ℝ) (H R : ι → Matrix ι ι ℝ)
    (hH : ∀ i s r, H i s r=H i r s) (hR : ∀ s, R s=-(M*H s*M)) (i j : ι) :
    (∑ s, ∑ r, H i s r*R j s r)=-(M*H i*M*H j).trace := by
  calc
    _ = (R j*H i).trace := by
      simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro r _
      rw [hH i r s,mul_comm]
    _ = -(M*H j*M*H i).trace := by simp only [hR,Matrix.neg_mul,Matrix.trace_neg]
    _ = _ := by
      congr 1
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (M*H j) (M*H i)

/-- Drift and third-derivative terms cancel in the weighted curl equation. -/
lemma weak_jacobian_source_algebra (M W : Matrix ι ι ℝ) (H R : ι → Matrix ι ι ℝ)
    (x score : ι → ℝ)
    (hH : ∀ i s r, H i s r=H i r s) (hR : ∀ s, R s=-(M*H s*M))
    (hdrift : ∀ r, (∑ s, R s s r)-(∑ s, x s*M s r)=-score r) (i j : ι) :
    (W i j+(M*H i*M*H j).trace) =
      (W i j+∑ r, score r*H r i j)-
        ∑ s, ∑ r, (x s*M s r*H r i j-H r i j*R s s r+H i s r*R j s r) := by
  have hs : (∑ s, ∑ r, (x s*M s r*H r i j-H r i j*R s s r+H i s r*R j s r)) =
      (∑ r, score r*H r i j)+(∑ s, ∑ r, H i s r*R j s r) := by
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have he : (∑ s, ∑ r, x s*M s r*H r i j)-(∑ s, ∑ r, H r i j*R s s r) =
        ∑ r, score r*H r i j := by
      rw [Finset.sum_comm (f := fun s r => x s*M s r*H r i j),
        Finset.sum_comm (f := fun s r => H r i j*R s s r),← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_mul,← Finset.mul_sum]
      nlinarith [congrArg (fun t : ℝ => t*H r i j) (hdrift r)]
    rw [he]
  rw [hs,weak_inverse_pairing M H R hH hR i j]
  ring

end Submission.Obl.Root
