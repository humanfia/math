import Mathlib

namespace Submission.Obl.SphereFlow__Ricci__bounded_curvature_metric_comparison

open Set

/-- The full tensor bound controls its Ricci contraction in every direction. -/
lemma abs_trace_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (C : ℝ)
    (hR : ∀ a b d e : V,
      |inner ℝ (R a b d) e| ≤
        C * Real.sqrt (inner ℝ a a) * Real.sqrt (inner ℝ b b) *
          Real.sqrt (inner ℝ d d) * Real.sqrt (inner ℝ e e))
    (v : V) :
    |LinearMap.trace ℝ V ((R.flip v).flip v)| ≤
      (Module.finrank ℝ V : ℝ) * C * inner ℝ v v := by
  classical
  let b := stdOrthonormalBasis ℝ V
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    |∑ i, inner ℝ (b i) (((R.flip v).flip v) (b i))| ≤
        ∑ i, |inner ℝ (b i) (((R.flip v).flip v) (b i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ V), C * inner ℝ v v := by
      apply Finset.sum_le_sum
      intro i hi
      have h := hR (b i) v v (b i)
      simpa [real_inner_comm, mul_assoc, pow_two] using h
    _ = (Module.finrank ℝ V : ℝ) * C * inner ℝ v v := by simp [mul_assoc]

/-- Integrating factors give a one-sided exponential estimate directly on a
half-open interval; the within derivative also supplies continuity at zero. -/
lemma exp_growth {q q' : ℝ → ℝ} {T K : ℝ} (hT : 0 < T)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (q' t) (Ico 0 T) t)
    (hb : ∀ t ∈ Ico 0 T, q' t ≤ K * q t) :
    ∀ t ∈ Ico 0 T, q t ≤ Real.exp (K * t) * q 0 := by
  have hd' (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun s => Real.exp (-K * s) * q s)
        (Real.exp (-K * t) * (q' t - K * q t)) (Ico 0 T) t := by
    convert (((hasDerivAt_id t).const_mul (-K)).exp.hasDerivWithinAt.fun_mul (hd t ht)) using 1 <;>
      dsimp; ring
  have hanti : AntitoneOn (fun s => Real.exp (-K * s) * q s) (Ico 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
      (fun t ht => (hd' t ht).continuousWithinAt)
      (fun t ht => (hd' t (interior_subset ht)).mono interior_subset)
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hb t (interior_subset ht)))
  intro t ht
  have h := hanti (show (0 : ℝ) ∈ Ico 0 T from ⟨le_rfl, hT⟩) ht ht.1
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (K * t)).le
  simpa [← mul_assoc, ← Real.exp_add] using hm

/-- A bound on the absolute derivative gives uniform two-sided comparison. -/
lemma exp_comparison {q q' : ℝ → ℝ} {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (hq : 0 ≤ q 0)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (q' t) (Ico 0 T) t)
    (hb : ∀ t ∈ Ico 0 T, |q' t| ≤ K * q t) :
    ∀ t ∈ Ico 0 T,
      (Real.exp (K * T))⁻¹ * q 0 ≤ q t ∧ q t ≤ Real.exp (K * T) * q 0 := by
  have hu := exp_growth hT hd (fun t ht => (le_abs_self _).trans (hb t ht))
  have hl := exp_growth (q := fun s => -q s) (q' := fun s => -q' s) (K := -K)
    hT (fun t ht => (hd t ht).neg) (fun t ht => by
      simpa only [neg_mul_neg] using (neg_le_abs (q' t)).trans (hb t ht))
  intro t ht
  constructor
  · calc
      (Real.exp (K * T))⁻¹ * q 0 = Real.exp (-K * T) * q 0 := by
        rw [neg_mul, Real.exp_neg]
      _ ≤ Real.exp (-K * t) * q 0 := by
        apply mul_le_mul_of_nonneg_right _ hq
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left ht.2.le hK]
      _ ≤ q t := by
        have h := hl t ht
        rw [mul_neg] at h
        exact neg_le_neg_iff.mp h
  · exact (hu t ht).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hK)) hq)

end Submission.Obl.SphereFlow__Ricci__bounded_curvature_metric_comparison
