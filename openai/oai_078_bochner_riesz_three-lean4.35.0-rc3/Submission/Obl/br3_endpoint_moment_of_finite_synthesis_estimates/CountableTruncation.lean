import Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates.RootCertificates

/-!
Elementary Hilbert-series glue: a finite coefficient-energy bound and a
finite square-tail bound control the omitted part of a weak expansion.
-/

namespace Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates

open Finset MeasureTheory Filter
open scoped BigOperators Topology ContDiff

/-- The finite reindexing used for retained and exterior families. -/
theorem sum_equiv_finset {β : Type*} [AddCommMonoid β]
    (p : Finset ℕ) (e : Fin p.card ≃ p) (f : ℕ → β) :
    (∑ j : Fin p.card, f (e j)) = ∑ i ∈ p, f i := by
  rw [e.sum_comp (fun i : p => f i)]
  exact (sum_subtype p (fun _ => Iff.rfl) f).symm

/-- The normalized root synthesis atom. -/
noncomputable def rootAtom (Φ : ℝ → Plane → Plane → ℝ) (lam ρ : ℝ)
    (V X : Plane) (η : Plane → ℂ) (v : Plane) : ℂ :=
  ((ρ⁻¹ : ℝ) : ℂ) * η (ρ⁻¹ • (v - V)) *
    Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) X v : ℝ) : ℂ)))

/-- A smooth bounded-support endpoint test belongs to L2. -/
theorem endpoint_test_memLp (Φ : ℝ → Plane → Plane → ℝ)
    (hΦ : ContDiff ℝ ∞ (Function.uncurry (fun c => Function.uncurry (Φ c))))
    (lam c : ℝ) (Y : Plane) (ψ : Plane → ℂ) (R : ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : ∀ v, ψ v ≠ 0 → ‖v‖ ≤ R) :
    MemLp (fun v => Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) * ψ v)
      2 volume := by
  have hphase : Continuous (fun v => Φ c Y v) := by
    exact hΦ.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have htest : Continuous (fun v =>
      Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) * ψ v) := by
    fun_prop
  have hs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) R) (by
      intro v hv
      simpa only [Metric.mem_closedBall, dist_zero_right] using hsupp v hv)
  exact htest.memLp_of_hasCompactSupport hs.mul_left

/-- Cauchy--Schwarz for a finite part of the exterior series. -/
theorem norm_sum_mul_le_of_square_bounds (q : Finset ℕ) (co a : ℕ → ℂ)
    {F H : ℝ} (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hco : (∑ i ∈ q, ‖co i‖ ^ 2) ≤ F ^ 2)
    (ha : (∑ i ∈ q, ‖a i‖ ^ 2) ≤ H ^ 2) :
    ‖∑ i ∈ q, co i * a i‖ ≤ F * H := by
  have hc := sum_mul_sq_le_sq_mul_sq q (fun i => ‖co i‖) (fun i => ‖a i‖)
  have hb : (∑ i ∈ q, ‖co i‖ * ‖a i‖) ^ 2 ≤ (F * H) ^ 2 := by
    calc
      _ ≤ (∑ i ∈ q, ‖co i‖ ^ 2) * ∑ i ∈ q, ‖a i‖ ^ 2 := hc
      _ ≤ F ^ 2 * H ^ 2 := mul_le_mul hco ha (by positivity) (by positivity)
      _ = _ := (mul_pow F H 2).symm
  have hsum : (∑ i ∈ q, ‖co i‖ * ‖a i‖) ≤ F * H := by
    nlinarith [sum_nonneg (fun i (_ : i ∈ q) => mul_nonneg (norm_nonneg (co i))
      (norm_nonneg (a i))), mul_nonneg hF hH]
  exact (norm_sum_le _ _).trans (by simpa only [norm_mul] using hsum)

/-- Pass the uniform finite exterior bound through the weak frame sum. -/
theorem norm_sub_sum_le_of_hasSum (p : Finset ℕ) (co a : ℕ → ℂ) {z : ℂ}
    {F H : ℝ} (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hco : ∀ q : Finset ℕ, (∑ i ∈ q, ‖co i‖ ^ 2) ≤ F ^ 2)
    (ha : ∀ q : Finset ℕ, Disjoint q p → (∑ i ∈ q, ‖a i‖ ^ 2) ≤ H ^ 2)
    (hsum : HasSum (fun i => co i * a i) z) :
    ‖z - ∑ i ∈ p, co i * a i‖ ≤ F * H := by
  have hlim := (hsum.sub_const (∑ i ∈ p, co i * a i)).norm
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop p] with q hpq
  rw [← sum_sdiff hpq, add_sub_cancel_right]
  exact norm_sum_mul_le_of_square_bounds (q \ p) co a hF hH (hco _)
    (ha _ (by exact Finset.disjoint_left.mpr (fun i hi hip => (mem_sdiff.mp hi).2 hip)))

/-- Reindex a finite retained series and move it through an L2 pairing. -/
theorem integral_finite_synthesis (p : Finset ℕ) (e : Fin p.card ≃ p)
    (co : ℕ → ℂ) (a : ℕ → Plane → ℂ) (h : Plane → ℂ)
    (hh : MemLp h 2 volume) (ha : ∀ i, MemLp (a i) 2 volume) :
    (∫ v, h v * (∑ j : Fin p.card, co (e j) * a (e j) v)) =
      ∑ i ∈ p, co i * (∫ v, h v * a i v) := by
  have hint (j : Fin p.card) : Integrable (fun v => h v * (co (e j) * a (e j) v)) := by
    convert (hh.integrable_mul (ha (e j))).const_mul (co (e j)) using 1
    ext v
    simp only [Pi.mul_apply]
    ring
  calc
    _ = ∫ v, ∑ j : Fin p.card, h v * (co (e j) * a (e j) v) := by
      congr 1
      funext v
      exact mul_sum ..
    _ = ∑ j : Fin p.card, ∫ v, h v * (co (e j) * a (e j) v) :=
      integral_finsetSum _ (fun j _ => hint j)
    _ = ∑ j : Fin p.card, co (e j) * (∫ v, h v * a (e j) v) := by
      apply sum_congr rfl
      intro j _
      rw [← integral_const_mul]
      congr 1
      funext v
      ring
    _ = _ := by
      rw [e.sum_comp (fun i : p => co i * (∫ v, h v * a i v))]
      exact (sum_subtype p (fun _ => Iff.rfl)
        (fun i : ℕ => co i * (∫ v, h v * a i v))).symm

end Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates
