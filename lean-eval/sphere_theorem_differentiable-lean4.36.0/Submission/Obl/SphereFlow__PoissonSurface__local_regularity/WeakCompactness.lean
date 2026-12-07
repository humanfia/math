import Mathlib

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

/-- A bounded Hilbert-space sequence whose pairings with a family of tests
converge has a vector realizing all those limits at once. The test family
need not be countable. -/
theorem exists_vector_of_bounded_pairing_limits
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} {f : ℕ → H} {B : ℝ} (hB : ∀ n, ‖f n‖ ≤ B)
    (φ : ι → H) (a : ι → ℝ)
    (ha : ∀ i, Tendsto (fun n => inner ℝ (f n) (φ i)) atTop (𝓝 (a i))) :
    ∃ g : H, ‖g‖ ≤ B ∧ ∀ i, inner ℝ g (φ i) = a i := by
  let t : ℕ → WeakDual ℝ H := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (f n))
  have ht : map t atTop ≤ 𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 B) := by
    rw [le_principal_iff]
    change ∀ᶠ n in atTop, t n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 B
    apply Eventually.of_forall
    intro n
    simpa [t, Metric.mem_closedBall, dist_zero_right] using hB n
  obtain ⟨p, hpB, hp⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) B).exists_clusterPt ht
  refine ⟨(InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual p), ?_, ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map,
      mem_preimage] using hpB
  · intro i
    rw [InnerProductSpace.toDual_symm_apply]
    let l : Filter (WeakDual ℝ H) := 𝓝 p ⊓ map t atTop
    haveI : NeBot l := hp
    have h1 : Tendsto (fun q : WeakDual ℝ H => q (φ i)) l (𝓝 (p (φ i))) :=
      ((WeakDual.eval_continuous (φ i)).tendsto p).mono_left inf_le_left
    have h2 : Tendsto (fun q : WeakDual ℝ H => q (φ i)) l (𝓝 (a i)) :=
      (tendsto_map' (show Tendsto ((fun q : WeakDual ℝ H => q (φ i)) ∘ t) atTop
        (𝓝 (a i)) from ha i)).mono_left inf_le_right
    exact tendsto_nhds_unique h1 h2

open MeasureTheory

theorem inner_toLp_eq_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

/-- Uniform L2 bounds and convergence of test integrals produce an L2
representative of the limiting distribution. -/
theorem exists_memLp_of_bounded_test_limits
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {ι : Type*}
    {f : ℕ → X → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) {B : ℝ}
    (hB : ∀ n, ∫ x, f n x ^ 2 ∂μ ≤ B) (φ : ι → X → ℝ)
    (hφ : ∀ i, MemLp (φ i) 2 μ) (a : ι → ℝ)
    (ha : ∀ i, Tendsto (fun n => ∫ x, f n x * φ i x ∂μ) atTop (𝓝 (a i))) :
    ∃ g : X → ℝ, MemLp g 2 μ ∧ (∫ x, g x ^ 2 ∂μ) ≤ B ∧
      ∀ i, ∫ x, g x * φ i x ∂μ = a i := by
  have hnorm (n : ℕ) : ‖(hf n).toLp (f n)‖ ≤ Real.sqrt B := by
    rw [norm_eq_sqrt_real_inner, inner_toLp_eq_integral_mul]
    simpa only [pow_two] using Real.sqrt_le_sqrt (hB n)
  obtain ⟨g, hgB, hg⟩ := exists_vector_of_bounded_pairing_limits hnorm
    (fun i => (hφ i).toLp (φ i)) a (fun i => by
      simpa only [inner_toLp_eq_integral_mul] using ha i)
  refine ⟨g, Lp.memLp g, ?_, ?_⟩
  · have hB0 : 0 ≤ B := (integral_nonneg fun x => sq_nonneg (f 0 x)).trans (hB 0)
    have heq : (∫ x, g x ^ 2 ∂μ) = ‖g‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1
      funext x
      simp [pow_two]
    rw [heq]
    exact (pow_le_pow_left₀ (norm_nonneg g) hgB 2).trans_eq (Real.sq_sqrt hB0)
  · intro i
    rw [← hg i, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hφ i).coeFn_toLp] with x hx
    simp [hx, mul_comm]

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
