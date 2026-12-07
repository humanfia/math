import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.Planar
import Submission.Obl.SphereFlow__PoissonSurface__green_identity.Parts

open Set MeasureTheory Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

/-- A function smooth on the specified disk neighborhood can be extended
without changing its values or first derivatives on the closed unit disk. -/
theorem exists_disk_smooth_extension {a : ℝ × ℝ → ℝ} {n : ℕ∞}
    (ha : ContDiffOn ℝ n a {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2}) :
    ∃ A : ℝ × ℝ → ℝ, ContDiff ℝ n A ∧
      ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 →
        A p = a p ∧ fderiv ℝ A p = fderiv ℝ a p := by
  let q : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 + p.2 ^ 2
  let ρ : ContDiffBump (0 : ℝ) := ⟨3 / 2, 7 / 4, by norm_num, by norm_num⟩
  let A : ℝ × ℝ → ℝ := fun p => ρ (q p) * a p
  have hq : ContDiff ℝ n q := by dsimp [q]; fun_prop
  have hU : IsOpen {p : ℝ × ℝ | q p < 2} := isOpen_lt hq.continuous continuous_const
  have hK : IsClosed {p : ℝ × ℝ | q p ≤ 7 / 4} :=
    isClosed_le hq.continuous continuous_const
  have hA : ContDiff ℝ n A := by
    apply Submission.Obl.SphereFlow__PoissonSurface__green_identity.contDiff_of_contDiffOn_of_vanish
      hU ((ρ.contDiff.comp hq).contDiffOn.mul ha) hK
      (fun p hp => by dsimp at hp ⊢; linarith) ?_
    intro p hp
    change ρ (q p) * a p = 0
    have hz : ρ (q p) = 0 := ρ.zero_of_le_dist (by
      change (7 / 4 : ℝ) ≤ |q p - 0|
      rw [sub_zero, abs_of_nonneg (by dsimp [q]; positivity)]
      exact le_of_lt (lt_of_not_ge hp))
    rw [hz, zero_mul]
  refine ⟨A, hA, ?_⟩
  intro p hp
  have hnear : ∀ᶠ y in 𝓝 p, q y < 3 / 2 :=
    (isOpen_lt hq.continuous continuous_const).mem_nhds (by dsimp [q]; linarith)
  have heq : A =ᶠ[𝓝 p] a := by
    filter_upwards [hnear] with y hy
    have hρ : ρ (q y) = 1 := ρ.one_of_mem_closedBall (by
      change |q y - 0| ≤ (3 / 2 : ℝ)
      rw [sub_zero, abs_of_nonneg (by dsimp [q]; positivity)]
      exact hy.le)
    change ρ (q y) * a y = a y
    rw [hρ, one_mul]
  exact ⟨heq.eq_of_nhds, heq.fderiv_eq⟩

/-- The local version needed for the smooth parameter neighborhood in the
surface problem. The functions may be arbitrary outside that neighborhood. -/
theorem planar_disk_isoperimetric_local {a b : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ 2 a {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2})
    (hb : ContDiffOn ℝ 2 b {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2})
    (hjac : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 → planarJacobian a b p ≠ 0) :
    4 * Real.pi * (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, |planarJacobian a b p|) ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖(fderiv ℝ a (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) : ℂ) +
          (fderiv ℝ b (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) : ℂ) * Complex.I‖) ^ 2 := by
  obtain ⟨A, hA, heA⟩ := exists_disk_smooth_extension ha
  obtain ⟨B, hB, heB⟩ := exists_disk_smooth_extension hb
  have hJac : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 →
      planarJacobian A B p = planarJacobian a b p := by
    intro p hp
    unfold planarJacobian
    rw [(heA p hp).2, (heB p hp).2]
  have h := planar_disk_isoperimetric_abs hA hB (fun p hp => by rw [hJac p hp]; exact hjac p hp)
  have harea : (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, |planarJacobian A B p|) =
      ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, |planarJacobian a b p| := by
    apply setIntegral_congr_fun (measurableSet_le (by fun_prop) measurable_const)
    intro p hp
    change |planarJacobian A B p| = |planarJacobian a b p|
    rw [hJac p hp]
  have hderiv (θ : ℝ) :
      (fderiv ℝ A (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) : ℂ) +
        (fderiv ℝ B (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) : ℂ) * Complex.I =
      (fderiv ℝ a (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) : ℂ) +
        (fderiv ℝ b (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ) : ℂ) * Complex.I := by
    have hp : (Real.cos θ, Real.sin θ) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
      simp [Real.cos_sq_add_sin_sq]
    rw [(heA _ hp).2, (heB _ hp).2]
  simpa only [harea, hderiv] using h

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
