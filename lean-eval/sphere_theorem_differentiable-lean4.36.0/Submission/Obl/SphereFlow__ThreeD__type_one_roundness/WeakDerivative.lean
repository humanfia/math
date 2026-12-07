import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.CompactPrimitive

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set MeasureTheory
open scoped ContDiff Topology

/-- There is a normalized smooth test function in every nonempty open interval. -/
theorem exists_normalized_test_on_interval {a b : ℝ} (hab : a < b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo a b ∧ ∫ x : ℝ, ψ x = 1 := by
  let c := (a + b) / 2
  let r := (b - a) / 4
  let φ : ContDiffBump c := ⟨r / 2, r, by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  refine ⟨φ.normed volume, φ.contDiff_normed, φ.hasCompactSupport_normed, ?_, φ.integral_normed⟩
  rw [φ.tsupport_normed_eq]
  intro x hx
  have hx' : |x - c| ≤ r := by simpa only [Metric.mem_closedBall, Real.dist_eq, φ] using hx
  have hh := abs_le.mp hx'
  dsimp [c, r] at hh
  constructor <;> linarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A locally integrable function with weak derivative zero is almost everywhere
constant on an open interval. -/
theorem weak_derivative_zero_ae_const
    {f : ℝ → V} {a b : ℝ} (hab : a < b) (hf : LocallyIntegrable f volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → ∫ x : ℝ, deriv φ x • f x = 0) :
    ∃ c : V, ∀ᵐ x : ℝ, x ∈ Ioo a b → f x = c := by
  obtain ⟨ψ, hψ, hψc, hψs, hψi⟩ := exists_normalized_test_on_interval hab
  let c : V := ∫ x : ℝ, ψ x • f x
  have hintψ := hf.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
  have htest : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → ∫ x : ℝ, φ x • f x = (∫ x : ℝ, φ x) • c := by
    intro φ hφ hφc hφs
    let J : ℝ := ∫ x : ℝ, φ x
    let q : ℝ → ℝ := fun x => φ x - J * ψ x
    have hq : ContDiff ℝ ∞ q := hφ.sub (contDiff_const.mul hψ)
    have hqc : HasCompactSupport q := hφc.sub hψc.mul_left
    have hqs : tsupport q ⊆ Ioo a b :=
      (tsupport_sub _ _).trans (union_subset hφs (tsupport_mul_subset_right.trans hψs))
    have hqi : ∫ x : ℝ, q x = 0 := by
      dsimp [q]
      rw [integral_sub (hφ.continuous.integrable_of_hasCompactSupport hφc)
        ((hψ.continuous.integrable_of_hasCompactSupport hψc).const_mul J),
        integral_const_mul, hψi, mul_one]
      exact sub_self _
    obtain ⟨F, hF, hFc, hFs, hFder⟩ := exists_compact_primitive_on_interval hq hqc hqs hqi
    have hW := hweak F hF hFc hFs
    have he : deriv F = q := funext (fun x => (hFder x).deriv)
    rw [he] at hW
    have hintφ := hf.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    dsimp only [q] at hW
    simp_rw [sub_smul, mul_smul] at hW
    have hintJ : Integrable (fun x : ℝ => J • (ψ x • f x)) volume := by
      exact hintψ.fun_smul J
    rw [integral_sub hintφ hintJ, integral_smul] at hW
    exact sub_eq_zero.mp hW
  have hzero : ∀ᵐ x : ℝ, x ∈ Ioo a b → f x - c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hf.sub (locallyIntegrable_const c)).locallyIntegrableOn _)
    intro φ hφ hφc hφs
    change (∫ x : ℝ, φ x • (f x - c)) = 0
    simp_rw [smul_sub]
    rw [integral_sub
      (hf.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc)
      ((hφ.continuous.integrable_of_hasCompactSupport hφc).smul_const c),
      integral_smul_const, htest φ hφ hφc hφs, sub_self]
  refine ⟨c, ?_⟩
  filter_upwards [hzero] with x hx
  intro hxab
  exact sub_eq_zero.mp (hx hxab)

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
