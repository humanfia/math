import Mathlib

/-!
Interpolation on a compact space using local derivative tests.  The tests need
only be defined near their base point; a common interval of existence is not
required.  In a tensor application the compact space consists of unit test
vectors, and the local tests move those vectors parallel to first order.
-/

namespace Submission.Obl.SphereFlow__pic2_rounding

open Set Filter
open scoped Topology

/-- A compact maximum argument for interpolation.  At a maximum of
`d² + C f`, the local test has derivative `d (2 q + C)`, so `d = 0`.
The second test derivative `q` only needs a lower bound at the base point. -/
theorem compact_interpolation_of_local_tests
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f d : K → ℝ) (hf : Continuous f) (hd : Continuous d)
    {A B C : ℝ} (hC : 2 * B < C) (hC0 : 0 ≤ C)
    (hA : ∀ x, |f x| ≤ A)
    (htest : ∀ x, ∃ F D : ℝ → ℝ, ∃ q : ℝ,
      F 0 = f x ∧ D 0 = d x ∧
      HasDerivAt F (d x) 0 ∧ HasDerivAt D q 0 ∧ -B ≤ q ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∃ y : K, F t = f y ∧ D t = d y) :
    ∀ x, (d x) ^ 2 ≤ 2 * C * A := by
  intro x
  let e : K → ℝ := fun y => (d y) ^ 2 + C * f y
  have he : Continuous e := (hd.pow 2).add (continuous_const.mul hf)
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn (show (Set.univ : Set K).Nonempty from ⟨x, trivial⟩)
    he.continuousOn
  obtain ⟨F, D, q, hF0, hD0, hF, hD, hq, hloc⟩ := htest z
  have hmax : IsLocalMax (fun t => (D t) ^ 2 + C * F t) 0 := by
    filter_upwards [hloc] with t ht
    obtain ⟨y, hFy, hDy⟩ := ht
    simpa only [hFy, hDy, hF0, hD0, e, mem_ofPred_eq] using hz (Set.mem_univ y)
  have hder : HasDerivAt (fun t => (D t) ^ 2 + C * F t)
      (2 * d z * q + C * d z) 0 := by
    convert (hD.pow 2).add (hF.const_mul C) using 1
    simp [hD0]
  have hzero : d z * (2 * q + C) = 0 := by
    have h := hmax.hasDerivAt_eq_zero hder
    nlinarith
  have hdz : d z = 0 := (mul_eq_zero.mp hzero).resolve_right (by linarith)
  have hx := hz (Set.mem_univ x)
  change (d x) ^ 2 + C * f x ≤ (d z) ^ 2 + C * f z at hx
  rw [hdz, zero_pow (by decide), zero_add] at hx
  have hupper : C * f z ≤ C * A :=
    mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hA z)) hC0
  have hlower : -(C * A) ≤ C * f x := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (hA x)).1 hC0
    nlinarith
  nlinarith

/-- Letting the auxiliary coefficient decrease to `2 B` gives the explicit
scale-invariant estimate `d² ≤ 4 A B`. -/
theorem compact_interpolation_sq_of_local_tests
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f d : K → ℝ) (hf : Continuous f) (hd : Continuous d)
    {A B : ℝ} (hB : 0 ≤ B) (hA : ∀ x, |f x| ≤ A)
    (htest : ∀ x, ∃ F D : ℝ → ℝ, ∃ q : ℝ,
      F 0 = f x ∧ D 0 = d x ∧
      HasDerivAt F (d x) 0 ∧ HasDerivAt D q 0 ∧ -B ≤ q ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∃ y : K, F t = f y ∧ D t = d y) :
    ∀ x, (d x) ^ 2 ≤ 4 * A * B := by
  intro x
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA x)
  apply le_of_forall_pos_le_add
  intro ε hε
  let r : ℝ := ε / (2 * (A + 1))
  have hr : 0 < r := div_pos hε (by positivity)
  have he : r * (2 * (A + 1)) = ε :=
    div_mul_cancel₀ _ (by positivity)
  have h := compact_interpolation_of_local_tests f d hf hd
    (C := 2 * B + r) (by linarith) (by positivity) hA htest x
  nlinarith

/-- The explicit square-root version of compact local-test interpolation. -/
theorem compact_interpolation_abs_of_local_tests
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (f d : K → ℝ) (hf : Continuous f) (hd : Continuous d)
    {A B : ℝ} (hB : 0 ≤ B) (hA : ∀ x, |f x| ≤ A)
    (htest : ∀ x, ∃ F D : ℝ → ℝ, ∃ q : ℝ,
      F 0 = f x ∧ D 0 = d x ∧
      HasDerivAt F (d x) 0 ∧ HasDerivAt D q 0 ∧ -B ≤ q ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∃ y : K, F t = f y ∧ D t = d y) :
    ∀ x, |d x| ≤ 2 * Real.sqrt (A * B) := by
  intro x
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA x)
  have h := compact_interpolation_sq_of_local_tests f d hf hd hB hA htest x
  have hs : (2 * Real.sqrt (A * B)) ^ 2 = 4 * A * B := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hA0 hB)]
    ring
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    (by simpa only [sq_abs, hs] using h)

/-- Uniform smallness in the preceding estimate, without any common interval
for the local tests. -/
theorem exists_small_value_bound_for_compact_tests {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K]
        (f d : K → ℝ), Continuous f → Continuous d →
        (∀ x, |f x| ≤ η) →
        (∀ x, ∃ F D : ℝ → ℝ, ∃ q : ℝ,
          F 0 = f x ∧ D 0 = d x ∧
          HasDerivAt F (d x) 0 ∧ HasDerivAt D q 0 ∧ -B ≤ q ∧
          ∀ᶠ t in 𝓝 (0 : ℝ), ∃ y : K, F t = f y ∧ D t = d y) →
        ∀ x, |d x| ≤ δ := by
  let C : ℝ := 2 * B + 1
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨δ ^ 2 / (2 * C), div_pos (sq_pos_of_pos hδ) (by positivity), ?_⟩
  intro K _ _ f d hf hd hsmall htest x
  have h := compact_interpolation_of_local_tests f d hf hd (by dsimp [C]; linarith)
    hC.le hsmall htest x
  have heq : 2 * C * (δ ^ 2 / (2 * C)) = δ ^ 2 := by
    field_simp
  rw [heq] at h
  exact (sq_le_sq₀ (abs_nonneg _) hδ.le).mp (by simpa only [sq_abs] using h)

end Submission.Obl.SphereFlow__pic2_rounding
