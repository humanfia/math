import Submission.Obl.SphereFlow__pic2_rounding.ScalarGradient

/-! The normalized scalar trace is close to every pointwise sectional center. -/

open Bundle
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

/-- Averaging the sectional values introduces no extra dimensional constant. -/
theorem normalized_scalar_value_bound
    (hn : 2 ≤ Module.finrank ℝ E) (x : M) {ε : ℝ} (hε : 0 ≤ ε) (q κ : ℝ)
    (htrace : ∀ e : Fin (Module.finrank ℝ E) → Fields I M,
      (∀ i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0) →
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ =
        ∑ i, ∑ j, rm cov (e i) (e j) (e j) (e i) x)
    (hsec : ∀ U V : Fields I M, ‖U x‖ = 1 → ‖V x‖ = 1 → inner ℝ (U x) (V x) = 0 →
      |rm cov U V V U x - q| ≤ ε) : |κ - q| ≤ ε := by
  classical
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    stdOrthonormalBasis ℝ (TangentSpace I x)
  choose e he using fun i : Fin (Module.finrank ℝ E) =>
    (show ∃ U : Fields I M, U x = b i from by
      obtain ⟨U, hU, hx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (b i)
      exact ⟨⟨U, hU⟩, hx⟩)
  have heON (i j : Fin (Module.finrank ℝ E)) :
      inner ℝ (e i x) (e j x) = if i = j then 1 else 0 := by
    rw [he i, he j]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hunit (i : Fin (Module.finrank ℝ E)) : ‖e i x‖ = 1 := by
    rw [he]
    exact b.orthonormal.1 i
  let a (i j : Fin (Module.finrank ℝ E)) :=
    rm cov (e i) (e j) (e j) (e i) x - (q - if i = j then q else 0)
  have hz (i : Fin (Module.finrank ℝ E)) : a i i = 0 := by
    have h := congrArg (fun f : Scalars I M => f x) (rm_first cov (e i) (e i) (e i) (e i))
    change rm cov (e i) (e i) (e i) (e i) x = -rm cov (e i) (e i) (e i) (e i) x at h
    have hz' : rm cov (e i) (e i) (e i) (e i) x = 0 := by linarith
    simp only [a, hz', ite_true, sub_self, sub_zero]
  have ha (i j : Fin (Module.finrank ℝ E)) : |a i j| ≤ ε := by
    by_cases hij : i = j
    · subst j; rw [hz, abs_zero]; exact hε
    · have hez : inner ℝ (e i x) (e j x) = 0 := by rw [heON, ite_eq_right hij]
      simpa only [a, ite_eq_right hij, sub_zero] using hsec (e i) (e j) (hunit i) (hunit j) hez
  let d : ℝ := (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1)
  have hd : 0 < d := by
    have hn' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    dsimp [d]
    exact mul_pos (by linarith) (by linarith)
  have heq : (∑ i, ∑ j, a i j) = d * (κ - q) := by
    simp only [a, Finset.sum_sub_distrib]
    rw [← htrace e heON]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [d]
    ring
  have h := abs_offDiagonal_sum_le a hz ha
  change |∑ i, ∑ j, a i j| ≤ d * ε at h
  rw [heq, abs_mul, abs_of_pos hd] at h
  exact (mul_le_mul_iff_right₀ hd).mp (by simpa only [mul_comm d] using h)

/-- The normalized scalar trace is within twice the pointwise sectional error
of every sectional curvature. -/
theorem sectional_near_normalized_scalar
    (hn : 2 ≤ Module.finrank ℝ E) (x : M) {ε : ℝ} (hε : 0 ≤ ε) (q κ : ℝ)
    (htrace : ∀ e : Fin (Module.finrank ℝ E) → Fields I M,
      (∀ i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0) →
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ =
        ∑ i, ∑ j, rm cov (e i) (e j) (e j) (e i) x)
    (hsec : ∀ U V : Fields I M, ‖U x‖ = 1 → ‖V x‖ = 1 → inner ℝ (U x) (V x) = 0 →
      |rm cov U V V U x - q| ≤ ε)
    (U V : Fields I M) (hU : ‖U x‖ = 1) (hV : ‖V x‖ = 1) (hUV : inner ℝ (U x) (V x) = 0) :
    |rm cov U V V U x - κ| ≤ 2 * ε := by
  have hq := normalized_scalar_value_bound cov hn x hε q κ htrace hsec
  calc
    _ ≤ |rm cov U V V U x - q| + |q - κ| := abs_sub_le _ _ _
    _ ≤ ε + ε := add_le_add (hsec U V hU hV hUV) (by simpa only [abs_sub_comm q] using hq)
    _ = _ := by ring

end Submission.Obl.SphereFlow__pic2_rounding
