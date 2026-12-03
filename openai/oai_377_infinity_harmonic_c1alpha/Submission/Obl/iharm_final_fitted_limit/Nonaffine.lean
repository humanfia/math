import Submission.Obl.iharm_final_fitted_limit.Growth
open Filter
open scoped Topology
namespace Submission.Obl.iharm_final_fitted_limit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma affine_limit_eventual_quadratic_upper {ι : Type*} {l : Filter ι}
    {F : ι → E × ℝ → ℝ} {f : E × ℝ → ℝ} {G : ℝ}
    (hg : ∀ i, BoxGrowth G (F i)) (hlim : TendstoLocallyUniformly F f l)
    (p : E) (hf : ∀ y : E, f (y, 1) = inner ℝ p y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ y : E, F i (y, 1) ≤ inner ℝ p y + ε + ‖y‖ ^ 2 / 2 := by
  obtain ⟨R, hR, hT, htail⟩ := boxGrowth_uniform_tail (E := E) G 1 (1 / 4) (by norm_num)
  let S := max R (4 * ‖p‖)
  let K : Set (E × ℝ) := Metric.closedBall (0 : E) S ×ˢ ({1} : Set ℝ)
  have hK : IsCompact K := (isCompact_closedBall (0 : E) S).prod isCompact_singleton
  have hc := (tendstoLocallyUniformly_iff_forall_isCompact.1 hlim) K hK
  have he := Metric.tendstoUniformlyOn_iff.1 hc ε hε
  filter_upwards [he] with i hi
  intro y
  by_cases hy : ‖y‖ ≤ S
  · have hyK : (y, (1 : ℝ)) ∈ K := by
      exact ⟨by simpa using hy, rfl⟩
    have hh := hi (y, 1) hyK
    rw [Real.dist_eq, hf y] at hh
    have hh' : F i (y, 1) - inner ℝ p y ≤ ε := (le_abs_self _).trans (by simpa [abs_sub_comm] using hh.le)
    linarith [sq_nonneg ‖y‖]
  · have hRy : R ≤ ‖y‖ := (le_max_left R (4 * ‖p‖)).trans (le_of_not_ge hy)
    have hpy : 4 * ‖p‖ ≤ ‖y‖ := (le_max_right R (4 * ‖p‖)).trans (le_of_not_ge hy)
    have ht := htail (F i) (hg i) y 1 hRy (by norm_num)
    have ht' : F i (y, 1) ≤ ‖y‖ ^ 2 / 4 := by
      exact (le_abs_self _).trans (by nlinarith [ht])
    have hip := neg_le_of_abs_le (abs_real_inner_le_norm p y)
    have hpn : ‖p‖ * ‖y‖ ≤ ‖y‖ ^ 2 / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right hpy (norm_nonneg y)]
    linarith


def BarycentricValues (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) : Set ℝ :=
  {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E),
    (∀ i, 0 < θ i) ∧ Finset.univ.sum θ = 1 ∧
      Finset.univ.sum (fun i => θ i • y i) = z.1 ∧
      s = Finset.univ.sum (fun i => θ i * f (y i, z.2)) -
        Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}

omit [FiniteDimensional ℝ E] in
lemma barycentricValues_nonempty (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) :
    (BarycentricValues r f z).Nonempty := by
  refine ⟨f z, 1, fun _ => 1, fun _ => z.1, ?_, ?_, ?_, ?_⟩ <;> simp

omit [FiniteDimensional ℝ E] in
lemma barycentric_unit_le_of_quadratic_upper {f : E × ℝ → ℝ} (p : E) (ε : ℝ)
    (hf : ∀ y : E, f (y, 1) ≤ inner ℝ p y + ε + ‖y‖ ^ 2 / 2) :
    sSup (BarycentricValues 1 f (0, 1)) ≤ ε := by
  apply csSup_le (barycentricValues_nonempty 1 f (0, 1))
  rintro s ⟨n, θ, y, hθ, hmass, hbar, hs⟩
  have hlin : ∑ i, θ i * inner ℝ p (y i) = 0 := by
    calc
      ∑ i, θ i * inner ℝ p (y i) = ∑ i, inner ℝ p (θ i • y i) := by
        simp [inner_smul_right]
      _ = inner ℝ p (∑ i, θ i • y i) := by rw [inner_sum]
      _ = 0 := by rw [hbar]; simp
  have hbound := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hf (y i)) (hθ i).le)
  have heq : (∑ i, θ i * (inner ℝ p (y i) + ε + ‖y i‖ ^ 2 / 2)) =
      ε + (∑ i, θ i * ‖y i‖ ^ 2) / 2 := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hlin,
      ← Finset.sum_mul, hmass]
    simp [mul_div_assoc, Finset.sum_div]
  rw [heq] at hbound
  simp only [sub_zero, mul_one] at hs
  rw [hs]
  linarith

lemma nonaffine_of_positive_barycentric_gap {ι : Type*} {l : Filter ι} [NeBot l]
    (C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ)
    (hC : ∀ r f z, C r f z = sSup (BarycentricValues r f z))
    {F : ι → E × ℝ → ℝ} {f : E × ℝ → ℝ} {G δ : ℝ}
    (hδ : 0 < δ) (hg : ∀ i, BoxGrowth G (F i))
    (hlim : TendstoLocallyUniformly F f l) (hcenter : f (0, 1) = 0)
    (hcenters : ∀ i, F i (0, 1) = 0)
    (hgap : ∀ i, C 1 (F i) (0, 1) - F i (0, 1) = δ) :
    ¬ (∃ (p : E) (q c : ℝ), ∀ (x : E) (t : ℝ),
      f (x, t) = inner ℝ p x + q * t + c) := by
  rintro ⟨p, q, c, haff⟩
  have hz := haff 0 1
  simp only [hcenter, inner_zero_right, zero_add, mul_one] at hz
  have hf : ∀ y : E, f (y, 1) = inner ℝ p y := by
    intro y
    rw [haff]
    simp only [mul_one]
    linarith
  obtain ⟨i, hi⟩ := (affine_limit_eventual_quadratic_upper hg hlim p hf
    (half_pos hδ)).exists
  have hh := barycentric_unit_le_of_quadratic_upper p (δ / 2) hi
  rw [← hC] at hh
  have hg' := hgap i
  rw [hcenters i, sub_zero] at hg'
  linarith

end Submission.Obl.iharm_final_fitted_limit
