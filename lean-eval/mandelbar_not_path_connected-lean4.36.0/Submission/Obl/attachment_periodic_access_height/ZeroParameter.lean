import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.BottcherRays
import Submission.Obl.zero_mem_mandelbar

/-!
# The parameter `0`: radial rays

For `f_0(w) = conj(w)²` the escaping set is `{1 < ‖w‖}` and the identity is a Böttcher coordinate,
so the canonical rays of `0` are radial and the ray of angle `k / 1023` lands at
`exp (2πi k / 1023)`. In particular the rays of angles `371/1023` and `404/1023` land at different
points (`rays_zero_land_apart`): `0` lies outside the wake of the marked component, whose
characteristic rays land together.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate Real
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

lemma norm_iterate_tantibar_zero (w : ℂ) (n : ℕ) :
    ‖(Tantibar 0)^[n] w‖ = ‖w‖ ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      show Tantibar 0 ((Tantibar 0)^[n] w) = conj ((Tantibar 0)^[n] w) ^ 2 + 0 from rfl,
      add_zero, norm_pow, Complex.norm_conj, ih, ← pow_mul, pow_succ]

lemma escaping_zero_iff (w : ℂ) :
    (¬ ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar 0)^[n] w‖ ≤ M) ↔ 1 < ‖w‖ := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    apply h
    refine ⟨1, fun n => ?_⟩
    rw [norm_iterate_tantibar_zero]
    exact pow_le_one₀ (norm_nonneg _) hle
  · rintro h ⟨M, hM⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
    have h2 : ‖w‖ ^ n ≤ ‖w‖ ^ (2 ^ n) := pow_le_pow_right₀ h.le (Nat.lt_two_pow_self).le
    have := hM n
    rw [norm_iterate_tantibar_zero] at this
    linarith

/-- The identity on `{1 < ‖w‖}`: the Böttcher coordinate of `f_0`. -/
noncomputable def bottZero : OpenPartialHomeomorph ℂ ℂ :=
  OpenPartialHomeomorph.ofSet {w : ℂ | 1 < ‖w‖} (isOpen_lt continuous_const continuous_norm)

lemma bottcher_zero : Bottcher 0 bottZero := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · ext w
    simp only [bottZero, OpenPartialHomeomorph.ofSet_source, mem_ofPred_eq]
    exact (escaping_zero_iff w).symm
  · intro w _
    simp only [bottZero, OpenPartialHomeomorph.ofSet_apply, id]
    exact analyticAt_id
  · intro w _
    simp only [bottZero, OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.ofSet_apply, id]
    exact analyticAt_id
  · intro w _
    simp only [bottZero, OpenPartialHomeomorph.ofSet_apply, id]
    show conj w ^ 2 + 0 = conj w ^ 2
    rw [add_zero]
  · apply tendsto_const_nhds.congr'
    have : ∀ᶠ w in cocompact ℂ, w ≠ 0 := by
      have h := (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_singleton,
        Bornology.isBounded_singleton⟩ : IsCompact ({0} : Set ℂ))
      exact h.compl_mem_cocompact
    filter_upwards [this] with w hw
    simp only [bottZero, OpenPartialHomeomorph.ofSet_apply, id]
    exact (div_self hw).symm

/-- The rays of `0` are radial. -/
lemma ray_zero (k : ℤ) (s : ℝ) : ray (bchart 0) k s = rayPoint k s := by
  rw [← ray_eq_bchart_ray Submission.zero_mem_mandelbar bottcher_zero k]
  rfl

/-- The ray of angle `k / 1023` of `0` lands at `exp (2πi k / 1023)`. -/
lemma ray_zero_lands (k : ℤ) :
    Tendsto (ray (bchart 0) k) atBot (𝓝 (exp (((2 * π * k / 1023 : ℝ) : ℂ) * I))) := by
  have h1 : Tendsto (fun s : ℝ => (1024 : ℝ) ^ s) atBot (𝓝 0) :=
    tendsto_rpow_atBot_of_base_gt_one 1024 (by norm_num)
  have h2 : Tendsto (fun s : ℝ => exp ((((1024 : ℝ) ^ s : ℝ) : ℂ) + ((2 * π * k / 1023 : ℝ) : ℂ) * I))
      atBot (𝓝 (exp (((0 : ℝ) : ℂ) + ((2 * π * k / 1023 : ℝ) : ℂ) * I))) :=
    (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto 0).comp h1).add tendsto_const_nhds)
  simp only [Complex.ofReal_zero, zero_add] at h2
  refine h2.congr (fun s => ?_)
  rw [ray_zero, rayPoint]

/-- The characteristic rays `371/1023` and `404/1023` land apart at the parameter `0`. -/
theorem rays_zero_land_apart :
    exp (((2 * π * (371 : ℤ) / 1023 : ℝ) : ℂ) * I) ≠
      exp (((2 * π * (404 : ℤ) / 1023 : ℝ) : ℂ) * I) := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him := congrArg Complex.im hn
  simp at him
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have h33 : ((-33 : ℤ) : ℝ) = ((1023 * n : ℤ) : ℝ) := by
    push_cast
    have h2 : (2 * π) * ((-33 : ℝ) - 1023 * n) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  have := Int.cast_injective h33
  omega

end Submission.Obl.attachment_periodic_access_height
