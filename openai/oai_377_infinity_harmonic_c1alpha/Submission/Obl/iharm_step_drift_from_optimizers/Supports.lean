import Mathlib

open Set Filter
open scoped Topology

namespace Submission.Obl.iharm_step_drift_from_optimizers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A quadratic upper test on a concave function supplies a global affine support. -/
lemma concave_upper_support_of_quadratic_upper {f : E → ℝ} {x p : E} {C : ℝ}
    (hf : ConcaveOn ℝ Set.univ f)
    (hu : ∀ y, f y ≤ f x + inner ℝ p (y - x) + C * ‖y - x‖ ^ 2) :
    ∀ y, f y ≤ f x + inner ℝ p (y - x) := by
  intro y
  have hh : ∀ᶠ a : ℝ in 𝓝[>] 0,
      f y ≤ f x + inner ℝ p (y - x) + C * a * ‖y - x‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with a ha
    have hc := hf.2 (Set.mem_univ x) (Set.mem_univ y)
      (by linarith only [ha.2] : 0 ≤ 1 - a) ha.1.le (by ring : (1 - a) + a = 1)
    have heq : (1 - a) • x + a • y = x + a • (y - x) := by module
    rw [heq] at hc
    have ht := hu (x + a • (y - x))
    simp only [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at ht
    simp only [smul_eq_mul] at hc
    apply (mul_le_mul_iff_right₀ ha.1).mp
    nlinarith only [hc, ht]
  have ht : Tendsto (fun a : ℝ => f x + inner ℝ p (y - x) + C * a * ‖y - x‖ ^ 2)
      (𝓝[>] 0) (𝓝 (f x + inner ℝ p (y - x))) := by
    have hc : Continuous (fun a : ℝ => f x + inner ℝ p (y - x) + C * a * ‖y - x‖ ^ 2) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht hh

/-- At a quadratic optimizer the optimizer velocity supports the original semiconcave slice. -/
lemma optimizer_support {f : E → ℝ} {x y : E} {s ell : ℝ}
    (hf : ConcaveOn ℝ Set.univ (fun w => f w - ‖w‖ ^ 2 / (2 * s)))
    (hy : ∀ w, f w - ‖w - x‖ ^ 2 / (2 * ell) ≤
      f y - ‖y - x‖ ^ 2 / (2 * ell)) :
    ∀ w, f w ≤ f y + inner ℝ (ell⁻¹ • (y - x)) (w - y) + ‖w - y‖ ^ 2 / (2 * s) := by
  let q : E := ell⁻¹ • (y - x)
  let p : E := q - s⁻¹ • y
  have hid (w : E) :
      inner ℝ p (w - y) + (1 / (2 * ell) - 1 / (2 * s)) * ‖w - y‖ ^ 2 =
      (‖w - x‖ ^ 2 - ‖y - x‖ ^ 2) / (2 * ell) - (‖w‖ ^ 2 - ‖y‖ ^ 2) / (2 * s) := by
    simp only [p, q, norm_sub_sq_real, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm y w,
      real_inner_comm x w, real_inner_comm x y, div_eq_mul_inv, mul_inv_rev]
    ring
  have hu (w : E) : f w - ‖w‖ ^ 2 / (2 * s) ≤
      (f y - ‖y‖ ^ 2 / (2 * s)) + inner ℝ p (w - y) +
        (1 / (2 * ell) - 1 / (2 * s)) * ‖w - y‖ ^ 2 := by
    rw [add_assoc, hid]
    have hyw := hy w
    simp only [sub_div] at *
    linarith only [hyw]
  have h := concave_upper_support_of_quadratic_upper hf hu
  intro w
  have hh := h w
  have he : inner ℝ p (w - y) + (‖w‖ ^ 2 - ‖y‖ ^ 2) / (2 * s) =
      inner ℝ q (w - y) + ‖w - y‖ ^ 2 / (2 * s) := by
    simp only [p, inner_sub_left, real_inner_smul_left, inner_sub_right, norm_sub_sq_real,
      real_inner_self_eq_norm_sq, real_inner_comm y w, div_eq_mul_inv, mul_inv_rev]
    ring
  change f w ≤ f y + inner ℝ q (w - y) + ‖w - y‖ ^ 2 / (2 * s)
  rw [add_assoc, ← he]
  simp only [sub_div] at *
  linarith only [hh]

/-- Completing the square in the spatial quadratic cost. -/
lemma quadratic_cost_upper {s ell : ℝ} (hell : 0 < ell) (hs : ell < s)
    (a u h : E) :
    inner ℝ (ell⁻¹ • a) u + ‖u‖ ^ 2 / (2 * s) - ‖u + a - h‖ ^ 2 / (2 * ell) ≤
      -‖a‖ ^ 2 / (2 * ell) + inner ℝ (ell⁻¹ • a) h + ‖h‖ ^ 2 / (2 * (s - ell)) := by
  have hs0 : 0 < s := hell.trans hs
  have ht : 0 < s - ell := sub_pos.mpr hs
  have he :
      (-‖a‖ ^ 2 / (2 * ell) + inner ℝ (ell⁻¹ • a) h + ‖h‖ ^ 2 / (2 * (s - ell))) -
        (inner ℝ (ell⁻¹ • a) u + ‖u‖ ^ 2 / (2 * s) - ‖u + a - h‖ ^ 2 / (2 * ell)) =
      ‖(s - ell) • u - s • h‖ ^ 2 / (2 * ell * s * (s - ell)) := by
    simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm u a]
    field_simp
    <;> ring
  have hn : 0 ≤ ‖(s - ell) • u - s • h‖ ^ 2 / (2 * ell * s * (s - ell)) := by positivity
  linarith only [he, hn]

/-- The two spatial supporting inequalities for a forward quadratic envelope. -/
lemma forward_supports {f : E → ℝ} {x y : E} {s ell : ℝ}
    (hell : 0 < ell) (hs : ell < s)
    (hf : ConcaveOn ℝ Set.univ (fun w => f w - ‖w‖ ^ 2 / (2 * s)))
    (hy : ∀ w, f w - ‖w - x‖ ^ 2 / (2 * ell) ≤
      f y - ‖y - x‖ ^ 2 / (2 * ell)) (h : E) :
    let F : E → ℝ := fun x' => sSup (Set.range fun w : E => f w - ‖w - x'‖ ^ 2 / (2 * ell))
    let q : E := ell⁻¹ • (y - x)
    F x + inner ℝ q h - ‖h‖ ^ 2 / (2 * ell) ≤ F (x + h) ∧
      F (x + h) ≤ F x + inner ℝ q h + ‖h‖ ^ 2 / (2 * (s - ell)) := by
  dsimp only
  let q : E := ell⁻¹ • (y - x)
  let V : ℝ := f y - ‖y - x‖ ^ 2 / (2 * ell)
  have hval : sSup (Set.range fun w : E => f w - ‖w - x‖ ^ 2 / (2 * ell)) = V := by
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro b ⟨w, rfl⟩
      exact hy w
    · exact le_csSup ⟨V, by rintro b ⟨w, rfl⟩; exact hy w⟩ (Set.mem_range_self y)
  have hfs := optimizer_support hf hy
  have hup (w : E) : f w - ‖w - (x + h)‖ ^ 2 / (2 * ell) ≤
      V + inner ℝ q h + ‖h‖ ^ 2 / (2 * (s - ell)) := by
    have hq := quadratic_cost_upper hell hs (y - x) (w - y) h
    have hw : w - y + (y - x) - h = w - (x + h) := by abel
    rw [hw] at hq
    simp only [neg_div] at hq
    dsimp [V, q]
    linarith only [hfs w, hq]
  have hbd : BddAbove (Set.range fun w : E => f w - ‖w - (x + h)‖ ^ 2 / (2 * ell)) := by
    exact ⟨V + inner ℝ q h + ‖h‖ ^ 2 / (2 * (s - ell)), fun b ⟨w, hw⟩ => hw ▸ hup w⟩
  rw [hval]
  constructor
  · have hl := le_csSup hbd (Set.mem_range_self y)
    have he : f y - ‖y - (x + h)‖ ^ 2 / (2 * ell) =
        V + inner ℝ q h - ‖h‖ ^ 2 / (2 * ell) := by
      have hw : y - (x + h) = (y - x) - h := by abel
      rw [hw, norm_sub_sq_real]
      simp only [V, q, real_inner_smul_left, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [he] at hl
    exact hl
  · apply csSup_le (Set.range_nonempty _)
    rintro b ⟨w, rfl⟩
    exact hup w

end Submission.Obl.iharm_step_drift_from_optimizers
