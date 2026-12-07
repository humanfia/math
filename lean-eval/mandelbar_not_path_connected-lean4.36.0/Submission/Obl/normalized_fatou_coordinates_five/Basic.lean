import Submission.Port.RealIrreducible
import Mathlib

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Basic tools for the Fatou coordinate construction

* the functional `rho u = Re u + |Im u|` and the petal regions `petal R = {R < rho u}`;
* an estimate for `log v - log u`;
* quantitative inverse function tools: a function whose derivative is within `1/2`
  of `1` on a convex set is bi-Lipschitz there, and on a closed ball it hits every value
  close enough to the value at the centre (Banach fixed point theorem);
* a Cauchy estimate on closed balls.
-/

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.normalized_fatou_coordinates_five

/-- The functional `Re u + |Im u|`. -/
def rho (u : ℂ) : ℝ := u.re + |u.im|

/-- The petal `{u | R < Re u + |Im u|}`: the complement of a left-pointing quarter-plane. -/
def petal (R : ℝ) : Set ℂ := {u | R < rho u}

theorem mem_petal {R : ℝ} {u : ℂ} : u ∈ petal R ↔ R < rho u := Iff.rfl

theorem re_le_rho (u : ℂ) : u.re ≤ rho u := by
  unfold rho
  linarith [abs_nonneg u.im]

theorem rho_le_two_mul_norm (u : ℂ) : rho u ≤ 2 * ‖u‖ := by
  unfold rho
  linarith [Complex.re_le_norm u, Complex.abs_im_le_norm u]

theorem norm_le_rho {u : ℂ} (hu : 0 ≤ u.re) : ‖u‖ ≤ rho u := by
  unfold rho
  have h := Complex.norm_le_abs_re_add_abs_im u
  rwa [abs_of_nonneg hu] at h

theorem abs_rho_sub_le (u v : ℂ) : |rho u - rho v| ≤ 2 * ‖u - v‖ := by
  unfold rho
  have h1 : |u.re - v.re| ≤ ‖u - v‖ := by
    have := Complex.abs_re_le_norm (u - v)
    simpa using this
  have h2 : |u.im - v.im| ≤ ‖u - v‖ := by
    have := Complex.abs_im_le_norm (u - v)
    simpa using this
  have h3 : |(|u.im| - |v.im|)| ≤ |u.im - v.im| := abs_abs_sub_abs_le_abs_sub _ _
  calc |u.re + |u.im| - (v.re + |v.im|)| = |(u.re - v.re) + (|u.im| - |v.im|)| := by ring_nf
    _ ≤ |u.re - v.re| + |(|u.im| - |v.im|)| := abs_add_le _ _
    _ ≤ 2 * ‖u - v‖ := by linarith

theorem rho_conj (u : ℂ) : rho (conj u) = rho u := by
  simp [rho]

theorem continuous_rho : Continuous rho := by
  unfold rho
  fun_prop

theorem isOpen_petal (R : ℝ) : IsOpen (petal R) := by
  exact isOpen_lt continuous_const continuous_rho

theorem isPreconnected_petal (R : ℝ) : IsPreconnected (petal R) := by
  have hA : Convex ℝ {u : ℂ | R < u.re + u.im} := by
    have : IsLinearMap ℝ (fun u : ℂ => u.re + u.im) :=
      { map_add := fun x y => by simp; ring
        map_smul := fun c x => by simp; ring }
    exact convex_halfSpace_gt this R
  have hB : Convex ℝ {u : ℂ | R < u.re - u.im} := by
    have : IsLinearMap ℝ (fun u : ℂ => u.re - u.im) :=
      { map_add := fun x y => by simp; ring
        map_smul := fun c x => by simp; ring }
    exact convex_halfSpace_gt this R
  have heq : petal R = {u : ℂ | R < u.re + u.im} ∪ {u : ℂ | R < u.re - u.im} := by
    ext u
    simp only [mem_petal, rho, mem_union, mem_ofPred_eq]
    rcases le_total 0 u.im with h | h
    · rw [abs_of_nonneg h]
      constructor
      · intro h1; left; exact h1
      · rintro (h1 | h1)
        · exact h1
        · linarith
    · rw [abs_of_nonpos h]
      constructor
      · intro h1; right; linarith
      · rintro (h1 | h1)
        · linarith
        · linarith
  rw [heq]
  refine IsPreconnected.union ((R + 1 : ℝ) : ℂ) ?_ ?_ hA.isPreconnected hB.isPreconnected
  · simp
  · simp

theorem petal_anti {R R' : ℝ} (h : R ≤ R') : petal R' ⊆ petal R := by
  exact fun _ hu => lt_of_le_of_lt h hu

/-- Points of `petal R` have norm `> R / 2`. -/
theorem half_lt_norm_of_mem_petal {R : ℝ} {u : ℂ} (hu : u ∈ petal R) : R / 2 < ‖u‖ := by
  have := rho_le_two_mul_norm u
  rw [mem_petal] at hu
  linarith

theorem conj_mem_petal {R : ℝ} {u : ℂ} (hu : u ∈ petal R) : conj u ∈ petal R := by
  rw [mem_petal, rho_conj]
  exact hu

/-- A closed ball of radius `r` around a point of `petal (2 r)` lies in the slit plane. -/
theorem mem_slitPlane_of_mem_petal {r : ℝ} (hr : 0 ≤ r) {u v : ℂ} (hu : u ∈ petal (2 * r))
    (hv : ‖v - u‖ ≤ r) : v ∈ slitPlane := by
  rw [mem_petal, rho] at hu
  rw [Complex.mem_slitPlane_iff]
  have h1 : |(v - u).re| ≤ ‖v - u‖ := Complex.abs_re_le_norm _
  have h2 : |(v - u).im| ≤ ‖v - u‖ := Complex.abs_im_le_norm _
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  rcases lt_or_ge r u.re with h | h
  · left
    have := (abs_le.mp h1).1
    linarith
  · right
    have h3 : r < |u.im| := by linarith
    have h4 : 0 < |u.im| := lt_of_le_of_lt hr h3
    intro hvim
    rw [hvim, zero_sub, abs_neg] at h2
    linarith

/-- `log v - log u` is `(v - u) / u` up to a quadratic error, if the closed ball around `u`
through `v` lies in the slit plane and `v` is close to `u` relative to `‖u‖`. -/
theorem norm_log_sub_log_sub_le {u v : ℂ}
    (hball : ∀ w : ℂ, ‖w - u‖ ≤ ‖v - u‖ → w ∈ slitPlane) (huv : 2 * ‖v - u‖ ≤ ‖u‖) :
    ‖log v - log u - (v - u) / u‖ ≤ 2 * ‖v - u‖ ^ 2 / ‖u‖ ^ 2 := by
  have hu : u ∈ slitPlane := hball u (by simp)
  have hu0 : u ≠ 0 := slitPlane_ne_zero hu
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hconv : Convex ℝ (closedBall u ‖v - u‖) := convex_closedBall _ _
  have hmem : ∀ w ∈ closedBall u ‖v - u‖, ‖w - u‖ ≤ ‖v - u‖ := fun w hw => by
    rwa [mem_closedBall, dist_eq_norm] at hw
  have hd : ∀ w ∈ closedBall u ‖v - u‖,
      HasDerivAt (fun w => log w - w / u) (w⁻¹ - 1 / u) w := by
    intro w hw
    exact (hasDerivAt_log (hball w (hmem w hw))).sub ((hasDerivAt_id' w).div_const u)
  have hderiv : ∀ w ∈ closedBall u ‖v - u‖,
      ‖deriv (fun w => log w - w / u) w‖ ≤ 2 * ‖v - u‖ / ‖u‖ ^ 2 := by
    intro w hw
    have hw' := hball w (hmem w hw)
    have hw0 : w ≠ 0 := slitPlane_ne_zero hw'
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    rw [(hd w hw).deriv]
    have huw : ‖u - w‖ ≤ ‖v - u‖ := by rw [norm_sub_rev]; exact hmem w hw
    have hwnorm : ‖u‖ ≤ 2 * ‖w‖ := by
      have := norm_sub_norm_le u w
      linarith
    have h1 : w⁻¹ - 1 / u = (u - w) / (w * u) := by field_simp
    rw [h1, norm_div, norm_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖u - w‖ * ‖u‖ ^ 2 ≤ ‖v - u‖ * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right huw (by positivity)
      _ = ‖v - u‖ * ‖u‖ * ‖u‖ := by ring
      _ ≤ ‖v - u‖ * ‖u‖ * (2 * ‖w‖) :=
          mul_le_mul_of_nonneg_left hwnorm (by positivity)
      _ = 2 * ‖v - u‖ * (‖w‖ * ‖u‖) := by ring
  have key := hconv.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (fun w hw => (hd w hw).differentiableAt) hderiv
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  have heq : log v - v / u - (log u - u / u) = log v - log u - (v - u) / u := by
    rw [sub_div, div_self hu0]; ring
  rw [heq] at key
  calc ‖log v - log u - (v - u) / u‖ ≤ 2 * ‖v - u‖ / ‖u‖ ^ 2 * ‖v - u‖ := key
    _ = 2 * ‖v - u‖ ^ 2 / ‖u‖ ^ 2 := by ring

theorem norm_log_le {u : ℂ} (hu : 1 ≤ ‖u‖) : ‖log u‖ ≤ Real.log ‖u‖ + Real.pi := by
  have h := Complex.norm_le_abs_re_add_abs_im (log u)
  rw [Complex.log_re, Complex.log_im] at h
  have h1 : 0 ≤ Real.log ‖u‖ := Real.log_nonneg hu
  rw [abs_of_nonneg h1] at h
  linarith [Complex.abs_arg_le_pi u]

theorem conj_log {u : ℂ} (hu : u ∈ slitPlane) : conj (log u) = log (conj u) := by
  rw [Complex.log_conj]
  exact Complex.slitPlane_arg_ne_pi hu

/-- Cauchy's estimate on a closed ball. -/
theorem norm_deriv_le_of_closedBall {f : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : ∀ v ∈ closedBall c r, DifferentiableAt ℂ f v) (hM : ∀ v ∈ closedBall c r, ‖f v‖ ≤ M) :
    ‖deriv f c‖ ≤ M / r := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
  · exact DifferentiableOn.diffContOnCl_ball (fun v hv => (hf v hv).differentiableWithinAt)
      subset_rfl
  · intro z hz
    exact hM z (sphere_subset_closedBall hz)

/-- If `‖f' - 1‖ ≤ 1/2` on a convex set, then `f - id` is `1/2`-Lipschitz there. -/
theorem norm_sub_sub_le_of_deriv {f : ℂ → ℂ} {s : Set ℂ} (hs : Convex ℝ s)
    (hf : ∀ v ∈ s, DifferentiableAt ℂ f v ∧ ‖deriv f v - 1‖ ≤ 1 / 2) {u v : ℂ} (hu : u ∈ s)
    (hv : v ∈ s) : ‖(f u - u) - (f v - v)‖ ≤ 1 / 2 * ‖u - v‖ := by
  have hd : ∀ x ∈ s, HasDerivAt (fun w => f w - w) (deriv f x - 1) x := fun x hx =>
    (hf x hx).1.hasDerivAt.sub (hasDerivAt_id' x)
  exact hs.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := fun w => f w - w)
    (fun x hx => (hd x hx).differentiableAt)
    (fun x hx => by rw [(hd x hx).deriv]; exact (hf x hx).2) hv hu

/-- If `‖f' - 1‖ ≤ 1/2` on a convex set, then `f` is injective there, with a Lipschitz inverse. -/
theorem norm_sub_le_two_mul_of_deriv {f : ℂ → ℂ} {s : Set ℂ} (hs : Convex ℝ s)
    (hf : ∀ v ∈ s, DifferentiableAt ℂ f v ∧ ‖deriv f v - 1‖ ≤ 1 / 2) {u v : ℂ} (hu : u ∈ s)
    (hv : v ∈ s) : ‖u - v‖ ≤ 2 * ‖f u - f v‖ := by
  have h1 := norm_sub_sub_le_of_deriv hs hf hu hv
  have h2 : ‖u - v‖ ≤ ‖f u - f v‖ + ‖(f u - u) - (f v - v)‖ := by
    calc ‖u - v‖ = ‖(f u - f v) - ((f u - u) - (f v - v))‖ := by ring_nf
      _ ≤ ‖f u - f v‖ + ‖(f u - u) - (f v - v)‖ := norm_sub_le _ _
  linarith

/-- Quantitative surjectivity: if `‖f' - 1‖ ≤ 1/2` on `closedBall c r`, then `f` takes every
value within `r / 2` of `f c` on that ball. -/
theorem exists_eq_of_deriv {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ v ∈ closedBall c r, DifferentiableAt ℂ f v ∧ ‖deriv f v - 1‖ ≤ 1 / 2) {ξ : ℂ}
    (hξ : ‖ξ - f c‖ ≤ r / 2) : ∃ u ∈ closedBall c r, f u = ξ := by
  set T : ℂ → ℂ := fun w => w - f w + ξ with hT
  have hconv : Convex ℝ (closedBall c r) := convex_closedBall c r
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hlip : ∀ w₁ ∈ closedBall c r, ∀ w₂ ∈ closedBall c r,
      ‖T w₁ - T w₂‖ ≤ 1 / 2 * ‖w₁ - w₂‖ := by
    intro w₁ h₁ w₂ h₂
    have := norm_sub_sub_le_of_deriv hconv hf h₁ h₂
    calc ‖T w₁ - T w₂‖ = ‖(f w₁ - w₁) - (f w₂ - w₂)‖ := by
          rw [← norm_neg]; simp only [hT]; ring_nf
      _ ≤ 1 / 2 * ‖w₁ - w₂‖ := this
  have hmaps : MapsTo T (closedBall c r) (closedBall c r) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    have h1 := hlip w (by rw [mem_closedBall, dist_eq_norm]; exact hw) c hc
    have h2 : T c - c = ξ - f c := by simp only [hT]; ring
    calc ‖T w - c‖ = ‖(T w - T c) + (T c - c)‖ := by ring_nf
      _ ≤ ‖T w - T c‖ + ‖T c - c‖ := norm_add_le _ _
      _ ≤ 1 / 2 * ‖w - c‖ + r / 2 := by rw [h2]; linarith
      _ ≤ r := by linarith
  have hcontr :
      ContractingWith (1 / 2 : NNReal) (hmaps.restrict T (closedBall c r) (closedBall c r)) := by
    constructor
    · norm_num
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
        dist_eq_norm, dist_eq_norm]
      simpa using hlip x x.2 y y.2
  obtain ⟨y, hy, hfix, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hc
    (edist_ne_top _ _)
  refine ⟨y, hy, ?_⟩
  have : y - f y + ξ = y := hfix
  linear_combination -this

/-- A function tends to `cocompact` iff its norm tends to `atTop`. -/
theorem tendsto_cocompact_of_norm {α : Type*} {l : Filter α} {f : α → ℂ}
    (h : Tendsto (fun x => ‖f x‖) l atTop) : Tendsto f l (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_norm_atTop_iff_cobounded.1 h

theorem tendsto_norm_of_cocompact {α : Type*} {l : Filter α} {f : α → ℂ}
    (h : Tendsto f l (cocompact ℂ)) : Tendsto (fun x => ‖f x‖) l atTop := by
  exact tendsto_norm_cocompact_atTop.comp h

end Submission.Obl.normalized_fatou_coordinates_five
