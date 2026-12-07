import Mathlib

open Topology MvPolynomial Filter Set Metric

/--
Let $f: (1, \infty) \to \mathbb{R}$ be a differentiable function such that
\[
 f'(x) = \frac{x^2 - f(x)^2}{x^2 (f(x)^2 + 1)}
\qquad \mbox{for all $x>1$.}
\]
Prove that $\lim_{x \to \infty} f(x) = \infty$.
-/
theorem putnam_2009_b5
(f : ℝ → ℝ)
(hfdiff : DifferentiableOn ℝ f (Ioi 1))
(hf : ∀ x > 1, deriv f x = (x ^ 2 - (f x) ^ 2) / ((x ^ 2) * ((f x) ^ 2 + 1)))
: (Tendsto f atTop atTop) :=
by
  let g : ℝ → ℝ := fun x => f x - x⁻¹
  have hderiv : ∀ {x : ℝ}, 1 < x → deriv g x =
      (x ^ 2 + 1) / (x ^ 2 * ((f x) ^ 2 + 1)) := by
    intro x hx
    have hxne : x ≠ 0 := by linarith
    have hfat : DifferentiableAt ℝ f x :=
      hfdiff.differentiableAt (isOpen_Ioi.mem_nhds hx)
    have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-1 / x ^ 2) x := by
      simpa [one_div] using (hasDerivAt_id x).fun_inv hxne
    have hg : HasDerivAt g (deriv f x - (-1 / x ^ 2)) x := by
      simpa [g] using hfat.hasDerivAt.fun_sub hinv
    rw [hg.deriv, hf x hx]
    have hx2ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hxne
    have hdenne : (f x) ^ 2 + 1 ≠ 0 := by nlinarith [sq_nonneg (f x)]
    field_simp [hx2ne, hdenne]
    ring
  have hdiff_at : ∀ {x : ℝ}, 1 < x → DifferentiableAt ℝ g x := by
    intro x hx
    have hxne : x ≠ 0 := by linarith
    have hfat : DifferentiableAt ℝ f x :=
      hfdiff.differentiableAt (isOpen_Ioi.mem_nhds hx)
    simpa [g] using hfat.fun_sub ((differentiableAt_id (𝕜 := ℝ) (x := x)).fun_inv hxne)
  have hcont : ContinuousOn g (Ici (2 : ℝ)) := by
    intro x hx
    have hx2 : (2 : ℝ) ≤ x := by simpa using hx
    exact (hdiff_at (by linarith)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Ici (2 : ℝ))) := by
    intro x hx
    rw [interior_Ici] at hx
    have hx2 : (2 : ℝ) < x := by simpa using hx
    exact (hdiff_at (by linarith)).differentiableWithinAt
  have hmono : MonotoneOn g (Ici (2 : ℝ)) := by
    exact monotoneOn_of_deriv_nonneg (convex_Ici (2 : ℝ)) hcont hdiff (by
      intro x hx
      rw [interior_Ici] at hx
      have hx2 : (2 : ℝ) < x := by simpa using hx
      rw [hderiv (by linarith)]
      positivity)
  have hunbounded : ∀ b : ℝ, ∃ x : ℝ, (2 : ℝ) ≤ x ∧ b ≤ g x := by
    intro b
    by_contra hb
    push_neg at hb
    have hg2lt : g 2 < b := hb 2 le_rfl
    let K : ℝ := max |g 2| |b + 1|
    have hKpos : 0 < K ^ 2 + 1 := by nlinarith [sq_nonneg K]
    have hderiv_lower : ∀ x ∈ interior (Ici (2 : ℝ)),
        1 / (K ^ 2 + 1) ≤ deriv g x := by
      intro x hx
      rw [interior_Ici] at hx
      have hx2lt : (2 : ℝ) < x := by simpa using hx
      have hxge : (2 : ℝ) ≤ x := le_of_lt hx2lt
      have hxpos : 0 < x := by linarith
      have hxmem : x ∈ Ici (2 : ℝ) := by simpa using hxge
      have hg2_le_gx : g 2 ≤ g x := hmono (by simp) hxmem hxge
      have hxinv_nonneg : 0 ≤ x⁻¹ := inv_nonneg.mpr hxpos.le
      have hgx_le_fx : g x ≤ f x := by
        dsimp [g]
        nlinarith
      have hfx_lower : g 2 ≤ f x := hg2_le_gx.trans hgx_le_fx
      have hxinvl : x⁻¹ ≤ (1 : ℝ) := by
        have hxone : (1 : ℝ) ≤ x := by linarith
        have h := (inv_le_inv₀ hxpos zero_lt_one).2 hxone
        simpa using h
      have hb_x : g x < b := hb x hxge
      have hfx_upper : f x ≤ b + 1 := by
        calc
          f x = g x + x⁻¹ := by dsimp [g]; ring
          _ ≤ b + 1 := by nlinarith [le_of_lt hb_x, hxinvl]
      have hnegK_le_g2 : -K ≤ g 2 := (abs_le.mp (le_max_left |g 2| |b + 1|)).1
      have hb1_le_K : b + 1 ≤ K := (le_abs_self (b + 1)).trans (le_max_right _ _)
      have h_abs_fx : |f x| ≤ K :=
        abs_le.mpr ⟨hnegK_le_g2.trans hfx_lower, hfx_upper.trans hb1_le_K⟩
      have hfsqK : (f x) ^ 2 ≤ K ^ 2 := by
        rw [sq_le_sq]
        exact h_abs_fx.trans (le_abs_self K)
      rw [hderiv (by linarith)]
      have hdenpos : 0 < x ^ 2 * ((f x) ^ 2 + 1) := by
        have hx2pos : 0 < x ^ 2 := sq_pos_of_ne_zero (by linarith : x ≠ 0)
        have hfdenpos : 0 < (f x) ^ 2 + 1 := by nlinarith [sq_nonneg (f x)]
        exact mul_pos hx2pos hfdenpos
      rw [div_le_div_iff₀ hKpos hdenpos]
      nlinarith [sq_nonneg x, sq_nonneg K, hfsqK]
    let y : ℝ := 2 + (K ^ 2 + 1) * (b - g 2 + 1)
    have hyge : (2 : ℝ) ≤ y := by
      have hdelta : 0 ≤ (K ^ 2 + 1) * (b - g 2 + 1) := by
        exact mul_nonneg hKpos.le (by linarith [hg2lt])
      dsimp [y]
      linarith
    have hgrowth := (convex_Ici (2 : ℝ)).mul_sub_le_image_sub_of_le_deriv
      hcont hdiff hderiv_lower (2 : ℝ) (by simp) y (by simpa using hyge) hyge
    have hleft : (K ^ 2 + 1)⁻¹ * (y - 2) = b - g 2 + 1 := by
      dsimp [y]
      field_simp [hKpos.ne']
      ring
    have hgrowth' : b - g 2 + 1 ≤ g y - g 2 := by
      simpa [hleft] using hgrowth
    have hgylt : g y < b := hb y hyge
    linarith
  have hg_tendsto : Tendsto g atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨x, hxge, hbgx⟩ := hunbounded b
    refine ⟨x, ?_⟩
    intro a hxa
    have hxmem : x ∈ Ici (2 : ℝ) := by simpa using hxge
    have hage : (2 : ℝ) ≤ a := hxge.trans hxa
    have hamem : a ∈ Ici (2 : ℝ) := by simpa using hage
    exact hbgx.trans (hmono hxmem hamem hxa)
  have h_event : g ≤ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    have hxinv_nonneg : 0 ≤ x⁻¹ := inv_nonneg.mpr hxpos.le
    dsimp [g]
    nlinarith
  exact Filter.tendsto_atTop_mono' atTop h_event hg_tendsto
