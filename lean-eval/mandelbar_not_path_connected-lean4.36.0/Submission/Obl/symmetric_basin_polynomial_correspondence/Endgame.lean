import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.equal_degree_semiconjugacy_rigidity

/-!
# Endgame for `symmetric_basin_polynomial_correspondence`

Write `F = f_c^10` and `G = f_{c̄}^10`. If the basin conjugacy `E` agrees on the basin `U` with an
affine map, the witnesses are `P = F`, `Q₁ = X` and `Q₂ = E`. If `E` merely agrees on `U` with an
entire function `f`, the involution `conj ∘ E ∘ conj ∘ E = id` extends from `U` to the plane by
the identity theorem, so `f` has the entire inverse `conj ∘ f ∘ conj`, and an entire function
with an entire inverse is affine.

* `witnesses_of_affine`: the affine case.
* `affine_of_entire_inverse`: an entire function with an entire two-sided inverse is affine.
* `witnesses_of_entire_extension`: the entire case.
* `witnesses_of_im_cube_eq_zero`: if `c³` is real, `F` and `G` are conjugate by a rotation
  `w ↦ α w` with `α³ = 1` and `c̄ = α c`, which gives the witnesses without using `E`.
-/

open Polynomial Set Filter Topology
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.symmetric_basin_polynomial_correspondence

open Submission.Obl.equal_degree_semiconjugacy_rigidity

/-- Witnesses from a conjugacy that is affine on a nonempty open forward-invariant set. -/
theorem witnesses_of_affine (c : ℂ) (U : Set ℂ) (hUo : IsOpen U) (hUne : U.Nonempty)
    (hmaps : MapsTo ((Tantibar c)^[10]) U U) (E : ℂ → ℂ)
    (hconj : ∀ w ∈ U, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w))
    (α β : ℂ) (hα : α ≠ 0) (hE : ∀ w ∈ U, E w = α * w + β) :
    ∃ P Q₁ Q₂ : ℂ[X], 0 < Q₁.natDegree ∧ Q₁.natDegree = Q₂.natDegree ∧
      (∀ w : ℂ, (Tantibar c)^[10] (Q₁.eval w) = Q₁.eval (P.eval w)) ∧
      (∀ w : ℂ, (Tantibar (conj c))^[10] (Q₂.eval w) = Q₂.eval (P.eval w)) := by
  have hpoly : (returnPoly (conj c)).comp (C α * X + C β) = C α * returnPoly c + C β := by
    apply Polynomial.eq_of_infinite_eval_eq
    obtain ⟨w₀, hw₀⟩ := hUne
    refine Set.Infinite.mono ?_ (infinite_of_mem_nhds w₀ (hUo.mem_nhds hw₀))
    intro w hw
    show eval w ((returnPoly (conj c)).comp (C α * X + C β)) = eval w (C α * returnPoly c + C β)
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_returnPoly]
    rw [← hE w hw, ← hconj w hw, hE _ (hmaps hw)]
  refine ⟨returnPoly c, X, C α * X + C β, by simp, ?_, ?_, ?_⟩
  · rw [natDegree_X, natDegree_linear hα]
  · intro w
    simp [eval_returnPoly]
  · intro w
    have h := congrArg (Polynomial.eval w) hpoly
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_returnPoly] at h
    simpa [eval_returnPoly] using h

/-- A continuous map with a continuous left inverse is proper, in the quantitative form needed
here: it is large outside a large ball. -/
theorem norm_large_of_left_inverse (f g : ℂ → ℂ) (hg : Continuous g) (hgf : ∀ w, g (f w) = w)
    (M : ℝ) : ∃ R : ℝ, ∀ w : ℂ, R ≤ ‖w‖ → M ≤ ‖f w‖ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨B + 1, fun w hw => ?_⟩
  by_contra h
  push Not at h
  have hmem : f w ∈ Metric.closedBall (0 : ℂ) M := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact h.le
  have := hB (f w) hmem
  rw [hgf] at this
  linarith

theorem tendsto_cobounded_of_left_inverse (f g : ℂ → ℂ) (hg : Continuous g)
    (hgf : ∀ w, g (f w) = w) : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  rw [tendsto_atTop]
  intro M
  obtain ⟨R, hR⟩ := norm_large_of_left_inverse f g hg hgf M
  filter_upwards [eventually_cobounded_le_norm R] with w hw
  exact hR w hw

/-- The inversion of `f` at infinity, `w ↦ 1 / f (1 / w)`, with value `0` at `0`. -/
noncomputable def invAtInfty (f : ℂ → ℂ) : ℂ → ℂ := Function.update (fun w => (f w⁻¹)⁻¹) 0 0

theorem invAtInfty_zero (f : ℂ → ℂ) : invAtInfty f 0 = 0 := by
  simp [invAtInfty]

theorem invAtInfty_of_ne (f : ℂ → ℂ) {w : ℂ} (hw : w ≠ 0) : invAtInfty f w = (f w⁻¹)⁻¹ := by
  simp [invAtInfty, hw]

theorem invAtInfty_differentiableOn (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hg : Continuous g)
    (hgf : ∀ w, g (f w) = w) :
    ∃ ρ > 0, DifferentiableOn ℂ (invAtInfty f) (Metric.ball 0 ρ) ∧
      ∀ w : ℂ, w ≠ 0 → ‖w‖ < ρ → f w⁻¹ ≠ 0 := by
  have hne : ∀ w : ℂ, w ≠ 0 → ‖w‖ < (‖g 0‖ + 1)⁻¹ → f w⁻¹ ≠ 0 := by
    intro w hw0 hwr h
    have h1 : g (f w⁻¹) = w⁻¹ := hgf _
    rw [h] at h1
    have h2 : ‖w⁻¹‖ = ‖g 0‖ := by rw [h1]
    rw [norm_inv] at h2
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have : ‖g 0‖ + 1 < ‖w‖⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) hpos]
      exact hwr
    linarith
  refine ⟨(‖g 0‖ + 1)⁻¹, by positivity, ?_, hne⟩
  have hball : Metric.ball (0 : ℂ) (‖g 0‖ + 1)⁻¹ ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds 0 (by positivity)
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball]
  constructor
  · intro w hw
    have hw0 : w ≠ 0 := hw.2
    have hwr : ‖w‖ < (‖g 0‖ + 1)⁻¹ := by simpa using hw.1
    have hfw : f w⁻¹ ≠ 0 := hne w hw0 hwr
    have hd : DifferentiableAt ℂ (fun w => (f w⁻¹)⁻¹) w :=
      ((hf _).comp w (differentiableAt_inv hw0)).inv hfw
    have heq : invAtInfty f =ᶠ[𝓝 w] fun w => (f w⁻¹)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hw0] with v hv
      exact invAtInfty_of_ne f hv
    exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt
  · unfold invAtInfty
    rw [continuousAt_update_same]
    exact tendsto_inv₀_cobounded.comp
      ((tendsto_cobounded_of_left_inverse f g hg hgf).comp tendsto_inv₀_nhdsNE_zero)


/-- An entire function with an entire two-sided inverse is affine. -/
theorem affine_of_entire_inverse (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hgf : ∀ w, g (f w) = w) (hfg : ∀ v, f (g v) = v) :
    ∃ α β : ℂ, α ≠ 0 ∧ ∀ w, f w = α * w + β := by
  obtain ⟨ρ₁, hρ₁, hH, hHne⟩ := invAtInfty_differentiableOn f g hf hg.continuous hgf
  obtain ⟨ρ₂, hρ₂, hK, hKne⟩ := invAtInfty_differentiableOn g f hg hf.continuous hfg
  set H := invAtInfty f with hHdef
  set K := invAtInfty g with hKdef
  have hH0 : H 0 = 0 := invAtInfty_zero f
  have hK0 : K 0 = 0 := invAtInfty_zero g
  have hHd : DifferentiableAt ℂ H 0 :=
    hH.differentiableAt (Metric.ball_mem_nhds 0 hρ₁)
  have hKd : DifferentiableAt ℂ K 0 :=
    hK.differentiableAt (Metric.ball_mem_nhds 0 hρ₂)
  -- `K ∘ H = id` near `0`
  have hKH : (K ∘ H) =ᶠ[𝓝 0] id := by
    have hc : Tendsto H (𝓝 0) (𝓝 0) := by
      have := hHd.continuousAt.tendsto
      rwa [hH0] at this
    filter_upwards [hc (Metric.ball_mem_nhds 0 hρ₂), Metric.ball_mem_nhds (0 : ℂ) hρ₁]
      with w hw hw1
    by_cases hw0 : w = 0
    · subst hw0
      simp [hH0, hK0]
    · have hw1' : ‖w‖ < ρ₁ := by simpa using hw1
      have hfw : f w⁻¹ ≠ 0 := hHne w hw0 hw1'
      have hHw : H w = (f w⁻¹)⁻¹ := invAtInfty_of_ne f hw0
      have hHw0 : H w ≠ 0 := by rw [hHw]; exact inv_ne_zero hfw
      simp only [Function.comp_apply, id]
      rw [hKdef, invAtInfty_of_ne g hHw0, hHw, inv_inv, hgf, inv_inv]
  -- the derivative of `H` at `0` is nonzero
  have hderiv : deriv K 0 * deriv H 0 = 1 := by
    have h1 : HasDerivAt (K ∘ H) (deriv K 0 * deriv H 0) 0 := by
      have hK' : HasDerivAt K (deriv K 0) (H 0) := by rw [hH0]; exact hKd.hasDerivAt
      exact hK'.comp 0 hHd.hasDerivAt
    have h2 : HasDerivAt (K ∘ H) 1 0 := (hasDerivAt_id 0).congr_of_eventuallyEq hKH
    exact h1.unique h2
  set a := deriv H 0 with ha_def
  have ha : a ≠ 0 := by
    intro h
    rw [h, mul_zero] at hderiv
    exact zero_ne_one hderiv
  -- a lower bound `‖H w‖ ≥ ‖a‖ / 2 * ‖w‖` near `0`
  have hlow : ∃ δ > 0, ∀ w : ℂ, ‖w‖ < δ → ‖a‖ / 2 * ‖w‖ ≤ ‖H w‖ := by
    have hlo := hHd.hasDerivAt.isLittleO
    have hε : (0 : ℝ) < ‖a‖ / 2 := by positivity
    have hev := hlo.def hε
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδw⟩ := hev
    refine ⟨δ, hδ, fun w hw => ?_⟩
    have h := hδw (show dist w 0 < δ by simpa using hw)
    simp only [hH0, sub_zero, smul_eq_mul] at h
    have h3 : ‖w * a‖ ≤ ‖H w‖ + ‖H w - w * a‖ := by
      have := norm_sub_le (H w) (H w - w * a)
      simpa using this
    rw [norm_mul] at h3
    nlinarith [norm_nonneg w, norm_nonneg a]
  obtain ⟨δ, hδ, hδlow⟩ := hlow
  -- linear growth of `f`
  have hgrowth : ∀ v : ℂ, δ⁻¹ < ‖v‖ → ‖f v‖ ≤ 2 / ‖a‖ * ‖v‖ := by
    intro v hv
    have hvpos : 0 < ‖v‖ := lt_trans (by positivity) hv
    have hv0 : v ≠ 0 := norm_pos_iff.mp hvpos
    have hw : ‖v⁻¹‖ < δ := by
      rw [norm_inv]
      exact (inv_lt_comm₀ hδ hvpos).mp hv
    have h := hδlow v⁻¹ hw
    rw [show H v⁻¹ = (f v)⁻¹ by rw [hHdef, invAtInfty_of_ne f (inv_ne_zero hv0), inv_inv],
      norm_inv, norm_inv] at h
    have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hfv : 0 < ‖f v‖ := by
      by_contra hcon
      push Not at hcon
      have h0 : ‖f v‖ = 0 := le_antisymm hcon (norm_nonneg _)
      rw [h0, inv_zero] at h
      have : 0 < ‖a‖ / 2 * ‖v‖⁻¹ := by positivity
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hapos]
    have := mul_le_mul_of_nonneg_left h (le_of_lt (mul_pos hfv hvpos))
    field_simp at this
    nlinarith [this]
  -- the difference quotient at `0` is entire and bounded
  have hds : Differentiable ℂ (dslope f 0) := by
    have := (Complex.differentiableOn_dslope (s := univ) (c := (0 : ℂ)) (f := f)
      Filter.univ_mem).mpr hf.differentiableOn
    exact fun w => (this w (mem_univ w)).differentiableAt Filter.univ_mem
  set R : ℝ := δ⁻¹ + 1 with hR
  have hRpos : 0 < R := by positivity
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hds.continuous.continuousOn
  have hbdd : Bornology.IsBounded (range (dslope f 0)) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max B (2 / ‖a‖ + ‖f 0‖ / R), ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hw : ‖w‖ ≤ R
    · exact (hB w (by simpa using hw)).trans (le_max_left _ _)
    · push Not at hw
      refine le_trans ?_ (le_max_right _ _)
      have hwpos : 0 < ‖w‖ := hRpos.trans hw
      have hw0 : w ≠ 0 := norm_pos_iff.mp hwpos
      rw [dslope_of_ne f hw0, slope_def_field, sub_zero, norm_div]
      rw [div_le_iff₀ hwpos]
      have h1 : ‖f w - f 0‖ ≤ ‖f w‖ + ‖f 0‖ := norm_sub_le _ _
      have h2 : ‖f w‖ ≤ 2 / ‖a‖ * ‖w‖ := hgrowth w (by linarith)
      have h3 : ‖f 0‖ ≤ ‖f 0‖ / R * ‖w‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hRpos]
        exact mul_le_mul_of_nonneg_left hw.le (norm_nonneg _)
      nlinarith
  refine ⟨dslope f 0 0, f 0, ?_, fun w => ?_⟩
  · intro h0
    have hconst : ∀ w, f w = f 0 := by
      intro w
      by_cases hw0 : w = 0
      · rw [hw0]
      · have := hds.apply_eq_apply_of_bounded hbdd w 0
        rw [h0, dslope_of_ne f hw0, slope_def_field, sub_zero, div_eq_zero_iff] at this
        rcases this with h | h
        · exact sub_eq_zero.mp h
        · exact absurd h hw0
    have h1 := hconst (g 1)
    have h0' := hconst (g 0)
    rw [hfg] at h1 h0'
    rw [← h0'] at h1
    exact one_ne_zero h1
  · by_cases hw0 : w = 0
    · simp [hw0]
    · have := hds.apply_eq_apply_of_bounded hbdd w 0
      rw [dslope_of_ne f hw0, slope_def_field, sub_zero] at this
      rw [← this]
      field_simp
      ring

/-- If the basin conjugacy agrees on the basin with an entire function, the witnesses exist. -/
theorem witnesses_of_entire_extension (c : ℂ) (U : Set ℂ) (hUo : IsOpen U) (hUne : U.Nonempty)
    (hmaps : MapsTo ((Tantibar c)^[10]) U U) (E : ℂ → ℂ)
    (hconj : ∀ w ∈ U, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w))
    (hEU : E '' U = conj '' U) (hinv : ∀ w ∈ U, conj (E (conj (E w))) = w)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hfE : EqOn f E U) :
    ∃ P Q₁ Q₂ : ℂ[X], 0 < Q₁.natDegree ∧ Q₁.natDegree = Q₂.natDegree ∧
      (∀ w : ℂ, (Tantibar c)^[10] (Q₁.eval w) = Q₁.eval (P.eval w)) ∧
      (∀ w : ℂ, (Tantibar (conj c))^[10] (Q₂.eval w) = Q₂.eval (P.eval w)) := by
  set g : ℂ → ℂ := fun v => conj (f (conj v)) with hgdef
  have hg : Differentiable ℂ g := by
    intro v
    have h := (hf (conj v)).conj_conj
    rw [Complex.conj_conj] at h
    exact h
  -- `g ∘ f = id` on `U`
  have hgfU : ∀ w ∈ U, g (f w) = w := by
    intro w hw
    have hEw : E w ∈ conj '' U := hEU ▸ mem_image_of_mem E hw
    obtain ⟨u, hu, hEu⟩ := hEw
    have hcu : conj (E w) ∈ U := by rw [← hEu, Complex.conj_conj]; exact hu
    simp only [hgdef]
    rw [hfE hw, hfE hcu]
    exact hinv w hw
  -- hence everywhere, by the identity theorem
  have hgf : ∀ w, g (f w) = w := by
    obtain ⟨w₀, hw₀⟩ := hUne
    have han1 : AnalyticOnNhd ℂ (g ∘ f) univ := fun w _ => (hg.comp hf).analyticAt w
    have han2 : AnalyticOnNhd ℂ (id : ℂ → ℂ) univ := fun w _ => analyticAt_id
    have hev : (g ∘ f) =ᶠ[𝓝 w₀] id := by
      filter_upwards [hUo.mem_nhds hw₀] with w hw
      exact hgfU w hw
    intro w
    exact han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_univ (mem_univ w₀) hev
      (mem_univ w)
  have hfg : ∀ v, f (g v) = v := by
    intro v
    have h := hgf (conj v)
    simp only [hgdef] at h
    have h' := congrArg conj h
    simpa only [hgdef, Complex.conj_conj] using h'
  obtain ⟨α, β, hα, hαβ⟩ := affine_of_entire_inverse f g hf hg hgf hfg
  exact witnesses_of_affine c U hUo ⟨_, hUne.some_mem⟩ hmaps E hconj α β hα
    (fun w hw => by rw [← hfE hw, hαβ])

/-! ### The symmetric case: no use of `E` -/
/-- For `c³` real there is a cube root of unity `α` with `c̄ = α c`. -/
theorem exists_cube_root_of_im_cube (c : ℂ) (h : (c ^ 3).im = 0) :
    ∃ α : ℂ, α ^ 3 = 1 ∧ conj c = α * c ∧ conj α ^ 2 = α := by
  by_cases hc : c = 0
  · exact ⟨1, by norm_num, by simp [hc], by simp⟩
  · have hreal : conj (c ^ 3) = c ^ 3 := Complex.conj_eq_iff_im.mpr h
    have hcc : conj c ≠ 0 := by simpa using hc
    refine ⟨conj c / c, ?_, ?_, ?_⟩
    · rw [div_pow, ← map_pow, hreal, div_self (pow_ne_zero 3 hc)]
    · field_simp
    · have hcube : (conj c / c) ^ 3 = 1 := by
        rw [div_pow, ← map_pow, hreal, div_self (pow_ne_zero 3 hc)]
      rw [map_div₀, Complex.conj_conj]
      have : (c / conj c) * (conj c / c) = 1 := by field_simp
      calc (c / conj c) ^ 2 = (c / conj c) ^ 2 * (conj c / c) ^ 3 := by rw [hcube, mul_one]
        _ = ((c / conj c) * (conj c / c)) ^ 2 * (conj c / c) := by ring
        _ = conj c / c := by rw [this]; ring

theorem tantibar_conj_mul (c α w : ℂ) (hα : conj c = α * c) (hα2 : conj α ^ 2 = α) :
    Tantibar (conj c) (α * w) = α * Tantibar c w := by
  simp only [Tantibar, map_mul, mul_pow, hα2, hα]
  ring

theorem iterate_tantibar_conj_mul (c α : ℂ) (hα : conj c = α * c) (hα2 : conj α ^ 2 = α)
    (n : ℕ) (w : ℂ) : (Tantibar (conj c))^[n] (α * w) = α * (Tantibar c)^[n] w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, tantibar_conj_mul c α w hα hα2,
      ih]

/-- If `c³` is real, the witnesses exist: `F` and `G` are conjugate by a rotation. -/
theorem witnesses_of_im_cube_eq_zero (c : ℂ) (h : (c ^ 3).im = 0) :
    ∃ P Q₁ Q₂ : ℂ[X], 0 < Q₁.natDegree ∧ Q₁.natDegree = Q₂.natDegree ∧
      (∀ w : ℂ, (Tantibar c)^[10] (Q₁.eval w) = Q₁.eval (P.eval w)) ∧
      (∀ w : ℂ, (Tantibar (conj c))^[10] (Q₂.eval w) = Q₂.eval (P.eval w)) := by
  obtain ⟨α, hα3, hα, hα2⟩ := exists_cube_root_of_im_cube c h
  have hα0 : α ≠ 0 := by
    rintro rfl
    norm_num at hα3
  refine ⟨returnPoly c, X, C α * X, by simp, ?_, ?_, ?_⟩
  · rw [natDegree_X, natDegree_C_mul_X α hα0]
  · intro w
    simp [eval_returnPoly]
  · intro w
    simp only [eval_mul, eval_C, eval_X, eval_returnPoly]
    exact iterate_tantibar_conj_mul c α hα hα2 10 w

end Submission.Obl.symmetric_basin_polynomial_correspondence
