import Mathlib

noncomputable section

namespace Submission.Lib.TorusMotion

open Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A homogeneous radial coordinate for the ball of radius `r + 1`.
It equals one on the ball of radius `r` and vanishes on the exterior. -/
private def height (r : ℝ) (y : E) : ℝ := min 1 (max 0 (r + 1 - ‖y‖))

private def gauge (r s : ℝ) (y : E) : ℝ := max ((r + 1) * s) (s + ‖y‖)

private def pack (r : ℝ) (x : E) : E := ((r + 1) / gauge r 1 x) • x

omit [NormedSpace ℝ E] in
private theorem height_nonneg (r : ℝ) (y : E) : 0 ≤ height r y :=
  le_min zero_le_one (le_max_left _ _)

omit [NormedSpace ℝ E] in
private theorem gauge_pos {r : ℝ} (hr : 0 ≤ r) (s : ℝ) (hs : 0 < s) (y : E) :
    0 < gauge r s y := lt_of_lt_of_le (by positivity) (le_max_left _ _)

private theorem height_pack {r : ℝ} (hr : 0 ≤ r) (x : E) :
    height r (pack r x) = (r + 1) / gauge r 1 x := by
  have ha : 0 < r + 1 := by linarith
  have hb : 0 < 1 + ‖x‖ := by positivity
  by_cases h : ‖x‖ ≤ r
  · simp only [height, pack, gauge, mul_one, max_eq_left (show 1 + ‖x‖ ≤ r + 1 by linarith),
      div_self ha.ne', one_smul]
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  · have h' : r < ‖x‖ := lt_of_not_ge h
    simp only [height, pack, gauge, mul_one, max_eq_right (show r + 1 ≤ 1 + ‖x‖ by linarith),
      norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ha hb)]
    have heq : r + 1 - (r + 1) / (1 + ‖x‖) * ‖x‖ = (r + 1) / (1 + ‖x‖) := by
      field_simp
      ring
    rw [heq, max_eq_right (div_pos ha hb).le, min_eq_right ((div_le_one hb).mpr (by linarith))]

private theorem pack_core {r : ℝ} (hr : 0 ≤ r) {x : E} (hx : ‖x‖ ≤ r) :
    pack r x = x := by
  have ha : 0 < r + 1 := by linarith
  simp [pack, gauge, max_eq_left (show 1 + ‖x‖ ≤ r + 1 by linarith), ha.ne']

omit [NormedSpace ℝ E] in
private theorem gauge_height {r : ℝ} (hr : 0 ≤ r) {y : E} (hy : 0 < height r y) :
    gauge r (height r y) y = r + 1 := by
  unfold height at *
  unfold gauge
  by_cases h : ‖y‖ ≤ r
  · rw [max_eq_right (by linarith : 0 ≤ r + 1 - ‖y‖), min_eq_left (by linarith), mul_one,
      max_eq_left (by linarith)]
  · have hpos : 0 < r + 1 - ‖y‖ := by
      by_contra! h'
      simp [max_eq_left h'] at hy
    rw [max_eq_right hpos.le, min_eq_right (by linarith)]
    have hsum : r + 1 - ‖y‖ + ‖y‖ = r + 1 := by ring
    rw [hsum, max_eq_right]
    nlinarith [mul_nonneg (show 0 ≤ r + 1 by linarith) (show 0 ≤ ‖y‖ - r by linarith)]

private theorem gauge_smul (r : ℝ) {s : ℝ} (hs : 0 ≤ s) (x : E) :
    gauge r s (s • x) = s * gauge r 1 x := by
  simp only [gauge, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, mul_one,
    mul_max_of_nonneg _ _ hs, mul_add]
  ring_nf

/-- The homogeneous action of `f` on a ray of height `s`. Expressing it by the
displacement makes its value and continuity at height zero explicit. -/
private def scaled (f : E → E) (s : ℝ) (y : E) : E :=
  y + s • (f (s⁻¹ • y) - s⁻¹ • y)

private theorem scaled_at {f : E → E} {s : ℝ} (hs : s ≠ 0) (y : E) :
    scaled f s y = s • f (s⁻¹ • y) := by simp [scaled, smul_sub, smul_smul, hs]

private theorem continuous_scaled (f : E ≃ₜ E) {C r : ℝ} (hC : ∀ x, ‖f x - x‖ ≤ C) :
    Continuous (fun y => scaled f (height r y) y) := by
  have ht : Continuous (height (E := E) r) := by unfold height; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : height r y = 0
  · have h0 : Tendsto (height (E := E) r) (𝓝 y) (𝓝 0) := hy ▸ ht.continuousAt
    have hb : IsBoundedUnder (· ≤ ·) (𝓝 y)
        (fun z => ‖f ((height r z)⁻¹ • z) - (height r z)⁻¹ • z‖) :=
      ⟨C, eventually_map.mpr (Eventually.of_forall fun z => hC _)⟩
    simpa [ContinuousAt, scaled, hy] using tendsto_id.add (h0.zero_smul_isBoundedUnder_le hb)
  · have hinv := ht.continuousAt.inv₀ hy
    have hx := hinv.smul (continuousAt_id (x := y))
    exact continuousAt_id.add (ht.continuousAt.smul ((f.continuous.continuousAt.comp hx).sub hx))

private def localized (f : E → E) (r : ℝ) (y : E) : E :=
  let s := height r y
  let z := scaled f s y
  (gauge r s y / gauge r s z) • z

private theorem localized_outside (f : E → E) {r : ℝ} (hr : 0 ≤ r) {y : E}
    (hy : height r y = 0) : localized f r y = y := by
  have hnorm : 0 < ‖y‖ := by
    by_contra! h'
    have : 1 ≤ r + 1 - ‖y‖ := by linarith
    simp [height, max_eq_right (le_trans zero_le_one this), min_eq_left this] at hy
  simp [localized, hy, scaled, gauge, hnorm.ne']

private theorem localized_inside (f : E → E) {r : ℝ} (hr : 0 ≤ r) {y : E}
    (hy : 0 < height r y) : localized f r y = pack r (f ((height r y)⁻¹ • y)) := by
  rw [localized, scaled_at hy.ne', gauge_smul r hy.le, gauge_height hr hy, smul_smul, pack]
  congr 1
  field_simp [hy.ne', (gauge_pos hr 1 one_pos _).ne']

private theorem localized_pack (f : E → E) {r : ℝ} (hr : 0 ≤ r) (x : E) :
    localized f r (pack r x) = pack r (f x) := by
  have hp : 0 < (r + 1) / gauge r 1 x := div_pos (by linarith) (gauge_pos hr 1 one_pos x)
  rw [localized_inside f hr (by rwa [height_pack hr]), height_pack hr]
  congr 2
  rw [pack, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

private theorem localized_leftInverse (f : E ≃ₜ E) {r : ℝ} (hr : 0 ≤ r) :
    Function.LeftInverse (localized f.symm r) (localized f r) := by
  intro y
  by_cases h : height r y = 0
  · rw [localized_outside f hr h, localized_outside f.symm hr h]
  · have hs := lt_of_le_of_ne (height_nonneg r y) (Ne.symm h)
    rw [localized_inside f hr hs, localized_pack f.symm hr, f.symm_apply_apply]
    let s := height r y
    have he : s • (s⁻¹ • y) = y := by simp [s, smul_smul, h]
    have hnorm := gauge_smul r hs.le (s⁻¹ • y)
    rw [he, gauge_height hr hs] at hnorm
    change ((r + 1) / gauge r 1 (s⁻¹ • y)) • (s⁻¹ • y) = y
    have hg := (gauge_pos hr 1 one_pos (s⁻¹ • y)).ne'
    rw [hnorm, mul_div_cancel_right₀ _ hg, he]

private theorem continuous_localized (f : E ≃ₜ E) {C r : ℝ} (hr : 0 ≤ r)
    (hC : ∀ x, ‖f x - x‖ ≤ C) : Continuous (localized f r) := by
  have ht : Continuous (height (E := E) r) := by unfold height; fun_prop
  have hz := continuous_scaled (r := r) f hC
  have hg {g : E → E} (hg : Continuous g) :
      Continuous (fun y => gauge r (height r y) (g y)) := by unfold gauge; fun_prop
  apply ((hg continuous_id).div (hg hz) ?_).smul hz
  intro y
  by_cases hy : height r y = 0
  · have hnorm : 0 < ‖y‖ := by
      by_contra! h'
      have : 1 ≤ r + 1 - ‖y‖ := by linarith
      simp [height, max_eq_right (le_trans zero_le_one this), min_eq_left this] at hy
    simp [hy, scaled, gauge, hnorm.ne']
  · exact (gauge_pos hr _ (lt_of_le_of_ne (height_nonneg r y) (Ne.symm hy)) _).ne'

/-- Any Euclidean homeomorphism with bounded displacement can be realized on a compact
set by a homeomorphism supported in a closed ball. The inverse has the same bound. -/
theorem localize_bounded_displacement [ProperSpace E] (f : E ≃ₜ E) (K : Set E)
    (hK : IsCompact K) {C : ℝ} (hC : ∀ x, ‖f x - x‖ ≤ C) :
    ∃ (g : E ≃ₜ E) (L : Set E), IsCompact L ∧ EqOn g id Lᶜ ∧ EqOn g f K := by
  obtain ⟨r, hr, hKr⟩ := (hK.union (hK.image f.continuous)).isBounded.subset_closedBall_lt 0 (0 : E)
  let g : E ≃ₜ E := {
    toFun := localized f r
    invFun := localized f.symm r
    left_inv := localized_leftInverse f hr.le
    right_inv := localized_leftInverse f.symm hr.le
    continuous_toFun := continuous_localized f hr.le hC
    continuous_invFun := continuous_localized f.symm hr.le (fun x => by
      simpa [norm_sub_rev] using hC (f.symm x)) }
  refine ⟨g, closedBall 0 (r+1), isCompact_closedBall _ _, ?_, ?_⟩
  · intro y hy
    have h := lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h))
    exact localized_outside f hr.le (by simp [height, max_eq_left (by linarith : r + 1 - ‖y‖ ≤ 0)])
  · intro x hx
    have h1 := pack_core hr.le (mem_closedBall_zero_iff.mp (hKr (Or.inl hx)))
    have h2 := pack_core hr.le (mem_closedBall_zero_iff.mp (hKr (Or.inr (mem_image_of_mem f hx))))
    change localized f r x = f x
    simpa only [h1, h2] using localized_pack f hr.le x

/-- Bounded-displacement realizations of small increments suffice throughout a connected
parameter space. Only the initial image needs to be compact. -/
theorem localize_of_bounded_increments [ProperSpace E] {T A : Type*}
    [TopologicalSpace T] [PreconnectedSpace T] (F : T → A → E) (K : Set A)
    (hlocal : ∀ t, ∀ᶠ s in 𝓝 t, ∃ (f : E ≃ₜ E) (C : ℝ),
      (∀ y, ‖f y - y‖ ≤ C) ∧ EqOn (f ∘ F t) (F s) K)
    (t s : T) (hK : IsCompact (F t '' K)) :
    ∃ (g : E ≃ₜ E) (L : Set E), IsCompact L ∧ EqOn g id Lᶜ ∧ EqOn (g ∘ F t) (F s) K := by
  let P (a b : T) := ∃ (f : E ≃ₜ E) (C : ℝ),
    (∀ y, ‖f y - y‖ ≤ C) ∧ EqOn (f ∘ F a) (F b) K
  have hnear (a : T) : ∀ᶠ b in 𝓝 a, P a b ∧ P b a := by
    filter_upwards [hlocal a] with b hb
    obtain ⟨f, C, hC, hf⟩ := hb
    refine ⟨⟨f, C, hC, hf⟩, f.symm, C, fun y => ?_, fun x hx => ?_⟩
    · simpa [norm_sub_rev] using hC (f.symm y)
    · change f.symm (F b x) = F a x
      rw [← hf hx]
      exact f.symm_apply_apply _
  have htrans : IsTrans T P := by
    refine ⟨?_⟩
    rintro a b c ⟨f, C, hC, hf⟩ ⟨g, D, hD, hg⟩
    refine ⟨f.trans g, D+C, fun y => ?_, fun x hx => ?_⟩
    · exact (norm_sub_le_norm_sub_add_norm_sub (g (f y)) (f y) y).trans
        (add_le_add (hD (f y)) (hC y))
    · change g ((f ∘ F a) x) = F c x
      rw [hf hx]
      exact hg hx
  obtain ⟨f, C, hC, hf⟩ := PreconnectedSpace.induction₂' P hnear htrans t s
  obtain ⟨g, L, hL, hg, hgf⟩ := localize_bounded_displacement f (F t '' K) hK hC
  exact ⟨g, L, hL, hg, fun x hx => (hgf (mem_image_of_mem _ hx)).trans (hf hx)⟩

end Submission.Lib.TorusMotion
