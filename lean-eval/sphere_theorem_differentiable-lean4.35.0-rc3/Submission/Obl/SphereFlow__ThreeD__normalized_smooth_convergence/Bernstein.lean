import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.Barrier

/-!
# A Bernstein estimate on a compact space

For nonnegative quantities `u` and `v`, inequalities
`u' ≤ Lu - v + C u` and `v' ≤ Lv + C v` control `v` by a bound on `u`
after a positive time. The combination `(t-a) v + (1+C) u` removes the
unknown initial bound on `v`. Only the maximum principle for its diffusion
term is used, so the result is independent of a choice of Laplacian API.
-/

open Set

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]

/-- A uniform derivative bound at spatial maxima bounds a function by an affine
barrier. The initial comparison is allowed to be non-strict. -/
lemma affine_bound_of_spatial_max_derivative
    (F : ℝ → M → ℝ) {a b B C : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn (fun p : ℝ × M => F p.1 p.2) (Icc a b ×ˢ univ))
    (h0 : ∀ x, F a x ≤ B)
    (hmax : ∀ t ∈ Ioc a b, ∀ x, (∀ y, F t y ≤ F t x) →
      ∃ d, HasDerivAt (fun s => F s x) d t ∧ d ≤ C) :
    ∀ t ∈ Icc a b, ∀ x, F t x ≤ B + C * (t - a) := by
  intro t ht x
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (b - a + 1)
  have hden : 0 < b - a + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hden
  let ψ := fun s : ℝ => B + C * (s - a) + δ * (s - a + 1)
  have hψ (s : ℝ) : HasDerivAt ψ (C + δ) s := by
    convert (((hasDerivAt_id s).sub_const a).const_mul C).const_add B |>.add
      ((((hasDerivAt_id s).sub_const a).add_const 1).const_mul δ) using 1
    · rfl
    · simp
  have h0' : ∀ y, F a y < ψ a := by
    intro y
    have := h0 y
    dsimp [ψ]
    linarith
  have hbnd := upper_barrier F ψ (fun _ => C + δ) hab hF (fun s _ => hψ s) h0'
    (by
      intro s hs y hmaxy _
      obtain ⟨d, hd, hdc⟩ := hmax s hs y hmaxy
      exact ⟨d, hd, by linarith⟩) t ht x
  have hsmall : δ * (t - a + 1) ≤ ε := by
    calc
      δ * (t - a + 1) ≤ δ * (b - a + 1) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hδ.le
      _ = ε := by dsimp [δ]; field_simp
  dsimp [ψ] at hbnd
  linarith

/-- The Bernstein derivative estimate with an arbitrary sufficiently large weight.
For a tensor, `u` is its squared norm and `v` the squared norm of its covariant
derivative. The hypothesis `hL` is the diffusion inequality at a spatial maximum
of the Bernstein combination. -/
theorem bernstein_estimate_weight
    (u v u' v' Lu Lv : ℝ → M → ℝ) {a b B C A : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hweight : 1 + C * (b - a) ≤ A)
    (hucont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hvcont : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc a b ×ˢ univ))
    (hu : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x ∧ u t x ≤ B)
    (hv : ∀ t ∈ Icc a b, ∀ x, 0 ≤ v t x)
    (hud : ∀ t ∈ Ioc a b, ∀ x, HasDerivAt (fun s => u s x) (u' t x) t)
    (hvd : ∀ t ∈ Ioc a b, ∀ x, HasDerivAt (fun s => v s x) (v' t x) t)
    (hue : ∀ t ∈ Ioc a b, ∀ x, u' t x ≤ Lu t x - v t x + C * u t x)
    (hve : ∀ t ∈ Ioc a b, ∀ x, v' t x ≤ Lv t x + C * v t x)
    (hL : ∀ t ∈ Ioc a b, ∀ x,
      (∀ y, (t - a) * v t y + A * u t y ≤
        (t - a) * v t x + A * u t x) →
      (t - a) * Lv t x + A * Lu t x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x,
      (t - a) * v t x ≤ A * B * (1 + C * (t - a)) := by
  let F : ℝ → M → ℝ := fun t x => (t - a) * v t x + A * u t x
  have hA : 0 ≤ A := by nlinarith
  have hFc : ContinuousOn (fun p : ℝ × M => F p.1 p.2) (Icc a b ×ˢ univ) :=
    ((continuous_fst.sub continuous_const).continuousOn.mul hvcont).add
      (continuousOn_const.mul hucont)
  have hF0 : ∀ x, F a x ≤ A * B := by
    intro x
    simpa only [F, sub_self, zero_mul, zero_add] using
      mul_le_mul_of_nonneg_left (hu a ⟨le_rfl, hab⟩ x).2 hA
  have hFm : ∀ t ∈ Ioc a b, ∀ x, (∀ y, F t y ≤ F t x) →
      ∃ d, HasDerivAt (fun s => F s x) d t ∧ d ≤ A * C * B := by
    intro t ht x hmax
    have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1.le
    have hta1 : 1 + C * (t - a) ≤ A := by nlinarith [ht.2]
    have htc : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    refine ⟨v t x + (t - a) * v' t x + A * u' t x, ?_, ?_⟩
    · convert (((hasDerivAt_id t).sub_const a).mul (hvd t ht x)).add
        ((hud t ht x).const_mul A) using 1
      · rfl
      · simp
    · have h1 := mul_le_mul_of_nonneg_left (hve t ht x) hta
      have h2 := mul_le_mul_of_nonneg_left (hue t ht x) hA
      have h3 := hL t ht x hmax
      have h4 : (1 + C * (t - a) - A) * v t x ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (hv t htc x)
      have h5 := mul_le_mul_of_nonneg_left (hu t htc x).2 (mul_nonneg hA hC)
      nlinarith
  have hbound := affine_bound_of_spatial_max_derivative F hab hFc hF0 hFm
  intro t ht x
  have h := hbound t ht x
  have hn : 0 ≤ A * u t x := mul_nonneg hA (hu t ht x).1
  dsimp [F] at h
  nlinarith

/-- The fixed-weight Bernstein estimate on an interval of length at most one. -/
theorem bernstein_estimate
    (u v u' v' Lu Lv : ℝ → M → ℝ) {a b B C : ℝ}
    (hab : a ≤ b) (hlen : b - a ≤ 1) (hC : 0 ≤ C)
    (hucont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hvcont : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc a b ×ˢ univ))
    (hu : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x ∧ u t x ≤ B)
    (hv : ∀ t ∈ Icc a b, ∀ x, 0 ≤ v t x)
    (hud : ∀ t ∈ Ioc a b, ∀ x, HasDerivAt (fun s => u s x) (u' t x) t)
    (hvd : ∀ t ∈ Ioc a b, ∀ x, HasDerivAt (fun s => v s x) (v' t x) t)
    (hue : ∀ t ∈ Ioc a b, ∀ x, u' t x ≤ Lu t x - v t x + C * u t x)
    (hve : ∀ t ∈ Ioc a b, ∀ x, v' t x ≤ Lv t x + C * v t x)
    (hL : ∀ t ∈ Ioc a b, ∀ x,
      (∀ y, (t - a) * v t y + (1 + C) * u t y ≤
        (t - a) * v t x + (1 + C) * u t x) →
      (t - a) * Lv t x + (1 + C) * Lu t x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x,
      (t - a) * v t x ≤ (1 + C) * B * (1 + C * (t - a)) :=
  bernstein_estimate_weight u v u' v' Lu Lv hab hC (by nlinarith)
    hucont hvcont hu hv hud hvd hue hve hL

/-- Applying the Bernstein estimate on successive intervals of length one
transfers exponential decay of `u` to exponential decay of `v`, with the same
exponent. No bound on `v` at the beginning of each interval is needed. -/
theorem bernstein_exponential_decay
    (u v u' v' Lu Lv : ℝ → M → ℝ) {a₀ B C δ : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hucont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Ici a₀ ×ˢ univ))
    (hvcont : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Ici a₀ ×ˢ univ))
    (hu : ∀ t ≥ a₀, ∀ x, 0 ≤ u t x ∧ u t x ≤ B * Real.exp (-δ * t))
    (hv : ∀ t ≥ a₀, ∀ x, 0 ≤ v t x)
    (hud : ∀ t > a₀, ∀ x, HasDerivAt (fun s => u s x) (u' t x) t)
    (hvd : ∀ t > a₀, ∀ x, HasDerivAt (fun s => v s x) (v' t x) t)
    (hue : ∀ t > a₀, ∀ x, u' t x ≤ Lu t x - v t x + C * u t x)
    (hve : ∀ t > a₀, ∀ x, v' t x ≤ Lv t x + C * v t x)
    (hL : ∀ a ≥ a₀, ∀ t ∈ Ioc a (a + 1), ∀ x,
      (∀ y, (t - a) * v t y + (1 + C) * u t y ≤
        (t - a) * v t x + (1 + C) * u t x) →
      (t - a) * Lv t x + (1 + C) * Lu t x ≤ 0) :
    ∀ t ≥ a₀ + 1, ∀ x,
      v t x ≤ ((1 + C) ^ 2 * B * Real.exp δ) * Real.exp (-δ * t) := by
  intro t ht x
  have ha : a₀ ≤ t - 1 := by linarith
  have hsub : Icc (t - 1) t ×ˢ (univ : Set M) ⊆ Ici a₀ ×ˢ univ :=
    fun p hp => ⟨ha.trans hp.1.1, mem_univ _⟩
  have hulo : ∀ s ∈ Icc (t - 1) t, ∀ y,
      0 ≤ u s y ∧ u s y ≤ B * Real.exp (-δ * (t - 1)) := by
    intro s hs y
    refine ⟨(hu s (ha.trans hs.1) y).1, (hu s (ha.trans hs.1) y).2.trans ?_⟩
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    exact mul_le_mul_of_nonpos_left hs.1 (neg_nonpos.mpr hδ)
  have h := bernstein_estimate u v u' v' Lu Lv (a := t - 1) (b := t)
    (B := B * Real.exp (-δ * (t - 1))) (C := C) (by linarith) (by linarith) hC
    (hucont.mono hsub) (hvcont.mono hsub) hulo
    (fun s hs y => hv s (ha.trans hs.1) y)
    (fun s hs y => hud s (ha.trans_lt hs.1) y)
    (fun s hs y => hvd s (ha.trans_lt hs.1) y)
    (fun s hs y => hue s (ha.trans_lt hs.1) y)
    (fun s hs y => hve s (ha.trans_lt hs.1) y)
    (fun s hs y hmax => hL (t - 1) ha s (by simpa using hs) y hmax)
    t ⟨by linarith, le_rfl⟩ x
  have he : Real.exp (-δ * (t - 1)) = Real.exp δ * Real.exp (-δ * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [sub_sub_cancel, one_mul, mul_one, he] at h
  convert h using 1
  ring

/-- A shrinking time interval transfers an extinction power bound to a first
derivative bound. The loss of one power is the parabolic spatial derivative scale
for squared tensor norms. This uses original time, without a logarithmic change
of variables. -/
theorem bernstein_extinction_power
    (u v u' v' Lu Lv : ℝ → M → ℝ) {a₀ T B C β : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hβ : β ≤ 2)
    (hucont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Ico a₀ T ×ˢ univ))
    (hvcont : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Ico a₀ T ×ˢ univ))
    (hu : ∀ t ∈ Ico a₀ T, ∀ x, 0 ≤ u t x ∧ u t x ≤ B * (T - t) ^ (β - 2))
    (hv : ∀ t ∈ Ico a₀ T, ∀ x, 0 ≤ v t x)
    (hud : ∀ t ∈ Ioo a₀ T, ∀ x, HasDerivAt (fun s => u s x) (u' t x) t)
    (hvd : ∀ t ∈ Ioo a₀ T, ∀ x, HasDerivAt (fun s => v s x) (v' t x) t)
    (hue : ∀ t ∈ Ioo a₀ T, ∀ x,
      u' t x ≤ Lu t x - v t x + C / (T - t) * u t x)
    (hve : ∀ t ∈ Ioo a₀ T, ∀ x,
      v' t x ≤ Lv t x + C / (T - t) * v t x)
    (hL : ∀ a ≥ a₀, ∀ t ∈ Ioo a T, ∀ A : ℝ, 0 ≤ A → ∀ x,
      (∀ y, (t - a) * v t y + A * u t y ≤ (t - a) * v t x + A * u t x) →
      (t - a) * Lv t x + A * Lu t x ≤ 0) :
    ∀ t ∈ Ico ((a₀ + T) / 2) T, ∀ x,
      v t x ≤ (1 + C) ^ 2 * B * (T - t) ^ (β - 3) := by
  intro t ht x
  let r := T - t
  have hr : 0 < r := sub_pos.mpr ht.2
  have ha : a₀ ≤ t - r := by dsimp [r]; linarith [ht.1]
  have hsub : Icc (t - r) t ×ˢ (univ : Set M) ⊆ Ico a₀ T ×ˢ univ :=
    fun p hp => ⟨⟨ha.trans hp.1.1, hp.1.2.trans_lt ht.2⟩, mem_univ _⟩
  have hsco (s : ℝ) (hs : s ∈ Icc (t - r) t) : s ∈ Ico a₀ T :=
    ⟨ha.trans hs.1, hs.2.trans_lt ht.2⟩
  have hsoo (s : ℝ) (hs : s ∈ Ioc (t - r) t) : s ∈ Ioo a₀ T :=
    ⟨ha.trans_lt hs.1, hs.2.trans_lt ht.2⟩
  have hulo : ∀ s ∈ Icc (t - r) t, ∀ y,
      0 ≤ u s y ∧ u s y ≤ B * r ^ (β - 2) := by
    intro s hs y
    refine ⟨(hu s (hsco s hs) y).1, (hu s (hsco s hs) y).2.trans ?_⟩
    apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr ?_ (by linarith)) hB
    dsimp [r]
    linarith [hs.2]
  have hcoeff (s : ℝ) (hs : s ∈ Icc (t - r) t) : C / (T - s) ≤ C / r :=
    div_le_div_of_nonneg_left hC hr (by dsimp [r]; linarith [hs.2])
  have hweight : 1 + (C / r) * (t - (t - r)) ≤ 1 + C := by
    rw [sub_sub_cancel, div_mul_cancel₀ _ hr.ne']
  have h := bernstein_estimate_weight u v u' v' Lu Lv
    (a := t - r) (b := t) (B := B * r ^ (β - 2)) (C := C / r) (A := 1 + C)
    (by linarith) (div_nonneg hC hr.le) hweight (hucont.mono hsub) (hvcont.mono hsub) hulo
    (fun s hs y => hv s (hsco s hs) y)
    (fun s hs y => hud s (hsoo s hs) y)
    (fun s hs y => hvd s (hsoo s hs) y)
    (by
      intro s hs y
      exact (hue s (hsoo s hs) y).trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (hcoeff s ⟨hs.1.le, hs.2⟩)
          (hu s (hsco s ⟨hs.1.le, hs.2⟩) y).1) _))
    (by
      intro s hs y
      exact (hve s (hsoo s hs) y).trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (hcoeff s ⟨hs.1.le, hs.2⟩)
          (hv s (hsco s ⟨hs.1.le, hs.2⟩) y)) _))
    (fun s hs y hmax => hL (t - r) ha s ⟨hs.1, hs.2.trans_lt ht.2⟩
      (1 + C) (by linarith) y hmax) t ⟨by linarith, le_rfl⟩ x
  simp only [sub_sub_cancel, div_mul_cancel₀ _ hr.ne'] at h
  have hp : r * r ^ (β - 3) = r ^ (β - 2) := by
    rw [show β - 3 = (β - 2) - 1 by ring, Real.rpow_sub_one hr.ne']
    field_simp
  apply (mul_le_mul_iff_right₀ hr).mp
  change r * v t x ≤ r * ((1 + C) ^ 2 * B * r ^ (β - 3))
  calc
    _ ≤ (1 + C) * (B * r ^ (β - 2)) * (1 + C) := h
    _ = r * ((1 + C) ^ 2 * B * r ^ (β - 3)) := by rw [← hp]; ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
