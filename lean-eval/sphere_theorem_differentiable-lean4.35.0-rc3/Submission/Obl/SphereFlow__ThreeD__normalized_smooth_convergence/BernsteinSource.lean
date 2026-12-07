import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.Bernstein

/-! Inhomogeneous Bernstein estimates for the higher tensor derivative hierarchy. -/

open Set

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]

theorem bernstein_estimate_with_source
    (u v u' v' Lu Lv : ℝ → M → ℝ) {a b B C A F G : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hG : 0 ≤ G) (hweight : 1 + C * (b - a) ≤ A)
    (hucont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hvcont : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc a b ×ˢ univ))
    (hu : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x ∧ u t x ≤ B)
    (hv : ∀ t ∈ Icc a b, ∀ x, 0 ≤ v t x)
    (hud : ∀ t ∈ Ioc a b, ∀ x, HasDerivAt (fun s => u s x) (u' t x) t)
    (hvd : ∀ t ∈ Ioc a b, ∀ x, HasDerivAt (fun s => v s x) (v' t x) t)
    (hue : ∀ t ∈ Ioc a b, ∀ x, u' t x ≤ Lu t x - v t x + C * u t x + F)
    (hve : ∀ t ∈ Ioc a b, ∀ x, v' t x ≤ Lv t x + C * v t x + G)
    (hL : ∀ t ∈ Ioc a b, ∀ x,
      (∀ y, (t - a) * v t y + A * u t y ≤
        (t - a) * v t x + A * u t x) →
      (t - a) * Lv t x + A * Lu t x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x,
      (t - a) * v t x ≤ A * B * (1 + C * (t - a)) +
        (t-a) * (A*F + (b-a)*G) := by
  let W : ℝ → M → ℝ := fun t x => (t - a) * v t x + A * u t x
  have hA : 0 ≤ A := by nlinarith
  have hFc : ContinuousOn (fun p : ℝ × M => W p.1 p.2) (Icc a b ×ˢ univ) :=
    ((continuous_fst.sub continuous_const).continuousOn.mul hvcont).add
      (continuousOn_const.mul hucont)
  have hF0 : ∀ x, W a x ≤ A * B := by
    intro x
    simpa only [W, sub_self, zero_mul, zero_add] using
      mul_le_mul_of_nonneg_left (hu a ⟨le_rfl, hab⟩ x).2 hA
  have hFm : ∀ t ∈ Ioc a b, ∀ x, (∀ y, W t y ≤ W t x) →
      ∃ d, HasDerivAt (fun s => W s x) d t ∧ d ≤ A * C * B + A*F + (b-a)*G := by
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
      have h6 := mul_le_mul_of_nonneg_right (show t-a ≤ b-a by linarith [ht.2]) hG
      nlinarith
  have hbound := affine_bound_of_spatial_max_derivative W hab hFc hF0 hFm
  intro t ht x
  have h := hbound t ht x
  have hn : 0 ≤ A * u t x := mul_nonneg hA (hu t ht x).1
  dsimp [W] at h
  nlinarith


/-- A source with the natural parabolic power preserves the decay exponent
when passing to the next squared derivative norm. -/
theorem bernstein_extinction_power_with_source
    (u v u' v' Lu Lv : ℝ → M → ℝ) {a₀ T B C F G e : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hF : 0 ≤ F) (hG : 0 ≤ G) (he : e ≤ 0)
    (hucont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Ico a₀ T ×ˢ univ))
    (hvcont : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Ico a₀ T ×ˢ univ))
    (hu : ∀ t ∈ Ico a₀ T, ∀ x, 0 ≤ u t x ∧ u t x ≤ B * (T - t) ^ e)
    (hv : ∀ t ∈ Ico a₀ T, ∀ x, 0 ≤ v t x)
    (hud : ∀ t ∈ Ioo a₀ T, ∀ x, HasDerivAt (fun s => u s x) (u' t x) t)
    (hvd : ∀ t ∈ Ioo a₀ T, ∀ x, HasDerivAt (fun s => v s x) (v' t x) t)
    (hue : ∀ t ∈ Ioo a₀ T, ∀ x,
      u' t x ≤ Lu t x - v t x + C / (T - t) * u t x + F*(T-t)^(e-1))
    (hve : ∀ t ∈ Ioo a₀ T, ∀ x,
      v' t x ≤ Lv t x + C / (T - t) * v t x + G*(T-t)^(e-2))
    (hL : ∀ a ≥ a₀, ∀ t ∈ Ioo a T, ∀ A : ℝ, 0 ≤ A → ∀ x,
      (∀ y, (t - a) * v t y + A * u t y ≤ (t - a) * v t x + A * u t x) →
      (t - a) * Lv t x + A * Lu t x ≤ 0) :
    ∀ t ∈ Ico ((a₀ + T) / 2) T, ∀ x,
      v t x ≤ ((1 + C)^2 * B + (1+C)*F + G) * (T-t)^(e-1) := by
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
  have hulo : ∀ s ∈ Icc (t - r) t, ∀ y, 0 ≤ u s y ∧ u s y ≤ B * r^e := by
    intro s hs y
    refine ⟨(hu s (hsco s hs) y).1, (hu s (hsco s hs) y).2.trans ?_⟩
    apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr ?_ he) hB
    dsimp [r]
    linarith [hs.2]
  have hcoeff (s : ℝ) (hs : s ∈ Icc (t - r) t) : C / (T - s) ≤ C / r :=
    div_le_div_of_nonneg_left hC hr (by dsimp [r]; linarith [hs.2])
  have hpow (s : ℝ) (hs : s ∈ Icc (t-r) t) (q : ℝ) (hq : q ≤ 0) :
      (T-s)^q ≤ r^q :=
    Real.rpow_le_rpow_of_nonpos hr (by dsimp [r]; linarith [hs.2]) hq
  have hweight : 1 + (C / r) * (t - (t - r)) ≤ 1 + C := by
    rw [sub_sub_cancel, div_mul_cancel₀ _ hr.ne']
  have h := bernstein_estimate_with_source u v u' v' Lu Lv
    (a := t-r) (b := t) (B := B*r^e) (C := C/r) (A := 1+C)
    (F := F*r^(e-1)) (G := G*r^(e-2))
    (by linarith) (div_nonneg hC hr.le) (by positivity) hweight
    (hucont.mono hsub) (hvcont.mono hsub) hulo
    (fun s hs y => hv s (hsco s hs) y)
    (fun s hs y => hud s (hsoo s hs) y)
    (fun s hs y => hvd s (hsoo s hs) y)
    (by
      intro s hs y
      have hc := mul_le_mul_of_nonneg_right (hcoeff s ⟨hs.1.le,hs.2⟩)
        (hu s (hsco s ⟨hs.1.le,hs.2⟩) y).1
      have hf := mul_le_mul_of_nonneg_left (hpow s ⟨hs.1.le,hs.2⟩ (e-1) (by linarith)) hF
      have hh := hue s (hsoo s hs) y
      linarith)
    (by
      intro s hs y
      have hc := mul_le_mul_of_nonneg_right (hcoeff s ⟨hs.1.le,hs.2⟩)
        (hv s (hsco s ⟨hs.1.le,hs.2⟩) y)
      have hg := mul_le_mul_of_nonneg_left (hpow s ⟨hs.1.le,hs.2⟩ (e-2) (by linarith)) hG
      have hh := hve s (hsoo s hs) y
      linarith)
    (fun s hs y hmax => hL (t-r) ha s ⟨hs.1,hs.2.trans_lt ht.2⟩
      (1+C) (by linarith) y hmax) t ⟨by linarith,le_rfl⟩ x
  simp only [sub_sub_cancel, div_mul_cancel₀ _ hr.ne'] at h
  have hp : r * r^(e-1) = r^e := by
    rw [Real.rpow_sub_one hr.ne']
    field_simp
  have hq : r * r^(e-2) = r^(e-1) := by
    rw [show e-2 = (e-1)-1 by ring, Real.rpow_sub_one hr.ne']
    field_simp
  apply (mul_le_mul_iff_right₀ hr).mp
  change r * v t x ≤ r * (((1+C)^2*B+(1+C)*F+G)*r^(e-1))
  calc
    _ ≤ (1+C)*(B*r^e)*(1+C) + r*((1+C)*(F*r^(e-1))+r*(G*r^(e-2))) := h
    _ = r * (((1+C)^2*B+(1+C)*F)*r^(e-1)+G*(r*r^(e-2))) := by rw [← hp]; ring
    _ = _ := by rw [hq]; ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
