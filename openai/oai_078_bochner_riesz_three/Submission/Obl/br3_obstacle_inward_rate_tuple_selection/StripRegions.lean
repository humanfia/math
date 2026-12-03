import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Strips

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open Filter MeasureTheory Set
open scoped Topology

theorem eventually_lt_of_pos {c : ℝ} (hc : 0 < c) : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ < c :=
  nhdsWithin_le_nhds (eventually_lt_nhds hc)

theorem eventually_pos_nhdsGT : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin

/-- Differentiability of the contact curve: its tangent error on `|t-u| < ρ` is `o(ρ)`. -/
theorem eventually_tangent_error {b : ℝ → ℝ} {u p ε : ℝ} (hdu : HasDerivAt b (-p) u)
    (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ t ∈ Ioo (u - ρ) (u + ρ), |b t - tangentLine (b u) u p t| ≤ ε * ρ := by
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp (hdu.isLittleO.bound hε)
  filter_upwards [eventually_lt_of_pos hδ, eventually_pos_nhdsGT] with ρ hρδ hρ t ht
  have hd : dist t u < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [ht.1, ht.2]
  have hb := hbound hd
  simp only [Real.norm_eq_abs, smul_eq_mul] at hb
  have heq : b t - tangentLine (b u) u p t = b t - b u - (t - u) * -p := by
    unfold tangentLine; ring
  rw [heq]
  have htu : |t - u| ≤ ρ := (abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩).le
  exact hb.trans (mul_le_mul_of_nonneg_left htu hε.le)

theorem eventually_Ioo_subset {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Ioo (u - ρ) (u + ρ) ⊆ Ioo 0 1 := by
  filter_upwards [eventually_lt_of_pos hu.1, eventually_lt_of_pos (sub_pos.mpr hu.2)]
    with ρ h1 h2 t ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The upper aperture slack is eventually larger than a multiple of the radius, unless the
speed is extreme. -/
theorem eventually_upper_slack {b : ℝ → ℝ} {u L p C : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hdu : HasDerivAt b (-p) u) (hbL : ∀ t ∈ Ioo (0:ℝ) 1, b t + L * t ≤ L) (hpL : p < L)
    (hC : 0 ≤ C) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), C * ρ < L - (b u + L * u) := by
  have hslack : 0 < L - (b u + L * u) := by
    rcases (sub_nonneg.mpr (hbL u hu)).lt_or_eq with h | h
    · exact h
    · exfalso
      have := deriv_eq_of_upper_contact hu hdu.differentiableAt hbL (by linarith)
      rw [hdu.deriv] at this
      linarith
  filter_upwards [eventually_lt_of_pos (div_pos hslack (by linarith : (0:ℝ) < C + 1)),
    eventually_pos_nhdsGT] with ρ hρ hρ0
  have := (lt_div_iff₀ (by linarith : (0:ℝ) < C + 1)).mp hρ
  nlinarith

/-- Minus strips: almost nonpositive mean surplus and vanishing trace error. -/
theorem minus_regions
    {Φ : ℝ × ℝ → ℝ} {K : NNReal} (hΦ : LipschitzWith K Φ)
    {a : Fin 4 → (ℝ × ℝ) → ℝ} (ha : ∀ j, Measurable (a j))
    (hcap : ∀ q j, 0 ≤ a j q ∧ a j q ≤ 1)
    {S : ℝ → ℝ} (hS : LipschitzWith K S) (c : Fin 4 → ℝ)
    {L : ℝ} {b H : ℝ → ℝ}
    (hslices : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ),
      (x, t) ∈ {q : ℝ × ℝ | q.2 ∈ Ioo (0:ℝ) 1} →
        deriv (fun s => Φ (s, t)) x = ∑ j, a j (x, t))
    (hb0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ b t) (hbL : ∀ t ∈ Ioo (0:ℝ) 1, b t + L * t ≤ L)
    (hobst : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y, 0 ≤ y → y + L * t ≤ L → 2 * y + H t ≤ Φ (y, t))
    (hcontact : ∀ t ∈ Ioo (0:ℝ) 1, Φ (b t, t) = 2 * b t + H t)
    {u p : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hdu : HasDerivAt b (-p) u) (hp : 0 < p) (hpL : p ≤ L)
    (htime : HasTimeMeanTrace (deriv S) u) (A : Fin 4 → ℝ)
    (htr : ∀ j, c j ≠ p → HalfTrace (a j) (b u) u p (A j) 0) :
    ApproxRegions (lawDomain L) (fun q => (∑ j, a j q) - 2) (traceError c p a A S u) := by
  set g : ℝ × ℝ → ℝ := fun q => ∑ j, a j q with hgdef
  have hg : Measurable g := Finset.measurable_sum _ (fun j _ => ha j)
  have hg0 : ∀ q, 0 ≤ g q := fun q => Finset.sum_nonneg (fun j _ => (hcap q j).1)
  have hg4 : ∀ q, g q ≤ 4 := fun q => by
    calc g q ≤ ∑ _j : Fin 4, (1:ℝ) := Finset.sum_le_sum (fun j _ => (hcap q j).2)
      _ = 4 := by norm_num
  have hab : ∀ j q, |a j q| ≤ 1 := fun j q =>
    abs_le.mpr ⟨by linarith [(hcap q j).1], (hcap q j).2⟩
  -- the contact point is strictly inside
  have hbpos : 0 < b u := by
    rcases (hb0 u hu).lt_or_eq with h | h
    · exact h
    · exfalso
      have := deriv_eq_zero_of_lower_contact hu hb0 h.symm
      rw [hdu.deriv] at this
      linarith
  -- the upper slack, unless p = L
  have hupper : ∀ᶠ ρ in 𝓝[>] (0:ℝ), (L - p) * ρ ≤ L - (b u + L * u) := by
    rcases hpL.lt_or_eq with h | h
    · filter_upwards [eventually_upper_slack hu hdu hbL h (sub_nonneg.mpr hpL)] with ρ hρ
      exact hρ.le
    · filter_upwards with ρ
      rw [h, sub_self, zero_mul]
      linarith [hbL u hu]
  have hlower : ∀ᶠ ρ in 𝓝[>] (0:ℝ), (p + 2) * ρ < b u := by
    filter_upwards [eventually_lt_of_pos (div_pos hbpos (by linarith : (0:ℝ) < p + 2))]
      with ρ hρ
    exact (lt_div_iff₀' (by linarith : (0:ℝ) < p + 2)).mp hρ
  apply ApproxRegions.of_normalized_limits (minusStrip (b u) u p) (κ := 2) (by norm_num)
  · filter_upwards [eventually_pos_nhdsGT, eventually_Ioo_subset hu, hupper, hlower] with
      ρ hρ hsub hup hlow
    refine ⟨measurableSet_minusStrip _ _ _ _, volume_minusStrip_lt_top _ _ _ _ hp.le, ?_, ?_,
      integrableOn_traceError c p ha hab A hS u (volume_minusStrip_lt_top _ _ _ _ hp.le)⟩
    · rintro x ⟨ht, h1, h2⟩
      have htI := hsub ht
      refine ⟨htI, ?_, ?_⟩
      · have : tangentLine (b u) u p x.2 - ρ ≥ b u - p * ρ - ρ := by
          unfold tangentLine
          nlinarith [ht.1, ht.2]
        nlinarith
      · have : tangentLine (b u) u p x.2 + L * x.2 ≤ b u + L * u + (L - p) * ρ := by
          unfold tangentLine
          nlinarith [ht.1, ht.2]
        linarith
    · exact integrableOn_of_bounded (f := fun q => (∑ j, a j q) - 2) (C := 2)
        (hg.sub measurable_const)
        (fun q => abs_le.mpr ⟨by linarith [hg0 q], by linarith [hg4 q]⟩)
        (volume_minusStrip_lt_top _ _ _ _ hp.le)
  · filter_upwards [eventually_pos_nhdsGT] with ρ hρ
    rw [volume_real_minusStrip _ _ _ hp.le hρ]
  · intro ε hε
    filter_upwards [eventually_pos_nhdsGT, eventually_Ioo_subset hu, hlower,
      eventually_tangent_error hdu (by positivity : 0 < ε / 8),
      eventually_tangent_error hdu one_pos] with ρ hρ hsub hlow herr herr1
    have hbρ : ∀ t ∈ Ioo (u - ρ) (u + ρ), ρ ≤ b t := by
      intro t ht
      have h1 := (abs_le.mp (herr1 t ht)).1
      have : tangentLine (b u) u p t ≥ b u - p * ρ := by
        unfold tangentLine; nlinarith [ht.1, ht.2]
      nlinarith
    have hm := minusStrip_surplus_le hΦ hg hg0 hg4 hslices hbL hobst hcontact hp.le hρ hsub hbρ
      herr
    apply (div_le_iff₀ (sq_pos_of_pos hρ)).mpr
    have : 8 * (ε / 8) * ρ ^ 2 = ε * ρ ^ 2 := by ring
    linarith
  · exact traceError_normalized_tendsto c p ha hab A hS htr htime (R := p + 2) (by linarith)
      (Eventually.of_forall fun ρ => volume_minusStrip_lt_top _ _ _ _ hp.le)
      (Eventually.of_forall fun ρ => minusStrip_halfBall hp.le)

/-- Plus strips: almost nonnegative mean surplus and vanishing trace error. -/
theorem plus_regions
    {Φ : ℝ × ℝ → ℝ} {K : NNReal} (hΦ : LipschitzWith K Φ)
    {a : Fin 4 → (ℝ × ℝ) → ℝ} (ha : ∀ j, Measurable (a j))
    (hcap : ∀ q j, 0 ≤ a j q ∧ a j q ≤ 1)
    {S : ℝ → ℝ} (hS : LipschitzWith K S) (c : Fin 4 → ℝ)
    {L : ℝ} {b H : ℝ → ℝ}
    (hslices : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ),
      (x, t) ∈ {q : ℝ × ℝ | q.2 ∈ Ioo (0:ℝ) 1} →
        deriv (fun s => Φ (s, t)) x = ∑ j, a j (x, t))
    (hb0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ b t) (hbL : ∀ t ∈ Ioo (0:ℝ) 1, b t + L * t ≤ L)
    (hobst : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y, 0 ≤ y → y + L * t ≤ L → 2 * y + H t ≤ Φ (y, t))
    (hcontact : ∀ t ∈ Ioo (0:ℝ) 1, Φ (b t, t) = 2 * b t + H t)
    {u p : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hdu : HasDerivAt b (-p) u) (hp : 0 ≤ p) (hpL : p < L)
    (htime : HasTimeMeanTrace (deriv S) u) (A : Fin 4 → ℝ)
    (htr : ∀ j, c j ≠ p → HalfTrace (a j) (b u) u p (A j) 1) :
    ApproxRegions (lawDomain L) (fun q => 2 - ∑ j, a j q) (traceError c p a A S u) := by
  set g : ℝ × ℝ → ℝ := fun q => ∑ j, a j q with hgdef
  have hg : Measurable g := Finset.measurable_sum _ (fun j _ => ha j)
  have hg0 : ∀ q, 0 ≤ g q := fun q => Finset.sum_nonneg (fun j _ => (hcap q j).1)
  have hg4 : ∀ q, g q ≤ 4 := fun q => by
    calc g q ≤ ∑ _j : Fin 4, (1:ℝ) := Finset.sum_le_sum (fun j _ => (hcap q j).2)
      _ = 4 := by norm_num
  have hab : ∀ j q, |a j q| ≤ 1 := fun j q =>
    abs_le.mpr ⟨by linarith [(hcap q j).1], (hcap q j).2⟩
  -- the lower slack, unless p = 0
  have hlower : ∀ᶠ ρ in 𝓝[>] (0:ℝ), p * ρ ≤ b u := by
    rcases (hb0 u hu).lt_or_eq with h | h
    · filter_upwards [eventually_lt_of_pos (div_pos h (by linarith : (0:ℝ) < p + 1)),
        eventually_pos_nhdsGT] with ρ hρ hρ0
      have := (lt_div_iff₀' (by linarith : (0:ℝ) < p + 1)).mp hρ
      nlinarith
    · have hd := deriv_eq_zero_of_lower_contact hu hb0 h.symm
      rw [hdu.deriv] at hd
      have hp0 : p = 0 := by linarith
      filter_upwards with ρ
      rw [hp0, zero_mul]
      exact hb0 u hu
  apply ApproxRegions.of_normalized_limits (plusStrip (b u) u p) (κ := 2) (by norm_num)
  · filter_upwards [eventually_pos_nhdsGT, eventually_Ioo_subset hu, hlower,
      eventually_upper_slack hu hdu hbL hpL (by linarith : (0:ℝ) ≤ L - p + 1)] with
      ρ hρ hsub hlow hup
    refine ⟨measurableSet_plusStrip _ _ _ _, volume_plusStrip_lt_top _ _ _ _ hp, ?_, ?_,
      integrableOn_traceError c p ha hab A hS u (volume_plusStrip_lt_top _ _ _ _ hp)⟩
    · rintro x ⟨ht, h1, h2⟩
      have htI := hsub ht
      refine ⟨htI, ?_, ?_⟩
      · have : tangentLine (b u) u p x.2 ≥ b u - p * ρ := by
          unfold tangentLine
          nlinarith [ht.1, ht.2]
        linarith
      · have : tangentLine (b u) u p x.2 + ρ + L * x.2 ≤ b u + L * u + (L - p + 1) * ρ := by
          unfold tangentLine
          nlinarith [ht.1, ht.2]
        linarith
    · exact integrableOn_of_bounded (f := fun q => 2 - ∑ j, a j q) (C := 2)
        (measurable_const.sub hg)
        (fun q => abs_le.mpr ⟨by linarith [hg4 q], by linarith [hg0 q]⟩)
        (volume_plusStrip_lt_top _ _ _ _ hp)
  · filter_upwards [eventually_pos_nhdsGT] with ρ hρ
    rw [volume_real_plusStrip _ _ _ hp hρ]
  · intro ε hε
    filter_upwards [eventually_pos_nhdsGT, eventually_Ioo_subset hu,
      eventually_upper_slack hu hdu hbL hpL (by linarith : (0:ℝ) ≤ L - p + 2),
      eventually_tangent_error hdu (by positivity : 0 < ε / 8),
      eventually_tangent_error hdu one_pos] with ρ hρ hsub hup herr herr1
    have hbρ : ∀ t ∈ Ioo (u - ρ) (u + ρ), b t + ρ + L * t ≤ L := by
      intro t ht
      have h1 := (abs_le.mp (herr1 t ht)).2
      have : tangentLine (b u) u p t + L * t ≤ b u + L * u + (L - p) * ρ := by
        unfold tangentLine; nlinarith [ht.1, ht.2]
      nlinarith
    have hm := plusStrip_surplus_ge hΦ hg hg0 hg4 hslices hb0 hobst hcontact hp hρ hsub hbρ
      herr
    have hneg : (∫ x in plusStrip (b u) u p ρ, (2 - ∑ j, a j x)) =
        -∫ x in plusStrip (b u) u p ρ, (g x - 2) := by
      rw [← integral_neg]
      congr 1
      funext x
      simp only [hgdef]
      ring
    rw [hneg]
    apply (div_le_iff₀ (sq_pos_of_pos hρ)).mpr
    have : 8 * (ε / 8) * ρ ^ 2 = ε * ρ ^ 2 := by ring
    linarith
  · exact traceError_normalized_tendsto c p ha hab A hS htr htime (R := p + 2) (by linarith)
      (Eventually.of_forall fun ρ => volume_plusStrip_lt_top _ _ _ _ hp)
      (Eventually.of_forall fun ρ => plusStrip_halfBall hp)

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
