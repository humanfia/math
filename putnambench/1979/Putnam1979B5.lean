import Mathlib

open Set Topology Filter MeasureTheory

private def putnam1979B5_regionCC (f g : ℝ → ℝ) (s : Set ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)}

private theorem putnam1979B5_measurableSet_regionCC {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : Measurable f) (hg : Measurable g) (hs : MeasurableSet s) :
    MeasurableSet (putnam1979B5_regionCC f g s) := by
  dsimp only [putnam1979B5_regionCC, Icc, mem_setOf_eq, setOf_and]
  refine MeasurableSet.inter ?_
    ((measurableSet_le (hf.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hg.comp measurable_fst)))
  exact measurable_fst hs

private theorem putnam1979B5_volume_regionCC_eq_lintegral {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : Measurable f) (hg : Measurable g) (hs : MeasurableSet s) :
    (volume : Measure (ℝ × ℝ)) (putnam1979B5_regionCC f g s) =
      ∫⁻ x in s, ENNReal.ofReal ((g - f) x) ∂(volume : Measure ℝ) := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  classical
  rw [Measure.prod_apply]
  · have h : (fun x => volume {a : ℝ | x ∈ s ∧ a ∈ Icc (f x) (g x)}) =
        s.indicator (fun x => ENNReal.ofReal (g x - f x)) := by
      funext x
      rw [indicator_apply]
      split_ifs with hx
      · have hxset : {a : ℝ | x ∈ s ∧ a ∈ Icc (f x) (g x)} = Icc (f x) (g x) := by
          ext a
          simp [hx]
        simp only [hxset, Real.volume_Icc]
      · have hxset : {a : ℝ | x ∈ s ∧ a ∈ Icc (f x) (g x)} = ∅ := by
          ext a
          simp [hx]
        simp only [hxset, measure_empty]
    dsimp only [putnam1979B5_regionCC, preimage_setOf_eq]
    rw [h, lintegral_indicator] <;> simp only [hs, Pi.sub_apply]
  · exact putnam1979B5_measurableSet_regionCC hf hg hs

private theorem putnam1979B5_volume_regionCC_eq_integral {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (f_int : IntegrableOn f s (volume : Measure ℝ))
    (g_int : IntegrableOn g s (volume : Measure ℝ))
    (hs : MeasurableSet s) (hfg : ∀ x ∈ s, f x ≤ g x) :
    (volume : Measure (ℝ × ℝ)) (putnam1979B5_regionCC f g s) =
      ENNReal.ofReal (∫ x in s, (g - f) x ∂(volume : Measure ℝ)) := by
  have hae : 0 ≤ᵐ[(volume : Measure ℝ).restrict s] g - f :=
    ((ae_restrict_iff' hs).mpr
      (Filter.Eventually.of_forall fun x hx => sub_nonneg.2 (hfg x hx)))
  rw [putnam1979B5_volume_regionCC_eq_lintegral hf hg hs]
  rw [← ofReal_integral_eq_lintegral_ofReal (g_int.sub f_int) hae]

private lemma putnam1979B5_integral_Icc_linear (a b t c : ℝ) (hab : a ≤ b) :
    ∫ x in Icc a b, (c + t * x) ∂volume =
      c * (b - a) + t * (b ^ 2 - a ^ 2) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have h1 : IntervalIntegrable (fun _ : ℝ => c) volume a b :=
    intervalIntegral.intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x : ℝ => t * x) volume a b := by
    exact (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [intervalIntegral.integral_add h1 h2]
  rw [intervalIntegral.integral_const]
  rw [show (∫ x in a..b, t * x) = t * ∫ x in a..b, x by
    rw [intervalIntegral.integral_const_mul]]
  rw [integral_id]
  simp [smul_eq_mul]
  ring

private lemma putnam1979B5_dual_apply_pair
    (f : StrongDual ℝ (ℝ × ℝ)) (p : ℝ × ℝ) :
    f p = p.1 * f (1, 0) + p.2 * f (0, 1) := by
  have hp : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  nth_rw 1 [hp]
  rw [map_add]
  rw [map_smul, map_smul]
  simp

private lemma putnam1979B5_top_line_of_separation {C : Set (ℝ × ℝ)}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (h0 : ((0, 0) : ℝ × ℝ) ∈ C)
    (hnot : ((0 : ℝ), (1 : ℝ)) ∉ C) :
    ∃ t : ℝ, ∀ p ∈ C, p.2 ≤ 1 + t * p.1 := by
  obtain ⟨f, u, hfC, hfu⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  let a : ℝ := f (1, 0)
  let c : ℝ := f (0, 1)
  have hu_pos : 0 < u := by
    have hzero := hfC (0, 0) h0
    change f (0 : ℝ × ℝ) < u at hzero
    simpa using hzero
  have hc_pos : 0 < c := lt_trans hu_pos hfu
  refine ⟨-a / c, ?_⟩
  intro p hp
  have hp_lt : f p < c := lt_trans (hfC p hp) hfu
  have hcoord : f p = p.1 * a + p.2 * c := by
    simpa [a, c] using putnam1979B5_dual_apply_pair f p
  have hline : p.1 * a + p.2 * c < c := by simpa [hcoord] using hp_lt
  have hdiv : p.2 ≤ (c - p.1 * a) / c := by
    rw [le_div_iff₀ hc_pos]
    linarith
  convert hdiv using 1
  field_simp [ne_of_gt hc_pos]
  ring

private lemma putnam1979B5_right_line_of_separation {C : Set (ℝ × ℝ)}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (h0 : ((0, 0) : ℝ × ℝ) ∈ C)
    (hnot : ((1 : ℝ), (0 : ℝ)) ∉ C) :
    ∃ r : ℝ, ∀ p ∈ C, p.1 ≤ 1 + r * p.2 := by
  obtain ⟨f, u, hfC, hfu⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  let a : ℝ := f (1, 0)
  let c : ℝ := f (0, 1)
  have hu_pos : 0 < u := by
    have hzero := hfC (0, 0) h0
    change f (0 : ℝ × ℝ) < u at hzero
    simpa using hzero
  have ha_pos : 0 < a := lt_trans hu_pos hfu
  refine ⟨-c / a, ?_⟩
  intro p hp
  have hp_lt : f p < a := lt_trans (hfC p hp) hfu
  have hcoord : f p = p.1 * a + p.2 * c := by
    simpa [a, c] using putnam1979B5_dual_apply_pair f p
  have hline : p.1 * a + p.2 * c < a := by simpa [hcoord] using hp_lt
  have hdiv : p.1 ≤ (a - p.2 * c) / a := by
    rw [le_div_iff₀ ha_pos]
    linarith
  convert hdiv using 1
  field_simp [ne_of_gt ha_pos]
  ring

private lemma putnam1979B5_left_line_of_separation {C : Set (ℝ × ℝ)}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (h0 : ((0, 0) : ℝ × ℝ) ∈ C)
    (hnot : ((-1 : ℝ), (0 : ℝ)) ∉ C) :
    ∃ s : ℝ, ∀ p ∈ C, -p.1 ≤ 1 + s * p.2 := by
  obtain ⟨f, u, hfC, hfu⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  let a : ℝ := f (1, 0)
  let c : ℝ := f (0, 1)
  have hu_pos : 0 < u := by
    have hzero := hfC (0, 0) h0
    change f (0 : ℝ × ℝ) < u at hzero
    simpa using hzero
  have hneg_a_pos : 0 < -a := by
    have hfa : f ((-1 : ℝ), (0 : ℝ)) = -a := by
      have hcoord := putnam1979B5_dual_apply_pair f ((-1 : ℝ), (0 : ℝ))
      simpa [a] using hcoord
    rw [← hfa]
    exact lt_trans hu_pos hfu
  refine ⟨c / a, ?_⟩
  intro p hp
  have hp_lt : f p < -a := by
    have hfa : f ((-1 : ℝ), (0 : ℝ)) = -a := by
      have hcoord := putnam1979B5_dual_apply_pair f ((-1 : ℝ), (0 : ℝ))
      simpa [a] using hcoord
    simpa [hfa] using lt_trans (hfC p hp) hfu
  have hcoord : f p = p.1 * a + p.2 * c := by
    simpa [a, c] using putnam1979B5_dual_apply_pair f p
  have hline : p.1 * a + p.2 * c < -a := by simpa [hcoord] using hp_lt
  have ha_neg : a < 0 := neg_pos.mp hneg_a_pos
  have hmul : -p.1 * (-a) ≤ -a - p.2 * c := by
    nlinarith
  have hdiv : -p.1 ≤ (-a - p.2 * c) / (-a) := by
    rw [le_div_iff₀ hneg_a_pos]
    exact hmul
  convert hdiv using 1
  field_simp [ne_of_lt ha_neg]
  ring

private lemma putnam1979B5_bottom_line_of_separation {C : Set (ℝ × ℝ)}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (h0 : ((0, 0) : ℝ × ℝ) ∈ C)
    (hnot : ((0 : ℝ), (-1 : ℝ)) ∉ C) :
    ∃ u : ℝ, ∀ p ∈ C, -p.2 ≤ 1 + u * p.1 := by
  obtain ⟨f, u, hfC, hfu⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  let a : ℝ := f (1, 0)
  let c : ℝ := f (0, 1)
  have hu_pos : 0 < u := by
    have hzero := hfC (0, 0) h0
    change f (0 : ℝ × ℝ) < u at hzero
    simpa using hzero
  have hneg_c_pos : 0 < -c := by
    have hfc : f ((0 : ℝ), (-1 : ℝ)) = -c := by
      have hcoord := putnam1979B5_dual_apply_pair f ((0 : ℝ), (-1 : ℝ))
      simpa [c] using hcoord
    rw [← hfc]
    exact lt_trans hu_pos hfu
  refine ⟨a / c, ?_⟩
  intro p hp
  have hp_lt : f p < -c := by
    have hfc : f ((0 : ℝ), (-1 : ℝ)) = -c := by
      have hcoord := putnam1979B5_dual_apply_pair f ((0 : ℝ), (-1 : ℝ))
      simpa [c] using hcoord
    simpa [hfc] using lt_trans (hfC p hp) hfu
  have hcoord : f p = p.1 * a + p.2 * c := by
    simpa [a, c] using putnam1979B5_dual_apply_pair f p
  have hline : p.1 * a + p.2 * c < -c := by simpa [hcoord] using hp_lt
  have hc_neg : c < 0 := neg_pos.mp hneg_c_pos
  have hmul : -p.2 * (-c) ≤ -c - p.1 * a := by
    nlinarith
  have hdiv : -p.2 ≤ (-c - p.1 * a) / (-c) := by
    rw [le_div_iff₀ hneg_c_pos]
    exact hmul
  convert hdiv using 1
  field_simp [ne_of_lt hc_neg]
  ring

private def putnam1979B5_R (a b : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 1 + a * p.2 ∧ p.2 ≤ 1 + b * p.1}

private lemma putnam1979B5_measurableSet_R (a b : ℝ) :
    MeasurableSet (putnam1979B5_R a b) := by
  dsimp only [putnam1979B5_R, mem_setOf_eq]
  repeat' apply MeasurableSet.inter
  · exact measurableSet_le measurable_const measurable_fst
  · exact measurableSet_le measurable_const measurable_snd
  · exact measurableSet_le measurable_fst
      (measurable_const.add (measurable_const.mul measurable_snd))
  · exact measurableSet_le measurable_snd
      (measurable_const.add (measurable_const.mul measurable_fst))

private lemma putnam1979B5_volume_R_nonpos_nonpos (α β : ℝ)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) :
    (volume : Measure (ℝ × ℝ)) (putnam1979B5_R (-α) (-β)) ≤ 1 := by
  have hsub : putnam1979B5_R (-α) (-β) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro p hp
    rcases hp with ⟨hx0, hy0, hx1, hy1⟩
    have hxle : p.1 ≤ 1 := by nlinarith [mul_nonneg hα0 hy0]
    have hyle : p.2 ≤ 1 := by nlinarith [mul_nonneg hβ0 hx0]
    exact ⟨⟨hx0, hxle⟩, ⟨hy0, hyle⟩⟩
  calc
    (volume : Measure (ℝ × ℝ)) (putnam1979B5_R (-α) (-β))
        ≤ volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := measure_mono hsub
    _ = 1 := by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
      simp [Real.volume_Icc]

private lemma putnam1979B5_volume_R_neg_pos_le (α β : ℝ)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hβα : β ≤ α) :
    (volume : Measure (ℝ × ℝ)) (putnam1979B5_R (-α) β) ≤ 1 := by
  by_cases hαzero : α = 0
  · subst α
    have hβzero : β = 0 := le_antisymm (by simpa using hβα) hβ0
    subst β
    simpa using putnam1979B5_volume_R_nonpos_nonpos 0 0 (by norm_num) (by norm_num)
  · have hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαzero)
    by_cases hαle1 : α ≤ 1
    · let x0 := (1 - α) / (1 + α * β)
      have hden_pos : 0 < 1 + α * β := by nlinarith [mul_nonneg hα0 hβ0]
      have hx0_nonneg : 0 ≤ x0 := by
        dsimp [x0]
        exact div_nonneg (sub_nonneg.2 hαle1) hden_pos.le
      have hx0_le_one : x0 ≤ 1 := by
        dsimp [x0]
        rw [div_le_iff₀ hden_pos]
        nlinarith [mul_nonneg hα0 hβ0]
      let S1 := putnam1979B5_regionCC (fun _ : ℝ => 0) (fun x => 1 + β * x) (Icc 0 x0)
      let S2 := putnam1979B5_regionCC (fun _ : ℝ => 0) (fun x => (1 - x) / α) (Icc x0 1)
      have hsub : putnam1979B5_R (-α) β ⊆ S1 ∪ S2 := by
        intro p hp
        rcases hp with ⟨hx0p, hy0p, hxline, hyline⟩
        have hxle1 : p.1 ≤ 1 := by nlinarith [mul_nonneg hα0 hy0p]
        by_cases hpx : p.1 ≤ x0
        · exact Or.inl ⟨⟨hx0p, hpx⟩, hy0p, hyline⟩
        · have hxge : x0 ≤ p.1 := le_of_lt (not_le.mp hpx)
          have hytop : p.2 ≤ (1 - p.1) / α := by
            rw [le_div_iff₀ hαpos]
            nlinarith
          exact Or.inr ⟨⟨hxge, hxle1⟩, hy0p, hytop⟩
      have hvol1 : (volume : Measure (ℝ × ℝ)) S1 =
          ENNReal.ofReal (x0 + β * x0 ^ 2 / 2) := by
        dsimp [S1]
        rw [putnam1979B5_volume_regionCC_eq_integral]
        · simp only [Pi.sub_apply, sub_zero]
          rw [putnam1979B5_integral_Icc_linear]
          · ring_nf
          · exact hx0_nonneg
        · exact measurable_const
        · exact (measurable_const.add (measurable_const.mul measurable_id))
        · exact continuous_const.integrableOn_Icc
        · exact (continuous_const.add (continuous_const.mul continuous_id)).integrableOn_Icc
        · exact measurableSet_Icc
        · intro x hx
          have hxnon : 0 ≤ x := hx.1
          change 0 ≤ 1 + β * x
          nlinarith [mul_nonneg hβ0 hxnon]
      have hvol2 : (volume : Measure (ℝ × ℝ)) S2 =
          ENNReal.ofReal ((1 / α) * (1 - x0) + (-1 / α) * (1 - x0 ^ 2) / 2) := by
        dsimp [S2]
        rw [putnam1979B5_volume_regionCC_eq_integral]
        · simp only [Pi.sub_apply, sub_zero]
          rw [show (fun x : ℝ => (1 - x) / α) =
              (fun x => 1 / α + (-1 / α) * x) by
            funext x
            field_simp [ne_of_gt hαpos]
            ring]
          rw [putnam1979B5_integral_Icc_linear]
          · ring_nf
          · exact hx0_le_one
        · exact measurable_const
        · exact ((measurable_const.sub measurable_id).div_const α)
        · exact continuous_const.integrableOn_Icc
        · exact ((continuous_const.sub continuous_id).div_const α).integrableOn_Icc
        · exact measurableSet_Icc
        · intro x hx
          have hxle : x ≤ 1 := hx.2
          change 0 ≤ (1 - x) / α
          exact div_nonneg (sub_nonneg.2 hxle) hαpos.le
      have harea1_nonneg : 0 ≤ x0 + β * x0 ^ 2 / 2 := by
        nlinarith [mul_nonneg hβ0 (sq_nonneg x0)]
      have harea2_nonneg :
          0 ≤ (1 / α) * (1 - x0) + (-1 / α) * (1 - x0 ^ 2) / 2 := by
        have heq :
            (1 / α) * (1 - x0) + (-1 / α) * (1 - x0 ^ 2) / 2 =
              (1 - x0) ^ 2 / (2 * α) := by
          field_simp [ne_of_gt hαpos]
          ring
        rw [heq]
        positivity
      calc
        (volume : Measure (ℝ × ℝ)) (putnam1979B5_R (-α) β)
            ≤ volume (S1 ∪ S2) := measure_mono hsub
        _ ≤ volume S1 + volume S2 := measure_union_le _ _
        _ = ENNReal.ofReal (x0 + β * x0 ^ 2 / 2) +
              ENNReal.ofReal ((1 / α) * (1 - x0) + (-1 / α) * (1 - x0 ^ 2) / 2) := by
          rw [hvol1, hvol2]
        _ = ENNReal.ofReal ((2 - α + β) / (2 * (1 + α * β))) := by
          rw [← ENNReal.ofReal_add harea1_nonneg harea2_nonneg]
          congr 1
          dsimp [x0]
          field_simp [ne_of_gt hαpos, ne_of_gt hden_pos]
          ring
        _ ≤ 1 := by
          rw [show (1 : ENNReal) = ENNReal.ofReal 1 by norm_num]
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ (by positivity : 0 < 2 * (1 + α * β))]
          nlinarith [mul_nonneg hα0 hβ0]
    · have hαge1 : 1 ≤ α := le_of_lt (not_le.mp hαle1)
      let T := putnam1979B5_regionCC (fun _ : ℝ => 0) (fun x => (1 - x) / α) (Icc 0 1)
      have hsub : putnam1979B5_R (-α) β ⊆ T := by
        intro p hp
        rcases hp with ⟨hx0p, hy0p, hxline, hyline⟩
        have hxle1 : p.1 ≤ 1 := by nlinarith [mul_nonneg hα0 hy0p]
        have hytop : p.2 ≤ (1 - p.1) / α := by
          rw [le_div_iff₀ hαpos]
          nlinarith
        exact ⟨⟨hx0p, hxle1⟩, hy0p, hytop⟩
      have hvolT : (volume : Measure (ℝ × ℝ)) T = ENNReal.ofReal (1 / (2 * α)) := by
        dsimp [T]
        rw [putnam1979B5_volume_regionCC_eq_integral]
        · simp only [Pi.sub_apply, sub_zero]
          rw [show (fun x : ℝ => (1 - x) / α) =
              (fun x => 1 / α + (-1 / α) * x) by
            funext x
            field_simp [ne_of_gt hαpos]
            ring]
          rw [putnam1979B5_integral_Icc_linear]
          · field_simp [ne_of_gt hαpos]
            ring_nf
          · norm_num
        · exact measurable_const
        · exact ((measurable_const.sub measurable_id).div_const α)
        · exact continuous_const.integrableOn_Icc
        · exact ((continuous_const.sub continuous_id).div_const α).integrableOn_Icc
        · exact measurableSet_Icc
        · intro x hx
          have hxle : x ≤ 1 := hx.2
          change 0 ≤ (1 - x) / α
          exact div_nonneg (sub_nonneg.2 hxle) hαpos.le
      calc
        (volume : Measure (ℝ × ℝ)) (putnam1979B5_R (-α) β)
            ≤ volume T := measure_mono hsub
        _ = ENNReal.ofReal (1 / (2 * α)) := hvolT
        _ ≤ 1 := by
          rw [show (1 : ENNReal) = ENNReal.ofReal 1 by norm_num]
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ (by positivity : 0 < 2 * α)]
          nlinarith

private lemma putnam1979B5_volume_R_pos_neg_le (α β : ℝ)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hαβ : α ≤ β) :
    (volume : Measure (ℝ × ℝ)) (putnam1979B5_R α (-β)) ≤ 1 := by
  have hswap : MeasurePreserving Prod.swap
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.measurePreserving_swap
  have hpre : Prod.swap ⁻¹' putnam1979B5_R (-β) α = putnam1979B5_R α (-β) := by
    ext p
    simp [putnam1979B5_R, and_left_comm, and_comm]
  calc
    (volume : Measure (ℝ × ℝ)) (putnam1979B5_R α (-β))
        = volume (Prod.swap ⁻¹' putnam1979B5_R (-β) α) := by rw [hpre]
    _ = volume (putnam1979B5_R (-β) α) := by
      exact hswap.measure_preimage
        ((putnam1979B5_measurableSet_R (-β) α).nullMeasurableSet)
    _ ≤ 1 := putnam1979B5_volume_R_neg_pos_le β α hβ0 hα0 hαβ

private def putnam1979B5_Qpp (C : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  C ∩ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}

private def putnam1979B5_Qpn (C : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  C ∩ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ≤ 0}

private def putnam1979B5_Qnp (C : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ 0 ≤ p.2}

private def putnam1979B5_Qnn (C : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ 0}

private lemma putnam1979B5_volume_le_four_of_qpp
    (C : Set (ℝ × ℝ))
    (hCeven :
      volume (putnam1979B5_Qpp C) = volume (putnam1979B5_Qpn C) ∧
      volume (putnam1979B5_Qpn C) = volume (putnam1979B5_Qnp C) ∧
      volume (putnam1979B5_Qnp C) = volume (putnam1979B5_Qnn C))
    (hQpp : volume (putnam1979B5_Qpp C) ≤ 1) :
    volume C ≤ 4 := by
  classical
  let Qpp := putnam1979B5_Qpp C
  let Qpn := putnam1979B5_Qpn C
  let Qnp := putnam1979B5_Qnp C
  let Qnn := putnam1979B5_Qnn C
  have hcover : C ⊆ ((Qpp ∪ Qpn) ∪ Qnp) ∪ Qnn := by
    intro p hp
    by_cases hx : 0 ≤ p.1
    · by_cases hy : 0 ≤ p.2
      · exact Or.inl <| Or.inl <| Or.inl ⟨hp, hx, hy⟩
      · have hy' : p.2 ≤ 0 := le_of_lt (not_le.mp hy)
        exact Or.inl <| Or.inl <| Or.inr ⟨hp, hx, hy'⟩
    · have hx' : p.1 ≤ 0 := le_of_lt (not_le.mp hx)
      by_cases hy : 0 ≤ p.2
      · exact Or.inl <| Or.inr ⟨hp, hx', hy⟩
      · have hy' : p.2 ≤ 0 := le_of_lt (not_le.mp hy)
        exact Or.inr ⟨hp, hx', hy'⟩
  have hsub :
      volume C ≤ volume Qpp + volume Qpn + volume Qnp + volume Qnn := by
    calc
      volume C ≤ volume (((Qpp ∪ Qpn) ∪ Qnp) ∪ Qnn) := measure_mono hcover
      _ ≤ volume ((Qpp ∪ Qpn) ∪ Qnp) + volume Qnn := measure_union_le _ _
      _ ≤ (volume (Qpp ∪ Qpn) + volume Qnp) + volume Qnn := by
        gcongr
        exact measure_union_le _ _
      _ ≤ (volume Qpp + volume Qpn + volume Qnp) + volume Qnn := by
        gcongr
        exact measure_union_le _ _
      _ = volume Qpp + volume Qpn + volume Qnp + volume Qnn := by
        simp [add_assoc]
  have hQpn : volume Qpn = volume Qpp := hCeven.1.symm
  have hQnp : volume Qnp = volume Qpp := hCeven.2.1.symm.trans hQpn
  have hQnn : volume Qnn = volume Qpp := hCeven.2.2.symm.trans hQnp
  calc
    volume C ≤ volume Qpp + volume Qpn + volume Qnp + volume Qnn := hsub
    _ = volume Qpp + volume Qpp + volume Qpp + volume Qpp := by
      rw [hQpn, hQnp, hQnn]
    _ ≤ (1 : ENNReal) + 1 + 1 + 1 := by
      gcongr
    _ = 4 := by norm_num

/--
In the plane, let $C$ be a closed convex set that contains $(0,0) but no other point with integer coordinations. Suppose that $A(C)$, the area of $C$, is equally distributed among the four quadrants. Prove that $A(C) \leq 4$.
-/
theorem putnam_1979_b5
(C : Set (ℝ × ℝ))
(hC : IsClosed C ∧ Convex ℝ C ∧ (0,0) ∈ C)
(hCnint : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → ((a : ℝ), (b : ℝ)) ∉ C)
(hCeven : volume (C ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≥ 0}) = volume (C ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≤ 0}) ∧ volume (C ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≤ 0}) = volume (C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≥ 0}) ∧ volume (C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≥ 0}) = volume (C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ 0}))
: volume C ≤ 4 := by
  classical
  rcases hC with ⟨hclosed, hconv, h0⟩
  have hnotA : ((1 : ℝ), (0 : ℝ)) ∉ C := by
    simpa using hCnint 1 0 (Or.inl (by norm_num))
  have hnotB : ((0 : ℝ), (1 : ℝ)) ∉ C := by
    simpa using hCnint 0 1 (Or.inr (by norm_num))
  have hnotC : ((-1 : ℝ), (0 : ℝ)) ∉ C := by
    simpa using hCnint (-1) 0 (Or.inl (by norm_num))
  have hnotD : ((0 : ℝ), (-1 : ℝ)) ∉ C := by
    simpa using hCnint 0 (-1) (Or.inr (by norm_num))
  obtain ⟨r, hrline⟩ := putnam1979B5_right_line_of_separation hclosed hconv h0 hnotA
  obtain ⟨t, htline⟩ := putnam1979B5_top_line_of_separation hclosed hconv h0 hnotB
  obtain ⟨s, hsline⟩ := putnam1979B5_left_line_of_separation hclosed hconv h0 hnotC
  obtain ⟨u, huline⟩ := putnam1979B5_bottom_line_of_separation hclosed hconv h0 hnotD
  have hCevenQ :
      volume (putnam1979B5_Qpp C) = volume (putnam1979B5_Qpn C) ∧
      volume (putnam1979B5_Qpn C) = volume (putnam1979B5_Qnp C) ∧
      volume (putnam1979B5_Qnp C) = volume (putnam1979B5_Qnn C) := by
    simpa [putnam1979B5_Qpp, putnam1979B5_Qpn, putnam1979B5_Qnp, putnam1979B5_Qnn]
      using hCeven
  have hmpY : MeasurePreserving (fun p : ℝ × ℝ => (p.1, -p.2))
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hmpX : MeasurePreserving (fun p : ℝ × ℝ => (-p.1, p.2))
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
  have hmpXY : MeasurePreserving (fun p : ℝ × ℝ => (-p.1, -p.2))
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hQpp_of_R :
      volume (putnam1979B5_R r t) ≤ 1 → volume (putnam1979B5_Qpp C) ≤ 1 := by
    intro hR
    have hsub : putnam1979B5_Qpp C ⊆ putnam1979B5_R r t := by
      intro p hp
      rcases hp with ⟨hpC, hx, hy⟩
      exact ⟨hx, hy, hrline p hpC, htline p hpC⟩
    exact (measure_mono hsub).trans hR
  have hQpn_of_R :
      volume (putnam1979B5_R (-r) u) ≤ 1 → volume (putnam1979B5_Qpn C) ≤ 1 := by
    intro hR
    have hsub :
        putnam1979B5_Qpn C ⊆
          (fun p : ℝ × ℝ => (p.1, -p.2)) ⁻¹' putnam1979B5_R (-r) u := by
      intro p hp
      rcases hp with ⟨hpC, hx, hy⟩
      refine ⟨hx, neg_nonneg.mpr hy, ?_, ?_⟩
      · simpa [mul_comm, mul_left_comm, mul_assoc] using hrline p hpC
      · simpa using huline p hpC
    calc
      volume (putnam1979B5_Qpn C)
          ≤ volume ((fun p : ℝ × ℝ => (p.1, -p.2)) ⁻¹' putnam1979B5_R (-r) u) :=
            measure_mono hsub
      _ = volume (putnam1979B5_R (-r) u) := by
        exact hmpY.measure_preimage
          ((putnam1979B5_measurableSet_R (-r) u).nullMeasurableSet)
      _ ≤ 1 := hR
  have hQnp_of_R :
      volume (putnam1979B5_R s (-t)) ≤ 1 → volume (putnam1979B5_Qnp C) ≤ 1 := by
    intro hR
    have hsub :
        putnam1979B5_Qnp C ⊆
          (fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' putnam1979B5_R s (-t) := by
      intro p hp
      rcases hp with ⟨hpC, hx, hy⟩
      refine ⟨neg_nonneg.mpr hx, hy, ?_, ?_⟩
      · simpa using hsline p hpC
      · simpa [mul_comm, mul_left_comm, mul_assoc] using htline p hpC
    calc
      volume (putnam1979B5_Qnp C)
          ≤ volume ((fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' putnam1979B5_R s (-t)) :=
            measure_mono hsub
      _ = volume (putnam1979B5_R s (-t)) := by
        exact hmpX.measure_preimage
          ((putnam1979B5_measurableSet_R s (-t)).nullMeasurableSet)
      _ ≤ 1 := hR
  have hQnn_of_R :
      volume (putnam1979B5_R (-s) (-u)) ≤ 1 → volume (putnam1979B5_Qnn C) ≤ 1 := by
    intro hR
    have hsub :
        putnam1979B5_Qnn C ⊆
          (fun p : ℝ × ℝ => (-p.1, -p.2)) ⁻¹' putnam1979B5_R (-s) (-u) := by
      intro p hp
      rcases hp with ⟨hpC, hx, hy⟩
      refine ⟨neg_nonneg.mpr hx, neg_nonneg.mpr hy, ?_, ?_⟩
      · simpa [mul_comm, mul_left_comm, mul_assoc] using hsline p hpC
      · simpa [mul_comm, mul_left_comm, mul_assoc] using huline p hpC
    calc
      volume (putnam1979B5_Qnn C)
          ≤ volume ((fun p : ℝ × ℝ => (-p.1, -p.2)) ⁻¹' putnam1979B5_R (-s) (-u)) :=
            measure_mono hsub
      _ = volume (putnam1979B5_R (-s) (-u)) := by
        exact hmpXY.measure_preimage
          ((putnam1979B5_measurableSet_R (-s) (-u)).nullMeasurableSet)
      _ ≤ 1 := hR
  have hQpp_from_Qpn (h : volume (putnam1979B5_Qpn C) ≤ 1) :
      volume (putnam1979B5_Qpp C) ≤ 1 := by
    exact hCevenQ.1.trans_le h
  have hQpp_from_Qnp (h : volume (putnam1979B5_Qnp C) ≤ 1) :
      volume (putnam1979B5_Qpp C) ≤ 1 := by
    exact (hCevenQ.1.trans hCevenQ.2.1).trans_le h
  have hQpp_from_Qnn (h : volume (putnam1979B5_Qnn C) ≤ 1) :
      volume (putnam1979B5_Qpp C) ≤ 1 := by
    exact (hCevenQ.1.trans (hCevenQ.2.1.trans hCevenQ.2.2)).trans_le h
  have hQpp_le_one : volume (putnam1979B5_Qpp C) ≤ 1 := by
    by_cases hr_nonpos : r ≤ 0
    · by_cases ht_nonpos : t ≤ 0
      · exact hQpp_of_R <| by
          simpa using putnam1979B5_volume_R_nonpos_nonpos (-r) (-t)
            (neg_nonneg.mpr hr_nonpos) (neg_nonneg.mpr ht_nonpos)
      · have ht_nonneg : 0 ≤ t := le_of_lt (not_le.mp ht_nonpos)
        by_cases hs_nonpos : s ≤ 0
        · exact hQpp_from_Qnp <| hQnp_of_R <| by
            simpa using putnam1979B5_volume_R_nonpos_nonpos (-s) t
              (neg_nonneg.mpr hs_nonpos) ht_nonneg
        · have hs_nonneg : 0 ≤ s := le_of_lt (not_le.mp hs_nonpos)
          by_cases hu_nonpos : u ≤ 0
          · have hnr : 0 ≤ -r := neg_nonneg.mpr hr_nonpos
            have hnu : 0 ≤ -u := neg_nonneg.mpr hu_nonpos
            by_cases h1 : t ≤ -r
            · exact hQpp_of_R <| by
                simpa using putnam1979B5_volume_R_neg_pos_le (-r) t hnr ht_nonneg h1
            · by_cases h2 : -r ≤ -u
              · exact hQpp_from_Qpn <| hQpn_of_R <| by
                  simpa using putnam1979B5_volume_R_pos_neg_le (-r) (-u) hnr hnu h2
              · by_cases h3 : s ≤ t
                · exact hQpp_from_Qnp <| hQnp_of_R <| by
                    simpa using putnam1979B5_volume_R_pos_neg_le s t hs_nonneg ht_nonneg h3
                · by_cases h4 : -u ≤ s
                  · exact hQpp_from_Qnn <| hQnn_of_R <| by
                      simpa using putnam1979B5_volume_R_neg_pos_le s (-u) hs_nonneg hnu h4
                  · exfalso
                    linarith
          · have hu_nonneg : 0 ≤ u := le_of_lt (not_le.mp hu_nonpos)
            exact hQpp_from_Qnn <| hQnn_of_R <| by
              simpa using putnam1979B5_volume_R_nonpos_nonpos s u hs_nonneg hu_nonneg
    · have hr_nonneg : 0 ≤ r := le_of_lt (not_le.mp hr_nonpos)
      by_cases hu_nonpos : u ≤ 0
      · exact hQpp_from_Qpn <| hQpn_of_R <| by
          simpa using putnam1979B5_volume_R_nonpos_nonpos r (-u)
            hr_nonneg (neg_nonneg.mpr hu_nonpos)
      · have hu_nonneg : 0 ≤ u := le_of_lt (not_le.mp hu_nonpos)
        by_cases hs_nonpos : s ≤ 0
        · by_cases ht_nonpos : t ≤ 0
          · have hnt : 0 ≤ -t := neg_nonneg.mpr ht_nonpos
            have hns : 0 ≤ -s := neg_nonneg.mpr hs_nonpos
            by_cases h1 : r ≤ -t
            · exact hQpp_of_R <| by
                simpa using putnam1979B5_volume_R_pos_neg_le r (-t) hr_nonneg hnt h1
            · by_cases h2 : u ≤ r
              · exact hQpp_from_Qpn <| hQpn_of_R <| by
                  simpa using putnam1979B5_volume_R_neg_pos_le r u hr_nonneg hu_nonneg h2
              · by_cases h3 : -t ≤ -s
                · exact hQpp_from_Qnp <| hQnp_of_R <| by
                    simpa using putnam1979B5_volume_R_neg_pos_le (-s) (-t) hns hnt h3
                · by_cases h4 : -s ≤ u
                  · exact hQpp_from_Qnn <| hQnn_of_R <| by
                      simpa using putnam1979B5_volume_R_pos_neg_le (-s) u hns hu_nonneg h4
                  · exfalso
                    linarith
          · have ht_nonneg : 0 ≤ t := le_of_lt (not_le.mp ht_nonpos)
            exact hQpp_from_Qnp <| hQnp_of_R <| by
              simpa using putnam1979B5_volume_R_nonpos_nonpos (-s) t
                (neg_nonneg.mpr hs_nonpos) ht_nonneg
        · have hs_nonneg : 0 ≤ s := le_of_lt (not_le.mp hs_nonpos)
          exact hQpp_from_Qnn <| hQnn_of_R <| by
            simpa using putnam1979B5_volume_R_nonpos_nonpos s u hs_nonneg hu_nonneg
  exact putnam1979B5_volume_le_four_of_qpp C hCevenQ hQpp_le_one
