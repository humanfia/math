import Submission.Obl.iharm_quadratic_envelopes_limit.Growth
open Filter
open scoped Topology
namespace Submission.Obl.iharm_quadratic_envelopes_limit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma quadratic_integrand_uniform_tail (A D B : ℝ) (hA : 0 < A)
    (hD : 0 ≤ D) (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 < R ∧ ∀ f : E → ℝ,
      (∀ y, |f y| ≤ A / 8 * ‖y‖ ^ 2 + D) →
      ∀ x : E, ‖x‖ ≤ B → ∀ y : E, R ≤ ‖y‖ →
        f y - A * ‖y - x‖ ^ 2 ≤ f 0 - A * ‖x‖ ^ 2 := by
  let Q := 16 * D / A + 8 * B ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hAQ : A * Q = 16 * D + 8 * A * B ^ 2 := by
    dsimp [Q]
    field_simp
    <;> ring
  refine ⟨1 + Q + 2 * B, by positivity, ?_⟩
  intro f hf x hx y hy
  have hy2B : 2 * B ≤ ‖y‖ := by linarith
  have hY2 : Q ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
  have hAX := mul_le_mul_of_nonneg_left hY2 hA.le
  rw [hAQ] at hAX
  have hx2 : ‖x‖ ^ 2 ≤ B ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hB (norm_nonneg x))]
  have hnorm : ‖y‖ ≤ ‖y - x‖ + B :=
    (norm_le_norm_sub_add y x).trans (add_le_add le_rfl hx)
  have hhalf : ‖y‖ / 2 ≤ ‖y - x‖ := by linarith
  have hsq : ‖y‖ ^ 2 / 4 ≤ ‖y - x‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hhalf)
      (show 0 ≤ ‖y - x‖ + ‖y‖ / 2 by positivity)]
  have hsqA := mul_le_mul_of_nonneg_left hsq hA.le
  have hx2A := mul_le_mul_of_nonneg_left hx2 hA.le
  have hfy := (le_abs_self (f y)).trans (hf y)
  have hf0 : -D ≤ f 0 := by simpa using (abs_le.1 (hf 0)).1
  nlinarith

lemma csSup_range_eq_image_of_tail {g : E → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (htail : ∀ y, R ≤ ‖y‖ → g y ≤ g 0) :
    sSup (Set.range g) = sSup (g '' Metric.closedBall 0 R) := by
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro v ⟨y, rfl⟩
    by_cases hy : ‖y‖ ≤ R
    · exact ⟨g y, ⟨y, by simpa using hy, rfl⟩, le_rfl⟩
    · exact ⟨g 0, ⟨0, by simpa using hR, rfl⟩, htail y (le_of_not_ge hy)⟩
  · rintro v ⟨y, hy, rfl⟩
    exact ⟨g y, Set.mem_range_self y, le_rfl⟩

lemma csSup_image_abs_sub_le {S : Set E} (hS : S.Nonempty) {f g : E → ℝ}
    (hf : BddAbove (f '' S)) (hg : BddAbove (g '' S)) {ε : ℝ}
    (hfg : ∀ y ∈ S, |f y - g y| ≤ ε) :
    |sSup (f '' S) - sSup (g '' S)| ≤ ε := by
  apply abs_le.2
  constructor
  · have hh : sSup (g '' S) ≤ sSup (f '' S) + ε := by
      apply csSup_le (hS.image g)
      rintro v ⟨y, hy, rfl⟩
      have hh' := le_csSup hf (Set.mem_image_of_mem f hy)
      have hh'' := (abs_le.1 (hfg y hy)).1
      linarith
    linarith
  · have hh : sSup (f '' S) ≤ sSup (g '' S) + ε := by
      apply csSup_le (hS.image f)
      rintro v ⟨y, hy, rfl⟩
      have hh' := le_csSup hg (Set.mem_image_of_mem g hy)
      have hh'' := (abs_le.1 (hfg y hy)).2
      linarith
    linarith


lemma quadratic_cost_abs_sub_le (x z y : E) {R : ℝ} (hy : ‖y‖ ≤ R) :
    |‖y - x‖ ^ 2 - ‖y - z‖ ^ 2| ≤
      2 * R * ‖x - z‖ + |‖x‖ ^ 2 - ‖z‖ ^ 2| := by
  have he : ‖y - x‖ ^ 2 - ‖y - z‖ ^ 2 =
      -2 * inner ℝ y (x - z) + (‖x‖ ^ 2 - ‖z‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
    ring
  have hi : |inner ℝ y (x - z)| ≤ R * ‖x - z‖ :=
    (abs_real_inner_le_norm y (x - z)).trans
      (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  rw [he]
  calc
    _ ≤ |-2 * inner ℝ y (x - z)| + |‖x‖ ^ 2 - ‖z‖ ^ 2| := abs_add_le _ _
    _ ≤ 2 * R * ‖x - z‖ + |‖x‖ ^ 2 - ‖z‖ ^ 2| := by
      rw [abs_mul]
      norm_num
      nlinarith

lemma quadratic_sup_converges {ι : Type*} {l : Filter ι}
    {F : ι → E → ℝ} {f : E → ℝ} {x : ι → E} {b : E} {A D : ℝ}
    (hA : 0 < A) (hD : 0 ≤ D)
    (hg : ∀ i y, |F i y| ≤ A / 8 * ‖y‖ ^ 2 + D)
    (hg0 : ∀ y, |f y| ≤ A / 8 * ‖y‖ ^ 2 + D)
    (hc : ∀ i, Continuous (F i)) (hc0 : Continuous f)
    (hlim : TendstoLocallyUniformly F f l) (hx : Tendsto x l (𝓝 b)) :
    Tendsto (fun i => sSup (Set.range fun y : E => F i y - A * ‖y - x i‖ ^ 2)) l
      (𝓝 (sSup (Set.range fun y : E => f y - A * ‖y - b‖ ^ 2))) := by
  let B := ‖b‖ + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbB : ‖b‖ ≤ B := by dsimp [B]; linarith
  have hxb : ∀ᶠ i in l, ‖x i‖ ≤ B :=
    (hx.norm.eventually (gt_mem_nhds (show ‖b‖ < B by dsimp [B]; linarith))).mono
      (fun _ hi => hi.le)
  obtain ⟨R, hR, htail⟩ := quadratic_integrand_uniform_tail (E := E) A D B hA hD hB
  let K : Set E := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hKne : K.Nonempty := ⟨0, by simpa [K] using hR.le⟩
  have hconst : sSup (Set.range fun y : E => f y - A * ‖y - b‖ ^ 2) =
      sSup ((fun y : E => f y - A * ‖y - b‖ ^ 2) '' K) := by
    apply csSup_range_eq_image_of_tail hR.le
    intro y hy
    simpa using htail f hg0 b hbB y hy
  have hFc := (tendstoLocallyUniformly_iff_forall_isCompact.1 hlim) K hK
  have hcostlim : Tendsto (fun i =>
      A * (2 * R * ‖x i - b‖ + |‖x i‖ ^ 2 - ‖b‖ ^ 2|)) l (𝓝 0) := by
    have hh := (((hx.sub_const b).norm.const_mul (2 * R)).add
      ((hx.norm.pow 2).sub_const (‖b‖ ^ 2)).abs).const_mul A
    simpa using hh
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hFε := Metric.tendstoUniformlyOn_iff.1 hFc (ε / 4) (by positivity)
  have hcostε := hcostlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
  filter_upwards [hxb, hFε, hcostε] with i hxi hFi hci
  have hvar : sSup (Set.range fun y : E => F i y - A * ‖y - x i‖ ^ 2) =
      sSup ((fun y : E => F i y - A * ‖y - x i‖ ^ 2) '' K) := by
    apply csSup_range_eq_image_of_tail hR.le
    intro y hy
    simpa using htail (F i) (hg i) (x i) hxi y hy
  have hif : ∀ y ∈ K,
      |(F i y - A * ‖y - x i‖ ^ 2) - (f y - A * ‖y - b‖ ^ 2)| ≤ ε / 2 := by
    intro y hy
    have hyR : ‖y‖ ≤ R := by simpa [K] using hy
    have hyy : |F i y - f y| ≤ ε / 4 := by
      simpa [Real.dist_eq, abs_sub_comm] using (hFi y hy).le
    have he : (F i y - A * ‖y - x i‖ ^ 2) - (f y - A * ‖y - b‖ ^ 2) =
        (F i y - f y) - A * (‖y - x i‖ ^ 2 - ‖y - b‖ ^ 2) := by ring
    rw [he]
    calc
      _ ≤ |F i y - f y| + |A * (‖y - x i‖ ^ 2 - ‖y - b‖ ^ 2)| := abs_sub _ _
      _ ≤ ε / 4 + A * (2 * R * ‖x i - b‖ + |‖x i‖ ^ 2 - ‖b‖ ^ 2|) := by
        gcongr
        rw [abs_mul, abs_of_pos hA]
        exact mul_le_mul_of_nonneg_left (quadratic_cost_abs_sub_le (x i) b y hyR) hA.le
      _ ≤ ε / 2 := by linarith
  have hbound : |sSup ((fun y : E => F i y - A * ‖y - x i‖ ^ 2) '' K) -
      sSup ((fun y : E => f y - A * ‖y - b‖ ^ 2) '' K)| ≤ ε / 2 := by
    apply csSup_image_abs_sub_le hKne
    · apply IsCompact.bddAbove
      apply hK.image
      exact (hc i).sub (by fun_prop)
    · apply IsCompact.bddAbove
      apply hK.image
      exact hc0.sub (by fun_prop)
    · exact hif
  rw [hvar, hconst, Real.dist_eq]
  exact hbound.trans_lt (half_lt_self hε)


lemma sInf_range_eq_neg_sSup_neg (h : E → ℝ) :
    sInf (Set.range h) = -sSup (Set.range fun y => -h y) := by
  rw [← Set.neg_range (f := h), Real.sSup_neg, neg_neg]

lemma quadratic_inf_converges {ι : Type*} {l : Filter ι}
    {F : ι → E → ℝ} {f : E → ℝ} {x : ι → E} {b : E} {A D : ℝ}
    (hA : 0 < A) (hD : 0 ≤ D)
    (hg : ∀ i y, |F i y| ≤ A / 8 * ‖y‖ ^ 2 + D)
    (hg0 : ∀ y, |f y| ≤ A / 8 * ‖y‖ ^ 2 + D)
    (hc : ∀ i, Continuous (F i)) (hc0 : Continuous f)
    (hlim : TendstoLocallyUniformly F f l) (hx : Tendsto x l (𝓝 b)) :
    Tendsto (fun i => sInf (Set.range fun y : E => F i y + A * ‖y - x i‖ ^ 2)) l
      (𝓝 (sInf (Set.range fun y : E => f y + A * ‖y - b‖ ^ 2))) := by
  have hng : ∀ i y, |-F i y| ≤ A / 8 * ‖y‖ ^ 2 + D := by simpa using hg
  have hng0 : ∀ y, |-f y| ≤ A / 8 * ‖y‖ ^ 2 + D := by simpa using hg0
  have hnlim : TendstoLocallyUniformly (fun i y => -F i y) (fun y => -f y) l :=
    uniformContinuous_neg.comp_tendstoLocallyUniformly hlim
  have hh := quadratic_sup_converges hA hD hng hng0
    (fun i => (hc i).neg) hc0.neg hnlim hx
  have hs (k : E → ℝ) (c : E) :
      sInf (Set.range fun y => k y + A * ‖y - c‖ ^ 2) =
        -sSup (Set.range fun y => -k y - A * ‖y - c‖ ^ 2) := by
    rw [sInf_range_eq_neg_sSup_neg]
    simp only [neg_add_rev, sub_eq_add_neg, add_comm]
  simp_rw [hs]
  exact hh.neg

lemma quadratic_envelopes_limit (P M : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ)
    (hP : ∀ r f z, P r f z = sSup (Set.range fun y : E =>
      f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r)))
    (hM : ∀ r f z, M r f z = sInf (Set.range fun y : E =>
      f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r)))
    (g : ℕ → E × ℝ → ℝ) (f : E × ℝ → ℝ) (G : ℝ)
    (hG : 0 < G) (hc : ∀ n, Continuous (g n)) (hc0 : Continuous f)
    (hg : ∀ n, BoxGrowth G (g n)) (hg0 : BoxGrowth G f)
    (hlim : TendstoLocallyUniformly g f atTop)
    (z : ℕ → E) (z₀ : E) (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n => g n (z n, 0)) atTop (𝓝 (f (z₀, 0))) ∧
      ∀ ℓ : ℝ, 0 < ℓ →
        Tendsto (fun n => P ℓ (g n) (z n, 0)) atTop (𝓝 (P ℓ f (z₀, 0))) ∧
        Tendsto (fun n => M ℓ (g n) (z n, 0)) atTop (𝓝 (M ℓ f (z₀, 0))) := by
  refine ⟨hlim.tendsto_comp hc0.continuousAt (hz.prodMk_nhds tendsto_const_nhds), ?_⟩
  intro ℓ hℓ
  have hA : 0 < (2 * ℓ)⁻¹ := by positivity
  obtain ⟨D, hD, hmajor⟩ := boxGrowth_uniform_majorant (E := E) G ℓ ((2 * ℓ)⁻¹ / 8)
    hG.le (by positivity)
  have hgp : ∀ n y, |g n (y, ℓ)| ≤ (2 * ℓ)⁻¹ / 8 * ‖y‖ ^ 2 + D := by
    intro n y
    exact hmajor (g n) (hg n) y ℓ (by rw [abs_of_pos hℓ])
  have hfp : ∀ y, |f (y, ℓ)| ≤ (2 * ℓ)⁻¹ / 8 * ‖y‖ ^ 2 + D := by
    intro y
    exact hmajor f hg0 y ℓ (by rw [abs_of_pos hℓ])
  have hgm : ∀ n y, |g n (y, -ℓ)| ≤ (2 * ℓ)⁻¹ / 8 * ‖y‖ ^ 2 + D := by
    intro n y
    exact hmajor (g n) (hg n) y (-ℓ) (by rw [abs_neg, abs_of_pos hℓ])
  have hfm : ∀ y, |f (y, -ℓ)| ≤ (2 * ℓ)⁻¹ / 8 * ‖y‖ ^ 2 + D := by
    intro y
    exact hmajor f hg0 y (-ℓ) (by rw [abs_neg, abs_of_pos hℓ])
  constructor
  · have hp := quadratic_sup_converges hA hD hgp hfp
      (fun n => (hc n).comp (by fun_prop)) (hc0.comp (by fun_prop))
      (hlim.comp (fun y => (y, ℓ)) (by fun_prop)) hz
    simpa [hP, div_eq_mul_inv, mul_comm] using hp
  · have hm := quadratic_inf_converges hA hD hgm hfm
      (fun n => (hc n).comp (by fun_prop)) (hc0.comp (by fun_prop))
      (hlim.comp (fun y => (y, -ℓ)) (by fun_prop)) hz
    simpa [hM, div_eq_mul_inv, mul_comm] using hm

end Submission.Obl.iharm_quadratic_envelopes_limit
