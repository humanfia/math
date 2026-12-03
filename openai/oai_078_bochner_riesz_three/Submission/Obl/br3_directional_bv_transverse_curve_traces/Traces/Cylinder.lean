import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.Defs

/-!
# Cylinder traces from one-sided slice limits, by Lebesgue differentiation

Written by session x0380 (o104 branch x0380) for o126.
-/

noncomputable section

namespace Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

/-! ### General measure-theoretic helpers -/

/-- A parametrized integral over `Ioc (a t) (b t)` of a jointly measurable function is
measurable in the parameter. -/
lemma cyl_measurable_setIntegral_Ioc {G : ℝ × ℝ → ℝ} (hG : Measurable G) {a b : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun t => ∫ τ in Ioc (a t) (b t), G (t, τ)) := by
  have hS : MeasurableSet {p : ℝ × ℝ | a p.1 < p.2 ∧ p.2 ≤ b p.1} :=
    (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have hm : StronglyMeasurable ({p : ℝ × ℝ | a p.1 < p.2 ∧ p.2 ≤ b p.1}.indicator G) :=
    (hG.indicator hS).stronglyMeasurable
  have h2 := hm.integral_prod_right' (ν := (volume : Measure ℝ))
  have heq : (fun t => ∫ τ in Ioc (a t) (b t), G (t, τ)) =
      fun t => ∫ τ, ({p : ℝ × ℝ | a p.1 < p.2 ∧ p.2 ≤ b p.1}.indicator G) (t, τ) := by
    funext t
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
  rw [heq]
  exact h2.measurable

/-- A parametrized interval integral of a jointly measurable function, with measurable
endpoints, is measurable in the parameter. -/
lemma cyl_measurable_intervalIntegral {G : ℝ × ℝ → ℝ} (hG : Measurable G) {a b : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun t => ∫ τ in a t..b t, G (t, τ)) :=
  (cyl_measurable_setIntegral_Ioc hG ha hb).sub (cyl_measurable_setIntegral_Ioc hG hb ha)

/-- A bounded measurable function is interval integrable. -/
lemma cyl_intervalIntegrable {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := M)).mono_fun hf.aestronglyMeasurable ?_
  refine ae_of_all _ (fun x => ?_)
  simp only [Real.norm_eq_abs]
  exact (hM x).trans (le_abs_self M)

/-- A bounded measurable function is locally integrable. -/
lemma cyl_locallyIntegrable {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    LocallyIntegrable f volume := by
  refine (locallyIntegrable_const M).mono hf.aestronglyMeasurable ?_
  refine ae_of_all _ (fun x => ?_)
  simp only [Real.norm_eq_abs]
  exact (hM x).trans (le_abs_self M)

/-- The average over a closed ball of `ℝ` as a normalized interval integral. -/
lemma cyl_setAverage_closedBall (g : ℝ → ℝ) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ⨍ y in Metric.closedBall x r, g y = (1 / (2 * r)) * ∫ y in x - r..x + r, g y := by
  rw [setAverage_eq, Real.closedBall_eq_Icc, intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc, smul_eq_mul, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  congr 1
  rw [one_div]
  ring_nf

/-- Lebesgue differentiation on `ℝ`, symmetric intervals, absolute deviation. -/
lemma cyl_ae_tendsto_avg_abs_sub {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun r => (1 / (2 * r)) * ∫ y in x - r..x + r, |f y - f x|) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (volume : Measure ℝ) hf 1]
    with x hx
  have h := hx (ι := ℝ) (l := 𝓝[>] (0 : ℝ)) (fun _ => x) id tendsto_id
    (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => by
      simp only [one_mul, id, Metric.mem_closedBall, dist_self]; exact hr.le)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [id, Real.norm_eq_abs]
  rw [cyl_setAverage_closedBall _ _ hr]

/-- Lebesgue differentiation on `ℝ`, symmetric intervals. -/
lemma cyl_ae_tendsto_avg {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun r => (1 / (2 * r)) * ∫ y in x - r..x + r, f y) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (volume : Measure ℝ) hf 1]
    with x hx
  have h := hx (ι := ℝ) (l := 𝓝[>] (0 : ℝ)) (fun _ => x) id tendsto_id
    (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => by
      simp only [one_mul, id, Metric.mem_closedBall, dist_self]; exact hr.le)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [id]
  rw [cyl_setAverage_closedBall _ _ hr]

/-! ### Slices -/

/-- Absolute deviations of a slice of a bounded measurable field are interval integrable. -/
lemma cyl_ii_slice {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    (t c a b : ℝ) : IntervalIntegrable (fun τ => |F (t, τ) - c|) volume a b := by
  refine cyl_intervalIntegrable (f := fun τ => |F (t, τ) - c|) (M := C + |c|)
    (continuous_abs.measurable.comp ((hF.comp measurable_prodMk_left).sub_const c)) ?_ a b
  intro τ
  show |(|F (t, τ) - c|)| ≤ C + |c|
  rw [abs_abs]
  have h1 := abs_le.mp (hC (t, τ))
  have h2 := le_abs_self c
  have h3 := neg_abs_le c
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

/-- Slices of a bounded measurable field are interval integrable. -/
lemma cyl_ii_slice' {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    (t a b : ℝ) : IntervalIntegrable (fun τ => F (t, τ)) volume a b :=
  cyl_intervalIntegrable (hF.comp measurable_prodMk_left) (fun τ => hC (t, τ)) a b

/-! ### The trace candidate -/

/-- Right average of the slice at `t` above `H t`, at scale `r`. -/
def cyl_A (F : ℝ × ℝ → ℝ) (H : ℝ → ℝ) (r t : ℝ) : ℝ :=
  (1 / r) * ∫ τ in H t..H t + r, F (t, τ)

lemma cyl_A_measurable {F : ℝ × ℝ → ℝ} (hF : Measurable F) {H : ℝ → ℝ} (hH : Measurable H)
    (r : ℝ) : Measurable (cyl_A F H r) :=
  measurable_const.mul (cyl_measurable_intervalIntegral hF hH (hH.add_const r))

lemma cyl_A_abs_le {F : ℝ × ℝ → ℝ} {C : ℝ} (hC : ∀ p, |F p| ≤ C) (H : ℝ → ℝ) {r : ℝ}
    (hr : 0 < r) (t : ℝ) : |cyl_A F H r t| ≤ C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := H t) (b := H t + r)
    (C := C) (f := fun τ => F (t, τ)) (fun τ _ => by rw [Real.norm_eq_abs]; exact hC (t, τ))
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hr] at h
  unfold cyl_A
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / r)]
  calc 1 / r * |∫ τ in H t..H t + r, F (t, τ)| ≤ 1 / r * (C * r) := by gcongr
    _ = C := by field_simp

lemma cyl_A_tendsto {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    {H : ℝ → ℝ} {t ℓ : ℝ} (h : RightLim (fun τ => F (t, τ)) (H t) ℓ) :
    Tendsto (fun r => cyl_A F H r t) (𝓝[>] 0) (𝓝 ℓ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_ h
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have heq : cyl_A F H r t - ℓ = (1 / r) * ∫ τ in H t..H t + r, (F (t, τ) - ℓ) := by
    rw [intervalIntegral.integral_sub (cyl_ii_slice' hF hC t _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    unfold cyl_A
    field_simp
    ring
  rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / r)]
  gcongr
  exact intervalIntegral.abs_integral_le_integral_abs (by linarith)

/-- The trace candidate: a clamped `limsup` of right averages. -/
def cyl_T (F : ℝ × ℝ → ℝ) (H : ℝ → ℝ) (C t : ℝ) : ℝ :=
  max (-C) (min C (limsup (fun n : ℕ => cyl_A F H (1 / ((n : ℝ) + 1)) t) atTop))

lemma cyl_T_measurable {F : ℝ × ℝ → ℝ} (hF : Measurable F) {H : ℝ → ℝ} (hH : Measurable H)
    (C : ℝ) : Measurable (cyl_T F H C) :=
  measurable_const.max
    (measurable_const.min (Measurable.limsup fun _ => cyl_A_measurable hF hH _))

lemma cyl_T_abs_le (F : ℝ × ℝ → ℝ) (H : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C) (t : ℝ) :
    |cyl_T F H C t| ≤ C := by
  unfold cyl_T
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma cyl_T_eq {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    {H : ℝ → ℝ} {t ℓ : ℝ} (h : RightLim (fun τ => F (t, τ)) (H t) ℓ) : cyl_T F H C t = ℓ := by
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => Set.mem_Ioi.2 (by positivity)⟩
  have hseq := (cyl_A_tendsto hF hC h).comp h1
  have hlim : limsup (fun n : ℕ => cyl_A F H (1 / ((n : ℝ) + 1)) t) atTop = ℓ := hseq.limsup_eq
  have hb : |ℓ| ≤ C := by
    refine le_of_tendsto' ((continuous_abs.tendsto ℓ).comp hseq) fun n => ?_
    exact cyl_A_abs_le hC H (r := 1 / ((n : ℝ) + 1)) (by positivity) t
  unfold cyl_T
  rw [hlim]
  have := abs_le.mp hb
  rw [min_eq_right this.2, max_eq_right this.1]

/-! ### Slice deviations and their dyadic maximal function -/

/-- Normalized deviation of the slice at `t` from `T t` above `H t`, at scale `r`. -/
def cyl_ω (F : ℝ × ℝ → ℝ) (H T : ℝ → ℝ) (r t : ℝ) : ℝ :=
  (1 / r) * ∫ τ in H t..H t + r, |F (t, τ) - T t|

/-- Dyadic maximal deviation at scales at most `(1/2)^k`. -/
def cyl_ωh (F : ℝ × ℝ → ℝ) (H T : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ⨆ j : ℕ, cyl_ω F H T ((1 / 2) ^ (j + k)) t

lemma cyl_ω_measurable {F : ℝ × ℝ → ℝ} (hF : Measurable F) {H T : ℝ → ℝ} (hH : Measurable H)
    (hT : Measurable T) (r : ℝ) : Measurable (cyl_ω F H T r) :=
  measurable_const.mul (cyl_measurable_intervalIntegral (G := fun p => |F p - T p.1|)
    (continuous_abs.measurable.comp (hF.sub (hT.comp measurable_fst))) hH (hH.add_const r))

lemma cyl_ω_nonneg (F : ℝ × ℝ → ℝ) (H T : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 ≤ cyl_ω F H T r t :=
  mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _)

lemma cyl_ω_le {F : ℝ × ℝ → ℝ} {C : ℝ} (hC : ∀ p, |F p| ≤ C) (H : ℝ → ℝ) {T : ℝ → ℝ}
    (hTC : ∀ t, |T t| ≤ C) {r : ℝ} (hr : 0 < r) (t : ℝ) : cyl_ω F H T r t ≤ 2 * C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := H t) (b := H t + r)
    (C := 2 * C) (f := fun τ => |F (t, τ) - T t|) (fun τ _ => by
      rw [Real.norm_eq_abs, abs_abs]
      have h1 := abs_le.mp (hC (t, τ))
      have h2 := abs_le.mp (hTC t)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hr] at h
  have h' : ∫ τ in H t..H t + r, |F (t, τ) - T t| ≤ 2 * C * r := (le_abs_self _).trans h
  unfold cyl_ω
  calc 1 / r * ∫ τ in H t..H t + r, |F (t, τ) - T t| ≤ 1 / r * (2 * C * r) := by gcongr
    _ = 2 * C := by field_simp

lemma cyl_ω_mono {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    (H T : ℝ → ℝ) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r) (t : ℝ) :
    cyl_ω F H T r t ≤ 2 * cyl_ω F H T s t := by
  have hs0 : 0 < s := by linarith
  have hI : ∫ τ in H t..H t + r, |F (t, τ) - T t| ≤ ∫ τ in H t..H t + s, |F (t, τ) - T t| :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (ae_of_all _ fun τ => abs_nonneg _) (cyl_ii_slice hF hC t (T t) _ _)
  have hI0 : 0 ≤ ∫ τ in H t..H t + s, |F (t, τ) - T t| :=
    intervalIntegral.integral_nonneg (by linarith) (fun τ _ => abs_nonneg _)
  unfold cyl_ω
  calc 1 / r * ∫ τ in H t..H t + r, |F (t, τ) - T t|
      ≤ 1 / r * ∫ τ in H t..H t + s, |F (t, τ) - T t| := by gcongr
    _ ≤ 2 / s * ∫ τ in H t..H t + s, |F (t, τ) - T t| := by
        have hrs' : 1 / r ≤ 2 / s := by
          rw [div_le_div_iff₀ hr hs0]
          linarith
        exact mul_le_mul_of_nonneg_right hrs' hI0
    _ = 2 * (1 / s * ∫ τ in H t..H t + s, |F (t, τ) - T t|) := by ring

lemma cyl_ω_bddAbove {F : ℝ × ℝ → ℝ} {C : ℝ} (hC : ∀ p, |F p| ≤ C) (H : ℝ → ℝ) {T : ℝ → ℝ}
    (hTC : ∀ t, |T t| ≤ C) (k : ℕ) (t : ℝ) :
    BddAbove (Set.range fun j : ℕ => cyl_ω F H T ((1 / 2) ^ (j + k)) t) := by
  refine ⟨2 * C, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact cyl_ω_le hC H hTC (by positivity) t

lemma cyl_ωh_measurable {F : ℝ × ℝ → ℝ} (hF : Measurable F) {H T : ℝ → ℝ} (hH : Measurable H)
    (hT : Measurable T) (k : ℕ) : Measurable (cyl_ωh F H T k) :=
  Measurable.iSup fun _ => cyl_ω_measurable hF hH hT _

lemma cyl_ωh_nonneg {F : ℝ × ℝ → ℝ} {C : ℝ} (hC : ∀ p, |F p| ≤ C) (H : ℝ → ℝ) {T : ℝ → ℝ}
    (hTC : ∀ t, |T t| ≤ C) (k : ℕ) (t : ℝ) : 0 ≤ cyl_ωh F H T k t :=
  le_ciSup_of_le (cyl_ω_bddAbove hC H hTC k t) 0 (cyl_ω_nonneg F H T (by positivity) t)

lemma cyl_ωh_le {F : ℝ × ℝ → ℝ} {C : ℝ} (hC : ∀ p, |F p| ≤ C) (H : ℝ → ℝ) {T : ℝ → ℝ}
    (hTC : ∀ t, |T t| ≤ C) (k : ℕ) (t : ℝ) : cyl_ωh F H T k t ≤ 2 * C :=
  ciSup_le fun _ => cyl_ω_le hC H hTC (by positivity) t

lemma cyl_ωh_abs_le {F : ℝ × ℝ → ℝ} {C : ℝ} (hC : ∀ p, |F p| ≤ C) (H : ℝ → ℝ) {T : ℝ → ℝ}
    (hTC : ∀ t, |T t| ≤ C) (k : ℕ) (t : ℝ) : |cyl_ωh F H T k t| ≤ 2 * C := by
  rw [abs_of_nonneg (cyl_ωh_nonneg hC H hTC k t)]
  exact cyl_ωh_le hC H hTC k t

/-- Key comparison: at scales `r ≤ (1/2)^k` the deviation is controlled by the dyadic
maximal deviation. -/
lemma cyl_ω_le_cyl_ωh {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    (H : ℝ → ℝ) {T : ℝ → ℝ} (hTC : ∀ t, |T t| ≤ C) {k : ℕ} {r : ℝ} (hr : 0 < r)
    (hrk : r ≤ (1 / 2) ^ k) (t : ℝ) : cyl_ω F H T r t ≤ 2 * cyl_ωh F H T k t := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := (1 / 2 : ℝ) ^ k / r) (y := 2)
    (by rw [le_div_iff₀ hr]; linarith) (by norm_num)
  have hpow : (1 / 2 : ℝ) ^ (n + k) * 2 ^ n = (1 / 2) ^ k := by
    rw [pow_add, mul_comm ((1 / 2 : ℝ) ^ n), mul_assoc, ← mul_pow]
    norm_num
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hrs : r ≤ (1 / 2) ^ (n + k) := by
    rw [le_div_iff₀ hr] at hn1
    refine le_of_mul_le_mul_right ?_ h2n
    rw [hpow]
    linarith
  have hs : (1 / 2 : ℝ) ^ (n + k) ≤ 2 * r := by
    rw [div_lt_iff₀ hr, pow_succ] at hn2
    refine le_of_mul_le_mul_right ?_ h2n
    rw [hpow]
    nlinarith
  calc cyl_ω F H T r t ≤ 2 * cyl_ω F H T ((1 / 2) ^ (n + k)) t :=
        cyl_ω_mono hF hC H T hr hrs hs t
    _ ≤ 2 * cyl_ωh F H T k t := by
        gcongr
        exact le_ciSup (cyl_ω_bddAbove hC H hTC k t) n

/-- At a point with a right averaged limit equal to `T t`, the dyadic maximal deviation tends
to zero. -/
lemma cyl_ωh_tendsto {F : ℝ × ℝ → ℝ} {C : ℝ} (hC : ∀ p, |F p| ≤ C) {H T : ℝ → ℝ}
    (hTC : ∀ t, |T t| ≤ C) {t : ℝ} (h : RightLim (fun τ => F (t, τ)) (H t) (T t)) :
    Tendsto (fun k => cyl_ωh F H T k t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun n => Set.mem_Ioi.2 (by positivity)⟩
  have hseq : Tendsto (fun n : ℕ => cyl_ω F H T ((1 / 2) ^ n) t) atTop (𝓝 0) := h.comp h1
  rw [Metric.tendsto_atTop] at hseq ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hseq (ε / 2) (by linarith)
  refine ⟨N, fun k hk => ?_⟩
  have hle : cyl_ωh F H T k t ≤ ε / 2 := ciSup_le fun j => by
    have := hN (j + k) (by omega)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cyl_ωh_nonneg hC H hTC k t)]
  linarith

/-! ### The cylinder estimate -/

lemma cyl_devUp_nonneg (F : ℝ × ℝ → ℝ) (H : ℝ → ℝ) (t₀ T : ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ cylDevUp F H t₀ T r :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun _ _ =>
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _)

/-- The cylinder deviation at a scale `r ≤ (1/2)^k` is bounded by averages of the dyadic
maximal deviation and of the oscillation of the trace candidate. -/
lemma cyl_up_bound {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    {H : ℝ → ℝ} (hH : Measurable H) {T : ℝ → ℝ} (hT : Measurable T) (hTC : ∀ t, |T t| ≤ C)
    {k : ℕ} {t₀ r : ℝ} (hr : 0 < r) (hrk : r ≤ (1 / 2) ^ k) :
    cylDevUp F H t₀ (T t₀) r ≤
      4 * ((1 / (2 * r)) * ∫ t in t₀ - r..t₀ + r, cyl_ωh F H T k t) +
        2 * ((1 / (2 * r)) * ∫ t in t₀ - r..t₀ + r, |T t - T t₀|) := by
  have hpt : ∀ t, ∫ τ in H t..H t + r, |F (t, τ) - T t₀| ≤
      r * (2 * cyl_ωh F H T k t + |T t - T t₀|) := by
    intro t
    have h1 : ∫ τ in H t..H t + r, |F (t, τ) - T t₀| ≤
        ∫ τ in H t..H t + r, (|F (t, τ) - T t| + |T t - T t₀|) :=
      intervalIntegral.integral_mono_on (by linarith) (cyl_ii_slice hF hC t _ _ _)
        ((cyl_ii_slice hF hC t _ _ _).add intervalIntegrable_const)
        (fun τ _ => abs_sub_le _ _ _)
    have h2 : ∫ τ in H t..H t + r, (|F (t, τ) - T t| + |T t - T t₀|) =
        r * cyl_ω F H T r t + r * |T t - T t₀| := by
      rw [intervalIntegral.integral_add (cyl_ii_slice hF hC t _ _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      unfold cyl_ω
      field_simp
      ring
    have h3 := cyl_ω_le_cyl_ωh hF hC H hTC hr hrk t
    calc ∫ τ in H t..H t + r, |F (t, τ) - T t₀|
        ≤ ∫ τ in H t..H t + r, (|F (t, τ) - T t| + |T t - T t₀|) := h1
      _ = r * cyl_ω F H T r t + r * |T t - T t₀| := h2
      _ ≤ r * (2 * cyl_ωh F H T k t) + r * |T t - T t₀| := by gcongr
      _ = r * (2 * cyl_ωh F H T k t + |T t - T t₀|) := by ring
  have hint_ωh : IntervalIntegrable (cyl_ωh F H T k) volume (t₀ - r) (t₀ + r) :=
    cyl_intervalIntegrable (cyl_ωh_measurable hF hH hT k) (cyl_ωh_abs_le hC H hTC k) _ _
  have hint_T : IntervalIntegrable (fun t => |T t - T t₀|) volume (t₀ - r) (t₀ + r) := by
    refine cyl_intervalIntegrable (f := fun t => |T t - T t₀|) (M := 2 * C)
      (continuous_abs.measurable.comp (hT.sub_const _)) (fun t => ?_) _ _
    show |(|T t - T t₀|)| ≤ 2 * C
    rw [abs_abs]
    have h1 := abs_le.mp (hTC t)
    have h2 := abs_le.mp (hTC t₀)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hint_I : IntervalIntegrable (fun t => ∫ τ in H t..H t + r, |F (t, τ) - T t₀|) volume
      (t₀ - r) (t₀ + r) := by
    refine cyl_intervalIntegrable (M := (C + |T t₀|) * r)
      (cyl_measurable_intervalIntegral (G := fun p => |F p - T t₀|)
        (continuous_abs.measurable.comp (hF.sub_const _)) hH (hH.add_const r)) (fun t => ?_) _ _
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := H t) (b := H t + r)
      (C := C + |T t₀|) (f := fun τ => |F (t, τ) - T t₀|) (fun τ _ => by
        rw [Real.norm_eq_abs, abs_abs]
        have h1 := abs_le.mp (hC (t, τ))
        have h2 := le_abs_self (T t₀)
        have h3 := neg_abs_le (T t₀)
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2])
    rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hr] at h
    exact h
  have hout : ∫ t in t₀ - r..t₀ + r, ∫ τ in H t..H t + r, |F (t, τ) - T t₀| ≤
      ∫ t in t₀ - r..t₀ + r, r * (2 * cyl_ωh F H T k t + |T t - T t₀|) :=
    intervalIntegral.integral_mono_on (by linarith) hint_I
      (((hint_ωh.const_mul 2).add hint_T).const_mul r) (fun t _ => hpt t)
  have heq : ∫ t in t₀ - r..t₀ + r, r * (2 * cyl_ωh F H T k t + |T t - T t₀|) =
      r * (2 * (∫ t in t₀ - r..t₀ + r, cyl_ωh F H T k t) +
        ∫ t in t₀ - r..t₀ + r, |T t - T t₀|) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint_ωh.const_mul 2) hint_T,
      intervalIntegral.integral_const_mul]
  rw [heq] at hout
  unfold cylDevUp
  calc 1 / r ^ 2 * ∫ t in t₀ - r..t₀ + r, ∫ τ in H t..H t + r, |F (t, τ) - T t₀|
      ≤ 1 / r ^ 2 * (r * (2 * (∫ t in t₀ - r..t₀ + r, cyl_ωh F H T k t) +
          ∫ t in t₀ - r..t₀ + r, |T t - T t₀|)) := by gcongr
    _ = 4 * ((1 / (2 * r)) * ∫ t in t₀ - r..t₀ + r, cyl_ωh F H T k t) +
        2 * ((1 / (2 * r)) * ∫ t in t₀ - r..t₀ + r, |T t - T t₀|) := by
      generalize (∫ t in t₀ - r..t₀ + r, cyl_ωh F H T k t) = A
      generalize (∫ t in t₀ - r..t₀ + r, |T t - T t₀|) = B
      field_simp
      ring

/-- Core: with a bounded measurable trace candidate `T`, at almost every `t₀` where the slice
has right averaged limit `T t₀`, the upper cylinder deviation tends to zero. -/
lemma cyl_up_core {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    {H : ℝ → ℝ} (hH : Measurable H) {T : ℝ → ℝ} (hT : Measurable T) (hTC : ∀ t, |T t| ≤ C) :
    ∀ᵐ t₀ ∂(volume : Measure ℝ), RightLim (fun τ => F (t₀, τ)) (H t₀) (T t₀) →
      Tendsto (cylDevUp F H t₀ (T t₀)) (𝓝[>] 0) (𝓝 0) := by
  have hLT := cyl_ae_tendsto_avg_abs_sub (cyl_locallyIntegrable hT hTC)
  have hLω : ∀ᵐ x ∂(volume : Measure ℝ), ∀ k : ℕ,
      Tendsto (fun r => (1 / (2 * r)) * ∫ y in x - r..x + r, cyl_ωh F H T k y) (𝓝[>] 0)
        (𝓝 (cyl_ωh F H T k x)) :=
    ae_all_iff.2 fun k =>
      cyl_ae_tendsto_avg (cyl_locallyIntegrable (cyl_ωh_measurable hF hH hT k)
        (cyl_ωh_abs_le hC H hTC k))
  filter_upwards [hLT, hLω] with t₀ hT₀ hω₀ hR
  have hωt := cyl_ωh_tendsto hC hTC hR
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun ε hε => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact ha.trans_le (cyl_devUp_nonneg F H t₀ (T t₀) hr)
  · obtain ⟨k, hk⟩ := (hωt.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 8 by linarith))).exists
    have hlim : Tendsto (fun r =>
        4 * ((1 / (2 * r)) * ∫ t in t₀ - r..t₀ + r, cyl_ωh F H T k t) +
          2 * ((1 / (2 * r)) * ∫ t in t₀ - r..t₀ + r, |T t - T t₀|)) (𝓝[>] 0)
        (𝓝 (4 * cyl_ωh F H T k t₀ + 2 * 0)) :=
      ((hω₀ k).const_mul 4).add (hT₀.const_mul 2)
    have hev := hlim.eventually
      (gt_mem_nhds (show 4 * cyl_ωh F H T k t₀ + 2 * 0 < ε by linarith))
    have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ (1 / 2) ^ k := by
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < (1 / 2) ^ k by positivity)] with r hr
      exact hr.2
    filter_upwards [hev, hsmall, self_mem_nhdsWithin] with r h1 h2 (h3 : 0 < r)
    exact (cyl_up_bound hF hC hH hT hTC h3 h2).trans_lt h1

/-- Upper cylinder traces at almost every point with a right averaged slice limit. -/
lemma cyl_up {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    {H : ℝ → ℝ} (hH : Measurable H) :
    ∀ᵐ t₀ ∂(volume : Measure ℝ), (∃ ℓ, RightLim (fun τ => F (t₀, τ)) (H t₀) ℓ) →
      ∃ T₁, Tendsto (cylDevUp F H t₀ T₁) (𝓝[>] 0) (𝓝 0) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (0, 0))
  filter_upwards [cyl_up_core hF hC hH (cyl_T_measurable hF hH C) (cyl_T_abs_le F H hC0)]
    with t₀ h hex
  obtain ⟨ℓ, hℓ⟩ := hex
  refine ⟨cyl_T F H C t₀, h ?_⟩
  rw [cyl_T_eq hF hC hℓ]
  exact hℓ

/-! ### Reflection `τ ↦ -τ` -/

lemma cyl_rightLim_of_leftLim {F : ℝ × ℝ → ℝ} {H : ℝ → ℝ} {t ℓ : ℝ}
    (h : LeftLim (fun τ => F (t, τ)) (H t) ℓ) :
    RightLim (fun τ => (fun p : ℝ × ℝ => F (p.1, -p.2)) (t, τ)) ((fun t => -H t) t) ℓ := by
  unfold LeftLim at h
  unfold RightLim
  refine h.congr fun r => ?_
  have := intervalIntegral.integral_comp_neg (a := -H t) (b := -H t + r)
    (fun s => |F (t, s) - ℓ|)
  simp only at this ⊢
  rw [this]
  congr 2 <;> ring

lemma cyl_cylDevDown_eq (F : ℝ × ℝ → ℝ) (H : ℝ → ℝ) (t₀ T r : ℝ) :
    cylDevDown F H t₀ T r =
      cylDevUp (fun p : ℝ × ℝ => F (p.1, -p.2)) (fun t => -H t) t₀ T r := by
  unfold cylDevDown cylDevUp
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have := intervalIntegral.integral_comp_neg (a := -H t) (b := -H t + r)
    (fun s => |F (t, s) - T|)
  simp only at this ⊢
  rw [this]
  congr 1 <;> ring

/-! ### Main theorem -/

theorem ae_cylinder_traces {F : ℝ × ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C)
    {H : ℝ → ℝ} (hH : Measurable H) {t₁ t₂ : ℝ}
    (hslice : ∀ᵐ t ∂(volume.restrict (Ioo t₁ t₂)),
      (∃ ℓ, RightLim (fun τ => F (t, τ)) (H t) ℓ) ∧ (∃ ℓ, LeftLim (fun τ => F (t, τ)) (H t) ℓ)) :
    ∀ᵐ t₀ ∂(volume.restrict (Ioo t₁ t₂)), ∃ T₁ T₂,
      Tendsto (cylDevUp F H t₀ T₁) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (cylDevDown F H t₀ T₂) (𝓝[>] 0) (𝓝 0) := by
  have hup := cyl_up hF hC hH
  have hdown := cyl_up (F := fun p : ℝ × ℝ => F (p.1, -p.2))
    (hF.comp (measurable_fst.prodMk measurable_snd.neg)) (fun p => hC _) hH.neg
  filter_upwards [hslice, ae_restrict_of_ae hup, ae_restrict_of_ae hdown] with t₀ hs hu hd
  obtain ⟨T₁, h₁⟩ := hu hs.1
  obtain ⟨T₂, h₂⟩ := hd (by
    obtain ⟨ℓ, hℓ⟩ := hs.2
    exact ⟨ℓ, cyl_rightLim_of_leftLim hℓ⟩)
  refine ⟨T₁, T₂, h₁, ?_⟩
  have heq : cylDevDown F H t₀ T₂ =
      cylDevUp (fun p : ℝ × ℝ => F (p.1, -p.2)) (fun t => -H t) t₀ T₂ :=
    funext fun r => cyl_cylDevDown_eq F H t₀ T₂ r
  rw [heq]
  exact h₂

end Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces
