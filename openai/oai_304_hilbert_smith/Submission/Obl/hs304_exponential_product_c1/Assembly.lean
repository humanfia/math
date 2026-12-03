import Submission.Obl.hs304_exponential_product_c1.Adjoint

set_option linter.unusedSectionVars false

/-!
# From the first variation of the exponential chart to `C¹` multiplication

Write `m x y = e.symm (e x * e y)` for multiplication in exponential coordinates. Suppose that
for `y` near `0` the right translation `z ↦ m z (-y)` has a derivative `Φ y` at `z = y` (the
first variation of the exponential map, right trivialized), and that `Φ` is continuous. Then
`m` is `C¹` near `(0, 0)`:

* `Φ 0 = 1`, so `Φ y` is invertible for `y` near `0`;
* `q ↦ m q p` is a local inverse of `z ↦ m z (-p)`, so it has derivative `(Φ p)⁻¹` at `0`;
* near `(x, y)`, `m x' y' = m (m (m x' (-x)) (Ad (e x) (m y' (-y)))) (m x y)`, and the
  chain rule (with the derivative `(u, v) ↦ u + v` of `m` at `(0, 0)`) gives
  `D m (x, y) = (Φ (m x y))⁻¹ ∘ (Φ x ∘ fst + Ad (e x) ∘ Φ y ∘ snd)`, continuous in `(x, y)`.
-/

namespace Submission.Obl.hs304_exponential_product_c1

open Filter Topology Asymptotics Metric

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A bilinear error estimate gives the addition map as the derivative at zero.

Adapted from this tree's obligation o038, branch `x0120`,
`Submission/Obl/hs304_smooth_identity_chart/FirstDerivative.lean` (session x0120's code). -/
lemma hasFDerivAt_of_bilinear_error (m : E × E → E) (r B : ℝ)
    (hr : 0 < r) (hB : 0 ≤ B)
    (herror : ∀ v w : E, ‖v‖ < r → ‖w‖ < r →
      ‖m (v, w) - (v + w)‖ ≤ B * ‖v‖ * ‖w‖) :
    HasFDerivAt m (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) 0 := by
  have hbig : (fun p : E × E => m p - (p.1 + p.2)) =O[𝓝 0]
      (fun p : E × E => ‖p - 0‖ ^ 2) := by
    apply IsBigO.of_bound B
    filter_upwards [Metric.ball_mem_nhds (0 : E × E) hr] with p hp
    have hp' : ‖p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    have hv : ‖p.1‖ < r := (norm_fst_le p).trans_lt hp'
    have hw : ‖p.2‖ < r := (norm_snd_le p).trans_lt hp'
    simp only [sub_zero, norm_pow, Real.norm_eq_abs, abs_norm]
    calc
      ‖m p - (p.1 + p.2)‖ ≤ B * ‖p.1‖ * ‖p.2‖ := herror p.1 p.2 hv hw
      _ ≤ B * ‖p‖ * ‖p‖ := by
        gcongr
        · exact norm_fst_le p
        · exact norm_snd_le p
      _ = B * ‖p‖ ^ 2 := by ring
  have herr : HasFDerivAt (fun p : E × E => m p - (p.1 + p.2))
      (0 : E × E →L[ℝ] E) 0 := hbig.hasFDerivAt (by decide)
  have hadd := (ContinuousLinearMap.fst ℝ E E +
    ContinuousLinearMap.snd ℝ E E).hasFDerivAt (x := (0 : E × E))
  have h := hadd.add herr
  convert h using 1
  · ext p
    change m p = (p.1 + p.2) + (m p - (p.1 + p.2))
    abel
  · simp

/-- A function continuous at `x` with value `0` there is eventually small. -/
lemma eventually_norm_lt_of_continuousAt {X : Type*} [TopologicalSpace X] {f : X → E} {x : X}
    (hf : ContinuousAt f x) (h0 : f x = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ q in 𝓝 x, ‖f q‖ < r := by
  have h := hf.eventually_mem (Metric.ball_mem_nhds (f x) hr)
  filter_upwards [h] with q hq
  simpa [h0, Metric.mem_ball, dist_eq_norm] using hq

/-- The quantitative exponential chart assumptions of the obligation. -/
structure ExpChart (d : OneParameterSystem E G) where
  e : OpenPartialHomeomorph E G
  r : ℝ
  B : ℝ
  chart_eq : ∀ v ∈ e.source, e v = d.curve v 1
  r_pos : 0 < r
  ball_subset : Metric.ball (0 : E) r ⊆ e.source
  B_nonneg : 0 ≤ B
  prod : ∀ v w : E, ‖v‖ < r → ‖w‖ < r →
    e v * e w ∈ e.target ∧ ‖e.symm (e v * e w) - (v + w)‖ ≤ B * ‖v‖ * ‖w‖

namespace ExpChart

variable {d : OneParameterSystem E G} (c : ExpChart d)

/-- Multiplication in exponential coordinates. -/
def mul (x y : E) : E := c.e.symm (c.e x * c.e y)

lemma mem_source {v : E} (hv : ‖v‖ < c.r) : v ∈ c.e.source :=
  c.ball_subset (by simpa [Metric.mem_ball, dist_eq_norm] using hv)

lemma norm_zero_lt : ‖(0 : E)‖ < c.r := by simpa using c.r_pos

lemma e_zero : c.e 0 = 1 := by
  rw [c.chart_eq 0 (c.mem_source c.norm_zero_lt), d.zero_vector]

lemma symm_one : c.e.symm 1 = 0 := by
  rw [← c.e_zero, c.e.left_inv (c.mem_source c.norm_zero_lt)]

lemma e_neg {v : E} (hv : ‖v‖ < c.r) : c.e (-v) = (c.e v)⁻¹ := by
  rw [c.chart_eq _ (c.mem_source (by rwa [norm_neg])), c.chart_eq _ (c.mem_source hv),
    d.curve_neg_vector]

lemma mul_mem_source {v w : E} (hv : ‖v‖ < c.r) (hw : ‖w‖ < c.r) :
    c.mul v w ∈ c.e.source :=
  c.e.map_target (c.prod v w hv hw).1

lemma e_mul {v w : E} (hv : ‖v‖ < c.r) (hw : ‖w‖ < c.r) :
    c.e (c.mul v w) = c.e v * c.e w :=
  c.e.right_inv (c.prod v w hv hw).1

lemma norm_mul_sub_le {v w : E} (hv : ‖v‖ < c.r) (hw : ‖w‖ < c.r) :
    ‖c.mul v w - (v + w)‖ ≤ c.B * ‖v‖ * ‖w‖ := (c.prod v w hv hw).2

lemma norm_mul_le {v w : E} (hv : ‖v‖ < c.r) (hw : ‖w‖ < c.r) :
    ‖c.mul v w‖ ≤ ‖v‖ + ‖w‖ + c.B * ‖v‖ * ‖w‖ := by
  have h1 := c.norm_mul_sub_le hv hw
  have h2 : ‖c.mul v w‖ ≤ ‖v + w‖ + ‖c.mul v w - (v + w)‖ := by
    simpa using norm_add_le (v + w) (c.mul v w - (v + w))
  have h3 := norm_add_le v w
  linarith

lemma mul_zero {v : E} (hv : v ∈ c.e.source) : c.mul v 0 = v := by
  simp [mul, c.e_zero, c.e.left_inv hv]

lemma zero_mul {v : E} (hv : v ∈ c.e.source) : c.mul 0 v = v := by
  simp [mul, c.e_zero, c.e.left_inv hv]

lemma mul_neg_self {v : E} (hv : ‖v‖ < c.r) : c.mul v (-v) = 0 := by
  rw [mul, c.e_neg hv, mul_inv_cancel, c.symm_one]

lemma continuousOn_e : ContinuousOn c.e (Metric.ball 0 c.r) :=
  c.e.continuousOn.mono c.ball_subset

lemma continuousOn_mul :
    ContinuousOn (fun p : E × E => c.mul p.1 p.2) (Metric.ball 0 c.r ×ˢ Metric.ball 0 c.r) := by
  have h1 : ContinuousOn (fun p : E × E => c.e p.1 * c.e p.2)
      (Metric.ball 0 c.r ×ˢ Metric.ball 0 c.r) :=
    (c.continuousOn_e.comp continuousOn_fst (fun p hp => hp.1)).mul
      (c.continuousOn_e.comp continuousOn_snd (fun p hp => hp.2))
  refine c.e.continuousOn_symm.comp h1 ?_
  intro p hp
  have hp1 : ‖p.1‖ < c.r := by simpa [Metric.mem_ball, dist_eq_norm] using hp.1
  have hp2 : ‖p.2‖ < c.r := by simpa [Metric.mem_ball, dist_eq_norm] using hp.2
  exact (c.prod p.1 p.2 hp1 hp2).1

lemma continuousAt_mul {x y : E} (hx : ‖x‖ < c.r) (hy : ‖y‖ < c.r) :
    ContinuousAt (fun p : E × E => c.mul p.1 p.2) (x, y) := by
  apply c.continuousOn_mul.continuousAt
  apply prod_mem_nhds
  · exact Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  · exact Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hy)

/-- Conjugation in the chart is the adjoint action, as long as everything stays in the
source. -/
lemma e_conj [T2Space G] [FiniteDimensional ℝ E] (g : G) {v : E} (hv : v ∈ c.e.source)
    (hAv : d.conjugateCLM g v ∈ c.e.source) :
    c.e (d.conjugateCLM g v) = g * c.e v * g⁻¹ := by
  rw [c.chart_eq _ hAv, d.curve_conjugateCLM, c.chart_eq _ hv]

/-- `Φ 0 = 1`: at `y = 0`, the translation `z ↦ m z 0` is the identity near `0`. -/
lemma firstVariation_zero (Φ₀ : E →L[ℝ] E)
    (h : HasFDerivAt (fun z => c.mul z (-0)) Φ₀ 0) : Φ₀ = 1 := by
  have hid : HasFDerivAt (fun z => c.mul z (-0)) (ContinuousLinearMap.id ℝ E) 0 := by
    apply (hasFDerivAt_id (0 : E)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : E) c.r_pos] with z hz
    rw [neg_zero, c.mul_zero (c.mem_source (by simpa using hz))]
    rfl
  exact h.unique hid

/-- Right translation `q ↦ m q p` has derivative `(Φ p)⁻¹` at `0`, by the local inverse
theorem applied to `z ↦ m z (-p)`. -/
lemma hasFDerivAt_mul_right {p : E} (hp : ‖p‖ < c.r) (Φp : E →L[ℝ] E) (hunit : IsUnit Φp)
    (hΦp : HasFDerivAt (fun z => c.mul z (-p)) Φp p) :
    HasFDerivAt (fun q => c.mul q p) (Ring.inverse Φp) 0 := by
  obtain ⟨u, rfl⟩ := hunit
  have hpos : (0 : E) ∈ c.e.source := c.mem_source c.norm_zero_lt
  have hcontR : ContinuousAt (fun q => c.mul q p) 0 :=
    (c.continuousAt_mul c.norm_zero_lt hp).comp (f := fun q : E => (q, p))
      (continuous_id.prodMk continuous_const).continuousAt
  have hf : HasFDerivAt (fun z => c.mul z (-p))
      ((ContinuousLinearEquiv.ofUnit u : E ≃L[ℝ] E) : E →L[ℝ] E) ((fun q => c.mul q p) 0) := by
    show HasFDerivAt _ _ (c.mul 0 p)
    rw [c.zero_mul (c.mem_source hp)]
    exact hΦp
  have hfg : ∀ᶠ q in 𝓝 (0 : E), c.mul (c.mul q p) (-p) = q := by
    have h1 : ∀ᶠ q in 𝓝 (0 : E), ‖q‖ < c.r :=
      eventually_norm_lt_of_continuousAt continuousAt_id rfl c.r_pos
    have h2 : ∀ᶠ q in 𝓝 (0 : E), c.mul q p ∈ Metric.ball p (c.r - ‖p‖) := by
      apply hcontR.eventually_mem
      rw [c.zero_mul (c.mem_source hp)]
      exact Metric.ball_mem_nhds p (by linarith)
    filter_upwards [h1, h2] with q hq hqp
    have hqp' : ‖c.mul q p‖ < c.r := by
      have := norm_le_norm_add_norm_sub' (c.mul q p) p
      rw [Metric.mem_ball, dist_eq_norm] at hqp
      linarith [norm_sub_rev (c.mul q p) p]
    have hpn : ‖-p‖ < c.r := by rwa [norm_neg]
    rw [mul, c.e_mul hq hp, c.e_neg hp, mul_inv_cancel_right, c.e.left_inv (c.mem_source hq)]
  have h := HasFDerivAt.of_local_left_inverse hcontR hf hfg
  rw [Ring.inverse_unit]
  exact h


/-- The derivative of multiplication at `(x, y)`, in terms of the first variation `Φ`. -/
noncomputable def mulDeriv [T2Space G] [FiniteDimensional ℝ E] (Φ : E → E →L[ℝ] E) (x y : E) :
    E × E →L[ℝ] E :=
  (Ring.inverse (Φ (c.mul x y))).comp ((Φ x).comp (ContinuousLinearMap.fst ℝ E E) +
    ((d.conjugateCLM (c.e x)).comp (Φ y)).comp (ContinuousLinearMap.snd ℝ E E))

/-- The chain rule through `m x' y' = m (m (m x' (-x)) (Ad (e x) (m y' (-y)))) (m x y)`. -/
lemma hasFDerivAt_mul [T2Space G] [FiniteDimensional ℝ E] (Φ : E → E →L[ℝ] E) {x y : E}
    (hx : ‖x‖ < c.r) (hy : ‖y‖ < c.r) (hp : ‖c.mul x y‖ < c.r)
    (hΦx : HasFDerivAt (fun z => c.mul z (-x)) (Φ x) x)
    (hΦy : HasFDerivAt (fun z => c.mul z (-y)) (Φ y) y)
    (hΦp : HasFDerivAt (fun z => c.mul z (-(c.mul x y))) (Φ (c.mul x y)) (c.mul x y))
    (hunit : IsUnit (Φ (c.mul x y))) :
    HasFDerivAt (fun q : E × E => c.mul q.1 q.2) (c.mulDeriv Φ x y) (x, y) := by
  set p := c.mul x y with hp_def
  set A := d.conjugateCLM (c.e x) with hA_def
  have h0 : ‖(0 : E)‖ < c.r := c.norm_zero_lt
  -- the three pieces
  have hR : HasFDerivAt (fun q => c.mul q p) (Ring.inverse (Φ p)) 0 :=
    c.hasFDerivAt_mul_right hp (Φ p) hunit hΦp
  have hM : HasFDerivAt (fun q : E × E => c.mul q.1 q.2)
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) 0 :=
    hasFDerivAt_of_bilinear_error (fun q : E × E => c.mul q.1 q.2) c.r c.B c.r_pos c.B_nonneg
      (fun v w hv hw => c.norm_mul_sub_le hv hw)
  have hα : HasFDerivAt (fun q : E × E => c.mul q.1 (-x))
      ((Φ x).comp (ContinuousLinearMap.fst ℝ E E)) (x, y) :=
    HasFDerivAt.comp (x, y) (g := fun z => c.mul z (-x)) (f := Prod.fst) hΦx hasFDerivAt_fst
  have hβ : HasFDerivAt (fun q : E × E => A (c.mul q.2 (-y)))
      ((A.comp (Φ y)).comp (ContinuousLinearMap.snd ℝ E E)) (x, y) :=
    HasFDerivAt.comp (x, y) (g := fun z => A (c.mul z (-y))) (f := Prod.snd)
      (A.hasFDerivAt.comp y hΦy) hasFDerivAt_snd
  have hF := hα.prodMk hβ
  have hF0 : (fun q : E × E => (c.mul q.1 (-x), A (c.mul q.2 (-y)))) (x, y) = 0 := by
    simp only [c.mul_neg_self hx, c.mul_neg_self hy, map_zero]
    rfl
  have hM0 : (fun q : E × E => c.mul q.1 q.2) 0 = 0 := c.mul_zero (c.mem_source h0)
  rw [← hM0] at hR
  have hRM := hR.comp (0 : E × E) hM
  rw [← hF0] at hRM
  have hall := hRM.comp (x, y) hF
  -- the composite agrees with multiplication near `(x, y)`
  have hcα : ∀ᶠ q in 𝓝 (x, y), ‖c.mul q.1 (-x)‖ < c.r :=
    eventually_norm_lt_of_continuousAt hα.continuousAt (c.mul_neg_self hx) c.r_pos
  have hcβ : ∀ᶠ q in 𝓝 (x, y), ‖c.mul q.2 (-y)‖ < c.r := by
    have hc : ContinuousAt (fun q : E × E => c.mul q.2 (-y)) (x, y) :=
      ContinuousAt.comp (x := (x, y)) (g := fun z => c.mul z (-y)) (f := Prod.snd)
        hΦy.continuousAt continuous_snd.continuousAt
    exact eventually_norm_lt_of_continuousAt hc (c.mul_neg_self hy) c.r_pos
  have hcβ' : ∀ᶠ q in 𝓝 (x, y), ‖A (c.mul q.2 (-y))‖ < c.r :=
    eventually_norm_lt_of_continuousAt hβ.continuousAt
      (by simp only [c.mul_neg_self hy, map_zero]) c.r_pos
  have hcq : ∀ᶠ q in 𝓝 (x, y), ‖c.mul (c.mul q.1 (-x)) (A (c.mul q.2 (-y)))‖ < c.r := by
    have hc : ContinuousAt
        (fun q : E × E => c.mul (c.mul q.1 (-x)) (A (c.mul q.2 (-y)))) (x, y) :=
      hM.continuousAt.comp_of_eq hF.continuousAt hF0
    have hval : c.mul (c.mul x (-x)) (A (c.mul y (-y))) = 0 := by
      rw [c.mul_neg_self hx, c.mul_neg_self hy, map_zero]
      exact c.mul_zero (c.mem_source h0)
    exact eventually_norm_lt_of_continuousAt hc hval c.r_pos
  have hcx : ∀ᶠ q in 𝓝 (x, y), ‖q.1‖ < c.r :=
    (continuous_norm.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hx
  have hcy : ∀ᶠ q in 𝓝 (x, y), ‖q.2‖ < c.r :=
    (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const hy
  have hxn : ‖-x‖ < c.r := by rwa [norm_neg]
  have hyn : ‖-y‖ < c.r := by rwa [norm_neg]
  refine (hall.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [hcα, hcβ, hcβ', hcq, hcx, hcy] with q h1 h2 h3 h4 h5 h6
    simp only [Function.comp_apply]
    change c.mul q.1 q.2 = c.e.symm (c.e (c.mul (c.mul q.1 (-x)) (A (c.mul q.2 (-y)))) * c.e p)
    rw [c.e_mul h1 h3, c.e_mul h5 hxn, hA_def, c.e_conj _ (c.mem_source h2) (c.mem_source h3),
      c.e_mul h6 hyn, c.e_neg hx, c.e_neg hy, hp_def, c.e_mul hx hy, mul]
    congr 1
    group
  · ext v
    · simp [mulDeriv, hA_def, hp_def]
    · simp [mulDeriv, hA_def, hp_def]

/-- Assembly: a continuous first variation `Φ` of the exponential chart near `0` makes
multiplication `C¹` on a small product ball. -/
theorem exists_contDiffOn_mul_of_firstVariation [T2Space G] [FiniteDimensional ℝ E]
    (ρ : ℝ) (hρ : 0 < ρ) (Φ : E → E →L[ℝ] E) (hΦc : ContinuousOn Φ (Metric.ball 0 ρ))
    (hΦd : ∀ y ∈ Metric.ball (0 : E) ρ, HasFDerivAt (fun z => c.mul z (-y)) (Φ y) y) :
    ∃ s, 0 < s ∧ s ≤ c.r ∧ ContDiffOn ℝ 1 (fun p : E × E => c.mul p.1 p.2)
      (Metric.ball 0 s ×ˢ Metric.ball 0 s) := by
  have hΦ0 : Φ 0 = 1 := c.firstVariation_zero (Φ 0) (hΦd 0 (Metric.mem_ball_self hρ))
  -- `Φ y` is invertible near `0`
  have hunit_nhds : ∀ᶠ y in 𝓝 (0 : E), IsUnit (Φ y) := by
    have hcont : ContinuousAt Φ 0 := hΦc.continuousAt (Metric.ball_mem_nhds 0 hρ)
    have h1 : IsUnit (Φ 0) := by rw [hΦ0]; exact isUnit_one
    exact hcont.eventually_mem (Units.isOpen.mem_nhds h1)
  obtain ⟨ρ₁, hρ₁, hρ₁sub⟩ := Metric.eventually_nhds_iff_ball.mp hunit_nhds
  set σ := min (min ρ ρ₁) c.r with hσ_def
  have hσ : 0 < σ := lt_min (lt_min hρ hρ₁) c.r_pos
  have hσρ : σ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hσρ₁ : σ ≤ ρ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hσr : σ ≤ c.r := min_le_right _ _
  set s := min (σ / 4) (1 / (c.B + 1)) with hs_def
  have hB := c.B_nonneg
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hsσ : s ≤ σ / 4 := min_le_left _ _
  have hsB : c.B * s ≤ 1 := by
    have : s ≤ 1 / (c.B + 1) := min_le_right _ _
    calc c.B * s ≤ c.B * (1 / (c.B + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hball_r : ∀ v : E, v ∈ Metric.ball (0 : E) s → ‖v‖ < c.r := by
    intro v hv
    have : ‖v‖ < s := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    linarith
  have hball_σ : ∀ v : E, ‖v‖ < σ → v ∈ Metric.ball (0 : E) ρ ∧ v ∈ Metric.ball (0 : E) ρ₁ := by
    intro v hv
    constructor <;> simp only [Metric.mem_ball, dist_eq_norm, sub_zero] <;> linarith
  have hsmall : ∀ v : E, v ∈ Metric.ball (0 : E) s → ‖v‖ < σ := by
    intro v hv
    have : ‖v‖ < s := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    linarith
  -- products of small elements stay in the good ball
  have hprod_small : ∀ q ∈ Metric.ball (0 : E) s ×ˢ Metric.ball (0 : E) s,
      ‖c.mul q.1 q.2‖ < σ := by
    intro q hq
    have h1 : ‖q.1‖ < s := by simpa [Metric.mem_ball, dist_eq_norm] using hq.1
    have h2 : ‖q.2‖ < s := by simpa [Metric.mem_ball, dist_eq_norm] using hq.2
    have h := c.norm_mul_le (hball_r _ hq.1) (hball_r _ hq.2)
    have h3 : c.B * ‖q.1‖ * ‖q.2‖ ≤ ‖q.2‖ := by
      have : c.B * ‖q.1‖ ≤ 1 := by
        calc c.B * ‖q.1‖ ≤ c.B * s := by gcongr
          _ ≤ 1 := hsB
      nlinarith [norm_nonneg q.2]
    linarith
  have hderiv : ∀ q ∈ Metric.ball (0 : E) s ×ˢ Metric.ball (0 : E) s,
      HasFDerivAt (fun q : E × E => c.mul q.1 q.2) (c.mulDeriv Φ q.1 q.2) q := by
    intro q hq
    have hp := hprod_small q hq
    exact c.hasFDerivAt_mul Φ (hball_r _ hq.1) (hball_r _ hq.2) (by linarith)
      (hΦd _ (hball_σ _ (hsmall _ hq.1)).1) (hΦd _ (hball_σ _ (hsmall _ hq.2)).1)
      (hΦd _ (hball_σ _ hp).1) (hρ₁sub _ (hball_σ _ hp).2)
  -- continuity of the derivative
  have hcontD : ContinuousOn (fun q : E × E => c.mulDeriv Φ q.1 q.2)
      (Metric.ball (0 : E) s ×ˢ Metric.ball (0 : E) s) := by
    have hΦ1 : ContinuousOn (fun q : E × E => Φ q.1)
        (Metric.ball (0 : E) s ×ˢ Metric.ball (0 : E) s) :=
      hΦc.comp continuousOn_fst (fun q hq => (hball_σ _ (hsmall _ hq.1)).1)
    have hΦ2 : ContinuousOn (fun q : E × E => Φ q.2)
        (Metric.ball (0 : E) s ×ˢ Metric.ball (0 : E) s) :=
      hΦc.comp continuousOn_snd (fun q hq => (hball_σ _ (hsmall _ hq.2)).1)
    have hAd : ContinuousOn (fun q : E × E => d.conjugateCLM (c.e q.1))
        (Metric.ball (0 : E) s ×ˢ Metric.ball (0 : E) s) :=
      (d.continuous_conjugateCLM c.e c.chart_eq c.r c.r_pos c.ball_subset).comp_continuousOn
        (c.continuousOn_e.comp continuousOn_fst (fun q hq => by
          simpa [Metric.mem_ball, dist_eq_norm] using hball_r _ hq.1))
    have hmulc : ContinuousOn (fun q : E × E => c.mul q.1 q.2)
        (Metric.ball (0 : E) s ×ˢ Metric.ball (0 : E) s) :=
      c.continuousOn_mul.mono (fun q hq => ⟨by
        simpa [Metric.mem_ball, dist_eq_norm] using hball_r _ hq.1, by
        simpa [Metric.mem_ball, dist_eq_norm] using hball_r _ hq.2⟩)
    have hΦm : ContinuousOn (fun q : E × E => Φ (c.mul q.1 q.2))
        (Metric.ball (0 : E) s ×ˢ Metric.ball (0 : E) s) :=
      hΦc.comp hmulc (fun q hq => (hball_σ _ (hprod_small q hq)).1)
    have hinv : ContinuousOn (fun q : E × E => Ring.inverse (Φ (c.mul q.1 q.2)))
        (Metric.ball (0 : E) s ×ˢ Metric.ball (0 : E) s) := by
      intro q hq
      have hu : IsUnit (Φ (c.mul q.1 q.2)) := hρ₁sub _ (hball_σ _ (hprod_small q hq)).2
      have hc := NormedRing.inverse_continuousAt hu.unit
      rw [hu.unit_spec] at hc
      exact hc.comp_continuousWithinAt (f := fun q : E × E => Φ (c.mul q.1 q.2)) (hΦm q hq)
    exact hinv.clm_comp ((hΦ1.clm_comp continuousOn_const).add
      ((hAd.clm_comp hΦ2).clm_comp continuousOn_const))
  -- conclusion
  refine ⟨s, hs, by linarith, ?_⟩
  have hopen : IsOpen (Metric.ball (0 : E) s ×ˢ Metric.ball (0 : E) s) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨fun q hq => (hderiv q hq).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro h
    exact absurd h (by decide)
  · rw [contDiffOn_zero]
    exact hcontD.congr (fun q hq => (hderiv q hq).fderiv)

end ExpChart

end Submission.Obl.hs304_exponential_product_c1
