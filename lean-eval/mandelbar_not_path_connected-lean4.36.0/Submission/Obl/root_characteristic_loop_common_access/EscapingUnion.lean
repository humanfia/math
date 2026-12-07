import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.RootPairReduction

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The saturated escaping set is the union of the two characteristic components

Near the parabolic point every escaping point has external direction close to
one of the two characteristic angles. Joining it, inside the repelling petal, by
an equipotential arc and a radial segment of the Böttcher coordinate to the tail
of the corresponding characteristic ray, and lifting by the inverse repelling
chart, puts it in the component of that lifted ray. Integer translation then
covers the whole saturated escaping set.
-/

open Set Filter Topology Function Complex Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

/-- Points escaping close to `z` lie in the repelling petal. -/
def FlowerData (c z : ℂ) (ψ : ℂ → ℂ) (R : ℝ) : Prop :=
  ∃ r > (0 : ℝ), ∀ w : ℂ, w ∉ filledSet c → dist w z < r →
    ∃ x : ℂ, x.re < -R ∧ ψ x = w

lemma RepellingData.isOpenMap_restrict {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) :
    IsOpenMap ({w : ℂ | w.re < -R}.domRestrict ψ) := by
  have hopen : IsOpen {w : ℂ | w.re < -R} := isOpen_lt continuous_re continuous_const
  have han : AnalyticOnNhd ℂ ψ {w : ℂ | w.re < -R} := h.diff.analyticOnNhd hopen
  have hconv : Convex ℝ {w : ℂ | w.re < -R} := convex_halfSpace_re_lt (-R)
  rcases han.is_constant_or_isOpen hconv.isPreconnected with ⟨v, hv⟩ | hop
  · exfalso
    have h1 : ((-R - 1 : ℝ) : ℂ) ∈ {w : ℂ | w.re < -R} := by
      simp only [mem_setOf_eq, ofReal_re]; linarith
    have h2 : ((-R - 1 : ℝ) : ℂ) + I ∈ {w : ℂ | w.re < -R} := by
      simp only [mem_setOf_eq, add_re, ofReal_re, I_re, add_zero]; linarith
    have he := h.inj h1 h2 ((hv _ h1).trans (hv _ h2).symm)
    have := congrArg Complex.im he
    simp at this
  · intro O hO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
    have himage : {w : ℂ | w.re < -R}.domRestrict ψ '' (Subtype.val ⁻¹' O') =
        ψ '' (O' ∩ {w : ℂ | w.re < -R}) := by
      ext v
      constructor
      · rintro ⟨⟨x, hx⟩, hxO, rfl⟩
        exact ⟨x, ⟨hxO, hx⟩, rfl⟩
      · rintro ⟨x, ⟨hxO, hx⟩, rfl⟩
        exact ⟨⟨x, hx⟩, hxO, rfl⟩
    rw [himage]
    exact hop _ inter_subset_right (hO'.inter hopen)

/-- The repelling chart on its half-plane, as an open partial homeomorphism. -/
noncomputable def RepellingData.chart {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) : OpenPartialHomeomorph ℂ ℂ :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (h.inj.toPartialEquiv ψ _)
    h.diff.continuousOn h.isOpenMap_restrict (isOpen_lt continuous_re continuous_const)

lemma RepellingData.chart_source {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ} (h : RepellingData c ψ R) :
    h.chart.source = {w : ℂ | w.re < -R} := rfl

lemma RepellingData.chart_target {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ} (h : RepellingData c ψ R) :
    h.chart.target = ψ '' {w : ℂ | w.re < -R} := rfl

lemma RepellingData.chart_apply {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ} (h : RepellingData c ψ R)
    (w : ℂ) : h.chart w = ψ w := rfl

lemma RepellingData.chart_symm_apply {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) {w : ℂ} (hw : w.re < -R) : h.chart.symm (ψ w) = w := by
  have := h.chart.left_inv (show w ∈ h.chart.source from hw)
  rwa [h.chart_apply] at this

lemma RepellingData.chart_symm_mem {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) {v : ℂ} (hv : v ∈ ψ '' {w : ℂ | w.re < -R}) :
    (h.chart.symm v).re < -R ∧ ψ (h.chart.symm v) = v := by
  refine ⟨h.chart.map_target (show v ∈ h.chart.target from hv), ?_⟩
  have := h.chart.right_inv (show v ∈ h.chart.target from hv)
  rwa [h.chart_apply] at this

/-- A point of the half-plane whose chart value escapes belongs to the saturated set. -/
lemma mem_escapingCoordinates_of_re {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ} {x : ℂ}
    (hx : x.re < -R) (he : ψ x ∉ filledSet c) : x ∈ escapingCoordinates c ψ R :=
  ⟨0, by simpa using hx, by simpa using he⟩

/-- Uniform radial landing, in the form of continuity of the radial extension at a boundary
direction: the inverse chart is uniformly close to the landing point near that direction. -/
lemma UniformRadialLanding.near_landing {φ : ℂ → ℂ} (h : UniformRadialLanding φ)
    (hφ : ContinuousOn φ {w : ℂ | 1 < ‖w‖}) (ξ : Circle) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 1 < r → r < 1 + τ → ∀ v : ℂ, ‖v‖ = 1 →
      ‖v - (ξ : ℂ)‖ < δ → dist (φ ((r : ℂ) * v)) (externalLanding φ ξ) < ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (h.continuousAt_radialExtension_boundary hφ ξ) ε hε
  refine ⟨δ, hδ, δ, hδ, fun r hr1 hr v hv hvd => ?_⟩
  let v' : Circle := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  have hdist : dist ((r, v') : ℝ × Circle) (1, ξ) < δ := by
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    · change dist v (ξ : ℂ) < δ
      rwa [dist_eq_norm]
  have hh := hball hdist
  have h0 : radialExtension φ (1, ξ) = externalLanding φ ξ := by simp [radialExtension]
  rw [h0, radialExtension, ite_eq_left hr1] at hh
  exact hh

/-- Escaping points near a landing direction join the tail of the lifted ray. -/
lemma RepellingData.joinedIn_ray_of_near {c z : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ} (h : RepellingData c ψ R) (hb : BoettcherData c b)
    (hl : UniformRadialLanding b.symm) (hfl : FlowerData c z ψ R) (ξ0 : Circle)
    (hξ0 : externalLanding b.symm ξ0 = z) {η : ℝ → ℂ} {a : ℝ}
    (hηa : ∀ s ≤ a, (η s).re < -R ∧ ψ (η s) = externalRay b ξ0 s) :
    ∃ τ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : ℂ, x.re < -R → ψ x ∉ filledSet c →
      ‖b (ψ x)‖ < 1 + τ → ‖(externalDirection b (ψ x) : ℂ) - (ξ0 : ℂ)‖ < δ →
      ∃ s ≤ a, JoinedIn (escapingCoordinates c ψ R) x (η s) := by
  obtain ⟨rf, hrf, hflower⟩ := hfl
  obtain ⟨τ, hτ, δ0, hδ0, hnear⟩ := hl.near_landing hb.inverse_continuousOn ξ0 hrf
  rw [hξ0] at hnear
  refine ⟨τ, hτ, min (δ0 / 2) (1 / 2), by positivity, ?_⟩
  intro x hx hxK hρτ hdir
  have hwsrc : ψ x ∈ b.source := hb.source.symm ▸ hxK
  set ρ : ℝ := ‖b (ψ x)‖ with hρdef
  have hρ1 : 1 < ρ := hb.norm_gt_one hwsrc
  set u : ℂ := (externalDirection b (ψ x) : ℂ) with hudef
  have hu : ‖u‖ = 1 := Circle.norm_coe _
  have hbw : b (ψ x) = (ρ : ℂ) * u := (externalDirection_decompose b (ψ x)).symm
  have hξn : ‖(ξ0 : ℂ)‖ = 1 := Circle.norm_coe _
  have hud1 : ‖u - (ξ0 : ℂ)‖ < 1 / 2 := hdir.trans_le (min_le_right _ _)
  have hud2 : ‖u - (ξ0 : ℂ)‖ < δ0 / 2 := hdir.trans_le (min_le_left _ _)
  -- a deep point of the ray tail inside the controlled annulus
  obtain ⟨s, hsa, hsτ⟩ : ∃ s ≤ a, rayRadius s < 1 + τ := by
    have hev := (rayRadius_tendsto.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + τ))).and
      (eventually_le_atBot a)
    obtain ⟨s, hs1, hs2⟩ := hev.exists
    exact ⟨s, hs2, hs1⟩
  have hs1 : 1 < rayRadius s := rayRadius_gt_one s
  -- any point of the controlled annular sector lies in the repelling petal
  have hsector : ∀ r : ℝ, 1 < r → r < 1 + τ → ∀ v : ℂ, ‖v‖ = 1 →
      ‖v - (ξ0 : ℂ)‖ < δ0 →
      b.symm ((r : ℂ) * v) ∈ ψ '' {w : ℂ | w.re < -R} ∧
        b.symm ((r : ℂ) * v) ∉ filledSet c ∧ 1 < ‖(r : ℂ) * v‖ := by
    intro r hr1 hrτ v hv hvd
    have hnorm : 1 < ‖(r : ℂ) * v‖ := by
      rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact hr1
    have hK : b.symm ((r : ℂ) * v) ∉ filledSet c := hb.inverse_mapsTo hnorm
    obtain ⟨y, hy, hyv⟩ := hflower _ hK (hnear r hr1 hrτ v hv hvd)
    exact ⟨⟨y, hy, hyv⟩, hK, hnorm⟩
  -- the lifted path through a family of sector points
  have hlift : ∀ P : ℝ → ℂ, ContinuousOn P (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 1 < r ∧ r < 1 + τ ∧ ∃ v : ℂ, ‖v‖ = 1 ∧
        ‖v - (ξ0 : ℂ)‖ < δ0 ∧ P t = (r : ℂ) * v) →
      JoinedIn (escapingCoordinates c ψ R) (h.chart.symm (b.symm (P 0)))
        (h.chart.symm (b.symm (P 1))) := by
    intro P hP hPs
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, b.symm (P t) ∈ ψ '' {w : ℂ | w.re < -R} ∧
        b.symm (P t) ∉ filledSet c ∧ 1 < ‖P t‖ := by
      intro t ht
      obtain ⟨r, hr1, hrτ, v, hv, hvd, hPt⟩ := hPs t ht
      rw [hPt]
      exact hsector r hr1 hrτ v hv hvd
    refine JoinedIn.ofLine (f := fun t => h.chart.symm (b.symm (P t))) ?_ rfl rfl ?_
    · have hbP : ContinuousOn (fun t => b.symm (P t)) (Icc 0 1) :=
        hb.inverse_continuousOn.comp hP (fun t ht => (hmem t ht).2.2)
      exact h.chart.continuousOn_symm.comp hbP (fun t ht => (hmem t ht).1)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨hre, hψ⟩ := h.chart_symm_mem (hmem t ht).1
      refine mem_escapingCoordinates_of_re hre ?_
      rw [hψ]
      exact (hmem t ht).2.1
  -- first segment: the normalized chord from `u` to `ξ0` at radius `ρ`
  let C : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * (ξ0 : ℂ)
  have hCsub : ∀ t : ℝ, C t - (ξ0 : ℂ) = ((1 - t : ℝ) : ℂ) * (u - (ξ0 : ℂ)) := by
    intro t
    simp only [C]
    push_cast
    ring
  have hCd : ∀ t ∈ Icc (0 : ℝ) 1, ‖C t - (ξ0 : ℂ)‖ ≤ ‖u - (ξ0 : ℂ)‖ := by
    intro t ht
    rw [hCsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
  have hClow : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 < ‖C t‖ := by
    intro t ht
    have h1 := norm_sub_norm_le (ξ0 : ℂ) (C t)
    rw [hξn, norm_sub_rev] at h1
    linarith [hCd t ht]
  have hCup : ∀ t ∈ Icc (0 : ℝ) 1, ‖C t‖ ≤ 1 := by
    intro t ht
    calc ‖C t‖ ≤ ‖((1 - t : ℝ) : ℂ) * u‖ + ‖(t : ℂ) * (ξ0 : ℂ)‖ := norm_add_le _ _
      _ = (1 - t) + t := by
        rw [norm_mul, norm_mul, hu, hξn, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]),
          abs_of_nonneg ht.1]
        ring
      _ = 1 := by ring
  let V : ℝ → ℂ := fun t => C t / ((‖C t‖ : ℝ) : ℂ)
  have hCne : ∀ t ∈ Icc (0 : ℝ) 1, (‖C t‖ : ℂ) ≠ 0 := by
    intro t ht
    exact_mod_cast (by linarith [hClow t ht] : ‖C t‖ ≠ 0)
  have hVn : ∀ t ∈ Icc (0 : ℝ) 1, ‖V t‖ = 1 := by
    intro t ht
    simp only [V, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self (by linarith [hClow t ht])
  have hVd : ∀ t ∈ Icc (0 : ℝ) 1, ‖V t - (ξ0 : ℂ)‖ < δ0 := by
    intro t ht
    have hVC : ‖V t - C t‖ ≤ ‖C t - (ξ0 : ℂ)‖ := by
      have he : V t - C t = V t * ((1 - ‖C t‖ : ℝ) : ℂ) := by
        simp only [V]
        push_cast
        rw [mul_sub, mul_one, div_mul_cancel₀ _ (hCne t ht)]
      rw [he, norm_mul, hVn t ht, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hCup t ht])]
      have h1 := norm_sub_norm_le (ξ0 : ℂ) (C t)
      rw [hξn, norm_sub_rev] at h1
      linarith
    calc ‖V t - (ξ0 : ℂ)‖ ≤ ‖V t - C t‖ + ‖C t - (ξ0 : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ‖u - (ξ0 : ℂ)‖ := by linarith [hCd t ht]
      _ < δ0 := by linarith
  have hCcont : Continuous C := by fun_prop
  have hP1c : ContinuousOn (fun t => (ρ : ℂ) * V t) (Icc 0 1) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.div hCcont.continuousOn
    · exact (Complex.continuous_ofReal.comp hCcont.norm).continuousOn
    · exact hCne
  have hJ1 := hlift (fun t => (ρ : ℂ) * V t) hP1c (fun t ht =>
    ⟨ρ, hρ1, hρτ, V t, hVn t ht, hVd t ht, rfl⟩)
  -- second segment: radial from radius `ρ` to the ray radius
  have hP2c : ContinuousOn (fun t : ℝ => (((1 - t) * ρ + t * rayRadius s : ℝ) : ℂ) * (ξ0 : ℂ))
      (Icc 0 1) := by fun_prop
  have hJ2 := hlift (fun t : ℝ => (((1 - t) * ρ + t * rayRadius s : ℝ) : ℂ) * (ξ0 : ℂ)) hP2c
    (fun t ht => ⟨(1 - t) * ρ + t * rayRadius s, by
        rcases le_total ρ (rayRadius s) with hle | hle
        · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hle)]
        · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hle)],
      by
        rcases le_total ρ (rayRadius s) with hle | hle
        · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hle)]
        · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hle)],
      ξ0, hξn, by simpa using hδ0, rfl⟩)
  -- identify the endpoints
  have hV0 : V 0 = u := by
    simp only [V, C]
    simp [hu]
  have hV1 : V 1 = (ξ0 : ℂ) := by
    simp only [V, C]
    simp [hξn]
  have hstart : h.chart.symm (b.symm ((ρ : ℂ) * V 0)) = x := by
    rw [hV0, ← hbw, b.left_inv hwsrc, h.chart_symm_apply hx]
  have hmid : (ρ : ℂ) * V 1 =
      (((1 - 0) * ρ + 0 * rayRadius s : ℝ) : ℂ) * (ξ0 : ℂ) := by
    rw [hV1]
    norm_num
  have hend : h.chart.symm (b.symm ((((1 - 1) * ρ + 1 * rayRadius s : ℝ) : ℂ) * (ξ0 : ℂ))) =
      η s := by
    have hr : ((((1 - 1) * ρ + 1 * rayRadius s : ℝ) : ℂ)) = (rayRadius s : ℂ) := by
      norm_num
    rw [hr, show b.symm ((rayRadius s : ℂ) * (ξ0 : ℂ)) = externalRay b ξ0 s from rfl,
      ← (hηa s hsa).2, h.chart_symm_apply (hηa s hsa).1]
  refine ⟨s, hsa, ?_⟩
  have hJ1' : JoinedIn (escapingCoordinates c ψ R) x
      (h.chart.symm (b.symm ((ρ : ℂ) * V 1))) := by
    simpa only [hstart] using hJ1
  have hJ2' : JoinedIn (escapingCoordinates c ψ R)
      (h.chart.symm (b.symm ((ρ : ℂ) * V 1))) (η s) := by
    rw [hmid, ← hend]
    exact hJ2
  exact hJ1'.trans hJ2'


/-- A continuous curve in a set joins its points inside that set. -/
lemma joinedIn_curve {F : Set ℂ} {η : ℝ → ℂ} (hη : Continuous η) (hF : ∀ s, η s ∈ F)
    (s t : ℝ) : JoinedIn F (η s) (η t) := by
  refine JoinedIn.ofLine (f := fun u : ℝ => η (s + u * (t - s))) (by fun_prop)
    (by simp) (by simp) ?_
  rintro _ ⟨u, -, rfl⟩
  exact hF _

/-- The saturated escaping set lies in the union of the components of two lifted rays,
when these are the only rays landing at the parabolic point. -/
lemma RepellingData.escaping_subset_union {c z : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ} (h : RepellingData c ψ R) (hb : BoettcherData c b)
    (hl : UniformRadialLanding b.symm) (hzK : z ∈ filledSet c)
    (hψz : Tendsto ψ (cocompact ℂ ⊓ 𝓟 {w : ℂ | w.re < -R}) (𝓝 z))
    (hfl : FlowerData c z ψ R) {ξA ξB : Circle}
    (hfib : ∀ θ : Circle, externalLanding b.symm θ = z → θ = ξA ∨ θ = ξB)
    (hA : externalLanding b.symm ξA = z) (hB : externalLanding b.symm ξB = z)
    {ηA ηB : ℝ → ℂ} {a a' : ℝ}
    (hAc : Continuous ηA) (hA1 : ∀ s, ηA (s + 1) = ηA s + 1)
    (hAE : ∀ s, ηA s ∈ escapingCoordinates c ψ R)
    (hAt : ∀ s ≤ a, (ηA s).re < -R ∧ ψ (ηA s) = externalRay b ξA s)
    (hBc : Continuous ηB) (hB1 : ∀ s, ηB (s + 1) = ηB s + 1)
    (hBE : ∀ s, ηB s ∈ escapingCoordinates c ψ R)
    (hBt : ∀ s ≤ a', (ηB s).re < -R ∧ ψ (ηB s) = externalRay b ξB s) :
    escapingCoordinates c ψ R ⊆
      pathComponentIn (escapingCoordinates c ψ R) (ηA 0) ∪
        pathComponentIn (escapingCoordinates c ψ R) (ηB 0) := by
  set E := escapingCoordinates c ψ R with hEdef
  obtain ⟨τA, hτA, δA, hδA, hjA⟩ := h.joinedIn_ray_of_near hb hl hfl ξA hA hAt
  obtain ⟨τB, hτB, δB, hδB, hjB⟩ := h.joinedIn_ray_of_near hb hl hfl ξB hB hBt
  set τ := min τA τB with hτdef
  set δ := min δA δB with hδdef
  have hτ : 0 < τ := lt_min hτA hτB
  have hδ : 0 < δ := lt_min hδA hδB
  -- directions near the root fiber
  let V : Set Circle := {v | ‖(v : ℂ) - (ξA : ℂ)‖ < δ} ∪ {v | ‖(v : ℂ) - (ξB : ℂ)‖ < δ}
  have hVo : IsOpen V := by
    apply IsOpen.union
    · exact isOpen_lt (by fun_prop) continuous_const
    · exact isOpen_lt (by fun_prop) continuous_const
  have hVf : {θ | externalLanding b.symm θ = z} ⊆ V := by
    intro θ hθ
    rcases hfib θ hθ with rfl | rfl
    · left; simpa using hδ
    · right; simpa using hδ
  obtain ⟨δ1, hδ1, hdirV⟩ := hb.externalDirection_near_fiber hl hzK hVo hVf
  -- moduli near one
  obtain ⟨ε2, hε2, hfar⟩ := hb.inverse_far τ hτ
  have hmod : ∀ w : ℂ, w ∉ filledSet c → dist w z < ε2 → ‖b w‖ < 1 + τ := by
    intro w hw hd
    by_contra hn
    have hs : w ∈ b.source := hb.source.symm ▸ hw
    have hb' := hfar (b w) (le_of_not_gt hn)
    rw [b.left_inv hs] at hb'
    have := infDist_le_dist_of_mem hzK (x := w)
    linarith
  -- deep points of the half-plane map close to z
  set r0 := min δ1 ε2 with hr0def
  have hr0 : 0 < r0 := lt_min hδ1 hε2
  have hev : {x : ℂ | dist (ψ x) z < r0} ∈ cocompact ℂ ⊓ 𝓟 {w : ℂ | w.re < -R} :=
    hψz (ball_mem_nhds z hr0)
  obtain ⟨S1, hS1, S2, hS2, hS⟩ := mem_inf_iff.mp hev
  obtain ⟨Kc, hKc, hKS⟩ := (mem_cocompact).mp hS1
  obtain ⟨M, hM⟩ := hKc.isBounded.exists_norm_le
  have hdeep : ∀ x : ℂ, x.re < -R → x.re < -M → dist (ψ x) z < r0 := by
    intro x hxR hxM
    have hx1 : x ∈ S1 := by
      apply hKS
      intro hxK
      have := hM x hxK
      have := Complex.abs_re_le_norm x
      rw [abs_of_neg (by linarith [norm_nonneg x])] at this
      linarith
    have hx2 : x ∈ S2 := mem_principal.mp hS2 hxR
    have : x ∈ S1 ∩ S2 := ⟨hx1, hx2⟩
    rw [← hS] at this
    exact this
  -- the components of the lifted rays absorb their own translates
  have hcompA : ∀ t : ℝ, pathComponentIn E (ηA t) = pathComponentIn E (ηA 0) := fun t =>
    pathComponentIn_congr (joinedIn_curve hAc hAE 0 t)
  have hcompB : ∀ t : ℝ, pathComponentIn E (ηB t) = pathComponentIn E (ηB 0) := fun t =>
    pathComponentIn_congr (joinedIn_curve hBc hBE 0 t)
  have htransA : ∀ (n : ℕ) (y : ℂ), y ∈ pathComponentIn E (ηA 0) →
      y + (n : ℂ) ∈ pathComponentIn E (ηA 0) := by
    intro n y hy
    have h1 := h.translate_component (ηA 0) (n : ℤ)
    have h2 : (fun w : ℂ => w + ((n : ℤ) : ℂ)) y ∈ pathComponentIn E (ηA 0 + ((n : ℤ) : ℂ)) :=
      h1 ▸ mem_image_of_mem _ hy
    have hn : ηA 0 + (n : ℂ) = ηA (n : ℝ) := by
      have := periodic_escaping_access_fundamental_loop.lift_add_int hA1 0 (n : ℤ)
      simp only [zero_add, Int.cast_natCast] at this
      exact this.symm
    simp only [Int.cast_natCast] at h2
    rw [hn, hcompA] at h2
    exact h2
  have htransB : ∀ (n : ℕ) (y : ℂ), y ∈ pathComponentIn E (ηB 0) →
      y + (n : ℂ) ∈ pathComponentIn E (ηB 0) := by
    intro n y hy
    have h1 := h.translate_component (ηB 0) (n : ℤ)
    have h2 : (fun w : ℂ => w + ((n : ℤ) : ℂ)) y ∈ pathComponentIn E (ηB 0 + ((n : ℤ) : ℂ)) :=
      h1 ▸ mem_image_of_mem _ hy
    have hn : ηB 0 + (n : ℂ) = ηB (n : ℝ) := by
      have := periodic_escaping_access_fundamental_loop.lift_add_int hB1 0 (n : ℤ)
      simp only [zero_add, Int.cast_natCast] at this
      exact this.symm
    simp only [Int.cast_natCast] at h2
    rw [hn, hcompB] at h2
    exact h2
  intro ξ hξ
  obtain ⟨n, hn⟩ := exists_nat_gt (ξ.re + max R M + 1)
  set x := ξ - (n : ℂ) with hxdef
  have hxre : x.re < -max R M - 1 := by
    simp only [hxdef, sub_re, natCast_re]
    linarith
  have hxR : x.re < -R := by linarith [le_max_left R M]
  have hxM : x.re < -M := by linarith [le_max_right R M]
  have hxE : x ∈ E := (h.mem_escapingCoordinates_sub_nat_iff ξ n).mpr hξ
  have hxK : ψ x ∉ filledSet c := by
    have := hxE
    rw [hEdef, h.escapingCoordinates_eq_preimage] at this
    change repellingExtension c ψ R x ∉ filledSet c at this
    rwa [h.extension_eq hxR] at this
  have hxd := hdeep x hxR hxM
  have hdir := hdirV (ψ x) hxK (hxd.trans_le (min_le_left _ _))
  have hρ := hmod (ψ x) hxK (hxd.trans_le (min_le_right _ _))
  have hξeq : ξ = x + (n : ℂ) := by rw [hxdef]; ring
  rcases hdir with hdA | hdB
  · obtain ⟨s, -, hjs⟩ := hjA x hxR hxK (hρ.trans_le (by linarith [min_le_left τA τB]))
      (lt_of_lt_of_le hdA (min_le_left _ _))
    have hx0 : x ∈ pathComponentIn E (ηA 0) := by
      rw [← hcompA s]
      exact hjs.symm
    left
    rw [hξeq]
    exact htransA n x hx0
  · obtain ⟨s, -, hjs⟩ := hjB x hxR hxK (hρ.trans_le (by linarith [min_le_right τA τB]))
      (lt_of_lt_of_le hdB (min_le_right _ _))
    have hx0 : x ∈ pathComponentIn E (ηB 0) := by
      rw [← hcompB s]
      exact hjs.symm
    right
    rw [hξeq]
    exact htransB n x hx0

end Submission.Obl.root_characteristic_loop_common_access
