import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.JacobianDiffgeo.LocalMultiplicity.PlanarNormalForm

open Set Filter Function Topology Metric

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

private noncomputable def quadraticRoot (z : ℂ) : ℂ :=
  (IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)).choose

private theorem quadraticRoot_sq (z : ℂ) : quadraticRoot z ^ 2 = z :=
  (IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)).choose_spec

private theorem quadraticRoot_zero : quadraticRoot 0 = 0 :=
  sq_eq_zero_iff.mp (quadraticRoot_sq 0)

private theorem quadraticRoot_continuousAt_zero : ContinuousAt quadraticRoot 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε ^ 2, sq_pos_of_pos hε, ?_⟩
  intro z hz
  rw [dist_zero_right] at hz
  rw [quadraticRoot_zero, dist_zero_right]
  have hn : ‖quadraticRoot z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, quadraticRoot_sq]
  nlinarith [norm_nonneg (quadraticRoot z)]

/-- An even analytic germ descends analytically through the squaring map.
The proof uses local inverses away from zero and removability at zero. -/
theorem even_analytic_germ_descends_square {q : ℂ → ℂ}
    (hq : AnalyticAt ℂ q 0) (heven : ∀ᶠ t in 𝓝 (0 : ℂ), q (-t) = q t) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = q 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), g (t ^ 2) = q t := by
  obtain ⟨r, hr, hrprop⟩ := Metric.eventually_nhds_iff.mp
    (hq.eventually_analyticAt.and heven)
  let g : ℂ → ℂ := fun z => q (quadraticRoot z)
  have hsmall {z : ℂ} (hz : ‖z‖ < r ^ 2) : ‖quadraticRoot z‖ < r := by
    have hn : ‖quadraticRoot z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, quadraticRoot_sq]
    nlinarith [norm_nonneg (quadraticRoot z)]
  have hfac {t : ℂ} (ht : ‖t‖ < r) : g (t ^ 2) = q t := by
    dsimp [g]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (quadraticRoot_sq (t ^ 2)) with h | h
    · rw [h]
    · rw [h]
      exact (hrprop (by simpa using ht)).2
  have han {z : ℂ} (hz : ‖z‖ < r ^ 2) (hz0 : z ≠ 0) : AnalyticAt ℂ g z := by
    let t := quadraticRoot z
    have ht : t ^ 2 = z := quadraticRoot_sq z
    have ht0 : t ≠ 0 := by
      intro h
      exact hz0 (by simpa [h] using ht.symm)
    have htr : ‖t‖ < r := hsmall hz
    have hqt : AnalyticAt ℂ q t := (hrprop (by simpa using htr)).1
    have hpow : AnalyticAt ℂ (fun t : ℂ => t ^ 2) t := analyticAt_id.pow 2
    have hd : deriv (fun t : ℂ => t ^ 2) t ≠ 0 := by
      simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ht0
    obtain ⟨φ, htφ, hφ, hφa, hφsa⟩ := RS.AnalyticAt.exists_openPartialHomeomorph hpow hd
    have hφt : φ t = z := (hφ t htφ).trans ht
    have hzφ : z ∈ φ.target := hφt ▸ φ.map_source htφ
    have hsym : φ.symm z = t := by rw [← hφt, φ.left_inv htφ]
    have haq : AnalyticAt ℂ (fun v => q (φ.symm v)) z := by
      apply AnalyticAt.comp
      · simpa only [hsym] using hqt
      · exact hφsa z hzφ
    apply haq.congr
    have hs : ∀ᶠ v in 𝓝 z, ‖φ.symm v‖ < r := by
      apply (φ.continuousAt_symm hzφ).norm.eventually_lt_const
      simpa only [hsym] using htr
    filter_upwards [φ.open_target.mem_nhds hzφ, hs] with v hv hvr
    have hp : φ.symm v ^ 2 = v := (hφ (φ.symm v) (φ.map_target hv)).symm.trans
      (φ.right_inv hv)
    exact (hfac hvr).symm.trans (congrArg g hp)
  have hg0 : AnalyticAt ℂ g 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · apply eventually_nhdsWithin_iff.mpr
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (sq_pos_of_pos hr)] with z hz
      intro hz0
      exact (han (by simpa only [mem_ball_zero_iff] using hz)
        (by simpa using hz0)).differentiableAt
    · have hq' : ContinuousAt q (quadraticRoot 0) := by
        simpa only [quadraticRoot_zero] using hq.continuousAt
      have h := hq'.comp quadraticRoot_continuousAt_zero
      simpa only [quadraticRoot_zero, comp_def] using h
  refine ⟨g, hg0, by simp only [g, quadraticRoot_zero], ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht
  exact hfac (by simpa only [mem_ball_zero_iff] using ht)

/-- If an analytic germ does not descend through squaring, its pair with
the square coordinate is an injective parametrization on a small disk. -/
theorem square_pair_injective_or_descends {q : ℂ → ℂ} (hq : AnalyticAt ℂ q 0) :
    (∃ r : ℝ, 0 < r ∧ InjOn (fun t : ℂ => (t ^ 2, q t)) (ball 0 r)) ∨
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = q 0 ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), g (t ^ 2) = q t := by
  have hneg : AnalyticAt ℂ (fun t => q (-t)) 0 := by
    have hq' : AnalyticAt ℂ q (-(0 : ℂ)) := by simpa only [neg_zero] using hq
    exact hq'.comp (analyticAt_id.neg : AnalyticAt ℂ (fun t : ℂ => -t) 0)
  rcases hneg.eventually_eq_or_eventually_ne hq with he | hn
  · exact Or.inr (even_analytic_germ_descends_square hq he)
  · obtain ⟨r, hr, hprop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hn)
    refine Or.inl ⟨r, hr, ?_⟩
    intro s hs t ht hst
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (congrArg Prod.fst hst) with h | h
    · exact h
    · by_cases ht0 : t = 0
      · simpa only [ht0, neg_zero] using h
      · exfalso
        have hnqt : q (-t) ≠ q t := hprop (by simpa only [mem_ball] using ht)
          (by simpa using ht0)
        exact hnqt (by simpa only [h] using congrArg Prod.snd hst)

/-- A primitive local parametrization of a pair of analytic functions.
The original parameter maps onto the primitive one by a local coordinate
followed by a power of degree at most two. -/
structure QuadraticPairNormalization (p q : ℂ → ℂ) (z : ℂ) where
  ramification : ℕ
  ramification_one_or_two : ramification = 1 ∨ ramification = 2
  coordinate : OpenPartialHomeomorph ℂ ℂ
  mem_source : z ∈ coordinate.source
  coordinate_zero : coordinate z = 0
  coordinate_analytic : AnalyticOnNhd ℂ coordinate coordinate.source
  inverse_analytic : AnalyticOnNhd ℂ coordinate.symm coordinate.target
  first : ℂ → ℂ
  second : ℂ → ℂ
  first_analytic : AnalyticAt ℂ first 0
  second_analytic : AnalyticAt ℂ second 0
  first_zero : first 0 = p z
  second_zero : second 0 = q z
  projection_degree : ℕ
  projection_degree_one_or_two : projection_degree = 1 ∨ projection_degree = 2
  first_eq : ∀ t, first t = p z + t ^ projection_degree
  radius : ℝ
  radius_pos : 0 < radius
  injective_pair : InjOn (fun t => (first t, second t)) (ball 0 radius)
  parametrizes : ∀ᶠ w in 𝓝 z,
    p w = first (coordinate w ^ ramification) ∧
      q w = second (coordinate w ^ ramification)

/-- Local primitive normalization needs no general Puiseux theorem when
one coordinate has local degree one or two. -/
theorem exists_quadratic_pair_normalization {p q : ℂ → ℂ} {z : ℂ}
    (hp : AnalyticAt ℂ p z) (hq : AnalyticAt ℂ q z)
    (horder : analyticOrderAt (fun w => p w - p z) z = 1 ∨
      analyticOrderAt (fun w => p w - p z) z = 2) :
    Nonempty (QuadraticPairNormalization p q z) := by
  obtain ⟨k, hk, horder⟩ : ∃ k : ℕ, (k = 1 ∨ k = 2) ∧
      analyticOrderAt (fun w => p w - p z) z = k := by
    rcases horder with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨2, Or.inr rfl, h⟩
  have hk0 : k ≠ 0 := by omega
  obtain ⟨φ, hzφ, hφ0, hφa, hφsa, hpφ⟩ :=
    RS.AnalyticAt.exists_normal_form_openPartialHomeomorph hp horder hk0
  have h0φ : (0 : ℂ) ∈ φ.target := hφ0 ▸ φ.map_source hzφ
  have hφsz : φ.symm 0 = z := by rw [← hφ0, φ.left_inv hzφ]
  let Q : ℂ → ℂ := fun t => q (φ.symm t)
  have hQ : AnalyticAt ℂ Q 0 := by
    apply AnalyticAt.comp
    · simpa only [hφsz] using hq
    · exact hφsa 0 h0φ
  have hQ0 : Q 0 = q z := by simp only [Q, hφsz]
  have hφlim : Tendsto (fun w : ℂ => φ w) (𝓝 z) (𝓝 (0 : ℂ)) := by
    simpa only [hφ0] using (φ.continuousAt hzφ).tendsto
  have hparam : ∀ᶠ w in 𝓝 z, p w = p z + φ w ^ k ∧ q w = Q (φ w) := by
    filter_upwards [φ.open_source.mem_nhds hzφ] with w hw
    exact ⟨hpφ w hw, by simp only [Q, φ.left_inv hw]⟩
  have hinj_first (g : ℂ → ℂ) (r : ℝ) :
      InjOn (fun t : ℂ => (p z + t, g t)) (ball 0 r) := by
    intro t ht s hs h
    exact add_left_cancel (congrArg Prod.fst h)
  rcases hk with rfl | rfl
  · refine ⟨{
      ramification := 1
      ramification_one_or_two := Or.inl rfl
      coordinate := φ
      mem_source := hzφ
      coordinate_zero := hφ0
      coordinate_analytic := hφa
      inverse_analytic := hφsa
      first := fun t => p z + t
      second := Q
      first_analytic := analyticAt_const.add analyticAt_id
      second_analytic := hQ
      first_zero := by simp
      second_zero := hQ0
      projection_degree := 1
      projection_degree_one_or_two := Or.inl rfl
      first_eq := by simp
      radius := 1
      radius_pos := zero_lt_one
      injective_pair := hinj_first Q 1
      parametrizes := ?_ }⟩
    simpa only [pow_one] using hparam
  · rcases square_pair_injective_or_descends hQ with ⟨r, hr, hi⟩ | ⟨g, hg, hg0, heq⟩
    · refine ⟨{
        ramification := 1
        ramification_one_or_two := Or.inl rfl
        coordinate := φ
        mem_source := hzφ
        coordinate_zero := hφ0
        coordinate_analytic := hφa
        inverse_analytic := hφsa
        first := fun t => p z + t ^ 2
        second := Q
        first_analytic := analyticAt_const.add (analyticAt_id.pow 2)
        second_analytic := hQ
        first_zero := by simp
        second_zero := hQ0
        projection_degree := 2
        projection_degree_one_or_two := Or.inr rfl
        first_eq := fun _ => rfl
        radius := r
        radius_pos := hr
        injective_pair := ?_
        parametrizes := ?_ }⟩
      · intro t ht s hs h
        apply hi ht hs
        have h₁ : t ^ 2 = s ^ 2 := add_left_cancel (congrArg Prod.fst h)
        have h₂ : Q t = Q s := congrArg Prod.snd h
        exact Prod.ext h₁ h₂
      · simpa only [pow_one] using hparam
    · refine ⟨{
        ramification := 2
        ramification_one_or_two := Or.inr rfl
        coordinate := φ
        mem_source := hzφ
        coordinate_zero := hφ0
        coordinate_analytic := hφa
        inverse_analytic := hφsa
        first := fun t => p z + t
        second := g
        first_analytic := analyticAt_const.add analyticAt_id
        second_analytic := hg
        first_zero := by simp
        second_zero := hg0.trans hQ0
        projection_degree := 1
        projection_degree_one_or_two := Or.inl rfl
        first_eq := by simp
        radius := 1
        radius_pos := zero_lt_one
        injective_pair := hinj_first g 1
        parametrizes := ?_ }⟩
      filter_upwards [hparam, hφlim.eventually heq] with w hw he
      exact ⟨hw.1, hw.2.trans he.symm⟩

/-- Every sufficiently small normalization disk comes from the original
parametrization, even when that parametrization is ramified. -/
theorem QuadraticPairNormalization.exists_disk_lift {p q : ℂ → ℂ} {z : ℂ}
    (M : QuadraticPairNormalization p q z) {N : Set ℂ} (hN : N ∈ 𝓝 z) :
    ∃ (W : Set ℂ) (r : ℝ), IsOpen W ∧ z ∈ W ∧ W ⊆ N ∩ M.coordinate.source ∧
      0 < r ∧ r ≤ M.radius ∧
      (∀ w ∈ W, p w = M.first (M.coordinate w ^ M.ramification) ∧
        q w = M.second (M.coordinate w ^ M.ramification)) ∧
      ∀ t ∈ ball (0 : ℂ) r, ∃ w ∈ W, M.coordinate w ^ M.ramification = t := by
  have hev := inter_mem hN (inter_mem (M.coordinate.open_source.mem_nhds M.mem_source)
    M.parametrizes)
  obtain ⟨W, hW, hWo, hzW⟩ := _root_.mem_nhds_iff.mp hev
  have hWs : W ⊆ M.coordinate.source := fun w hw => (hW hw).2.1
  have hWi : IsOpen (M.coordinate '' W) := M.coordinate.isOpen_image_of_subset_source hWo hWs
  have h0 : (0 : ℂ) ∈ M.coordinate '' W := by
    exact ⟨z, hzW, M.coordinate_zero⟩
  obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.mp (hWi.mem_nhds h0)
  let r := min (ρ ^ M.ramification) M.radius
  have hr : 0 < r := lt_min (pow_pos hρ _) M.radius_pos
  refine ⟨W, r, hWo, hzW, fun w hw => ⟨(hW hw).1, (hW hw).2.1⟩,
    hr, min_le_right _ _, fun w hw => (hW hw).2.2, ?_⟩
  intro t ht
  have htρ : t ∈ ball (0 : ℂ) (ρ ^ M.ramification) :=
    ball_subset_ball (min_le_left _ _) ht
  have hm0 : M.ramification ≠ 0 := by
    have := M.ramification_one_or_two
    omega
  rw [← RS.image_pow_ball hm0 hρ.le] at htρ
  obtain ⟨s, hs, hst⟩ := htρ
  obtain ⟨w, hw, hws⟩ := hρW hs
  exact ⟨w, hw, by rw [hws]; exact hst⟩

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
