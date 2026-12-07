import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.Landing
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

lemma BoettcherData.inverse_mapsTo {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) : MapsTo b.symm {w : ℂ | 1 < ‖w‖} (filledSet c)ᶜ := by
  intro w hw
  rw [← h.source]
  exact b.map_target (h.target.symm ▸ hw)

lemma BoettcherData.inverse_continuousOn {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) : ContinuousOn b.symm {w : ℂ | 1 < ‖w‖} := by
  rw [← h.target]
  exact b.continuousOn_symm

lemma BoettcherData.inverse_equation {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) {w : ℂ} (hw : 1 < ‖w‖) :
    Tantibar c (b.symm w) = b.symm ((conj w) ^ 2) := by
  have hw' : w ∈ b.target := h.target.symm ▸ hw
  have hs := b.map_target hw'
  have hfs : Tantibar c (b.symm w) ∈ b.source := by
    exact (h.iterate_source_iff (b.symm w) 1).mpr hs
  have he := congrArg b.symm (h.equation _ hs)
  rwa [b.left_inv hfs, b.right_inv hw'] at he

/-- Normalization at infinity controls inverse images of bounded external potentials. -/
lemma BoettcherData.norm_lower_bound {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) :
    ∃ A > (0 : ℝ), ∀ w : ℂ, A ≤ ‖w‖ → ‖w‖ < 2 * ‖b w‖ := by
  have he : ∀ᶠ w : ℂ in cocompact ℂ, (1 / 2 : ℝ) < ‖b w / w‖ :=
    h.normalized.norm (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < ‖(1 : ℂ)‖))
  rw [← Metric.cobounded_eq_cocompact] at he
  obtain ⟨A, -, hA⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp he
  refine ⟨max A 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun w hw => ?_⟩
  have hn : 0 < ‖w‖ := lt_of_lt_of_le (by norm_num) ((le_max_right A 1).trans hw)
  have hb := hA ((le_max_left A 1).trans hw)
  rw [norm_div, lt_div_iff₀ hn] at hb
  linarith

lemma BoettcherData.inverse_bounded {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (M : ℝ) :
    ∃ A > (0 : ℝ), ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ ≤ M → ‖b.symm w‖ ≤ A := by
  obtain ⟨A, hA, hbound⟩ := h.norm_lower_bound
  refine ⟨max A (2 * M), hA.trans_le (le_max_left _ _), fun w hw hwM => ?_⟩
  by_cases ha : ‖b.symm w‖ < A
  · exact ha.le.trans (le_max_left _ _)
  · have ht : w ∈ b.target := h.target.symm ▸ hw
    have hlt := hbound (b.symm w) (not_lt.mp ha)
    rw [b.right_inv ht] at hlt
    exact (hlt.le.trans (mul_le_mul_of_nonneg_left hwM (by norm_num))).trans (le_max_right _ _)

private lemma preconnected_exterior {M : ℝ} (hM : 0 ≤ M) :
    IsPreconnected {w : ℂ | M < ‖w‖} := by
  have he : {w : ℂ | M < ‖w‖} =
      (fun p : ℝ × Circle => (p.1 : ℂ) * (p.2 : ℂ)) '' (Ioi M ×ˢ univ) := by
    ext w
    constructor
    · intro hw
      exact ⟨(‖w‖, Circle.exp w.arg), ⟨hw, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
    · rintro ⟨⟨r, ξ⟩, ⟨hr, -⟩, rfl⟩
      change M < ‖(r : ℂ) * (ξ : ℂ)‖
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hM.trans hr.le)]
      exact hr
  rw [he]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image
    (fun p : ℝ × Circle => (p.1 : ℂ) * (p.2 : ℂ)) (by fun_prop)

/-- The inverse chart also preserves the end at infinity. The proof uses a large
circle and connectedness of its external image region, retaining quantitative bounds. -/
lemma BoettcherData.inverse_norm_lower_bound {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (S : ℝ) :
    ∃ N > (1 : ℝ), ∀ w : ℂ, N < ‖w‖ → S < ‖b.symm w‖ := by
  let T : ℝ := max S (‖c‖ + 3)
  have hT : 0 < T := (by positivity : (0 : ℝ) < ‖c‖ + 3).trans_le (le_max_right _ _)
  have hTS : S ≤ T := le_max_left _ _
  have hTK : ‖c‖ + 2 < T := by dsimp [T]; linarith [le_max_right S (‖c‖ + 3)]
  have hsph : sphere (0 : ℂ) T ⊆ b.source := by
    intro v hv
    rw [h.source]
    intro hvK
    have hvn : ‖v‖ = T := mem_sphere_zero_iff_norm.mp hv
    have := norm_lt_of_mem_filledSet hvK
    linarith
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : ℂ) T).image_of_continuousOn
    (b.continuousOn.norm.mono hsph)).bddAbove
  let N : ℝ := max M 2
  have hN : 1 < N := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨A, hA, hbound⟩ := h.norm_lower_bound
  let r : ℝ := max A (max T (2 * N)) + 1
  have hrA : A ≤ r := by dsimp [r]; linarith [le_max_left A (max T (2 * N))]
  have hrT : T < r := by
    dsimp [r]
    linarith [le_max_right A (max T (2 * N)), le_max_left T (2 * N)]
  have hrN : 2 * N < r := by
    dsimp [r]
    linarith [le_max_right A (max T (2 * N)), le_max_right T (2 * N)]
  have hr : 0 < r := hT.trans hrT
  have hnormr : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
  have hrs : (r : ℂ) ∈ b.source := by
    rw [h.source]
    intro hrK
    have := norm_lt_of_mem_filledSet hrK
    rw [hnormr] at this
    linarith
  have hrb : N < ‖b (r : ℂ)‖ := by
    have := hbound (r : ℂ) (by rwa [hnormr])
    rw [hnormr] at this
    linarith
  have hcont : ContinuousOn (fun w : ℂ => ‖b.symm w‖) {w : ℂ | N < ‖w‖} :=
    h.inverse_continuousOn.norm.mono (fun w hw => hN.trans hw)
  refine ⟨N, hN, fun w hw => ?_⟩
  by_contra hn
  have hle : ‖b.symm w‖ ≤ T := (not_lt.mp hn).trans hTS
  have hright : T ≤ ‖b.symm (b (r : ℂ))‖ := by
    rw [b.left_inv hrs, hnormr]
    exact hrT.le
  obtain ⟨u, hu, heu⟩ := (preconnected_exterior (by linarith : 0 ≤ N)).intermediate_value
    hw hrb hcont ⟨hle, hright⟩
  have hut : u ∈ b.target := h.target.symm ▸ hN.trans hu
  have hs : b.symm u ∈ sphere (0 : ℂ) T := mem_sphere_zero_iff_norm.mpr heu
  have hbu : ‖b (b.symm u)‖ ≤ M := hM (mem_image_of_mem _ hs)
  rw [b.right_inv hut] at hbu
  exact (not_le.mpr hu) (hbu.trans (le_max_left _ _))

/-- Small positive external potentials lie uniformly close to the filled Julia set. -/
lemma BoettcherData.inverse_near {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) :
    ∀ ε > (0 : ℝ), ∃ τ > (0 : ℝ), ∀ w : ℂ,
      1 < ‖w‖ → ‖w‖ < 1 + τ → infDist (b.symm w) (filledSet c) < ε := by
  intro ε hε
  obtain ⟨T, -, hT⟩ := h.inverse_bounded 2
  let A : Set ℂ := closedBall 0 T ∩ {v | ε ≤ infDist v (filledSet c)}
  have hAc : IsCompact A := (isCompact_closedBall (0 : ℂ) T).inter_right
    (isClosed_le continuous_const (continuous_infDist_pt _))
  have hAs : A ⊆ b.source := by
    rintro v ⟨-, hv⟩
    rw [h.source]
    intro hvK
    have hzero := infDist_zero_of_mem hvK
    change ε ≤ infDist v (filledSet c) at hv
    linarith
  have hgap : ∃ κ > (0 : ℝ), ∀ v ∈ A, 1 + κ ≤ ‖b v‖ := by
    by_cases hne : A.Nonempty
    · obtain ⟨v, hv, hmin⟩ := hAc.exists_isMinOn hne (b.continuousOn.norm.mono hAs)
      have hvn := h.norm_gt_one (hAs hv)
      refine ⟨(‖b v‖ - 1) / 2, by linarith, fun u hu => ?_⟩
      have : ‖b v‖ ≤ ‖b u‖ := hmin hu
      linarith
    · exact ⟨1, by norm_num, fun v hv => (hne ⟨v, hv⟩).elim⟩
  obtain ⟨κ, hκ, hκgap⟩ := hgap
  refine ⟨min 1 κ, lt_min (by norm_num) hκ, fun w hw hwn => ?_⟩
  by_contra hn
  have ht : w ∈ b.target := h.target.symm ▸ hw
  have hw2 : ‖w‖ ≤ 2 := by linarith [min_le_left (1 : ℝ) κ]
  have hmem : b.symm w ∈ A :=
    ⟨mem_closedBall_zero_iff.mpr (hT w hw hw2), not_lt.mp hn⟩
  have hbound := hκgap _ hmem
  rw [b.right_inv ht] at hbound
  linarith [min_le_right (1 : ℝ) κ]

/-- Potentials bounded away from zero stay uniformly away from the filled Julia set. -/
lemma BoettcherData.inverse_far {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) :
    ∀ τ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ w : ℂ,
      1 + τ ≤ ‖w‖ → ε ≤ infDist (b.symm w) (filledSet c) := by
  intro τ hτ
  obtain ⟨N, hN, hbound⟩ := h.inverse_norm_lower_bound (‖c‖ + 3)
  let A : Set ℂ := closedBall 0 N ∩ {w | 1 + τ ≤ ‖w‖}
  have hAc : IsCompact A := (isCompact_closedBall (0 : ℂ) N).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hAo : A ⊆ {w : ℂ | 1 < ‖w‖} := by
    rintro w ⟨-, hw⟩
    change 1 + τ ≤ ‖w‖ at hw
    change 1 < ‖w‖
    linarith
  have hKne : (filledSet c).Nonempty :=
    parabolic_basin_jordan_boundary.landing_filledJulia_nonempty c
  have hgap : ∃ κ > (0 : ℝ), ∀ w ∈ A, κ ≤ infDist (b.symm w) (filledSet c) := by
    by_cases hne : A.Nonempty
    · obtain ⟨w, hw, hmin⟩ := hAc.exists_isMinOn hne
        ((continuous_infDist_pt _).continuousOn.comp
          (h.inverse_continuousOn.mono hAo) (fun _ _ => mem_univ _))
      have hpos : 0 < infDist (b.symm w) (filledSet c) :=
        ((isClosed_filledSet c).notMem_iff_infDist_pos hKne).mp (h.inverse_mapsTo (hAo hw))
      exact ⟨_, hpos, fun v hv => hmin hv⟩
    · exact ⟨1, by norm_num, fun w hw => (hne ⟨w, hw⟩).elim⟩
  obtain ⟨κ, hκ, hκgap⟩ := hgap
  refine ⟨min 1 κ, lt_min (by norm_num) hκ, fun w hw => ?_⟩
  by_cases hwn : ‖w‖ ≤ N
  · exact (min_le_right _ _).trans (hκgap w ⟨mem_closedBall_zero_iff.mpr hwn, hw⟩)
  · apply (min_le_left (1 : ℝ) κ).trans
    apply (le_infDist hKne).mpr
    intro v hv
    have hnorm := hbound w (not_le.mp hwn)
    have hvn := norm_lt_of_mem_filledSet hv
    have hdist := norm_sub_norm_le (b.symm w) v
    rw [← dist_eq_norm] at hdist
    linarith

/-- The supplied injective Böttcher chart has uniformly landing external rays. -/
lemma BoettcherData.uniformRadialLanding {c z : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b)
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hf : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    UniformRadialLanding b.symm :=
  parabolic_basin_jordan_boundary.uniform_ray_landing h.inverse_continuousOn h.inverse_mapsTo
    (fun _ hw => h.inverse_equation hw) h.inverse_near
    (parabolic_basin_jordan_boundary.parabolic_pullbacks_shrink hi hf hper hd hd2 ht)
    (parabolic_basin_jordan_boundary.offcycle_pullbacks_shrink hi hf hper hd hd2 ht)

lemma BoettcherData.range_externalLanding {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (hl : UniformRadialLanding b.symm) :
    range (externalLanding b.symm) = frontier (filledSet c) := by
  apply hl.range_externalLanding h.inverse_continuousOn (isClosed_filledSet c)
    (parabolic_basin_jordan_boundary.landing_filledJulia_nonempty c) h.inverse_mapsTo
    _ h.inverse_near h.inverse_far
  intro w hw
  have hs : w ∈ b.source := h.source.symm ▸ hw
  exact ⟨b w, h.norm_gt_one hs, b.left_inv hs⟩

end Submission.Obl.root_characteristic_loop_common_access
