import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.ContinuumExpansion

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Shrinking of preconnected pullbacks

* `offcycle_pullbacks_shrink`: preconnected sets mapped by a deep even iterate into a small
  closed disc centered on the Julia set, at distance `η` from the marked cycle, are small.
* `parabolic_pullbacks_shrink`: preconnected sets mapped by a deep return iterate into the
  escaping part of a small disc around a point of the parabolic cycle are small.

The second statement is the Leau–Fatou flower argument in the reciprocal coordinate
`kap a ζ` at a simple parabolic point `ζ`: the escaping part of a small disc lies in a
repelling sector `S D` (`petalDepth` larger than `D`), a preconnected set mapped into
`S D` either lies near `ζ`, and then in the deeper sector `S (D + 1/2)`, or near another
preimage of `ζ`, which is a Julia point off the cycle. Pulling back from the last such exit
uses `offcycle_pullbacks_shrink` when many iterates remain and the elementary estimate
`polynomial_preconnected_preimage_small` for the finitely many remaining iterates otherwise.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_jordan_boundary

open normalized_fatou_coordinates_five parabolic_characteristic_component_properties
  parabolic_basin_covering_of_jordan

/-- Away from the marked cycle, preconnected pullbacks of small discs centered on the
Julia set shrink uniformly. -/
theorem offcycle_pullbacks_shrink {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    ∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε > (0:ℝ), ∃ M : ℕ, ∀ m ≥ M,
      ∀ w ∈ frontier (filledJulia c), (∀ j < 5, η ≤ dist w ((Tantibar c)^[j] z)) →
      ∀ C : Set ℂ, IsPreconnected C →
        Set.MapsTo ((Tantibar c)^[2 * m]) C (Metric.closedBall w δ) →
      ∀ x ∈ C, ∀ y ∈ C, dist x y < ε := by
  classical
  have _ := hper
  intro η hη
  let E : Set ℂ :=
    {w | w ∈ frontier (filledJulia c) ∧ ∀ j < 5, η ≤ dist w ((Tantibar c)^[j] z)}
  have hEc : IsClosed E := by
    have he : E = frontier (filledJulia c) ∩
        ⋂ j : ℕ, ⋂ (_ : j < 5), {w | η ≤ dist w ((Tantibar c)^[j] z)} := by
      ext w
      simp only [E, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [he]
    exact isClosed_frontier.inter (isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hE : IsCompact E := (isCompact_filledJulia c).of_isClosed_subset hEc
    (fun w hw => (isClosed_filledJulia c).frontier_subset hw.1)
  have hEP : Disjoint E (closure (criticalTail c)) := by
    refine Set.disjoint_left.mpr fun w hw hwP => ?_
    obtain ⟨i, hi⟩ :=
      closure_criticalTail_inter_frontier_subset_cycle hinj hfix hd hd2 ht ⟨hwP, hw.1⟩
    have h := hw.2 i.val i.isLt
    rw [← hi, dist_self] at h
    linarith
  obtain ⟨r, hr, hthick⟩ := hE.exists_thickening_subset_open
    isClosed_closure.isOpen_compl (Set.disjoint_left.mp hEP)
  have hball (w : E) : Disjoint (ball (w : ℂ) r) (criticalTail c) := by
    apply Set.disjoint_left.mpr
    intro v hv hvP
    exact hthick (ball_subset_thickening w.property r hv) (subset_closure hvP)
  refine ⟨r / 4, by positivity, fun ε hε => ?_⟩
  choose N hN using fun w : E =>
    preconnected_pullbacks_uniformly_shrink hr w.property.1 (hball w) hε
  have hcover : E ⊆ ⋃ w : E, ball (w : ℂ) (r / 4) := by
    intro w hw
    exact mem_iUnion.mpr ⟨⟨w, hw⟩, mem_ball_self (by positivity)⟩
  obtain ⟨s, hs⟩ := hE.elim_finite_subcover (fun w : E => ball (w : ℂ) (r / 4))
    (fun _ => isOpen_ball) hcover
  refine ⟨s.sup N, fun m hm w hwJ hwη C hC hmap x hx y hy => ?_⟩
  have hwE : w ∈ E := ⟨hwJ, hwη⟩
  obtain ⟨w', hw's, hww'⟩ := mem_iUnion₂.mp (hs hwE)
  apply hN w' m ((Finset.le_sup hw's).trans hm) C hC _ x hx y hy
  intro v hv
  apply mem_closedBall.mpr
  have hvd := mem_closedBall.mp (hmap hv)
  have hd' := mem_ball.mp hww'
  exact (dist_triangle _ w (w' : ℂ)).trans (by linarith)

/-- Preconnected sets which a nonconstant polynomial maps into a sufficiently small
closed disc lie in a small disc around a single preimage of its center. -/
lemma polynomial_preconnected_preimage_small {q : Polynomial ℂ} (hq : 0 < q.natDegree)
    (y : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > (0:ℝ), ∀ C : Set ℂ, IsPreconnected C → MapsTo q.eval C (closedBall y κ) →
      ∀ x ∈ C, ∃ x₀, q.eval x₀ = y ∧ C ⊆ ball x₀ ε := by
  classical
  let Z : Set ℂ := q.eval ⁻¹' {y}
  have hne : q ≠ Polynomial.C y := by
    intro he
    rw [he, Polynomial.natDegree_C] at hq
    exact lt_irrefl 0 hq
  have hZ : Z.Finite := by
    simpa only [Z, Polynomial.preimage_eval_singleton hne] using
      Polynomial.rootSet_finite (q - Polynomial.C y) ℂ
  obtain ⟨s, hs, hsep⟩ := finite_positive_common_bound hZ.offDiag.toFinset
    (r := fun p : ℂ × ℂ => dist p.1 p.2) (by
      intro p hp
      exact dist_pos.mpr (hZ.offDiag.mem_toFinset.mp hp).2.2)
  have hsep' : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → s ≤ dist z₁ z₂ := fun z₁ h₁ z₂ h₂ hne =>
    hsep (z₁, z₂) (hZ.offDiag.mem_toFinset.mpr ⟨h₁, h₂, hne⟩)
  set ε' := min ε (s / 2) with hε'
  have hε'pos : 0 < ε' := lt_min hε (half_pos hs)
  let U : Set ℂ := ⋃ z ∈ Z, ball z ε'
  have hUo : IsOpen U := isOpen_biUnion fun _ _ => isOpen_ball
  let A : Set ℂ := q.eval ⁻¹' closedBall y 1
  have hAc : IsClosed A := isClosed_closedBall.preimage q.continuous
  have hA : IsCompact A := by
    have htend : Tendsto (fun w : ℂ => ‖q.eval w‖) (cocompact ℂ) atTop :=
      Polynomial.tendsto_norm_atTop q (Polynomial.natDegree_pos_iff_degree_pos.mp hq)
        tendsto_norm_cocompact_atTop
    obtain ⟨t, ht, hts⟩ := mem_cocompact.mp (htend.eventually_gt_atTop (‖y‖ + 1))
    apply ht.of_isClosed_subset hAc
    intro w hw
    by_contra hwt
    have h1 : ‖y‖ + 1 < ‖q.eval w‖ := hts hwt
    have h2 : dist (q.eval w) y ≤ 1 := mem_closedBall.mp hw
    rw [dist_eq_norm] at h2
    have h3 := norm_sub_norm_le (q.eval w) y
    linarith
  have hB : IsCompact (A \ U) := hA.diff hUo
  have hyB : y ∉ q.eval '' (A \ U) := by
    rintro ⟨w, ⟨-, hwU⟩, hwy⟩
    exact hwU (mem_biUnion (x := w) hwy (mem_ball_self hε'pos))
  have hBc : IsClosed (q.eval '' (A \ U)) := (hB.image q.continuous).isClosed
  obtain ⟨κ', hκ', hball⟩ := Metric.isOpen_iff.mp hBc.isOpen_compl y hyB
  refine ⟨min 1 (κ' / 2), lt_min one_pos (half_pos hκ'), fun C hC hmap x hx => ?_⟩
  have hCU : ∀ v ∈ C, ∃ z ∈ Z, v ∈ ball z ε' := by
    intro v hv
    have hv1 := mem_closedBall.mp (hmap hv)
    by_contra hno
    push Not at hno
    have hvA : v ∈ A := mem_closedBall.mpr (hv1.trans (min_le_left _ _))
    have hvU : v ∉ U := by
      intro hvU
      obtain ⟨z, hz, hvz⟩ := mem_iUnion₂.mp hvU
      exact hno z hz hvz
    have hmem : q.eval v ∈ ball y κ' :=
      mem_ball.mpr (lt_of_le_of_lt hv1 ((min_le_right _ _).trans_lt (half_lt_self hκ')))
    exact hball hmem ⟨v, ⟨hvA, hvU⟩, rfl⟩
  obtain ⟨z₀, hz₀, hxz₀⟩ := hCU x hx
  refine ⟨z₀, hz₀, ?_⟩
  have hsub : C ⊆ ball z₀ ε' := by
    apply hC.subset_left_of_subset_union isOpen_ball
      (isOpen_biUnion fun _ _ => isOpen_ball (x := _) (ε := ε'))
      (v := ⋃ z ∈ Z \ {z₀}, ball z ε')
    · refine Set.disjoint_left.mpr fun v hv1 hv2 => ?_
      obtain ⟨z, ⟨hz, hzz₀⟩, hvz⟩ := mem_iUnion₂.mp hv2
      have hzne : z ≠ z₀ := hzz₀
      have h1 := mem_ball.mp hv1
      have h2 := mem_ball.mp hvz
      have h3 := hsep' z₀ hz₀ z hz hzne.symm
      have h4 := dist_triangle z₀ v z
      rw [dist_comm z₀ v] at h4
      have : ε' ≤ s / 2 := min_le_right _ _
      linarith
    · intro v hv
      obtain ⟨z, hz, hvz⟩ := hCU v hv
      by_cases hzz : z = z₀
      · left
        rw [← hzz]
        exact hvz
      · right
        exact mem_iUnion₂.mpr ⟨z, ⟨hz, hzz⟩, hvz⟩
    · exact ⟨x, hx, hxz₀⟩
  exact hsub.trans (ball_subset_ball (min_le_left _ _))

/-- A simple parabolic fixed point of the return map lies on the Julia set. -/
lemma parabolic_mem_frontier_filledJulia {c ζ : ℂ}
    (hfix : returnMap c ζ = ζ) (hd : deriv (returnMap c) ζ = 1)
    (hd2 : deriv (deriv (returnMap c)) ζ ≠ 0) : ζ ∈ frontier (filledJulia c) := by
  have hK : ζ ∈ filledJulia c := by
    apply mem_filledJulia_of_mem_basin (z := ζ)
    have h : ∀ n : ℕ, (returnMap c)^[n] ζ = ζ := fun n => Function.IsFixedPt.iterate hfix n
    change Tendsto (fun n : ℕ => (returnMap c)^[n] ζ) atTop (𝓝 ζ)
    simp only [h]
    exact tendsto_const_nhds
  rw [(isClosed_filledJulia c).frontier_eq]
  refine ⟨hK, fun hint => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hF : Differentiable ℂ (returnMap c) := differentiable_returnMap c
  have hr2 : 0 < r / 2 := half_pos hr
  have hbound (n : ℕ) :
      ‖deriv (deriv ((returnMap c)^[n])) ζ‖ ≤ 2 * (‖c‖ + 2) / (r / 2) ^ 2 := by
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := ζ)
      (f := (returnMap c)^[n]) (C := ‖c‖ + 2) 2 hr2 (hF.iterate n).diffContOnCl
      (fun w hw => by
        have hwK : w ∈ filledJulia c := hball (by
          rw [Metric.mem_ball]
          rw [Metric.mem_sphere] at hw
          linarith)
        rw [returnMap_iterate]
        exact norm_le_of_mem_filledJulia (iterate_mem_filledJulia hwK _))
    simpa only [iteratedDeriv_two_eq, Nat.factorial_two, Nat.cast_ofNat] using hc
  have hpos : 0 < ‖deriv (deriv (returnMap c)) ζ‖ := norm_pos_iff.mpr hd2
  obtain ⟨n, hn⟩ :=
    exists_nat_gt ((2 * (‖c‖ + 2) / (r / 2) ^ 2) / ‖deriv (deriv (returnMap c)) ζ‖)
  have hlarge : 2 * (‖c‖ + 2) / (r / 2) ^ 2 < (n : ℝ) * ‖deriv (deriv (returnMap c)) ζ‖ :=
    (div_lt_iff₀ hpos).mp hn
  have hc := hbound n
  rw [parabolic_iterate_second_deriv hF hfix hd, norm_mul, Complex.norm_natCast] at hc
  linarith

/-- Depth in the repelling direction of the reciprocal parabolic coordinate. -/
def petalDepth (u : ℂ) : ℝ := |u.im| - u.re

lemma petalDepth_le_two_mul_norm (u : ℂ) : petalDepth u ≤ 2 * ‖u‖ := by
  have h1 := Complex.abs_im_le_norm u
  have h2 := Complex.abs_re_le_norm u
  have h3 := neg_abs_le u.re
  unfold petalDepth
  linarith

lemma petalDepth_step {u e : ℂ} (he : ‖e‖ ≤ 1 / 4) :
    petalDepth (u + 1 + e) ≤ petalDepth u - 1 / 2 ∧ u.re + 3 / 4 ≤ (u + 1 + e).re := by
  have h1 := Complex.abs_re_le_norm e
  have h2 := Complex.abs_im_le_norm e
  have h3 := abs_add_le u.im e.im
  have h4 := neg_abs_le e.re
  simp only [petalDepth, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    add_zero]
  constructor <;> linarith

lemma re_ge_of_petalDepth_le {u : ℂ} {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hd : petalDepth u ≤ D) (hu : 2 * R + 2 * D ≤ ‖u‖) : R ≤ u.re := by
  by_contra hlt
  push Not at hlt
  have h1 := Complex.norm_le_abs_re_add_abs_im u
  have h0 := abs_nonneg u.im
  unfold petalDepth at hd
  rcases abs_cases u.re with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith

/-- The reciprocal coordinate at a simple parabolic fixed point of the return map
turns the return map into a translation by one, up to a quarter. -/
lemma parabolic_coordinate_step {c ζ : ℂ}
    (hfix : returnMap c ζ = ζ) (hd : deriv (returnMap c) ζ = 1)
    (hd2 : deriv (deriv (returnMap c)) ζ ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ v : ℂ, v ≠ ζ → R₀ ≤ ‖kap a ζ v‖ →
      ‖kap a ζ (returnMap c v) - kap a ζ v - 1‖ ≤ 1 / 4 := by
  let p := evenPolynomial c 5
  have hp : p.eval = returnMap c := funext (eval_evenPolynomial c 5)
  have hpfix : p.eval ζ = ζ := (congrFun hp ζ).trans hfix
  have hpder : deriv p.eval = p.derivative.eval := funext (fun _ => Polynomial.deriv p)
  have hpd : p.derivative.eval ζ = 1 := by rw [← Polynomial.deriv, hp]; exact hd
  have hpd2 : p.derivative.derivative.eval ζ ≠ 0 := by
    rw [← Polynomial.deriv, ← hpder, hp]
    exact hd2
  obtain ⟨R, ha, hR⟩ := parabolic_polynomial_factor hpfix hpd hpd2
  have htrans := parabolic_coordinate_increment ha rfl hR
  have hev : ∀ᶠ u : ℂ in Bornology.cobounded ℂ,
      ‖kap (R.eval ζ) ζ (p.eval (kapInv (R.eval ζ) ζ u)) - u - 1‖ ≤ 1 / 4 := by
    rw [Metric.cobounded_eq_cocompact]
    filter_upwards [(Metric.tendsto_nhds.mp htrans) (1 / 4) (by norm_num)] with u hu
    rw [dist_eq_norm] at hu
    exact hu.le
  obtain ⟨R₁, _, hR₁⟩ := (Metric.hasBasis_cobounded_compl_ball (0 : ℂ)).mem_iff.mp hev
  refine ⟨R.eval ζ, ha, max R₁ 1, le_max_right _ _, fun v hv hvR => ?_⟩
  have h := hR₁ (show kap (R.eval ζ) ζ v ∈ (ball (0:ℂ) R₁)ᶜ by
    simp only [mem_compl_iff, mem_ball, dist_zero_right, not_lt]
    exact (le_max_left _ _).trans hvR)
  rw [mem_ofPred_eq, kapInv_kap ha hv, show p.eval v = returnMap c v from congrFun hp v] at h
  exact h

/-- Pullbacks of the escaping part of a small disc around a simple parabolic fixed point
of the return map shrink. -/
lemma parabolic_point_pullbacks_shrink {c z ζ : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hζfix : returnMap c ζ = ζ) (hζd : deriv (returnMap c) ζ = 1)
    (hζd2 : deriv (deriv (returnMap c)) ζ ≠ 0) :
    ∃ r > (0:ℝ), ∀ ε > (0:ℝ), ∃ M : ℕ, ∀ m ≥ M, ∀ C : Set ℂ, IsPreconnected C →
      MapsTo ((Tantibar c)^[10 * m]) C (ball ζ r \ filledJulia c) →
      ∀ x ∈ C, ∀ y ∈ C, dist x y < ε := by
  classical
  obtain ⟨a, ha, R₀, hR₀, hstep⟩ := parabolic_coordinate_step hζfix hζd hζd2
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnk : ∀ v : ℂ, v ≠ ζ → ‖kap a ζ v‖ * (‖a‖ * ‖v - ζ‖) = 1 := by
    intro v hv
    have hpos : 0 < ‖v - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
    rw [norm_kap]
    field_simp
  let S : ℝ → Set ℂ := fun D => {v | v ≠ ζ ∧ D < petalDepth (kap a ζ v)}
  have hS_mono : ∀ D D' : ℝ, D ≤ D' → S D' ⊆ S D :=
    fun D D' h v hv => ⟨hv.1, lt_of_le_of_lt h hv.2⟩
  have hS_ball : ∀ D t : ℝ, 0 < t → 2 / (‖a‖ * t) ≤ D → S D ⊆ ball ζ t := by
    intro D t ht hDt v hv
    obtain ⟨hvζ, hvD⟩ := hv
    have h1 := petalDepth_le_two_mul_norm (kap a ζ v)
    have h2 : 2 / (‖a‖ * t) < 2 * ‖kap a ζ v‖ := by linarith
    rw [div_lt_iff₀ (by positivity)] at h2
    have h3 := hnk v hvζ
    rw [mem_ball, dist_eq_norm]
    by_contra hge
    push Not at hge
    have h4 : ‖kap a ζ v‖ * (‖a‖ * t) ≤ ‖kap a ζ v‖ * (‖a‖ * ‖v - ζ‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hge han.le) (norm_nonneg _)
    linarith
  have hS_step : ∀ (D : ℝ) (v : ℂ), ‖a‖ * ‖v - ζ‖ * R₀ < 1 →
      returnMap c v ∈ S D → v ∈ S (D + 1 / 2) := by
    intro D v hvR hFv
    have hvζ : v ≠ ζ := by
      rintro rfl
      exact hFv.1 hζfix
    have h3 := hnk v hvζ
    have hR : R₀ ≤ ‖kap a ζ v‖ := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < ‖a‖ * ‖v - ζ‖ := mul_pos han (norm_pos_iff.mpr (sub_ne_zero.mpr hvζ))
      have h5 := mul_lt_mul_of_pos_right hlt hpos
      have h6 : R₀ * (‖a‖ * ‖v - ζ‖) = ‖a‖ * ‖v - ζ‖ * R₀ := by ring
      linarith
    obtain ⟨h1, -⟩ := petalDepth_step (u := kap a ζ v) (hstep v hvζ hR)
    have heq : kap a ζ v + 1 + (kap a ζ (returnMap c v) - kap a ζ v - 1) =
        kap a ζ (returnMap c v) := by ring
    rw [heq] at h1
    exact ⟨hvζ, by linarith [hFv.2]⟩
  have hζJ : ζ ∈ frontier (filledJulia c) := parabolic_mem_frontier_filledJulia hζfix hζd hζd2
  have hζK : ζ ∈ filledJulia c := (isClosed_filledJulia c).frontier_subset hζJ
  have htrap : ∀ D : ℝ, 0 ≤ D → ∃ r > (0:ℝ), ball ζ r \ filledJulia c ⊆ S D := by
    intro D hD
    refine ⟨1 / (‖a‖ * (2 * R₀ + 2 * D + 1)), by positivity, ?_⟩
    rintro v ⟨hvb, hvK⟩
    have hvζ : v ≠ ζ := by
      rintro rfl
      exact hvK hζK
    refine ⟨hvζ, ?_⟩
    by_contra hle
    push Not at hle
    apply hvK
    have hv0 : 2 * R₀ + 2 * D ≤ ‖kap a ζ v‖ := by
      have h3 := hnk v hvζ
      rw [mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity)] at hvb
      by_contra hlt
      push Not at hlt
      have hpos : 0 < ‖a‖ * ‖v - ζ‖ := mul_pos han (norm_pos_iff.mpr (sub_ne_zero.mpr hvζ))
      have h5 := mul_lt_mul_of_pos_right hlt hpos
      have h6 : (2 * R₀ + 2 * D) * (‖a‖ * ‖v - ζ‖) ≤
          ‖v - ζ‖ * (‖a‖ * (2 * R₀ + 2 * D + 1)) := by
        have : 0 ≤ ‖a‖ * ‖v - ζ‖ := hpos.le
        nlinarith
      linarith
    have horb : ∀ n : ℕ, (returnMap c)^[n] v ≠ ζ ∧
        petalDepth (kap a ζ ((returnMap c)^[n] v)) ≤ D ∧
        R₀ + (n : ℝ) / 2 ≤ (kap a ζ ((returnMap c)^[n] v)).re := by
      intro n
      induction n with
      | zero =>
        simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_div, add_zero]
        exact ⟨hvζ, hle, re_ge_of_petalDepth_le hD (by linarith) hle hv0⟩
      | succ n ih =>
        obtain ⟨hn1, hn2, hn3⟩ := ih
        rw [Function.iterate_succ_apply']
        generalize (returnMap c)^[n] v = w at hn1 hn2 hn3 ⊢
        have hn0 : (0:ℝ) ≤ (n : ℝ) / 2 := by positivity
        have hR : R₀ ≤ ‖kap a ζ w‖ := by
          have := Complex.re_le_norm (kap a ζ w)
          linarith
        obtain ⟨h1, h2⟩ := petalDepth_step (u := kap a ζ w) (hstep w hn1 hR)
        have heq : kap a ζ w + 1 + (kap a ζ (returnMap c w) - kap a ζ w - 1) =
            kap a ζ (returnMap c w) := by ring
        rw [heq] at h1 h2
        refine ⟨?_, by linarith, ?_⟩
        · intro hFw
          rw [hFw, kap_self, Complex.zero_re] at h2
          linarith
        · push_cast
          linarith
    have hs : Tendsto (fun n : ℕ => kap a ζ ((returnMap c)^[n] v)) atTop (cocompact ℂ) := by
      apply tendsto_cocompact_of_norm
      apply tendsto_atTop_mono (fun n => (horb n).2.2.trans (Complex.re_le_norm _))
      exact tendsto_atTop_add_const_left _ R₀
        (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have hbasin : v ∈ basin (returnMap c) ζ := by
      show Tendsto (fun n : ℕ => (returnMap c)^[n] v) atTop (𝓝 ζ)
      apply ((tendsto_kapInv (z := ζ) ha).comp hs).congr
      intro n
      exact kapInv_kap ha (horb n).1
    exact mem_filledJulia_of_mem_basin hbasin
  let P : Set ℂ := {y | returnMap c y = ζ ∧ y ≠ ζ}
  have hPfin : P.Finite := by
    have hne : evenPolynomial c 5 ≠ Polynomial.C ζ := by
      intro he
      have h := natDegree_evenPolynomial c 5
      rw [he, Polynomial.natDegree_C] at h
      norm_num at h
    have hfin : ((evenPolynomial c 5).eval ⁻¹' {ζ}).Finite := by
      simpa only [Polynomial.preimage_eval_singleton hne] using
        Polynomial.rootSet_finite (evenPolynomial c 5 - Polynomial.C ζ) ℂ
    apply hfin.subset
    intro y hy
    simp only [mem_preimage, mem_singleton_iff, eval_evenPolynomial]
    exact hy.1
  have hPJ : ∀ y ∈ P, y ∈ frontier (filledJulia c) := by
    intro y hy
    apply (iterate_mem_frontier_filledJulia_iff c y 10).mp
    change returnMap c y ∈ frontier (filledJulia c)
    rw [hy.1]
    exact hζJ
  have hcycfix : ∀ k : ℕ, returnMap c ((Tantibar c)^[k] z) = (Tantibar c)^[k] z := by
    intro k
    change (Tantibar c)^[10] ((Tantibar c)^[k] z) = (Tantibar c)^[k] z
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
    exact congrArg _ (returnMap_fixed hfix)
  have hPcyc : ∀ y ∈ P, ∀ k : ℕ, y ≠ (Tantibar c)^[k] z := by
    intro y hy k hyk
    apply hy.2
    rw [← hy.1, hyk, hcycfix k]
  obtain ⟨η, hη, hηle⟩ := finite_positive_common_bound (hPfin.toFinset ×ˢ Finset.range 5)
    (r := fun yk : ℂ × ℕ => dist yk.1 ((Tantibar c)^[yk.2] z)) (by
      rintro ⟨y, k⟩ hyk
      rw [Finset.mem_product, Set.Finite.mem_toFinset] at hyk
      exact dist_pos.mpr (hPcyc y hyk.1 k))
  have hPη : ∀ y ∈ P, ∀ k < 5, η ≤ dist y ((Tantibar c)^[k] z) := by
    intro y hy k hk
    exact hηle (y, k)
      (Finset.mem_product.mpr ⟨hPfin.mem_toFinset.mpr hy, Finset.mem_range.mpr hk⟩)
  obtain ⟨δ, hδ, hG1⟩ := offcycle_pullbacks_shrink hinj hfix hper hd hd2 ht η hη
  set ε₁ := min δ (1 / (‖a‖ * R₀)) with hε₁
  have hε₁pos : 0 < ε₁ := lt_min hδ (by positivity)
  obtain ⟨κ₁, hκ₁, hA1⟩ := polynomial_preconnected_preimage_small
    (q := evenPolynomial c 5) (by rw [natDegree_evenPolynomial]; positivity) ζ hε₁pos
  set D₀ := 2 / (‖a‖ * κ₁) with hD₀
  have hD₀pos : 0 < D₀ := by positivity
  have hone : ∀ (C' : Set ℂ) (D : ℝ), IsPreconnected C' → D₀ ≤ D →
      MapsTo (returnMap c) C' (S D) → C' ⊆ S (D + 1 / 2) ∨ ∃ y ∈ P, C' ⊆ ball y ε₁ := by
    intro C' D hC' hD hmap
    rcases C'.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · left
      rw [he]
      exact empty_subset _
    have hmap' : MapsTo (evenPolynomial c 5).eval C' (closedBall ζ κ₁) := by
      intro v hv
      show Polynomial.eval v (evenPolynomial c 5) ∈ closedBall ζ κ₁
      rw [eval_evenPolynomial]
      exact ball_subset_closedBall (hS_ball D₀ κ₁ hκ₁ hD₀.ge (hS_mono _ _ hD (hmap hv)))
    obtain ⟨x₀, hx₀, hsub⟩ := hA1 C' hC' hmap' x hx
    rw [eval_evenPolynomial] at hx₀
    by_cases hx₀ζ : x₀ = ζ
    · left
      intro v hv
      apply hS_step D v _ (hmap hv)
      have hvb := mem_ball.mp (hsub hv)
      rw [hx₀ζ, dist_eq_norm] at hvb
      have h := lt_of_lt_of_le hvb (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h
      have h7 : ‖a‖ * ‖v - ζ‖ * R₀ = ‖v - ζ‖ * (‖a‖ * R₀) := by ring
      rw [h7]
      exact h
    · right
      exact ⟨x₀, ⟨hx₀, hx₀ζ⟩, hsub⟩
  have hback : ∀ (m : ℕ) (C : Set ℂ), IsPreconnected C →
      (Tantibar c)^[10 * m] '' C ⊆ S D₀ →
      ∀ k ≤ m, (Tantibar c)^[10 * (m - k)] '' C ⊆ S (D₀ + (k : ℝ) / 2) ∨
        ∃ i < m, ∃ y ∈ P, (Tantibar c)^[10 * i] '' C ⊆ ball y ε₁ ∧
          (Tantibar c)^[10 * (i + 1)] '' C ⊆ S (D₀ + ((m - (i + 1) : ℕ) : ℝ) / 2) := by
    intro m C hC h0 k
    induction k with
    | zero =>
      intro _
      left
      simpa only [Nat.sub_zero, Nat.cast_zero, zero_div, add_zero] using h0
    | succ k ih =>
      intro hk
      rcases ih (by omega) with hnear | hexit
      · have hmk : m - k = (m - (k + 1)) + 1 := by omega
        have hCn : IsPreconnected ((Tantibar c)^[10 * (m - (k + 1))] '' C) :=
          hC.image _ ((continuous_tantibar c).iterate _).continuousOn
        have hmapn : MapsTo (returnMap c) ((Tantibar c)^[10 * (m - (k + 1))] '' C)
            (S (D₀ + (k : ℝ) / 2)) := by
          rintro _ ⟨x, hx, rfl⟩
          apply hnear
          refine ⟨x, hx, ?_⟩
          rw [hmk, show 10 * (m - (k + 1) + 1) = 10 + 10 * (m - (k + 1)) by ring,
            Function.iterate_add_apply]
          rfl
        have hk0 : (0:ℝ) ≤ (k : ℝ) / 2 := by positivity
        rcases hone _ _ hCn (by linarith) hmapn with h | ⟨y, hy, hsub⟩
        · left
          have he : D₀ + ((k + 1 : ℕ) : ℝ) / 2 = D₀ + (k : ℝ) / 2 + 1 / 2 := by
            push_cast
            ring
          rw [he]
          exact h
        · right
          refine ⟨m - (k + 1), by omega, y, hy, hsub, ?_⟩
          have h1 : m - (m - (k + 1) + 1) = k := by omega
          rw [h1, ← hmk]
          exact hnear
      · right
        exact hexit
  obtain ⟨r, hr, htrapr⟩ := htrap D₀ hD₀pos.le
  refine ⟨r, hr, fun ε hε => ?_⟩
  obtain ⟨I, hI⟩ := hG1 ε hε
  have hAi : ∀ i : ℕ, ∃ κ > (0:ℝ), ∀ C : Set ℂ, IsPreconnected C →
      MapsTo ((Tantibar c)^[10 * (i + 1)]) C (closedBall ζ κ) →
      ∀ x ∈ C, ∀ y ∈ C, dist x y < ε := by
    intro i
    obtain ⟨κ, hκ, hA⟩ := polynomial_preconnected_preimage_small
      (q := evenPolynomial c (5 * (i + 1))) (by rw [natDegree_evenPolynomial]; positivity)
      ζ (half_pos hε)
    refine ⟨κ, hκ, fun C hC hmap x hx y hy => ?_⟩
    have hmap' : MapsTo (evenPolynomial c (5 * (i + 1))).eval C (closedBall ζ κ) := by
      intro v hv
      show Polynomial.eval v (evenPolynomial c (5 * (i + 1))) ∈ closedBall ζ κ
      rw [eval_evenPolynomial, show 2 * (5 * (i + 1)) = 10 * (i + 1) by ring]
      exact hmap hv
    obtain ⟨x₀, -, hsub⟩ := hA C hC hmap' x hx
    have h1 := mem_ball.mp (hsub hx)
    have h2 := mem_ball.mp (hsub hy)
    calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by rw [dist_comm x₀ y]; exact add_lt_add h1 h2
      _ = ε := add_halves ε
  choose κ hκ hAκ using hAi
  obtain ⟨κm, hκm, hκmle⟩ := finite_positive_common_bound (Finset.range I) (r := κ)
    (fun i _ => hκ i)
  refine ⟨I + 1 + ⌈8 / (‖a‖ * ε)⌉₊ + ⌈4 / (‖a‖ * κm)⌉₊,
    fun m hm C hC hmap x hx y hy => ?_⟩
  have h0 : (Tantibar c)^[10 * m] '' C ⊆ S D₀ := by
    rintro _ ⟨v, hv, rfl⟩
    exact htrapr (hmap hv)
  rcases hback m C hC h0 m le_rfl with hnear | ⟨i, him, w, hw, hsub, hsub'⟩
  · simp only [Nat.sub_self, mul_zero, Function.iterate_zero, image_id] at hnear
    have hm8 : 8 / (‖a‖ * ε) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈8 / (‖a‖ * ε)⌉₊ ≤ m))
    have hball := hS_ball (D₀ + (m : ℝ) / 2) (ε / 2) (half_pos hε) (by
      have he : 2 / (‖a‖ * (ε / 2)) = 8 / (‖a‖ * ε) / 2 := by
        field_simp
        ring
      rw [he]
      linarith)
    have h1 := mem_ball.mp (hball (hnear hx))
    have h2 := mem_ball.mp (hball (hnear hy))
    calc dist x y ≤ dist x ζ + dist ζ y := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by rw [dist_comm ζ y]; exact add_lt_add h1 h2
      _ = ε := add_halves ε
  · by_cases hiI : I ≤ i
    · apply hI (5 * i) (by omega) w (hPJ w hw) (hPη w hw) C hC _ x hx y hy
      intro v hv
      rw [show 2 * (5 * i) = 10 * i by ring]
      exact closedBall_subset_closedBall (min_le_left _ _)
        (ball_subset_closedBall (hsub ⟨v, hv, rfl⟩))
    · push Not at hiI
      apply hAκ i C hC _ x hx y hy
      intro v hv
      have hv' := hsub' ⟨v, hv, rfl⟩
      have hk : 4 / (‖a‖ * κm) ≤ ((m - (i + 1) : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans
          (by exact_mod_cast (by omega : ⌈4 / (‖a‖ * κm)⌉₊ ≤ m - (i + 1)))
      have hb := hS_ball _ κm hκm (by
        have he : 2 / (‖a‖ * κm) = 4 / (‖a‖ * κm) / 2 := by ring
        rw [he]
        linarith) hv'
      exact closedBall_subset_closedBall (hκmle i (Finset.mem_range.mpr hiI))
        (ball_subset_closedBall hb)

/-- Preconnected pullbacks of the escaping part of a small disc around any point of
the parabolic cycle shrink uniformly. -/
theorem parabolic_pullbacks_shrink {c z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    ∃ r > (0:ℝ), ∀ ε > (0:ℝ), ∃ M : ℕ, ∀ m ≥ M, ∀ j < 5, ∀ C : Set ℂ, IsPreconnected C →
      Set.MapsTo ((Tantibar c)^[10 * m]) C
        (Metric.ball ((Tantibar c)^[j] z) r \ filledJulia c) →
      ∀ x ∈ C, ∀ y ∈ C, dist x y < ε := by
  have hpt : ∀ j : ℕ, ∃ r > (0:ℝ), ∀ ε > (0:ℝ), ∃ M : ℕ, ∀ m ≥ M, ∀ C : Set ℂ,
      IsPreconnected C →
      MapsTo ((Tantibar c)^[10 * m]) C (ball ((Tantibar c)^[j] z) r \ filledJulia c) →
      ∀ x ∈ C, ∀ y ∈ C, dist x y < ε := by
    intro j
    have h := cycle_simple_parabolic hfix hd hd2 j 1 (by norm_num)
    simp only [Function.iterate_one] at h
    exact parabolic_point_pullbacks_shrink hinj hfix hper hd hd2 ht h.1 h.2.1 h.2.2
  choose r hr hM using hpt
  obtain ⟨r₀, hr₀, hr₀le⟩ := finite_positive_common_bound (Finset.range 5) (r := r)
    (fun j _ => hr j)
  refine ⟨r₀, hr₀, fun ε hε => ?_⟩
  choose M hM' using fun j => hM j ε hε
  refine ⟨(Finset.range 5).sup M, fun m hm j hj C hC hmap => ?_⟩
  apply hM' j m ((Finset.le_sup (Finset.mem_range.mpr hj)).trans hm) C hC
  intro v hv
  obtain ⟨hb, hK⟩ := hmap hv
  exact ⟨ball_subset_ball (hr₀le j (Finset.mem_range.mpr hj)) hb, hK⟩

end Submission.Obl.parabolic_basin_jordan_boundary
