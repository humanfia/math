import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Saturation
import Submission.Obl.parabolic_characteristic_component_properties.Parabolic

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric

/-- A closed set with the fibre bound has closed first-coordinate projection. -/
theorem isClosed_fst_image {C : Set (ℂ × ℂ)} (hC : IsClosed C)
    (hbound : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ, (x, y) ∈ C → ‖x‖ ≤ r → ‖y‖ ≤ s) :
    IsClosed (Prod.fst '' C) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hk := isCompact_slice hC hbound (isCompact_closedBall x 1)
  have hp : IsClosed (Prod.fst '' (C ∩ Prod.fst ⁻¹' closedBall x 1)) :=
    (hk.image continuous_fst).isClosed
  have hs : ball x 1 ∩ (Prod.fst '' C) ⊆
      Prod.fst '' (C ∩ Prod.fst ⁻¹' closedBall x 1) := by
    rintro y ⟨hy, p, hpC, rfl⟩
    exact ⟨p, ⟨hpC, ball_subset_closedBall hy⟩, rfl⟩
  have hxc : x ∈ closure (ball x 1 ∩ (Prod.fst '' C)) :=
    isOpen_ball.inter_closure ⟨mem_ball_self (by norm_num), hx⟩
  have hxp := closure_minimal hs hp hxc
  exact image_mono inter_subset_left hxp

/-- A simple parabolic germ cannot have all of its forward images avoid a fixed
open ball. The reciprocal images would be uniformly bounded, contradicting
the linear growth of the second derivative of the iterates. -/
theorem parabolic_iterates_not_avoid_ball {F : ℂ → ℂ} {z a : ℂ} {V : Set ℂ} {δ : ℝ}
    (hF : Differentiable ℂ F) (hz : F z = z) (hd : deriv F z = 1)
    (hd2 : deriv (deriv F) z ≠ 0) (hV : V ∈ 𝓝 z) (hδ : 0 < δ) :
    ¬ ∀ n : ℕ, ∀ w ∈ V, δ ≤ ‖F^[n] w - a‖ := by
  intro hav
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hr2 : 0 < r / 2 := half_pos hr
  have hclosedV : closedBall z (r / 2) ⊆ V := by
    intro w hw
    apply hball
    rw [mem_closedBall] at hw
    rw [mem_ball]
    linarith
  have hza : z - a ≠ 0 := by
    have ht := hav 0 z (mem_of_mem_nhds hV)
    simpa only [iterate_zero_apply] using ne_zero_of_norm_ne_zero (ne_of_gt (hδ.trans_le ht))
  let H : ℂ → ℂ := fun w => (w - a)⁻¹
  have hHa : AnalyticAt ℂ H z := (analyticAt_id.sub analyticAt_const).inv hza
  have hHd : deriv H z ≠ 0 := by
    have hh : HasDerivAt H (-(1 : ℂ) / (z - a) ^ 2) z :=
      ((hasDerivAt_id z).sub_const a).inv hza
    rw [hh.deriv]
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ hza)
  have hiter (n : ℕ) : F^[n] z = z := IsFixedPt.iterate hz n
  have hder (n : ℕ) : deriv (F^[n]) z = 1 := by
    simpa using (((hd ▸ (hF z).hasDerivAt : HasDerivAt F 1 z)).iterate z hz n).deriv
  have hj (n : ℕ) : deriv (deriv (H ∘ F^[n])) z =
      deriv (deriv H) z + (n : ℂ) * (deriv H z * deriv (deriv F) z) := by
    have hHcd : ContDiffAt ℂ 2 H (F^[n] z) := by
      rw [hiter n]
      exact hHa.contDiffAt
    have hh := iteratedDeriv_comp_two hHcd (hF.iterate n).contDiff.contDiffAt
    rw [parabolic_characteristic_component_properties.iteratedDeriv_two_eq,
      parabolic_characteristic_component_properties.iteratedDeriv_two_eq,
      parabolic_characteristic_component_properties.iteratedDeriv_two_eq,
      hiter n, hder n, parabolic_characteristic_component_properties.parabolic_iterate_second_deriv
        hF hz hd n] at hh
    rw [hh]
    ring
  have hbound (n : ℕ) : ‖deriv (deriv (H ∘ F^[n])) z‖ ≤ 2 * δ⁻¹ / (r / 2) ^ 2 := by
    have hdiff : DiffContOnCl ℂ (H ∘ F^[n]) (ball z (r / 2)) := by
      apply ((hF.iterate n).diffContOnCl.sub_const a).inv
      intro w hw
      have hwV : w ∈ V := hclosedV (by simpa only [closure_ball z (ne_of_gt hr2)] using hw)
      exact ne_zero_of_norm_ne_zero (ne_of_gt (hδ.trans_le (hav n w hwV)))
    have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (c := z) (C := δ⁻¹) (f := H ∘ F^[n]) 2 hr2 hdiff (fun w hw => ?_)
    · simpa only [parabolic_characteristic_component_properties.iteratedDeriv_two_eq,
        Nat.factorial_two, Nat.cast_ofNat] using hh
    · change ‖(F^[n] w - a)⁻¹‖ ≤ δ⁻¹
      rw [norm_inv]
      exact inv_anti₀ hδ (hav n w (hclosedV (sphere_subset_closedBall hw)))
  let A : ℂ := deriv H z * deriv (deriv F) z
  have hA : 0 < ‖A‖ := norm_pos_iff.mpr (mul_ne_zero hHd hd2)
  have hlinear (n : ℕ) : (n : ℝ) * ‖A‖ ≤
      2 * δ⁻¹ / (r / 2) ^ 2 + ‖deriv (deriv H) z‖ := by
    calc
      (n : ℝ) * ‖A‖ = ‖(n : ℂ) * A‖ := by simp only [norm_mul, Complex.norm_natCast]
      _ = ‖deriv (deriv (H ∘ F^[n])) z - deriv (deriv H) z‖ := by simp only [hj, add_sub_cancel_left, A]
      _ ≤ ‖deriv (deriv (H ∘ F^[n])) z‖ + ‖deriv (deriv H) z‖ := norm_sub_le _ _
      _ ≤ 2 * δ⁻¹ / (r / 2) ^ 2 + ‖deriv (deriv H) z‖ := add_le_add (hbound n) le_rfl
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((2 * δ⁻¹ / (r / 2) ^ 2 + ‖deriv (deriv H) z‖) / ‖A‖)
  exact (not_lt_of_ge (hlinear n)) ((div_lt_iff₀ hA).mp hn)

/-- Forward images of every neighbourhood of a simple parabolic fixed point
are dense in the plane. -/
theorem dense_parabolic_forward_images {F : ℂ → ℂ} {z : ℂ} {V : Set ℂ}
    (hF : Differentiable ℂ F) (hz : F z = z) (hd : deriv F z = 1)
    (hd2 : deriv (deriv F) z ≠ 0) (hV : V ∈ 𝓝 z) :
    Dense (⋃ n : ℕ, F^[n] '' V) := by
  intro a
  by_contra ha
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds ha)
  apply parabolic_iterates_not_avoid_ball hF hz hd hd2 hV hδ
  intro n w hw
  by_contra hlt
  have hm : F^[n] w ∈ ball a δ := mem_ball.mpr (by simpa only [dist_eq_norm] using lt_of_not_ge hlt)
  exact hball hm (subset_closure (mem_iUnion.mpr ⟨n, w, hw, rfl⟩))

/-- Properness of the first projection and parabolic density give a nonempty
fibre over every base point, before any analyticity of the saturation is known. -/
theorem exists_fiber_of_parabolic_saturation {F G E : ℂ → ℂ} {z : ℂ} {V : Set ℂ}
    (hF : Differentiable ℂ F) (hz : F z = z) (hd : deriv F z = 1)
    (hd2 : deriv (deriv F) z ≠ 0) (hV : V ∈ 𝓝 z)
    (hbound : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ,
      (x, y) ∈ saturation F G E V → ‖x‖ ≤ r → ‖y‖ ≤ s) (x : ℂ) :
    ∃ y : ℂ, (x, y) ∈ saturation F G E V := by
  have hs : (⋃ n : ℕ, F^[n] '' V) ⊆ Prod.fst '' saturation F G E V := by
    intro v hv
    obtain ⟨n, w, hw, rfl⟩ := mem_iUnion.mp hv
    exact ⟨_, iterate_pair_mem_saturation F G E hw n, rfl⟩
  have hc := isClosed_fst_image (isClosed_saturation F G E V) hbound
  have hx := closure_minimal hs hc (dense_parabolic_forward_images hF hz hd hd2 hV x)
  obtain ⟨p, hp, hpx⟩ := hx
  exact ⟨p.2, hpx ▸ hp⟩

end Submission.Obl.basin_graph_saturation_local_equations
