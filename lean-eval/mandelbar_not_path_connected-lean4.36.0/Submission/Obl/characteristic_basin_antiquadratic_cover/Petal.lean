import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_basin_antiquadratic_cover.Exhaustion
import Submission.Obl.marked_parabolic_fatou_reflection.Dynamics
import Submission.Obl.marked_parabolic_fatou_reflection.Absorption

open Set Filter Topology Function Metric Complex
open LeanEval.ComplexAnalysis

namespace Submission.Obl.characteristic_basin_antiquadratic_cover

open normalized_fatou_coordinates_five marked_parabolic_fatou_reflection

/-- The total reciprocal coordinate and its total inverse are algebraic inverses. -/
theorem uncoord_coord_all {a z s : ℂ} (ha : a ≠ 0) (w : ℂ) :
    uncoord a z s (coord a z s w) = w := by
  by_cases hw : w = z
  · subst w
    simp [uncoord, coord, kap, kapInv]
  · exact uncoord_coord ha hw

theorem coord_uncoord_all {a z s : ℂ} (ha : a ≠ 0) (u : ℂ) :
    coord a z s (uncoord a z s u) = u := by
  by_cases hu : u + s = 0
  · have he : u = -s := eq_neg_of_add_eq_zero_left hu
    subst u
    simp [uncoord, coord, kap, kapInv]
  · exact coord_uncoord ha hu

/-- An escaping even-return orbit eventually reaches every right half-plane. -/
theorem exists_re_gt_of_escaping_return {G : ℂ → ℂ} {e : ℂ} {R1 R K : ℝ}
    (h : Good G e R1 R K) {v : ℕ → ℂ}
    (hs : ∀ n, v (n + 1) = G (G (v n)))
    (ht : Tendsto v atTop (cocompact ℂ)) (H : ℝ) : ∃ n, H < (v n).re := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_mem_good_petal h (Eventually.of_forall hs) ht)
  have horbit : ∀ j : ℕ, v (N + j) = (Fmap G)^[j] (v N) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show N + (j + 1) = (N + j) + 1 by omega, hs, ih,
        Function.iterate_succ_apply']
      rfl
  obtain ⟨j, hj⟩ := exists_nat_gt ((H - (v N).re) * (4 / 3))
  refine ⟨N + j, ?_⟩
  rw [horbit]
  have hh := h.iterate_re (hN N le_rfl) j
  linarith

/-- A reciprocal right half-plane is a simply connected absorbing petal. -/
theorem reciprocal_halfplane_petal {a z s e : ℂ} {R1 R K : ℝ} {T G : ℂ → ℂ}
    (ha : a ≠ 0) (hz : T z = z)
    (hG : ∀ u, G u = coord a z s (T (uncoord a z s u)))
    (hg : Good G e R1 R K) :
    ∃ P : Set ℂ, IsOpen P ∧ IsSimplyConnected P ∧
      MapsTo (fun w => T (T w)) P P ∧
      (∀ w ∈ P, Tendsto (fun n : ℕ => (fun v => T (T v))^[n] w) atTop (𝓝 z)) ∧
      (∀ w : ℂ, Tendsto (fun n : ℕ => (fun v => T (T v))^[n] w) atTop (𝓝 z) →
        (∀ n : ℕ, (fun v => T (T v))^[n] w ≠ z) →
        ∃ n : ℕ, (fun v => T (T v))^[n] w ∈ P) := by
  let H : ℝ := R + ‖s‖ + 1
  let V : Set ℂ := {u | H < u.re}
  let P : Set ℂ := uncoord a z s '' V
  have hVo : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hVn : V.Nonempty := ⟨((H + 1 : ℝ) : ℂ), by change H < H + 1; linarith⟩
  have hVsc : IsSimplyConnected V := by
    let : ContractibleSpace V := (convex_halfSpace_re_gt H).contractibleSpace hVn
    exact (inferInstance : SimplyConnectedSpace V)
  have hVp : V ⊆ petal R := by
    intro u hu
    have hR := hg.eight_le
    have hs := norm_nonneg s
    have hr := re_le_rho u
    change H < u.re at hu
    change R < rho u
    dsimp only [H] at hu
    linarith
  have hVs : ∀ u ∈ V, u + s ≠ 0 := by
    intro u hu he
    have hR := hg.eight_le
    have hs := (abs_le.mp (Complex.abs_re_le_norm s)).1
    have hre := congrArg Complex.re he
    simp only [Complex.add_re, Complex.zero_re] at hre
    change H < u.re at hu
    dsimp only [H] at hu
    linarith
  have hud : DifferentiableOn ℂ (uncoord a z s) V :=
    fun u hu => (differentiableAt_uncoord (hVs u hu)).differentiableWithinAt
  have hui : InjOn (uncoord a z s) V := by
    intro u hu v hv he
    have hh := congrArg (coord a z s) he
    simpa only [coord_uncoord_all ha] using hh
  obtain ⟨q, hqs, hqt, _, _, _⟩ := analytic_chart_of_injOn hVo hud hui
  have hPo : IsOpen P := by
    change IsOpen (uncoord a z s '' V)
    rw [← hqt]
    exact q.open_target
  have hPsc : IsSimplyConnected P := by
    change IsSimplyConnected (uncoord a z s '' V)
    rw [← hqt]
    exact simplyConnected_target_of_chart q (hqs.symm ▸ hVsc)
  have hVm : MapsTo (Fmap G) V V := by
    intro u hu
    have hb := hg.stepF_re u (half_lt_norm_of_mem_petal (hVp hu)).le
    change H < u.re at hu
    change H < (G (G u)).re
    linarith
  have hconj : ∀ u, T (T (uncoord a z s u)) = uncoord a z s (Fmap G u) := by
    intro u
    simp only [Fmap, hG, uncoord_coord_all ha]
  have hiter : ∀ (n : ℕ) (u : ℂ),
      (fun v => T (T v))^[n] (uncoord a z s u) =
        uncoord a z s ((Fmap G)^[n] u) := by
    intro n u
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hconj,
        Function.iterate_succ_apply']
  refine ⟨P, hPo, hPsc, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨Fmap G u, hVm hu, (hconj u).symm⟩
  · rintro _ ⟨u, hu, rfl⟩
    have ht := (uncoord_tendsto (z := z) (s := s) ha).comp (hg.tendsto_iterate (hVp hu))
    exact ht.congr (fun n => (hiter n u).symm)
  · intro w hw hn
    obtain ⟨ht, hs⟩ := coordinate_even_sequence ha hz hG hw hn
      (fun n => Function.iterate_succ_apply' (fun v => T (T v)) n w)
    obtain ⟨n, hh⟩ := exists_re_gt_of_escaping_return hg hs ht H
    exact ⟨n, coord a z s ((fun v => T (T v))^[n] w), hh,
      uncoord_coord_all ha _⟩

end Submission.Obl.characteristic_basin_antiquadratic_cover
