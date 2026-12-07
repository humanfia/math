import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_covering_of_jordan.ParabolicCoordinate
import Submission.Obl.parabolic_characteristic_component_properties.Basin

open Set Filter Topology Function Metric

namespace Submission.Obl.parabolic_basin_covering_of_jordan

open normalized_fatou_coordinates_five parabolic_characteristic_component_properties

lemma real_growth_of_half_step {s : ℕ → ℝ}
    (hs : ∀ n, s n + 1 / 2 ≤ s (n + 1)) (n : ℕ) : s 0 + n / 2 ≤ s n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hh := hs n
      push_cast
      linarith

set_option maxHeartbeats 1000000 in
/-- A reciprocal coordinate with translation increment at infinity gives an open
attracting petal which absorbs every convergent orbit avoiding the fixed point. -/
lemma interior_basin_of_translation_at_infinity {F : ℂ → ℂ} {a z w : ℂ}
    (ha : a ≠ 0) (hF : Continuous F)
    (htrans : Tendsto (fun u : ℂ => kap a z (F (kapInv a z u)) - u)
      (cocompact ℂ) (𝓝 1))
    (ht : Tendsto (fun n : ℕ => F^[n] w) atTop (𝓝 z))
    (hne : ∀ n : ℕ, F^[n] w ≠ z) :
    w ∈ interior (basin F z) := by
  let G : ℂ → ℂ := fun u => kap a z (F (kapInv a z u))
  have hfar : ∀ᶠ u : ℂ in Bornology.cobounded ℂ, u.re + 1 / 2 ≤ (G u).re := by
    have hh := ((Complex.continuous_re.tendsto (1 : ℂ)).comp htrans).eventually
      (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re))
    rw [Metric.cobounded_eq_cocompact]
    filter_upwards [hh] with u hu
    change 1 / 2 < (G u - u).re at hu
    simp only [Complex.sub_re] at hu
    linarith
  obtain ⟨R₀, _, hR₀⟩ := (Metric.hasBasis_cobounded_compl_ball (0 : ℂ)).mem_iff.mp hfar
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hgrowth (u : ℂ) (hu : R₀ ≤ ‖u‖) : u.re + 1 / 2 ≤ (G u).re := by
    apply hR₀
    simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hu
  have hstep (u : ℂ) (hu : R < u.re) : R < (G u).re ∧ u.re + 1 / 2 ≤ (G u).re := by
    have hh := hgrowth u ((le_max_left R₀ 1).trans (hu.le.trans (Complex.re_le_norm u)))
    exact ⟨by linarith, hh⟩
  have hiter (u : ℂ) (hu : R < u.re) (n : ℕ) : R < (G^[n] u).re := by
    induction n with
    | zero => exact hu
    | succ n ih => simpa only [Function.iterate_succ_apply'] using (hstep _ ih).1
  have hescape (u : ℂ) (hu : R < u.re) :
      Tendsto (fun n : ℕ => G^[n] u) atTop (cocompact ℂ) := by
    apply tendsto_cocompact_of_norm
    have hlow (n : ℕ) : u.re + n / 2 ≤ ‖G^[n] u‖ := by
      apply (real_growth_of_half_step (s := fun n => (G^[n] u).re) (fun n => ?_) n).trans
        (Complex.re_le_norm _)
      simpa only [Function.iterate_succ_apply'] using (hstep _ (hiter u hu n)).2
    apply tendsto_atTop_mono hlow
    exact tendsto_atTop_add_const_left _ u.re
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  let P : Set ℂ := {v | v ≠ z ∧ R < (kap a z v).re}
  have hPo : IsOpen P := by
    exact (continuousOn_kap ha).isOpen_inter_preimage isOpen_ne
      (isOpen_lt continuous_const Complex.continuous_re)
  have hconj (v : ℂ) (hv : v ≠ z) : kap a z (F v) = G (kap a z v) := by
    dsimp only [G]
    rw [kapInv_kap ha hv]
  have hPm : MapsTo F P P := by
    intro v hv
    have he := (hstep _ hv.2).1
    rw [← hconj v hv.1] at he
    refine ⟨?_, he⟩
    intro hvz
    rw [hvz, kap_self, Complex.zero_re] at he
    linarith
  have hPb : P ⊆ basin F z := by
    intro v hv
    have hi (n : ℕ) : kap a z (F^[n] v) = G^[n] (kap a z v) := by
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply', hconj _ (hPm.iterate n hv).1,
            ih, Function.iterate_succ_apply']
    have hh := (tendsto_kapInv (z := z) ha).comp (hescape _ hv.2)
    apply hh.congr
    intro n
    change kapInv a z (G^[n] (kap a z v)) = F^[n] v
    rw [← hi n, kapInv_kap ha (hPm.iterate n hv).1]
  have htne : Tendsto (fun n : ℕ => F^[n] w) atTop (𝓝[≠] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Eventually.of_forall hne)
  let s : ℕ → ℂ := fun n => kap a z (F^[n] w)
  have hs : Tendsto s atTop (cocompact ℂ) := (tendsto_kap ha).comp htne
  have hrec (n : ℕ) : s (n + 1) = G (s n) := by
    change kap a z (F^[n + 1] w) = G (kap a z (F^[n] w))
    rw [Function.iterate_succ_apply']
    exact hconj _ (hne n)
  have hn : ∀ᶠ n in atTop, R₀ ≤ ‖s n‖ :=
    (tendsto_norm_of_cocompact hs).eventually (eventually_ge_atTop R₀)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn
  have hlow (j : ℕ) : (s N).re + j / 2 ≤ (s (N + j)).re := by
    have hh := real_growth_of_half_step (s := fun j => (s (N + j)).re) (fun j => ?_) j
    · simpa only [Nat.add_zero] using hh
    · rw [← Nat.add_assoc, hrec]
      exact hgrowth _ (hN _ (by omega))
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * (R - (s N).re))
  have hentry : F^[N + j] w ∈ P := ⟨hne _, by
    have hh := hlow j
    change R < (s (N + j)).re
    linarith⟩
  exact mem_interior_basin_of_iterate hF (N + j) ((interior_maximal hPb hPo) hentry)

/-- A convergent orbit of a simple parabolic polynomial either lands on the point
or belongs to the interior of its attracting basin. -/
lemma polynomial_parabolic_absorption {p : Polynomial ℂ} {z w : ℂ}
    (hfix : p.eval z = z) (hd : p.derivative.eval z = 1)
    (hd2 : p.derivative.derivative.eval z ≠ 0)
    (ht : Tendsto (fun n : ℕ => p.eval^[n] w) atTop (𝓝 z))
    (hne : ∀ n : ℕ, p.eval^[n] w ≠ z) :
    w ∈ interior (basin p.eval z) := by
  obtain ⟨R, ha, he⟩ := parabolic_polynomial_factor hfix hd hd2
  exact interior_basin_of_translation_at_infinity ha p.continuous
    (parabolic_coordinate_increment ha rfl he) ht hne

end Submission.Obl.parabolic_basin_covering_of_jordan
