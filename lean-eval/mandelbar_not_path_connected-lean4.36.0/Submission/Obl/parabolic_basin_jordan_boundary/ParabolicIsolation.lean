import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.Unbranched
import Submission.Obl.parabolic_basin_covering_of_jordan.PetalAbsorption
import Submission.Obl.parabolic_basin_covering_of_jordan.PeriodicJets

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_jordan_boundary

open normalized_fatou_coordinates_five
open parabolic_characteristic_component_properties
open parabolic_basin_covering_of_jordan

/-- An orbit remaining in a sufficiently small neighborhood of a simple parabolic
fixed point converges to that point. The reciprocal coordinate grows in real part. -/
lemma parabolic_orbits_staying_near_converge {p : Polynomial ℂ} {z : ℂ}
    (hfix : p.eval z = z) (hd : p.derivative.eval z = 1)
    (hd2 : p.derivative.derivative.eval z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ℂ,
      (∀ n : ℕ, p.eval^[n] w ∈ closedBall z r) →
      Tendsto (fun n : ℕ => p.eval^[n] w) atTop (𝓝 z) := by
  obtain ⟨R, ha, hR⟩ := parabolic_polynomial_factor hfix hd hd2
  let a := R.eval z
  have htrans := parabolic_coordinate_increment ha rfl hR
  have hlim : Tendsto (fun w : ℂ => kap a z (p.eval w) - kap a z w)
      (𝓝[≠] z) (𝓝 1) := by
    apply (htrans.comp (tendsto_kap ha)).congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [Function.comp_apply, kapInv_kap ha hw]
    rfl
  have hgrowth : ∀ᶠ w in 𝓝 z, w ≠ z →
      (kap a z w).re + 1 / 2 ≤ (kap a z (p.eval w)).re := by
    apply (eventually_nhdsWithin_iff (s := ({z}ᶜ : Set ℂ))).mp
    have hh := (Complex.continuous_re.tendsto (1 : ℂ) |>.comp hlim).eventually
      (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re))
    filter_upwards [hh] with w hw
    change 1 / 2 < (kap a z (p.eval w) - kap a z w).re at hw
    simp only [Complex.sub_re] at hw
    linarith
  obtain ⟨ρ, hρ, hgrow⟩ := Metric.mem_nhds_iff.mp hgrowth
  refine ⟨ρ / 2, half_pos hρ, fun w hw => ?_⟩
  by_cases hland : ∃ N : ℕ, p.eval^[N] w = z
  · obtain ⟨N, hN⟩ := hland
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have he : p.eval^[n] w = z := by
      rw [← Nat.sub_add_cancel hn, Function.iterate_add_apply, hN]
      exact (show IsFixedPt (fun v => p.eval v) z from hfix).iterate (n - N)
    exact he.symm
  · push Not at hland
    let s : ℕ → ℂ := fun n => kap a z (p.eval^[n] w)
    have hstep (n : ℕ) : (s n).re + 1 / 2 ≤ (s (n + 1)).re := by
      change (kap a z (p.eval^[n] w)).re + 1 / 2 ≤
        (kap a z (p.eval^[n + 1] w)).re
      rw [Function.iterate_succ_apply']
      exact hgrow (closedBall_subset_ball (half_lt_self hρ) (hw n)) (hland n)
    have hs : Tendsto s atTop (cocompact ℂ) := by
      apply tendsto_cocompact_of_norm
      apply tendsto_atTop_mono (fun n =>
        (real_growth_of_half_step hstep n).trans (Complex.re_le_norm _))
      exact tendsto_atTop_add_const_left _ (s 0).re
        (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    apply ((tendsto_kapInv (z := z) ha).comp hs).congr
    intro n
    exact kapInv_kap ha (hland n)

/-- A simple parabolic point is isolated among its own nearby preimages. -/
lemma parabolic_no_other_preimage {p : Polynomial ℂ} {z : ℂ}
    (hfix : p.eval z = z) (hd : p.derivative.eval z = 1) :
    ∀ᶠ w in 𝓝 z, p.eval w = z → w = z := by
  have hne : p.derivative.eval z ≠ 0 := by rw [hd]; exact one_ne_zero
  have hi := (p.hasStrictDerivAt z).eventually_left_inverse hne
  have hz := mem_of_mem_nhds hi
  filter_upwards [hi] with w hw he
  rw [← hfix] at he
  exact hw.symm.trans ((congrArg _ he).trans hz)

/-- On the Julia set, a simple parabolic point is the only orbit that stays
forever in a sufficiently small closed disc. -/
lemma parabolic_julia_isolating_radius {c z : ℂ}
    (hfix : returnMap c z = z)
    (hd : deriv (returnMap c) z = 1)
    (hd2 : deriv (deriv (returnMap c)) z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ frontier (filledJulia c),
      (∀ n : ℕ, (returnMap c)^[n] w ∈ closedBall z r) → w = z := by
  let p := evenPolynomial c 5
  have hp : p.eval = returnMap c := funext (eval_evenPolynomial c 5)
  have hpfix : p.eval z = z := (congrFun hp z).trans hfix
  have hpder : deriv p.eval = p.derivative.eval := funext (fun _ => Polynomial.deriv p)
  have hpd : p.derivative.eval z = 1 := by rw [← Polynomial.deriv, hp]; exact hd
  have hpd2 : p.derivative.derivative.eval z ≠ 0 := by
    rw [← Polynomial.deriv, ← hpder, hp]
    exact hd2
  obtain ⟨r, hr, hconv⟩ := parabolic_orbits_staying_near_converge hpfix hpd hpd2
  obtain ⟨s, hs, hpre⟩ := Metric.mem_nhds_iff.mp (parabolic_no_other_preimage hpfix hpd)
  refine ⟨min r (s / 2), lt_min hr (half_pos hs), fun w hw hstay => ?_⟩
  have hstay' (n : ℕ) : p.eval^[n] w ∈ closedBall z (min r (s / 2)) := by
    rw [hp]
    exact hstay n
  have ht := hconv w (fun n => closedBall_subset_closedBall (min_le_left _ _) (hstay' n))
  have hland : ∃ n : ℕ, p.eval^[n] w = z := by
    by_contra hnone
    push Not at hnone
    have hinterior := polynomial_parabolic_absorption hpfix hpd hpd2 ht hnone
    apply hw.2
    apply interior_mono (fun v hv => mem_filledJulia_of_mem_basin (z := z) hv)
    rw [← hp]
    exact hinterior
  obtain ⟨n, hn⟩ := hland
  have hback : ∀ n : ℕ, p.eval^[n] w = z → w = z := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih =>
      intro hn
      apply ih
      apply hpre (closedBall_subset_ball
        ((min_le_right r (s / 2)).trans_lt (half_lt_self hs)) (hstay' n))
      simpa only [Function.iterate_succ_apply'] using hn
  exact hback n hn

/-- Compactness makes escape from an isolating neighborhood uniform away from
its unique trapped point. -/
lemma finite_trapping_implies_near {X : Type*} [MetricSpace X]
    {F : X → X} {K : Set X} {z : X} {r : ℝ}
    (hK : IsCompact K) (hF : Continuous F)
    (hisolate : ∀ w ∈ K, (∀ n : ℕ, F^[n] w ∈ closedBall z r) → w = z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ w ∈ K,
      (∀ n : ℕ, n ≤ N → F^[n] w ∈ closedBall z r) → w ∈ ball z ε := by
  classical
  let E := K \ ball z ε
  have hE : IsCompact E := hK.diff isOpen_ball
  have hcover : E ⊆ ⋃ n : ℕ, (F^[n]) ⁻¹' (closedBall z r)ᶜ := by
    intro w hw
    by_contra hn
    have hstay : ∀ n : ℕ, F^[n] w ∈ closedBall z r := by
      intro n
      by_contra hno
      exact hn (mem_iUnion.mpr ⟨n, hno⟩)
    have he := hisolate w hw.1 hstay
    exact hw.2 (he ▸ mem_ball_self hε)
  obtain ⟨s, hs⟩ := hE.elim_finite_subcover
    (fun n : ℕ => (F^[n]) ⁻¹' (closedBall z r)ᶜ)
    (fun n => isClosed_closedBall.isOpen_compl.preimage (hF.iterate n)) hcover
  refine ⟨s.sup id, fun w hw hstay => ?_⟩
  by_contra hn
  obtain ⟨n, hns, hno⟩ := mem_iUnion₂.mp (hs ⟨hw, hn⟩)
  exact hno (hstay n (Finset.le_sup (f := id) hns))

/-- Uniform parabolic control on finite orbit segments in the Julia set. -/
lemma parabolic_julia_uniform_trapping {c z : ℂ}
    (hfix : returnMap c z = z)
    (hd : deriv (returnMap c) z = 1)
    (hd2 : deriv (deriv (returnMap c)) z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ w ∈ frontier (filledJulia c),
        (∀ n : ℕ, n ≤ N → (returnMap c)^[n] w ∈ closedBall z r) →
        w ∈ ball z ε := by
  obtain ⟨r, hr, hisolate⟩ := parabolic_julia_isolating_radius hfix hd hd2
  refine ⟨r, hr, fun ε hε => finite_trapping_implies_near ?_
    (continuous_returnMap c) hisolate hε⟩
  exact (isCompact_filledJulia c).of_isClosed_subset isClosed_frontier
    (isClosed_filledJulia c).frontier_subset

/-- The finite-time trapping estimate holds at every phase of the marked cycle. -/
lemma marked_cycle_julia_uniform_trapping {c z : ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv (returnMap c) z = 1)
    (hd2 : deriv (deriv (returnMap c)) z ≠ 0) (j : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ w ∈ frontier (filledJulia c),
        (∀ n : ℕ, n ≤ N → (returnMap c)^[n] w ∈
          closedBall ((Tantibar c)^[j] z) r) →
        w ∈ ball ((Tantibar c)^[j] z) ε := by
  obtain ⟨hfixj, hdj, hd2j⟩ := cycle_simple_parabolic hfix hd hd2 j 1 (by norm_num)
  simp only [Function.iterate_one] at hfixj hdj hd2j
  exact parabolic_julia_uniform_trapping hfixj hdj hd2j

end Submission.Obl.parabolic_basin_jordan_boundary
