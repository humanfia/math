import Submission.P2M.Context_ca52d731759e426d8c16dffe7eb74c44
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic
import Submission.Definitions.Def_Geometry_Equichordal_HornRetractionData
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
                                         
                                                   
                                                         
                                       
                                            
                                                 
                     
                                                              
                                                
                                            

open Topology Filter Metric Set

open Geometry.Equichordal

theorem _root_.P2M_Sol_6f3ed90fa4134f598021ac5390978312.solution
    (D : FixedLineHornData) (F : HornForwardData D) :
    ∃ L : HornLimitData D, L.forwardData = F := by
  let C : ℝ := max (D.Cx * F.normalRadius ^ 2)
    (2 * F.normalRadius)
  have hq'nonneg : 0 ≤ D.q' :=
    (lt_of_le_of_lt D.q_bounds.1 D.q_bounds.2.1).le
  have hq'le : D.q' ≤ 1 := D.q_bounds.2.2.le
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    exact (mul_nonneg (by norm_num) F.normalRadius_pos.le).trans
      (le_max_right _ _)
  have hstep : ∀ z ∈ F.horn, ∀ n : ℕ,
      dist ((D.T^[n]) z) ((D.T^[n + 1]) z) ≤ C * D.q' ^ n := by
    intro z hz n
    let zn := (D.T^[n]) z
    have hzn : zn ∈ F.horn := (F.forward.iterate n) hz
    have hznTube : zn ∈ D.tube := F.horn_subset hzn
    have hyn := F.normal_geometric z hz n
    have hy0 : ‖z.2‖ ≤ F.normalRadius := (F.normal_lt z hz).le
    have hpowNonneg : 0 ≤ D.q' ^ n := pow_nonneg hq'nonneg n
    have hpowOne : D.q' ^ n ≤ 1 := pow_le_one₀ hq'nonneg hq'le
    have hynRadius : ‖zn.2‖ ≤ D.q' ^ n * F.normalRadius :=
      hyn.trans (mul_le_mul_of_nonneg_left hy0 hpowNonneg)
    have hx : ‖(D.T zn).1 - zn.1‖ ≤ C * D.q' ^ n := by
      calc
        ‖(D.T zn).1 - zn.1‖ ≤ D.Cx * ‖zn.2‖ ^ 2 :=
          (D.value_remainder_bound zn hznTube).1
        _ ≤ D.Cx * (D.q' ^ n * F.normalRadius) ^ 2 := by
          gcongr
          exact D.remainder_constants_nonnegative.1
        _ ≤ D.Cx * F.normalRadius ^ 2 * D.q' ^ n := by
          have hsquare : (D.q' ^ n) ^ 2 ≤ D.q' ^ n := by nlinarith
          calc
            D.Cx * (D.q' ^ n * F.normalRadius) ^ 2 =
                (D.Cx * F.normalRadius ^ 2) * (D.q' ^ n) ^ 2 := by ring
            _ ≤ (D.Cx * F.normalRadius ^ 2) * D.q' ^ n :=
              mul_le_mul_of_nonneg_left hsquare
                (mul_nonneg D.remainder_constants_nonnegative.1
                  (sq_nonneg F.normalRadius))
            _ = D.Cx * F.normalRadius ^ 2 * D.q' ^ n := rfl
        _ ≤ C * D.q' ^ n := by
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpowNonneg
    have hy : ‖(D.T zn).2 - zn.2‖ ≤
        2 * F.normalRadius * D.q' ^ n := by
      calc
        ‖(D.T zn).2 - zn.2‖ ≤ ‖(D.T zn).2‖ + ‖zn.2‖ := norm_sub_le _ _
        _ ≤ D.q' * ‖zn.2‖ + ‖zn.2‖ := by
          gcongr
          exact F.normal_geometric zn hzn 1 |>.trans_eq (by simp)
        _ ≤ D.q' * (D.q' ^ n * F.normalRadius) +
            D.q' ^ n * F.normalRadius := by
          gcongr
        _ ≤ 2 * F.normalRadius * D.q' ^ n := by
          nlinarith [mul_le_mul_of_nonneg_right hq'le
            (mul_nonneg hpowNonneg F.normalRadius_pos.le)]
    have hyC : ‖(D.T zn).2 - zn.2‖ ≤ C * D.q' ^ n :=
      hy.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpowNonneg)
    rw [show n + 1 = n.succ by omega, Function.iterate_succ_apply',
      Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa only [norm_sub_rev] using max_le hx hyC
  let π : (ℂ × ℂ) → (ℂ × ℂ) := fun z =>
    atTop.limUnder (fun n : ℕ => (D.T^[n]) z)
  have hcauchy : ∀ z ∈ F.horn,
      CauchySeq (fun n : ℕ => (D.T^[n]) z) := by
    intro z hz
    exact cauchySeq_of_le_geometric D.q' C D.q_bounds.2.2 (hstep z hz)
  have hlimit : ∀ z ∈ F.horn,
      Tendsto (fun n : ℕ => (D.T^[n]) z) atTop (𝓝 (π z)) := by
    intro z hz
    exact (hcauchy z hz).tendsto_limUnder
  have herror : ∀ z ∈ F.horn, ∀ n : ℕ,
      dist ((D.T^[n]) z) (π z) ≤
        C * D.q' ^ n / (1 - D.q') := by
    intro z hz n
    exact dist_le_of_le_geometric_of_tendsto D.q' C D.q_bounds.2.2
      (hstep z hz) (hlimit z hz) n
  have hboundZero : Tendsto
      (fun n : ℕ => C * D.q' ^ n / (1 - D.q')) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq'nonneg D.q_bounds.2.2)).div_const
        (1 - D.q')
  have huniform : TendstoUniformlyOn
      (fun n z => (D.T^[n]) z) π atTop F.horn := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hev : ∀ᶠ n : ℕ in atTop,
        C * D.q' ^ n / (1 - D.q') < ε :=
      hboundZero.eventually (gt_mem_nhds hε)
    filter_upwards [hev] with n hn
    intro z hz
    rw [dist_comm]
    exact (herror z hz n).trans_lt hn
  have hsecond : ∀ z ∈ F.horn, (π z).2 = 0 := by
    intro z hz
    have hcoord := (continuous_snd.tendsto (π z)).comp (hlimit z hz)
    have hzero : Tendsto (fun n : ℕ => ((D.T^[n]) z).2) atTop (𝓝 0) := by
      apply squeeze_zero_norm
      · exact F.normal_geometric z hz
      · simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq'nonneg
            D.q_bounds.2.2).mul_const ‖z.2‖
    exact tendsto_nhds_unique hcoord hzero
  have haxis : ∀ x ∈ D.inner, π ((x : ℂ), 0) = ((x : ℂ), 0) := by
    intro x hx
    have hconst : ∀ n : ℕ,
        (D.T^[n]) ((x : ℂ), 0) = ((x : ℂ), 0) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply']
          rw [ih, D.fixes_axis x
            (interior_subset (D.inner_subset_outer hx))]
    exact tendsto_nhds_unique (hlimit _ (F.inner_axis_subset x hx))
      (tendsto_const_nhds.congr'
        (Filter.Eventually.of_forall fun n => (hconst n).symm))
  have haxisProjection : ∀ z ∈ F.horn,
      π (z.1, (0 : ℂ)) = (z.1, 0) := by
    intro z hz
    have hconst : ∀ n : ℕ,
        (D.T^[n]) (z.1, (0 : ℂ)) = (z.1, 0) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          exact F.axis_fixed z hz
    exact tendsto_nhds_unique
      (hlimit _ (F.axis_projection_mem z hz))
      (tendsto_const_nhds.congr'
        (Filter.Eventually.of_forall fun n => (hconst n).symm))
  have hinvariant : Set.EqOn (π ∘ D.T) π F.horn := by
    intro z hz
    have hshift : Tendsto (fun n : ℕ => (D.T^[n]) (D.T z)) atTop (𝓝 (π z)) := by
      rw [show (fun n : ℕ => (D.T^[n]) (D.T z)) =
          fun n => (D.T^[n + 1]) z by
        funext n
        rw [Function.iterate_add_apply, Function.iterate_one]]
      exact (tendsto_add_atTop_iff_nat 1).mpr (hlimit z hz)
    exact tendsto_nhds_unique (hlimit (D.T z) (F.forward hz)) hshift
  exact ⟨{
    forwardData := F
    π := π
    iterate_limit := hlimit
    iterate_uniform := huniform
    π_second_zero := hsecond
    π_axis := haxis
    π_axis_projection := haxisProjection
    π_invariant := hinvariant }, rfl⟩

