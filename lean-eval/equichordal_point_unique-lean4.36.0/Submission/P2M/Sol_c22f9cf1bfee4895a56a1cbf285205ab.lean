import Submission.P2M.Context_cc1997868cf946899f77afcbd7a9a47c
import Submission.Theorems.Thm_Geometry_Equichordal_fanAxialMultiplier_even_lower_bound
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_product_bounds
import Submission.Theorems.Thm_Geometry_Equichordal_fanWord_centers_reflected_separation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
                                                                            
                                                                             
                                                                             
                                             
                     

open Geometry.Equichordal Filter Topology

theorem _root_.P2M_Sol_c22f9cf1bfee4895a56a1cbf285205ab.solution (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let ν := μ * ((3 - 2 * b) / (3 + 2 * b))
    let q := μ * ((3 + 2 * b) / (3 - 2 * b))
    (∀ w : List Bool, ν ^ (fanWordActiveTrace w).length ≤ fanWordCharacteristic b w ∧
      fanWordCharacteristic b w ≤ q ^ (fanWordActiveTrace w).length) ∧
    ∀ w : ℕ → List Bool,
      (Tendsto (fun n => fanWordCharacteristic b (w n)) atTop (𝓝 0) ↔
        Tendsto (fun n => (fanWordActiveTrace (w n)).length) atTop atTop) ∧
      (Tendsto (fun n => fanWordCharacteristic b (w n)) atTop (𝓝 0) →
        Tendsto (fun n => ((fanWordActiveTrace (w n)).length + 1 : ℝ) *
          fanWordCharacteristic b (w n)) atTop (𝓝 0)) := by
  let μ := (1 - 2 * b) / (1 + 2 * b)
  let ν := μ * ((3 - 2 * b) / (3 + 2 * b))
  let q := μ * ((3 + 2 * b) / (3 - 2 * b))
  obtain ⟨hμ, _, hμν, hν1, _, hmult⟩ := fanAxialMultiplier_even_lower_bound b hb hb1
  change 0 < μ at hμ
  change μ ^ 2 < ν at hμν
  change ν < 1 at hν1
  have hν : 0 < ν := (sq_pos_of_pos hμ).trans hμν
  obtain ⟨hq, hq1, hchar⟩ := fanWordCharacteristic_product_bounds b hb hb1
  change 0 < q at hq
  change q < 1 at hq1
  have heven : ∀ w : List Bool, ∀ k ∈ fanWordTrace w, Even k := by
    intro w
    induction w with
    | nil => simp [fanWordTrace]
    | cons s w ih =>
      intro k hk
      simp only [fanWordTrace, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact fanWord_centers_reflected_separation.1 w
      · exact ih k hk
  have hprod : ∀ l : List ℤ, (∀ k ∈ l, Even k) →
      ν ^ l.length ≤ (l.map (fanAxialMultiplier b)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      intro he
      have hk := hmult k (he k (by simp))
      have hi := ih (fun j hj => he j (by simp [hj]))
      simp only [List.length_cons, List.map_cons, List.prod_cons]
      calc
        _ = ν * ν ^ l.length := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul hk hi (pow_nonneg hν.le _) (hν.le.trans hk)
  have hbounds : ∀ w : List Bool, ν ^ (fanWordActiveTrace w).length ≤
      fanWordCharacteristic b w ∧ fanWordCharacteristic b w ≤ q ^ (fanWordActiveTrace w).length := by
    intro w
    refine ⟨?_, (hchar w).2.2.1⟩
    rw [(hchar w).1]
    exact hprod (fanWordActiveTrace w) (fun k hk =>
      heven w k (List.mem_filter.mp hk).1)
  refine ⟨hbounds, ?_⟩
  intro w
  have hiff : Tendsto (fun n => fanWordCharacteristic b (w n)) atTop (𝓝 0) ↔
      Tendsto (fun n => (fanWordActiveTrace (w n)).length) atTop atTop := by
    constructor
    · intro hc
      apply tendsto_atTop.2
      intro N
      have hn : ∀ᶠ n in atTop, fanWordCharacteristic b (w n) < ν ^ N :=
        hc.eventually (gt_mem_nhds (pow_pos hν N))
      filter_upwards [hn] with n hn
      by_contra hnot
      have hm : (fanWordActiveTrace (w n)).length ≤ N := by omega
      have hp := pow_le_pow_of_le_one hν.le hν1.le hm
      linarith [(hbounds (w n)).1]
    · intro hm
      exact squeeze_zero (fun n => (hchar (w n)).2.1.le)
        (fun n => (hbounds (w n)).2)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).comp hm)
  refine ⟨hiff, ?_⟩
  intro hc
  have hpoly : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * q ^ n) atTop (𝓝 0) := by
    simpa only [add_mul, one_mul, zero_add] using
      (tendsto_self_mul_const_pow_of_lt_one hq.le hq1).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1)
  apply squeeze_zero (fun n => mul_nonneg (by positivity) (hchar (w n)).2.1.le)
    (fun n => mul_le_mul_of_nonneg_left (hbounds (w n)).2 (by positivity))
  exact hpoly.comp (hiff.mp hc)

