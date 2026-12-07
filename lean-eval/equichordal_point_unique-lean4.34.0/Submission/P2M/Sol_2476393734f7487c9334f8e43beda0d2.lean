import Submission.P2M.Context_092e0960b83c4f5a8aa8735b0364c148
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_projective_complete_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_fanDirectionFunction_analytic_identities
import Mathlib.Tactic
                                                                                 
                                                                                 
                     

open Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_2476393734f7487c9334f8e43beda0d2.solution (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (b a : ℂ) (q : ℂ × ℂ) (p : CP2),
      d ≤ ‖a - b‖ → d ≤ ‖a + b‖ → ‖q - (a, 0)‖ < δ →
      CartesianProjectiveRelation b p (affineToCP2 q) →
      ∃ (s : Bool) (v : ℂ × ℂ), p = affineToCP2 v ∧
        ‖v - ((if s then 1 else -1) - a, 0)‖ < ε := by
  have hA : ContinuousAt fanDirectionFunction 0 :=
    fanDirectionFunction_analytic_identities.2.2.1.continuousAt
  have hF : ContinuousAt (fun w : ℂ =>
      (fanDirectionFunction w - 1, w * fanDirectionFunction w)) 0 :=
    (hA.sub continuousAt_const).prodMk (continuousAt_id.mul hA)
  obtain ⟨η, hη, hηbound⟩ := Metric.continuousAt_iff.mp hF (ε / 2) (by positivity)
  let ρ := min η (1 / 2)
  have hρ : 0 < ρ := lt_min hη (by norm_num)
  let δ := min (d / 2) (min (ε / 2) ((d / 2) * ρ))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (mul_pos (by positivity) hρ))
  refine ⟨δ, hδ, ?_⟩
  intro b a q p ham hap hq hp
  have hx : ‖q.1 - a‖ < δ := by
    simpa using lt_of_le_of_lt (norm_fst_le (q - (a, 0))) hq
  have hy : ‖q.2‖ < δ := by
    simpa using lt_of_le_of_lt (norm_snd_le (q - (a, 0))) hq
  have hxsmall : ‖q.1 - a‖ < d / 2 := hx.trans_le (min_le_left _ _)
  have hdenom (t : ℂ) (hat : d ≤ ‖a + t‖) : d / 2 ≤ ‖q.1 + t‖ := by
    have hh := norm_sub_le (q.1 + t) (q.1 - a)
    rw [show q.1 + t - (q.1 - a) = a + t by ring] at hh
    linarith
  have hqm : d / 2 ≤ ‖q.1 - b‖ := by
    simpa only [sub_eq_add_neg] using hdenom (-b) (by simpa only [sub_eq_add_neg] using ham)
  have hqp : d / 2 ≤ ‖q.1 + b‖ := hdenom b hap
  have hqm0 : q.1 - b ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hqm)
  have hqp0 : q.1 + b ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hqp)
  let w : ℂ := q.2 / (q.1 + b)
  have hw : ‖w‖ < ρ := by
    rw [show ‖w‖ = ‖q.2‖ / ‖q.1 + b‖ by simp [w, norm_div]]
    apply (div_lt_iff₀ (norm_pos_iff.mpr hqp0)).mpr
    calc
      ‖q.2‖ < δ := hy
      _ ≤ (d / 2) * ρ := (min_le_right _ _).trans (min_le_right _ _)
      _ ≤ ρ * ‖q.1 + b‖ := by nlinarith
  have hw1 : ‖w‖ < 1 := (hw.trans_le (min_le_right _ _)).trans (by norm_num)
  have hAw : ‖fanDirectionFunction w - 1‖ < ε / 2 ∧
      ‖w * fanDirectionFunction w‖ < ε / 2 := by
    have hh := hηbound (show dist w 0 < η by simpa using hw.trans_le (min_le_left _ _))
    simpa [fanDirectionFunction_analytic_identities.2.1, Prod.dist_eq, dist_eq_norm,
      max_lt_iff] using hh
  let Q : ℂ × ℂ := (q.1, q.2 / (q.1 - b))
  have hQw : fanSlopeTransfer b Q.1 * Q.2 = w := by
    dsimp [Q, w, fanSlopeTransfer]
    field_simp
  have hQq : semiProjectivePoint b Q.1 Q.2 = q := by
    apply Prod.ext
    · rfl
    · dsimp [Q, semiProjectivePoint]
      field_simp
  have hQ : Q ∈ fanPredecessorDomain b := ⟨hqp0, hQw ▸ hw1⟩
  rw [← hQq] at hp
  obtain ⟨s, hs, _⟩ := (fanPredecessor_projective_complete_fiber b Q hQ).2.2 p |>.mp hp
  let e : ℂ := if s then 1 else -1
  have he : ‖e‖ = 1 := by cases s <;> norm_num [e]
  let v := semiProjectivePoint b (fanPredecessor b s Q).1 (fanPredecessor b s Q).2
  have hv : v = (-q.1 + e * fanDirectionFunction w, -q.2 + e * (w * fanDirectionFunction w)) := by
    dsimp [v, fanPredecessor, semiProjectivePoint]
    rw [hQw]
    dsimp only [Q]
    apply Prod.ext
    · rfl
    · dsimp only
      change (-q.1 + e * fanDirectionFunction w - b) * w = _
      have hwy : (q.1 + b) * w = q.2 := by dsimp [w]; field_simp
      linear_combination -hwy
  refine ⟨s, v, hs, ?_⟩
  rw [hv]
  change max ‖(-q.1 + e * fanDirectionFunction w) - (e - a)‖
    ‖-q.2 + e * (w * fanDirectionFunction w) - 0‖ < ε
  apply max_lt
  · calc
      _ = ‖-(q.1 - a) + e * (fanDirectionFunction w - 1)‖ := by congr 1; ring
      _ ≤ ‖q.1 - a‖ + ‖fanDirectionFunction w - 1‖ := by
        simpa only [norm_neg, norm_mul, he, one_mul] using
          norm_add_le (-(q.1 - a)) (e * (fanDirectionFunction w - 1))
      _ < ε / 2 + ε / 2 := add_lt_add (hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hAw.1
      _ = ε := by ring
  · calc
      _ ≤ ‖q.2‖ + ‖w * fanDirectionFunction w‖ := by
        simpa [norm_mul, he] using norm_add_le (-q.2) (e * (w * fanDirectionFunction w))
      _ < ε / 2 + ε / 2 := add_lt_add (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hAw.2
      _ = ε := by ring

