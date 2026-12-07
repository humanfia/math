import Submission.P2M.Context_25e58a17652d4755aefa514b9320477a
import Submission.Theorems.Thm_Geometry_Equichordal_cartesianProjective_predecessor_uniform_axial_control
import Submission.Theorems.Thm_Geometry_Equichordal_fan_half_integer_center_bounds
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_reversal_iff
import Mathlib.Tactic
                                                                                              
                                                                       
                                                                           
                     

open Geometry.Equichordal Metric Set Filter Topology

private theorem next_center (s : Bool) (k : ℤ) :
    fanHalfCenter (fanNextIndex s k) = (if s then 1 else -1) - fanHalfCenter k := by
  cases s <;> simp [fanHalfCenter, fanNextIndex] <;> push_cast <;> ring

private theorem next_even (s : Bool) (k : ℤ) : Even (fanNextIndex s k - k) := by
  cases s
  · exact ⟨-k, by simp [fanNextIndex]; ring⟩
  · exact ⟨1-k, by simp [fanNextIndex]; ring⟩

private theorem target_control (b : ℂ) (d : ℝ) (hd : 0 < d)
    (hgap : ∀ k : ℤ, d ≤ ‖fanHalfCenter k - b‖ ∧ d ≤ ‖fanHalfCenter k + b‖)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H : CartesianProjectiveHistory b N) (k : ℤ) (q : ℂ × ℂ),
      H.val (Fin.last N) = affineToCP2 q → ‖q - (fanHalfCenter k, 0)‖ < δ →
      ∀ i : Fin (N + 1), ∃ (j : ℤ) (v : ℂ × ℂ),
        H.val i = affineToCP2 v ∧ Even (j - k) ∧ ‖v - (fanHalfCenter j, 0)‖ < ε := by
  induction N generalizing ε with
  | zero =>
      refine ⟨ε, hε, ?_⟩
      intro H k q he hq i
      refine ⟨k, q, ?_, by simp, hq⟩
      have hi : i = Fin.last 0 := by apply Fin.ext; have := i.isLt; simp
      simpa only [hi] using he
  | succ N ih =>
      obtain ⟨δ₀, hδ₀, hprevious⟩ := ih ε hε
      obtain ⟨δ₁, hδ₁, hstep⟩ := cartesianProjective_predecessor_uniform_axial_control d δ₀ hd hδ₀
      refine ⟨min δ₁ ε, lt_min hδ₁ hε, ?_⟩
      intro H k q he hq i
      have hrel : CartesianProjectiveRelation b (H.val (Fin.last N).castSucc) (affineToCP2 q) := by
        simpa only [Fin.succ_last, he] using H.property (Fin.last N)
      obtain ⟨s, v, hv, hnear⟩ := hstep b (fanHalfCenter k) q _
        (hgap k).1 (hgap k).2 (hq.trans_le (min_le_left _ _)) hrel
      rw [← next_center] at hnear
      let G : CartesianProjectiveHistory b N :=
        ⟨fun t => H.val t.castSucc, by
          intro t
          simpa only [Fin.castSucc_succ] using H.property t.castSucc⟩
      have hG : ∀ t : Fin (N + 1), ∃ (j : ℤ) (u : ℂ × ℂ),
          G.val t = affineToCP2 u ∧ Even (j - fanNextIndex s k) ∧
            ‖u - (fanHalfCenter j, 0)‖ < ε :=
        hprevious G (fanNextIndex s k) v hv hnear
      refine Fin.lastCases ?_ (fun t => ?_) i
      · exact ⟨k, q, he, by simp, hq.trans_le (min_le_right _ _)⟩
      · obtain ⟨j, u, hu, hj, hdist⟩ := hG t
        refine ⟨j, u, hu, ?_, hdist⟩
        convert hj.add (next_even s k) using 1 <;> congr 1 <;> ring

private def reverse_history {b : ℂ} {N : ℕ} (H : CartesianProjectiveHistory b N) :
    CartesianProjectiveHistory (-b) N :=
  ⟨fun i => H.val i.rev, by
    intro i
    obtain ⟨u, v, hu, hv, hrel⟩ := H.property i.rev
    refine ⟨v, u, ?_, ?_, (cartesian_homogeneous_reversal_iff b u.val v.val).mp hrel⟩
    · simpa only [Fin.rev_castSucc] using hv
    · simpa only [Fin.rev_succ] using hu⟩

theorem _root_.P2M_Sol_8bd25fe022b348a0addc8562eb021e28.solution (b : ℂ) (d : ℝ) (hd : 0 < d)
    (hgap : ∀ k : ℤ, d ≤ ‖fanHalfCenter k - b‖ ∧ d ≤ ‖fanHalfCenter k + b‖)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H : CartesianProjectiveHistory b N) (k : ℤ) (q : ℂ × ℂ),
      (H.val 0 = affineToCP2 q ∨ H.val (Fin.last N) = affineToCP2 q) →
      ‖q - (fanHalfCenter k, 0)‖ < δ →
      ∀ i : Fin (N + 1), ∃ (j : ℤ) (v : ℂ × ℂ),
        H.val i = affineToCP2 v ∧ Even (j - k) ∧ ‖v - (fanHalfCenter j, 0)‖ < ε := by
  obtain ⟨δp, hδp, hforward⟩ := target_control b d hd hgap N ε hε
  have hneg : ∀ k : ℤ, d ≤ ‖fanHalfCenter k - (-b)‖ ∧ d ≤ ‖fanHalfCenter k + (-b)‖ := by
    intro k
    simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using (hgap k).symm
  obtain ⟨δm, hδm, hbackward⟩ := target_control (-b) d hd hneg N ε hε
  refine ⟨min δp δm, lt_min hδp hδm, ?_⟩
  intro H k q he hq i
  rcases he with he | he
  · have hrev : (reverse_history H).val (Fin.last N) = affineToCP2 q := by
      simpa only [reverse_history, Fin.rev_last] using he
    simpa only [reverse_history, Fin.rev_rev] using
      hbackward (reverse_history H) k q hrev (hq.trans_le (min_le_right _ _)) i.rev
  · exact hforward H k q he (hq.trans_le (min_le_left _ _)) i

