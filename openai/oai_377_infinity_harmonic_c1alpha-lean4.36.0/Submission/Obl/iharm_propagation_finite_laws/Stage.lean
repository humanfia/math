import Submission.Obl.iharm_propagation_finite_laws.Packaging

namespace Submission.Obl.iharm_propagation_finite_laws

open WalkTools
open iharm_fit_compactness (Fit)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable section

/-- Construct the finite joint data from the raw walk and all higher stopped marks.
Only the fitted localization probability is supplied separately. -/
def construct_finite_data {C c H B K ε R : ℝ} {lo hi q : ℤ} {r : ℕ → ℝ}
    {v J : E × ℝ → ℝ} {qp qm q0 : E × ℝ → E} {N n : ℕ}
    (level : ℕ → ℤ) (fit : ℕ → (E × ℝ) → E × ℝ)
    (hε : 0 < ε) (hc : 0 ≤ c) (hB : 2 ≤ B) (hR : 0 ≤ R) (hRB : R + 1 ≤ B)
    (hlo : 1 ≤ lo) (hloq : lo ≤ q) (hqhi : q ≤ hi)
    (hq : (q : ℝ) * ε = 1) (hhi : (hi : ℝ) * ε ≤ B)
    (hbottom : (lo : ℝ) * ε = r N)
    (hlevel : ∀ j, j ≤ N → lo ≤ level j ∧ level j ≤ q ∧ (level j : ℝ) * ε = r j)
    (hr1 : ∀ j, r j ≤ 1)
    (hfit : ∀ j z, Fit C v z.1 z.2 (r j) (fit j z).1 (fit j z).2)
    (hshort : ∀ s, StoppedWalk.live lo hi R s →
      ε * ‖qp (StoppedWalk.point ε s)‖ ≤ 1 ∧ ε * ‖qm (StoppedWalk.point ε s)‖ ≤ 1)
    (hJ : ∀ s, StoppedWalk.live lo hi R s →
      J (StoppedWalk.point ε s) + c *
        (‖qp (StoppedWalk.point ε s) - q0 (StoppedWalk.point ε s)‖ ^ 2 +
          ‖qm (StoppedWalk.point ε s) - q0 (StoppedWalk.point ε s)‖ ^ 2) ≤
      (J ((StoppedWalk.point ε s).1 + ε • qp (StoppedWalk.point ε s),
          (StoppedWalk.point ε s).2 + ε) +
        J ((StoppedWalk.point ε s).1 - ε • qm (StoppedWalk.point ε s),
          (StoppedWalk.point ε s).2 - ε)) / 2)
    (hstart : H - 1 ≤ J (0, 1))
    (hloc : ∀ j, j ≤ N → (1 / 4 : ℝ) ≤
      FairWalk.mean (List.cons true) (List.cons false) n (fun h =>
        if (StoppedWalk.run ε R lo hi qp qm (0, q) h).2 = lo ∧
          ‖(StoppedWalk.run ε R lo hi qp qm (0, q) h).1 -
            (StoppedWalk.run ε R (level j) hi qp qm (0, q) h).1 -
            ((StoppedWalk.point ε (StoppedWalk.run ε R lo hi qp qm (0, q) h)).2 - r j) •
              (fit j (StoppedWalk.point ε
                (StoppedWalk.run ε R (level j) hi qp qm (0, q) h))).1‖ ≤ K * r j then 1 else 0) []) :
    FiniteData E C H B K ε v J r N := by
  classical
  let raw := StoppedWalk.run ε R lo hi qp qm (0, q)
  let endpoint := fun h => StoppedWalk.point ε (raw h)
  let pos : ℕ → List Bool → E × ℝ := fun j h => if j ≤ N then
    StoppedWalk.point ε (StoppedWalk.run ε R (level j) hi qp qm (0, q) h) else (0, 1)
  let mark : ℕ → List Bool → (E × ℝ) × E × ℝ := fun j h => (pos j h, fit j (pos j h))
  let flag : List Bool → Bool := fun h => if (raw h).2 = lo then true else false
  have hs₀ : lo ≤ ((0, q) : E × ℤ).2 ∧ ((0, q) : E × ℤ).2 ≤ hi ∧
      ‖((0, q) : E × ℤ).1‖ ≤ R + 1 := by simp only [Prod.snd, Prod.fst, norm_zero]; exact ⟨hloq, hqhi, by linarith⟩
  have hraw : ∀ h, lo ≤ (raw h).2 ∧ (raw h).2 ≤ hi ∧ ‖(raw h).1‖ ≤ R + 1 :=
    StoppedWalk.run_bounds hε.le hs₀ hshort
  have hpositive : ∀ h, 0 < (endpoint h).2 := by
    intro h
    have hk : (0 : ℤ) < (raw h).2 := by have hh := (hraw h).1; omega
    exact mul_pos (by exact_mod_cast hk) hε
  have hendpoint : ∀ h, ‖(endpoint h).1‖ ≤ B ∧ 0 < (endpoint h).2 ∧ (endpoint h).2 ≤ B := by
    intro h
    exact ⟨(hraw h).2.2.trans hRB, hpositive h,
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (hraw h).2.1) hε.le).trans hhi⟩
  have hmarkshort : ∀ j, j ≤ N → ∀ s, StoppedWalk.live (level j) hi R s →
      ε * ‖qp (StoppedWalk.point ε s)‖ ≤ 1 ∧ ε * ‖qm (StoppedWalk.point ε s)‖ ≤ 1 := by
    intro j hj s hs
    exact hshort s ⟨lt_of_le_of_lt (hlevel j hj).1 hs.1, hs.2⟩
  have hmarkbounds : ∀ j, j ≤ N → ∀ h,
      level j ≤ (StoppedWalk.run ε R (level j) hi qp qm (0, q) h).2 ∧
      (StoppedWalk.run ε R (level j) hi qp qm (0, q) h).2 ≤ hi ∧
      ‖(StoppedWalk.run ε R (level j) hi qp qm (0, q) h).1‖ ≤ R + 1 := by
    intro j hj
    apply StoppedWalk.run_bounds hε.le
      ⟨(hlevel j hj).2.1, hqhi, by simpa only [Prod.fst, norm_zero] using hs₀.2.2⟩
      (hmarkshort j hj)
  have hpos : ∀ j h, ‖(pos j h).1‖ ≤ B ∧ r j ≤ (pos j h).2 ∧ (pos j h).2 ≤ B := by
    intro j h
    dsimp [pos]
    split_ifs with hj
    · have hb := hmarkbounds j hj h
      refine ⟨hb.2.2.trans hRB, ?_, ?_⟩
      · rw [← (hlevel j hj).2.2]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb.1) hε.le
      · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2.1) hε.le).trans hhi
    · simpa only [Prod.fst, Prod.snd, norm_zero] using
        (show (0 : ℝ) ≤ B ∧ r j ≤ 1 ∧ 1 ≤ B from ⟨by linarith, hr1 j, by linarith⟩)
  have hmarkJ : ∀ j, j ≤ N → ∀ s, StoppedWalk.live (level j) hi R s →
      J (StoppedWalk.point ε s) + c *
        (‖qp (StoppedWalk.point ε s) - q0 (StoppedWalk.point ε s)‖ ^ 2 +
          ‖qm (StoppedWalk.point ε s) - q0 (StoppedWalk.point ε s)‖ ^ 2) ≤
      (J ((StoppedWalk.point ε s).1 + ε • qp (StoppedWalk.point ε s),
          (StoppedWalk.point ε s).2 + ε) +
        J ((StoppedWalk.point ε s).1 - ε • qm (StoppedWalk.point ε s),
          (StoppedWalk.point ε s).2 - ε)) / 2 := by
    intro j hj s hs
    exact hJ s ⟨lt_of_le_of_lt (hlevel j hj).1 hs.1, hs.2⟩
  refine ⟨n, endpoint, flag, mark, hendpoint, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j h
    exact ⟨(hpos j h).1, (hpos j h).2.1, (hpos j h).2.2, hfit j (pos j h)⟩
  · have hh := StoppedWalk.stopped_J_lower ε R c hc lo hi J qp qm q0 (0, q) hJ n
    have hinit : StoppedWalk.point ε ((0, q) : E × ℤ) = (0, 1) := by
      simp [StoppedWalk.point, hq]
    rw [hinit] at hh
    exact hstart.trans hh
  · intro j hj
    have hh := StoppedWalk.stopped_J_lower ε R c hc (level j) hi J qp qm q0 (0, q) (hmarkJ j hj) n
    have hinit : StoppedWalk.point ε ((0, q) : E × ℤ) = (0, 1) := by
      simp [StoppedWalk.point, hq]
    rw [hinit] at hh
    simpa only [mark, pos, hj, if_pos] using hstart.trans hh
  · intro h hh
    have heq : (raw h).2 = lo := by
      by_contra hne
      simp [flag, hne] at hh
    simpa only [endpoint, StoppedWalk.point, heq] using hbottom
  · intro j hj h hh
    have heq : (raw h).2 = lo := by
      by_contra hne
      simp [flag, hne] at hh
    have hm := StoppedWalk.higher_mark_reached_of_lower_hit (hlevel j hj).1
      ⟨(hlevel j hj).2.1, hqhi⟩ h heq
    simpa only [mark, pos, hj, if_pos, StoppedWalk.point, hm] using (hlevel j hj).2.2
  · intro j hj
    convert hloc j hj using 1
    congr 1
    funext h
    dsimp only [endpoint, flag, mark, pos]
    simp only [hj, ite_eq_left, StoppedWalk.point]
    split_ifs <;> simp_all [raw]

end
end Submission.Obl.iharm_propagation_finite_laws
