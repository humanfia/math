import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PageSampling

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open Set Function
open scoped unitInterval
noncomputable section

theorem cornerClock_covers {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/4)) :
    ∃ u : I, cornerClock u = t := by
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc (zero_le_one' ℝ) cornerClock_continuous.continuousOn
    (show t ∈ Icc (cornerClock 0) (cornerClock 1) by rwa [cornerClock_zero,cornerClock_one])
  exact ⟨⟨u,hu⟩,e⟩

theorem angular_quarters (t : I) :
    ∃ (j : Fin 4) (u : I), (t:ℝ) = j.val/4+cornerClock u := by
  have side (j : Fin 4) (lo : (j.val:ℝ)/4 ≤ t) (hi : (t:ℝ) ≤ j.val/4+1/4) :
      ∃ (k : Fin 4) (u : I), (t:ℝ) = k.val/4+cornerClock u := by
    obtain ⟨u,e⟩ := cornerClock_covers (t := t.val-j.val/4) ⟨by linarith,by linarith⟩
    exact ⟨j,u,by linarith⟩
  by_cases h₁ : t.val ≤ 1/4
  · exact side 0 (by simpa using t.2.1) (by simpa using h₁)
  by_cases h₂ : t.val ≤ 2/4
  · apply side 1 <;> norm_num at * <;> linarith
  by_cases h₃ : t.val ≤ 3/4
  · apply side 2 <;> norm_num at * <;> linarith
  · apply side 3 <;> norm_num at * <;> linarith [t.2.2]

private def time (t : ℝ) := (⌊4*t⌋ : ℝ)/4 + cornerClock (Int.fract (4*t))

private theorem clock_on_edge (k : ℤ) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    time ((k+u)/4) = k/4+cornerClock u := by
  rw [time,show 4*(((k:ℝ)+u)/4) = k+u by ring,Int.floor_intCast_add,Int.fract_intCast_add,
    Int.floor_eq_zero_iff.mpr hu,Int.fract_eq_self.mpr hu,add_zero]

private theorem time_strictMono : StrictMono time := by
  intro a b hab
  have h : ⌊4*a⌋ ≤ ⌊4*b⌋ := Int.floor_mono (by linarith)
  rcases h.eq_or_lt with eq|lt
  · simp only [time,Int.fract,eq]
    exact add_lt_add_right (cornerClock_strictMono (by linarith)) _
  · have hk : (⌊4*a⌋ : ℝ)+1 ≤ ⌊4*b⌋ := by exact_mod_cast lt
    have h₁ := cornerClock_strictMono (Int.fract_lt_one (4*a))
    have h₂ := cornerClock_strictMono.monotone (Int.fract_nonneg (4*b))
    rw [cornerClock_one] at h₁
    rw [cornerClock_zero] at h₂
    unfold time
    linarith

private theorem time_surjective : Surjective time := by
  intro t
  let k := ⌊4*t⌋
  have hf : Int.fract (4*t) / 4 ∈ Icc (0:ℝ) (1/4) :=
    ⟨by positivity, by linarith [Int.fract_lt_one (4*t)]⟩
  obtain ⟨u,hu⟩ := cornerClock_covers hf
  have hu' : u.val < 1 := u.2.2.lt_of_ne fun h => by
    rw [h,cornerClock_one] at hu
    linarith [Int.fract_lt_one (4*t)]
  refine ⟨((k:ℝ)+u.val)/4,?_⟩
  rw [clock_on_edge k ⟨u.2.1,hu'⟩,hu]
  unfold k
  linarith [Int.fract_add_floor (4*t)]

/-- The square traversal with equal time per edge, measured in round base angle. -/
def quarterTurnClock : ℝ ≃o ℝ := time_strictMono.orderIsoOfSurjective time time_surjective

theorem quarterTurnClock_edge (k : ℤ) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    quarterTurnClock ((k+u)/4) = k/4+cornerClock u := clock_on_edge k hu

theorem quarterTurnClock_period (t : ℝ) : quarterTurnClock (t+1) = quarterTurnClock t + 1 := by
  change time (t+1) = time t+1
  unfold time
  rw [show 4*(t+1) = 4*t+((4:ℤ):ℝ) by norm_num; ring,Int.fract_add_intCast (4*t) 4,
    Int.floor_add_intCast (4*t) 4]
  push_cast
  ring

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
