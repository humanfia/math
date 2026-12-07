import Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler.States
import Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler.CompactEuler

namespace Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler

open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin
open Set

set_option maxHeartbeats 800000

noncomputable section

variable {n : ℕ} {α β : ℝ}

lemma active_picPull (hL : LinearFacts n) (hP : ActivePIC n) (hα : 0 < α)
    (x : Param α β × Tensor n) (hx : x ∈ States n α β) (z : FrameTests n)
    (hz : picPull x.1.val z x.2 = 0) : 0 < picPull x.1.val z (reaction x.2) := by
  have hs := hα.trans_le x.1.property.1
  obtain ⟨ha, hp, hr⟩ := (cone_iff hL hs x.2).mp (state_cone hL hα hx)
  have hne := undo_ne_zero hL hs ha hx.2.2.2
  have hi := (hL.1 x.1.val hs x.2 ha).2.2.2
  have h := hP x.1.val hs (undo x.1.val x.2) hp hr hne z.1.val z.1.property
    z.2.1.val z.2.2.val z.2.1.property z.2.2.property hz
  change 0 < test (undo x.1.val (reaction x.2)) z.1.val z.2.1.val z.2.2.val
  simpa only [X, hi] using h

lemma active_ricPull (hL : LinearFacts n) (hR : ActiveRicci n) (hα : 0 < α)
    (x : Param α β × Tensor n) (hx : x ∈ States n α β) (v : UnitVec n)
    (hv : ricPull x.1.val v x.2 = 0) : 0 < ricPull x.1.val v (reaction x.2) := by
  have hs := hα.trans_le x.1.property.1
  obtain ⟨ha, hp, hr⟩ := (cone_iff hL hs x.2).mp (state_cone hL hα hx)
  have hne := undo_ne_zero hL hs ha hx.2.2.2
  have hi := (hL.1 x.1.val hs x.2 ha).2.2.2
  have h := hR x.1.val hs (undo x.1.val x.2) hp hr hne v.val v.property hv
  change 0 < gap x.1.val (undo x.1.val (reaction x.2)) v.val
  simpa only [X, hi] using h

/-- Both compact families together characterize the relative Euler estimate. -/
theorem euler (hn : 4 ≤ n) (hL : LinearFacts n) (hP : ActivePIC n)
    (hR : ActiveRicci n) :
    ∀ α β : ℝ, 0 < α → α ≤ β → ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧
      ∀ s ∈ Icc α β, ∀ R ∈ Cone s, ‖R‖ = 1 → ∀ t ∈ Ioc 0 τ,
        ∀ S : Tensor n, Algebraic S → ‖S - (R + t • reaction R)‖ ≤ c * t → S ∈ Cone s := by
  intro α β hα _hαβ
  have hK := compact_states (β := β) hn hL hα
  obtain ⟨cp, τp, hcp, hτp, hpic⟩ := compact_constraints_euler
    (fun (s : Param α β) (z : FrameTests n) => picPull s.val z)
    (continuous_picPull hL hα) reaction continuous_reaction hK
    (fun _ hx => hx.2.1) (active_picPull hL hP hα)
  obtain ⟨cr, τr, hcr, hτr, hric⟩ := compact_constraints_euler
    (fun (s : Param α β) (v : UnitVec n) => ricPull s.val v)
    (continuous_ricPull hn hL hα) reaction continuous_reaction hK
    (fun _ hx => hx.2.2.1) (active_ricPull hL hR hα)
  refine ⟨min cp cr, min τp τr, lt_min hcp hcr, lt_min hτp hτr, ?_⟩
  intro s hs R hR hnorm t ht S ha hS
  have hx := state_of_cone hL hα (s := (⟨s, hs⟩ : Param α β)) hR hnorm
  apply cone_of_tests hL (hα.trans_le hs.1) ha
  · apply hpic (⟨s, hs⟩, R) hx t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ S
    exact hS.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.1.le)
  · apply hric (⟨s, hs⟩, R) hx t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩ S
    exact hS.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.1.le)

end
end Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler
