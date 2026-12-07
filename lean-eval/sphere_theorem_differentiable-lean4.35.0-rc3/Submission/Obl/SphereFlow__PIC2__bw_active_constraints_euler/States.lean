import Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler.Tests

namespace Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler

open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin
open Set

set_option maxHeartbeats 800000

attribute [local irreducible] undo test gap

noncomputable section

abbrev Param (α β : ℝ) := Set.Icc α β

variable {n : ℕ} {α β : ℝ}

lemma continuous_undo_interval (hL : LinearFacts n) (hα : 0 < α) :
    Continuous (fun x : Param α β × Tensor n => undo x.1.val x.2) := by
  apply hL.2.2.2.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  intro x
  exact ⟨hα.trans_le x.1.property.1, mem_univ _⟩

lemma continuous_picPull (hL : LinearFacts n) (hα : 0 < α) :
    Continuous (fun x : (Param α β × FrameTests n) × Tensor n =>
      picPull x.1.1.val x.1.2 x.2) := by
  change Continuous (fun x : (Param α β × FrameTests n) × Tensor n =>
    test (undo x.1.1.val x.2) x.1.2.1.val x.1.2.2.1.val x.1.2.2.2.val)
  have hu : Continuous (fun x : (Param α β × FrameTests n) × Tensor n =>
      undo x.1.1.val x.2) :=
    (continuous_undo_interval hL hα).comp (continuous_fst.fst.prodMk continuous_snd)
  have hm : Continuous (fun x : (Param α β × FrameTests n) × Tensor n =>
      ((undo x.1.1.val x.2, x.1.2.1.val), (x.1.2.2.1.val, x.1.2.2.2.val))) :=
    (hu.prodMk (continuous_subtype_val.comp continuous_fst.snd.fst)).prodMk
      ((continuous_subtype_val.comp continuous_fst.snd.snd.fst).prodMk
        (continuous_subtype_val.comp continuous_fst.snd.snd.snd))
  exact (continuous_test n).comp hm

lemma continuous_ricPull (hn : 4 ≤ n) (hL : LinearFacts n) (hα : 0 < α) :
    Continuous (fun x : (Param α β × UnitVec n) × Tensor n =>
      ricPull x.1.1.val x.1.2 x.2) := by
  change Continuous (fun x : (Param α β × UnitVec n) × Tensor n =>
    gap x.1.1.val (undo x.1.1.val x.2) x.1.2.val)
  have hu : Continuous (fun x : (Param α β × UnitVec n) × Tensor n =>
      undo x.1.1.val x.2) :=
    (continuous_undo_interval hL hα).comp (continuous_fst.fst.prodMk continuous_snd)
  have hm : Continuous (fun x : (Param α β × UnitVec n) × Tensor n =>
      ((x.1.1.val, undo x.1.1.val x.2), x.1.2.val)) :=
    ((continuous_subtype_val.comp continuous_fst.fst).prodMk hu).prodMk
      (continuous_subtype_val.comp continuous_fst.snd)
  exact (continuous_gap hn).comp hm

/-- The normalized states, described directly by all pulled-back inequalities. -/
def States (n : ℕ) (α β : ℝ) : Set (Param α β × Tensor n) :=
  {x | Algebraic x.2 ∧ (∀ z : FrameTests n, 0 ≤ picPull x.1.val z x.2) ∧
    (∀ v : UnitVec n, 0 ≤ ricPull x.1.val v x.2) ∧ ‖x.2‖ = 1}

lemma isClosed_algebraic (n : ℕ) : IsClosed {R : Tensor n | Algebraic R} := by
  change IsClosed ((space n : Set (Tensor n)))
  exact (space n).closed_of_finiteDimensional

lemma compact_states (hn : 4 ≤ n) (hL : LinearFacts n) (hα : 0 < α) :
    IsCompact (States n α β) := by
  have hp := continuous_picPull (β := β) hL hα
  have hr := continuous_ricPull (β := β) hn hL hα
  have hpc : IsClosed {x : Param α β × Tensor n |
      ∀ z : FrameTests n, 0 ≤ picPull x.1.val z x.2} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro z
    have hm : Continuous (fun x : Param α β × Tensor n => ((x.1, z), x.2)) := by fun_prop
    exact isClosed_le continuous_const (hp.comp hm)
  have hrc : IsClosed {x : Param α β × Tensor n |
      ∀ v : UnitVec n, 0 ≤ ricPull x.1.val v x.2} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro v
    have hm : Continuous (fun x : Param α β × Tensor n => ((x.1, v), x.2)) := by fun_prop
    exact isClosed_le continuous_const (hr.comp hm)
  have hc : IsClosed (States n α β) :=
    ((isClosed_algebraic n).preimage continuous_snd).inter
      (hpc.inter (hrc.inter (isClosed_eq continuous_snd.norm continuous_const)))
  apply ((isCompact_univ : IsCompact (univ : Set (Param α β))).prod
    (isCompact_sphere (0 : Tensor n) 1)).of_isClosed_subset hc
  intro x hx
  exact ⟨mem_univ _, by simpa only [Metric.mem_sphere, dist_zero_right] using hx.2.2.2⟩

lemma state_of_cone (hL : LinearFacts n) (hα : 0 < α)
    {s : Param α β} {R : Tensor n} (hR : R ∈ Cone s.val) (hnorm : ‖R‖ = 1) :
    (s, R) ∈ States n α β := by
  have hs := hα.trans_le s.property.1
  obtain ⟨ha, hp, hr⟩ := (cone_iff hL hs R).mp hR
  exact ⟨ha, (pic_iff_tests _).mp hp |>.2, (pinch_iff_unit _ _).mp hr, hnorm⟩

lemma cone_of_tests (hL : LinearFacts n) {s : ℝ} (hs : 0 < s) {R : Tensor n}
    (ha : Algebraic R) (hp : ∀ z : FrameTests n, 0 ≤ picPull s z R)
    (hr : ∀ v : UnitVec n, 0 ≤ ricPull s v R) : R ∈ Cone s := by
  apply (cone_iff hL hs R).mpr
  exact ⟨ha, (pic_iff_tests _).mpr ⟨(hL.1 s hs R ha).2.1, hp⟩,
    (pinch_iff_unit _ _).mpr hr⟩

lemma state_cone (hL : LinearFacts n) (hα : 0 < α)
    {x : Param α β × Tensor n} (hx : x ∈ States n α β) : x.2 ∈ Cone x.1.val :=
  cone_of_tests hL (hα.trans_le x.1.property.1) hx.1 hx.2.1 hx.2.2.1

end
end Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler
