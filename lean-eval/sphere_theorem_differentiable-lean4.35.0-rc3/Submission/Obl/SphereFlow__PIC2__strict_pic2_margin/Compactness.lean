import Submission.Obl.SphereFlow__PIC2__strict_pic2_margin.Basic

namespace Submission.Obl.SphereFlow__PIC2__strict_pic2_margin

open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder
open scoped BigOperators

set_option maxHeartbeats 800000

lemma isClosed_frames (n : ℕ) : IsClosed {e : Frame n | IsFrame e} := by
  simp only [IsFrame, Set.ofPred_forall]
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro b
  apply isClosed_eq _ continuous_const
  simp only [dot_apply]
  fun_prop

lemma frame_coordinate_bound {n : ℕ} {e : Frame n} (he : IsFrame e)
    (a : Fin 4) (i : Fin n) : e a i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hs : ∑ j, e a j * e a j = 1 := by simpa [dot_apply] using he a a
  have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (e a j))
    (Finset.mem_univ i)
  rw [hs] at hi
  constructor <;> nlinarith [sq_nonneg (e a i + 1), sq_nonneg (e a i - 1)]

lemma isCompact_frames (n : ℕ) : IsCompact {e : Frame n | IsFrame e} := by
  have hc : IsCompact (Set.univ.pi (fun _ : Fin 4 =>
      Set.univ.pi (fun _ : Fin n => Set.Icc (-1 : ℝ) 1))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  apply hc.of_isClosed_subset (isClosed_frames n)
  intro e he a _ i _
  exact frame_coordinate_bound he a i

lemma continuous_test (n : ℕ) :
    Continuous (fun p : (Tensor n × Frame n) × (ℝ × ℝ) =>
      test p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold test
  simp only [form_apply]
  fun_prop

/-- A compact family of strict tensors has a single positive PIC2 margin. -/
lemma compact_pic_margin {n : ℕ} {K : Set (Tensor n)} (hK : IsCompact K)
    (hstrict : ∀ R ∈ K, StrictPIC R) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ R ∈ K, PIC (R - μ • round n) := by
  let D : Set ((Tensor n × Frame n) × (ℝ × ℝ)) :=
    (K ×ˢ {e | IsFrame e}) ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)
  have hD : IsCompact D :=
    (hK.prod (isCompact_frames n)).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨m, hm, hmin⟩ := hD.exists_forall_le' (continuous_test n).continuousOn
    (a := 0) (fun p hp => (hstrict p.1.1 hp.1.1).2 p.1.2 hp.1.2
      p.2.1 p.2.2 hp.2.1 hp.2.2)
  refine ⟨m / 4, by positivity, ?_⟩
  intro R hR
  refine ⟨algebraic_sub_round (hstrict R hR).1 _, ?_⟩
  intro e he a b ha hb
  have htest := hmin ((R, e), (a, b)) ⟨⟨hR, he⟩, ha, hb⟩
  have hround := round_test_le_four ha hb
  rw [test_sub_round R _ he]
  dsimp at htest
  nlinarith

end Submission.Obl.SphereFlow__PIC2__strict_pic2_margin
