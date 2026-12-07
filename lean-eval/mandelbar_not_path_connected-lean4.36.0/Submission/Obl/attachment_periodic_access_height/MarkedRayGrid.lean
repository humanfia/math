import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.MarkedRayAngles

-- v4.36 port: noncomputable section
noncomputable section


/-! Soundness of a finite grid of inverse-ray disk certificates. -/

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

noncomputable def traceGridTime (i : ℕ) : ℝ := (12 + i) * Real.log 2

noncomputable def traceCurve (n : ℕ) (j : Fin 10) (t : ℝ) : ℂ :=
  bpt cW (t / 2 ^ n) (traceAngle j)

abbrev RayDiskRow := Fin 12 → Fin 10 → RationalRayDisk

def TraceRowBounds (n : ℕ) (D E : RayDiskRow) : Prop :=
  ∀ i j, (∀ t ∈ Icc (traceGridTime i.val) (traceGridTime (i.val + 1)),
    ‖traceCurve n j t - (D i j).center‖ ≤ ((D i j).radius : ℝ)) ∧
    ‖traceCurve n j (traceGridTime i.val) - (E i j).center‖ ≤ ((E i j).radius : ℝ)

def traceTopDisk (prevEnd currentEnd : RayDiskRow) (i : Fin 12) (j : Fin 10) :
    RationalRayDisk :=
  if h : i.val + 1 < 12 then currentEnd ⟨i.val + 1, h⟩ j else prevEnd 0 j

def TraceRowCheck (prev prevEnd current currentEnd : RayDiskRow)
    (q : Fin 12 → Fin 10 → RationalPullbackCheck) : Prop :=
  ∀ i j, (q i j).Valid (prev i (traceNext j)) (prevEnd i (traceNext j))
    (traceTopDisk prevEnd currentEnd i j) (current i j) (currentEnd i j)

scoped instance (p e d f : RayDiskRow) (q : Fin 12 → Fin 10 → RationalPullbackCheck) :
    Decidable (TraceRowCheck p e d f q) := by
  unfold TraceRowCheck
  infer_instance

lemma traceGridTime_pos (i : ℕ) : 0 < traceGridTime i := by
  unfold traceGridTime
  positivity

lemma traceGridTime_mono (i : ℕ) : traceGridTime i ≤ traceGridTime (i + 1) := by
  unfold traceGridTime
  gcongr
  norm_num

lemma traceCurve_continuousOn (n : ℕ) (j : Fin 10) (i : ℕ) :
    ContinuousOn (traceCurve n j) (Icc (traceGridTime i) (traceGridTime (i + 1))) := by
  apply (continuousOn_bpt_pot cW_mem_mandelbar (traceAngle j)).comp
    (continuous_id.div_const _).continuousOn
  intro t ht
  exact div_pos ((traceGridTime_pos i).trans_le ht.1) (by positivity)

lemma traceCurve_forward (n : ℕ) (j : Fin 10) {t : ℝ} (ht : 0 < t) :
    Tantibar cW (traceCurve (n + 1) j t) = traceCurve n (traceNext j) t := by
  unfold traceCurve
  rw [trace_forward (by positivity)]
  congr 1
  rw [pow_succ]
  field_simp

lemma traceCurve_top (n : ℕ) (j : Fin 10) :
    traceCurve (n + 1) j (traceGridTime 12) = traceCurve n j (traceGridTime 0) := by
  unfold traceCurve traceGridTime
  congr 1
  rw [pow_succ]
  norm_num
  ring

theorem traceRow_step {n : ℕ} {prev prevEnd current currentEnd : RayDiskRow}
    {q : Fin 12 → Fin 10 → RationalPullbackCheck}
    (hp : TraceRowBounds n prev prevEnd)
    (hq : TraceRowCheck prev prevEnd current currentEnd q) :
    TraceRowBounds (n + 1) current currentEnd := by
  have step (i : Fin 12) (j : Fin 10)
      (htop : ‖traceCurve (n + 1) j (traceGridTime (i.val + 1)) -
        (traceTopDisk prevEnd currentEnd i j).center‖ ≤
          ((traceTopDisk prevEnd currentEnd i j).radius : ℝ)) :
      (∀ t ∈ Icc (traceGridTime i.val) (traceGridTime (i.val + 1)),
        ‖traceCurve (n + 1) j t - (current i j).center‖ ≤ ((current i j).radius : ℝ)) ∧
      ‖traceCurve (n + 1) j (traceGridTime i.val) - (currentEnd i j).center‖ ≤
        ((currentEnd i j).radius : ℝ) := by
    have hh := RationalPullbackCheck.sound (hq i j) (traceGridTime_mono i.val)
      (traceCurve_continuousOn (n + 1) j i.val)
      (fun t ht => by
        rw [traceCurve_forward n j ((traceGridTime_pos i.val).trans_le ht.1)]
        exact (hp i (traceNext j)).1 t ht)
      (by rw [traceCurve_forward n j (traceGridTime_pos i.val)]
          exact (hp i (traceNext j)).2) htop
    exact ⟨fun t ht => (hh.1 t ht).le, hh.2⟩
  intro i
  induction i using Fin.reverseInduction with
  | last =>
    intro j
    apply step
    norm_num only [traceTopDisk, Fin.val_last, show ¬ 11 + 1 < 12 by decide,
      dite_false, Fin.val_zero]
    rw [traceCurve_top]
    exact (hp 0 j).2
  | cast i ih =>
    intro j
    apply step
    have hi : i.val + 1 < 12 := by omega
    simp only [traceTopDisk, Fin.val_castSucc, hi, dite_true]
    have hi' : (⟨i.val + 1, hi⟩ : Fin 12) = i.succ := by ext; rfl
    rw [hi']
    exact (ih j).2

end Submission.Obl.attachment_periodic_access_height
