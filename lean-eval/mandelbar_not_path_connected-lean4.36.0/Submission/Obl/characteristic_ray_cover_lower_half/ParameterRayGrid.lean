import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.ParameterRayDisks
import Submission.Obl.attachment_periodic_access_height.MarkedRayInitial

-- v4.36 port: noncomputable section
noncomputable section


open Submission.Obl.attachment_periodic_access_height

/-! Uniform inverse-ray grids at parameters in a certified disk. -/

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_lower_half

lemma parameter_trace_forward {c : ℂ} (hc : c ∈ Mandelbar) {u : ℝ} (hu : 0 < u) (j : Fin 10) :
    Tantibar c (bpt c u (traceAngle j)) = bpt c (2 * u) (traceAngle (traceNext j)) := by
  rw [bpt_tantibar hc hu]
  let shifts : Fin 10 → ℤ := ![-1, -1, -1, -1, -2, -1, -1, -2, -2, -1]
  have he : -2 * traceAngle j = traceAngle (traceNext j) + (shifts j : ℝ) := by
    fin_cases j <;> norm_num [traceAngle, traceNumerator, traceNext, shifts]
  rw [he, bpt_add_int]

noncomputable def parameterGridTime (i : ℕ) : ℝ := (16 + i) * Real.log 2

noncomputable def parameterTraceCurve (c : ℂ) (n : ℕ) (j : Fin 10) (t : ℝ) : ℂ :=
  bpt c (t / 2 ^ n) (traceAngle j)

abbrev ParameterRayRow := Fin 16 → Fin 10 → RationalRayDisk

def ParameterTraceBounds (c : ℂ) (n : ℕ) (D E : ParameterRayRow) : Prop :=
  ∀ i j, (∀ t ∈ Icc (parameterGridTime i.val) (parameterGridTime (i.val + 1)),
    ‖parameterTraceCurve c n j t - (D i j).center‖ ≤ ((D i j).radius : ℝ)) ∧
    ‖parameterTraceCurve c n j (parameterGridTime i.val) - (E i j).center‖ ≤ ((E i j).radius : ℝ)

def parameterTopDisk (prevEnd currentEnd : ParameterRayRow) (i : Fin 16) (j : Fin 10) :
    RationalRayDisk :=
  if h : i.val + 1 < 16 then currentEnd ⟨i.val + 1, h⟩ j else prevEnd 0 j

def ParameterTraceCheck (P : RationalRayDisk) (prev prevEnd current currentEnd : ParameterRayRow)
    (q : Fin 16 → Fin 10 → RationalPullbackCheck) : Prop :=
  ∀ i j, ParameterPullbackCheck P (q i j) (prev i (traceNext j)) (prevEnd i (traceNext j))
    (parameterTopDisk prevEnd currentEnd i j) (current i j) (currentEnd i j)

scoped instance (P : RationalRayDisk) (p e d f : ParameterRayRow) (q : Fin 16 → Fin 10 → RationalPullbackCheck) :
    Decidable (ParameterTraceCheck P p e d f q) := by
  unfold ParameterTraceCheck
  infer_instance

lemma parameterGridTime_pos (i : ℕ) : 0 < parameterGridTime i := by
  unfold parameterGridTime
  positivity

lemma parameterGridTime_mono (i : ℕ) : parameterGridTime i ≤ parameterGridTime (i + 1) := by
  unfold parameterGridTime
  gcongr
  norm_num

lemma parameterTraceCurve_continuousOn {c : ℂ} (hc : c ∈ Mandelbar) (n : ℕ) (j : Fin 10) (i : ℕ) :
    ContinuousOn (parameterTraceCurve c n j) (Icc (parameterGridTime i) (parameterGridTime (i + 1))) := by
  apply (continuousOn_bpt_pot hc (traceAngle j)).comp
    (continuous_id.div_const _).continuousOn
  intro t ht
  exact div_pos ((parameterGridTime_pos i).trans_le ht.1) (by positivity)

lemma parameterTraceCurve_forward {c : ℂ} (hc : c ∈ Mandelbar) (n : ℕ) (j : Fin 10)
    {t : ℝ} (ht : 0 < t) :
    Tantibar c (parameterTraceCurve c (n + 1) j t) = parameterTraceCurve c n (traceNext j) t := by
  unfold parameterTraceCurve
  rw [parameter_trace_forward hc (by positivity)]
  congr 1
  rw [pow_succ]
  field_simp

lemma parameterTraceCurve_top (c : ℂ) (n : ℕ) (j : Fin 10) :
    parameterTraceCurve c (n + 1) j (parameterGridTime 16) =
      parameterTraceCurve c n j (parameterGridTime 0) := by
  unfold parameterTraceCurve parameterGridTime
  congr 1
  rw [pow_succ]
  norm_num
  ring

theorem parameterTraceRow_step {c : ℂ} {P : RationalRayDisk} (hc : c ∈ Mandelbar)
    (hcP : ‖c - P.center‖ ≤ (P.radius : ℝ))
    {n : ℕ} {prev prevEnd current currentEnd : ParameterRayRow}
    {q : Fin 16 → Fin 10 → RationalPullbackCheck}
    (hp : ParameterTraceBounds c n prev prevEnd)
    (hq : ParameterTraceCheck P prev prevEnd current currentEnd q) :
    ParameterTraceBounds c (n + 1) current currentEnd := by
  have step (i : Fin 16) (j : Fin 10)
      (htop : ‖parameterTraceCurve c (n + 1) j (parameterGridTime (i.val + 1)) -
        (parameterTopDisk prevEnd currentEnd i j).center‖ ≤
          ((parameterTopDisk prevEnd currentEnd i j).radius : ℝ)) :
      (∀ t ∈ Icc (parameterGridTime i.val) (parameterGridTime (i.val + 1)),
        ‖parameterTraceCurve c (n + 1) j t - (current i j).center‖ ≤ ((current i j).radius : ℝ)) ∧
      ‖parameterTraceCurve c (n + 1) j (parameterGridTime i.val) - (currentEnd i j).center‖ ≤
        ((currentEnd i j).radius : ℝ) := by
    have hh := ParameterPullbackCheck.sound (hq i j) hcP (parameterGridTime_mono i.val)
      (parameterTraceCurve_continuousOn hc (n + 1) j i.val)
      (fun t ht => by
        rw [parameterTraceCurve_forward hc n j ((parameterGridTime_pos i.val).trans_le ht.1)]
        exact (hp i (traceNext j)).1 t ht)
      (by rw [parameterTraceCurve_forward hc n j (parameterGridTime_pos i.val)]
          exact (hp i (traceNext j)).2) htop
    exact ⟨fun t ht => (hh.1 t ht).le, hh.2⟩
  intro i
  induction i using Fin.reverseInduction with
  | last =>
    intro j
    apply step
    norm_num only [parameterTopDisk, Fin.val_last, show ¬ 15 + 1 < 16 by decide,
      dite_false, Fin.val_zero]
    rw [parameterTraceCurve_top]
    exact (hp 0 j).2
  | cast i ih =>
    intro j
    apply step
    have hi : i.val + 1 < 16 := by omega
    simp only [parameterTopDisk, Fin.val_castSucc, hi, dite_true]
    have hi' : (⟨i.val + 1, hi⟩ : Fin 16) = i.succ := by ext; rfl
    rw [hi']
    exact (ih j).2

end Submission.Obl.characteristic_ray_cover_lower_half
