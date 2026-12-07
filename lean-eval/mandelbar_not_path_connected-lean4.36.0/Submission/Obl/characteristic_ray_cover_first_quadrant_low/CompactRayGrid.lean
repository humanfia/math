import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.SumPullback
import Submission.Obl.localized_attachment_simple_root.ParameterRayTrapping

-- v4.36 port: noncomputable section
noncomputable section


open Submission.Obl.attachment_periodic_access_height
open Submission.Obl.localized_attachment_simple_root

/-! Uniform ray grids with any positive finite number of potential bands. -/

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

noncomputable def compactGridTime (k i : ℕ) : ℝ := (k + 1 + i) * Real.log 2
abbrev CompactRayRow (k : ℕ) := Fin (k + 1) → Fin 10 → RationalRayDisk

def CompactTraceBounds (k : ℕ) (c : ℂ) (n : ℕ) (D E : CompactRayRow k) : Prop :=
  ∀ i j, (∀ t ∈ Icc (compactGridTime k i.val) (compactGridTime k (i.val + 1)),
    ‖parameterTraceCurve c n j t - (D i j).center‖ ≤ ((D i j).radius : ℝ)) ∧
    ‖parameterTraceCurve c n j (compactGridTime k i.val) - (E i j).center‖ ≤ ((E i j).radius : ℝ)

def compactTopDisk {k : ℕ} (prevEnd currentEnd : CompactRayRow k) (i : Fin (k + 1)) (j : Fin 10) :
    RationalRayDisk :=
  if h : i.val + 1 < k + 1 then currentEnd ⟨i.val + 1, h⟩ j else prevEnd 0 j

def CompactTraceCheck {k : ℕ} (P : RationalRayDisk)
    (prev prevEnd current currentEnd : CompactRayRow k)
    (q : Fin (k + 1) → Fin 10 → SumPullbackCheck) : Prop :=
  ∀ i j, SumPullbackCheck.Valid P (q i j) (prev i (traceNext j)) (prevEnd i (traceNext j))
    (compactTopDisk prevEnd currentEnd i j) (current i j) (currentEnd i j)

scoped instance compactTraceCheckDecidable {k : ℕ} (P : RationalRayDisk)
    (p e d f : CompactRayRow k) (q : Fin (k + 1) → Fin 10 → SumPullbackCheck) :
    Decidable (CompactTraceCheck P p e d f q) := by unfold CompactTraceCheck; infer_instance

lemma compactGridTime_pos (k i : ℕ) : 0 < compactGridTime k i := by
  unfold compactGridTime
  positivity

lemma compactGridTime_mono (k i : ℕ) : compactGridTime k i ≤ compactGridTime k (i + 1) := by
  unfold compactGridTime
  gcongr
  norm_num

lemma compactCurve_continuousOn {c : ℂ} (hc : c ∈ Mandelbar) (k n : ℕ) (j : Fin 10) (i : ℕ) :
    ContinuousOn (parameterTraceCurve c n j) (Icc (compactGridTime k i) (compactGridTime k (i + 1))) := by
  apply (continuousOn_bpt_pot hc (traceAngle j)).comp (continuous_id.div_const _).continuousOn
  intro t ht
  exact div_pos ((compactGridTime_pos k i).trans_le ht.1) (by positivity)

lemma compactCurve_top (c : ℂ) (k n : ℕ) (j : Fin 10) :
    parameterTraceCurve c (n + 1) j (compactGridTime k (k + 1)) =
      parameterTraceCurve c n j (compactGridTime k 0) := by
  unfold parameterTraceCurve compactGridTime
  congr 1
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem compactTraceRow_step {k : ℕ} {c : ℂ} {P : RationalRayDisk} (hc : c ∈ Mandelbar)
    (hcP : ‖c - P.center‖ ≤ (P.radius : ℝ))
    {n : ℕ} {prev prevEnd current currentEnd : CompactRayRow k}
    {q : Fin (k + 1) → Fin 10 → SumPullbackCheck}
    (hp : CompactTraceBounds k c n prev prevEnd)
    (hq : CompactTraceCheck P prev prevEnd current currentEnd q) :
    CompactTraceBounds k c (n + 1) current currentEnd := by
  have step (i : Fin (k + 1)) (j : Fin 10)
      (htop : ‖parameterTraceCurve c (n + 1) j (compactGridTime k (i.val + 1)) -
        (compactTopDisk prevEnd currentEnd i j).center‖ ≤
          ((compactTopDisk prevEnd currentEnd i j).radius : ℝ)) :
      (∀ t ∈ Icc (compactGridTime k i.val) (compactGridTime k (i.val + 1)),
        ‖parameterTraceCurve c (n + 1) j t - (current i j).center‖ ≤ ((current i j).radius : ℝ)) ∧
      ‖parameterTraceCurve c (n + 1) j (compactGridTime k i.val) - (currentEnd i j).center‖ ≤
        ((currentEnd i j).radius : ℝ) := by
    have hh := SumPullbackCheck.sound (hq i j) hcP (compactGridTime_mono k i.val)
      (compactCurve_continuousOn hc k (n + 1) j i.val)
      (fun t ht => by
        rw [parameterTraceCurve_forward hc n j ((compactGridTime_pos k i.val).trans_le ht.1)]
        exact (hp i (traceNext j)).1 t ht)
      (by rw [parameterTraceCurve_forward hc n j (compactGridTime_pos k i.val)]
          exact (hp i (traceNext j)).2) htop
    exact ⟨fun t ht => (hh.1 t ht).le, hh.2⟩
  intro i
  induction i using Fin.reverseInduction with
  | last =>
    intro j
    apply step
    simp only [compactTopDisk, Fin.val_last, lt_self_iff_false, dite_false]
    rw [compactCurve_top]
    exact (hp 0 j).2
  | cast i ih =>
    intro j
    apply step
    have hi : i.val + 1 < k + 1 := by omega
    simp only [compactTopDisk, Fin.val_castSucc, hi, dite_true]
    have hi' : (⟨i.val + 1, hi⟩ : Fin (k + 1)) = i.succ := by ext; rfl
    rw [hi']
    exact (ih j).2

def CompactTraceInside {k : ℕ} (D : CompactRayRow k) (C : RayCycleDisks) : Prop :=
  ∀ i j, 0 < (C j).radius - (D i j).radius ∧
    (D i j).distSq (C j) < ((C j).radius - (D i j).radius) ^ 2

scoped instance compactTraceInsideDecidable {k : ℕ} (D : CompactRayRow k) (C : RayCycleDisks) :
    Decidable (CompactTraceInside D C) := by unfold CompactTraceInside; infer_instance

lemma compactGrid_interval (k : ℕ) {t : ℝ} (n : ℕ)
    (ht : t ∈ Icc (compactGridTime k 0) (compactGridTime k (n + 1))) :
    ∃ i : Fin (n + 1), t ∈ Icc (compactGridTime k i.val) (compactGridTime k (i.val + 1)) := by
  induction n with
  | zero => exact ⟨0, ht⟩
  | succ n ih =>
    by_cases h : t ≤ compactGridTime k (n + 1)
    · obtain ⟨i, hi⟩ := ih ⟨ht.1, h⟩
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last (n + 1), ⟨(not_le.mp h).le, ht.2⟩⟩

lemma CompactTraceInside.sound {k : ℕ} {c : ℂ} {n : ℕ} {D E : CompactRayRow k} {C : RayCycleDisks}
    (hb : CompactTraceBounds k c n D E) (hi : CompactTraceInside D C) :
    CyclePotentialBand c C (compactGridTime k 0 / 2 ^ n) := by
  intro j u hu
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have he : compactGridTime k (k + 1) = 2 * compactGridTime k 0 := by
    simp only [compactGridTime, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    ring
  have ht : u * 2 ^ n ∈ Icc (compactGridTime k 0) (compactGridTime k (k + 1)) := by
    constructor
    · exact (div_le_iff₀ hpos).mp hu.1
    · exact (le_div_iff₀ hpos).mp (show u ≤ compactGridTime k (k + 1) / 2 ^ n by
        rw [he]; convert hu.2 using 1 <;> ring)
  obtain ⟨i, hit⟩ := compactGrid_interval k k ht
  have hp := (hb i j).1 (u * 2 ^ n) hit
  have hd := RationalRayDisk.dist_lt (hi i j).1 (hi i j).2
  have htri := norm_sub_le_norm_sub_add_norm_sub (bpt c u (traceAngle j))
    (D i j).center (C j).center
  simp only [parameterTraceCurve, mul_div_cancel_right₀ _ (ne_of_gt hpos)] at hp
  have hd' : ‖(D i j).center - (C j).center‖ < ((C j).radius : ℝ) - (D i j).radius := by
    exact_mod_cast hd
  linarith

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
