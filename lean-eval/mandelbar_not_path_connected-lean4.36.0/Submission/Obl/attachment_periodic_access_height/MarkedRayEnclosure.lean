import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.MarkedRayGrid
import Submission.Obl.attachment_periodic_access_height.MarkedRayExpansion

-- v4.36 port: noncomputable section
noncomputable section


/-! Enclosing the characteristic ray pair using the checked grid. -/

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

def tracePairIndex (j : Fin 2) : Fin 10 := ⟨5 * j.val, by omega⟩

def TraceRowInside (D : RayDiskRow) (A : RationalRayDisk) (R : ℚ) : Prop :=
  ∀ i : Fin 12, ∀ j : Fin 2,
    0 ≤ R - (D i (tracePairIndex j)).radius ∧
    (D i (tracePairIndex j)).distSq A ≤ (R - (D i (tracePairIndex j)).radius) ^ 2

scoped instance (D : RayDiskRow) (A : RationalRayDisk) (R : ℚ) : Decidable (TraceRowInside D A R) := by
  unfold TraceRowInside
  infer_instance

lemma traceGrid_interval {t : ℝ} (n : ℕ)
    (ht : t ∈ Icc (traceGridTime 0) (traceGridTime (n + 1))) :
    ∃ i : Fin (n + 1), t ∈ Icc (traceGridTime i.val) (traceGridTime (i.val + 1)) := by
  induction n with
  | zero => exact ⟨0, ht⟩
  | succ n ih =>
    by_cases h : t ≤ traceGridTime (n + 1)
    · obtain ⟨i, hi⟩ := ih ⟨ht.1, h⟩
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last (n + 1), ⟨(not_le.mp h).le, ht.2⟩⟩

theorem TraceRowInside.sound {n : ℕ} {D E : RayDiskRow} {A : RationalRayDisk} {R : ℚ}
    (hb : TraceRowBounds n D E) (hi : TraceRowInside D A R)
    (j : Fin 2) {u : ℝ}
    (hu : u ∈ Icc (traceGridTime 0 / 2 ^ n) (traceGridTime 12 / 2 ^ n)) :
    ‖bpt cW u (traceAngle (tracePairIndex j)) - A.center‖ ≤ (R : ℝ) := by
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have ht : u * 2 ^ n ∈ Icc (traceGridTime 0) (traceGridTime 12) := by
    exact ⟨(div_le_iff₀ hpos).mp hu.1, (le_div_iff₀ hpos).mp hu.2⟩
  obtain ⟨i, hit⟩ := traceGrid_interval 11 ht
  have hp := (hb i (tracePairIndex j)).1 (u * 2 ^ n) hit
  have hd := RationalRayDisk.dist_le (hi i j).1 (hi i j).2
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (bpt cW u (traceAngle (tracePairIndex j))) (D i (tracePairIndex j)).center A.center
  simp only [traceCurve, mul_div_cancel_right₀ _ (ne_of_gt hpos)] at hp
  have hd' : ‖(D i (tracePairIndex j)).center - A.center‖ ≤
      (R : ℝ) - (D i (tracePairIndex j)).radius := by exact_mod_cast hd
  linarith only [hp, htri, hd']

lemma marked_ray_sphere_expands {w : ℂ}
    (hw : dist w markedRayCenter = 1 / 5000) :
    1 / 5000 < dist ((Tantibar cW)^[10] w) markedRayCenter := by
  rw [dist_eq_norm] at hw ⊢
  obtain ⟨he, herr⟩ := marked_ray_center_expansion
    (x := w) (y := markedRayCenter) hw.le (by simp)
  rw [hw] at he
  have h := norm_sub_le_norm_sub_add_norm_sub ((Tantibar cW)^[10] w)
    markedRayCenter ((Tantibar cW)^[10] markedRayCenter)
  rw [norm_sub_rev markedRayCenter] at h
  linarith

lemma marked_ray_fixed_unique {p q : ℂ}
    (hp : ‖p - markedRayCenter‖ ≤ 1 / 5000)
    (hq : ‖q - markedRayCenter‖ ≤ 1 / 5000)
    (hpf : (Tantibar cW)^[10] p = p) (hqf : (Tantibar cW)^[10] q = q) : p = q := by
  have h := (marked_ray_center_expansion hp hq).1
  rw [hpf, hqf] at h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith only [h, norm_nonneg (p - q)]

end Submission.Obl.attachment_periodic_access_height
