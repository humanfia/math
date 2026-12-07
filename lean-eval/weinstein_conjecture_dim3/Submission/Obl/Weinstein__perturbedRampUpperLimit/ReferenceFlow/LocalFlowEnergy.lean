-- Adapted from this LOT tree, o058/x0146 at fb4a70a, LocalFlowEnergy.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SlabElliptic

/-! # Local physical compactness from the weak bounds of the perturbed cylinder equation -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.LocalFlowEnergy

open MeasureTheory Set Filter Topology Metric
open scoped Interval

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Local energy bounds yield equicontinuity at every time, with constants that may grow
toward both ends of the real axis. -/
theorem local_time (x v : ℕ → ℝ → Y) (cv : ∀ n, Continuous (v n))
    (d : ∀ n t, HasDerivAt (x n) (v n t) t)
    (energy : ∀ s : ℝ, ∃ K, ∀ n, (∫ t in s..s+1, ‖v n t‖^2) ≤ K) :
    Equicontinuous x := by
  intro t
  obtain ⟨K,hK⟩ := energy (t-1)
  obtain ⟨L,hL⟩ := energy t
  simp only [sub_add_cancel] at hK
  let C := |K|+|L|+1
  have hC : 0 < C := by dsimp [C]; positivity
  have bK : K ≤ C := by dsimp [C]; linarith only [le_abs_self K,abs_nonneg L]
  have bL : L ≤ C := by dsimp [C]; linarith only [le_abs_self L,abs_nonneg K]
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  refine ⟨min (ε^2/C) 1,lt_min (div_pos (pow_pos hε _) hC) one_pos,fun u hu n => ?_⟩
  have hu1 := hu.trans_le (min_le_right ..)
  have small := (lt_div_iff₀ hC).mp (hu.trans_le (min_le_left ..))
  rw [Real.dist_eq] at hu1 small
  obtain ⟨h0,h1⟩ := abs_lt.mp hu1
  have H : dist (x n t) (x n u)^2 ≤ |u-t| * C := by
    rcases le_total u t with ut | tu
    · have hl : t-1 ≤ u := by linarith
      have e := intervalIntegral.integral_mono_interval (f := fun s => ‖v n s‖^2) (μ := volume)
        hl ut (le_refl t) (.of_forall fun _ => sq_nonneg _) (((cv n).norm.pow 2).intervalIntegrable ..)
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ut)]
      exact (KineticCompact.dist_sq (d n) (cv n) ut).trans (mul_le_mul_of_nonneg_left ((e.trans (hK n)).trans bK) (sub_nonneg.mpr ut))
    · have hu' : u ≤ t+1 := by linarith
      have e := intervalIntegral.integral_mono_interval (f := fun s => ‖v n s‖^2) (μ := volume)
        (le_refl t) tu hu' (.of_forall fun _ => sq_nonneg _) (((cv n).norm.pow 2).intervalIntegrable ..)
      rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr tu)]
      exact (KineticCompact.dist_sq (d n) (cv n) tu).trans (mul_le_mul_of_nonneg_left ((e.trans (hL n)).trans bL) (sub_nonneg.mpr tu))
  nlinarith only [H,small,(dist_nonneg : 0 ≤ dist (x n t) (x n u)),hε]

/-- A uniform L² bound on the physical field and its elliptic residual on each slab
gives one subsequence converging strongly in physical L², locally uniformly in time,
and uniform local integrability of the full spatial graph norm squared. -/
theorem compact (J T : X →L[ℝ] Y) (green : ∀ x y, inner ℝ (J x) (T y) = inner ℝ (T x) (J y))
    (cJ : IsCompactOperator J) (graph : ∀ x, ‖x‖^2 = ‖J x‖^2+‖T x‖^2)
    (x : ℕ → C(ℝ,X)) (v : ℕ → C(ℝ,Y)) (d : ∀ n t, HasDerivAt (fun s => J (x n s)) (v n t) t)
    (bound : ∀ s : ℝ, ∃ D, ∀ n,
      (∫ t in s-1..s+2, ‖J (x n t)‖^2+‖v n t+T (x n t)‖^2) ≤ D) :
    (∀ s : ℝ, ∃ K, ∀ n, (∫ t in s..s+1, ‖x n t‖^2+‖v n t‖^2) ≤ K) ∧
    ∃ (φ : ℕ → ℕ) (u : C(ℝ,Y)), StrictMono φ ∧
      ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n t => J (x (φ n) t)) u atTop K := by
  have energy (s : ℝ) : ∃ D, ∀ n, (∫ t in s..s+1, ‖x n t‖^2+‖v n t‖^2) ≤ D := by
    obtain ⟨D,hD⟩ := bound s
    refine ⟨400*D,fun n => ?_⟩
    have H := (SlabElliptic.interior J T green (x n).continuous (v n).continuous (d n) s).trans
      (mul_le_mul_of_nonneg_left (hD n) (by norm_num))
    have eq (t : ℝ) : ‖x n t‖^2+‖v n t‖^2 = ‖J (x n t)‖^2+‖v n t‖^2+‖T (x n t)‖^2 := by rw [graph]; ring
    simpa only [eq] using! H
  have parts (s : ℝ) : ∃ D, ∀ n, (∫ t in s..s+1, ‖x n t‖^2) ≤ D ∧ (∫ t in s..s+1, ‖v n t‖^2) ≤ D := by
    obtain ⟨D,hD⟩ := energy s
    refine ⟨D,fun n => ?_⟩
    have cx := (x n).continuous.norm.pow 2
    have cv := (v n).continuous.norm.pow 2
    have hs : s ≤ s+1 := by linarith
    exact ⟨(intervalIntegral.integral_mono_on hs (cx.intervalIntegrable ..) ((cx.add cv).intervalIntegrable ..)
      (fun t _ => le_add_of_nonneg_right (sq_nonneg _))).trans (hD n),
      (intervalIntegral.integral_mono_on hs (cv.intervalIntegrable ..) ((cx.add cv).intervalIntegrable ..)
      (fun t _ => le_add_of_nonneg_left (sq_nonneg _))).trans (hD n)⟩
  choose C hC using parts
  refine ⟨energy,KineticCompact.compact_from_local_energy J cJ x ?_ (fun s => ⟨C s,fun n => (hC s n).1⟩)⟩
  exact local_time _ _ (fun n => (v n).continuous) d (fun s => ⟨C s,fun n => (hC s n).2⟩)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.LocalFlowEnergy
