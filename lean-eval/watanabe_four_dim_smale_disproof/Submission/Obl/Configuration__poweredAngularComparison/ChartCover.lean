import Submission.Obl.Configuration__poweredAngularComparison.Gaps
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Ordered gap charts for four labelled points

A vertex position is recovered from the consecutive gaps in each coordinate
by summing up to its place in that coordinate order and subtracting the
corresponding sum for the origin.
-/

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Finset Set MeasureTheory Filter
open Submission.Lib.TetrahedronIntegral
open scoped BigOperators ContDiff Topology

noncomputable section

def gapSize (O : Order) (g : Gap) (s : Ratios) : ℝ :=
  level (O.rank none) (O.rank (some g)) s

def partialSum (f : Fin 4 → ℝ) (i : Fin 5) : ℝ :=
  ∑ k : Fin 4, if k.val < i.val then f k else 0

theorem prefix_step (f : Fin 4 → ℝ) (k : Fin 4) :
    partialSum f k.succ - partialSum f k.castSucc = f k := by
  rw [partialSum, partialSum, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin 4, if j = k then f j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases he : j = k
      · subst j
        simp
      · simp only [he, ite_false]
        have : j.val < k.succ.val ↔ j.val < k.castSucc.val := by
          simp only [Fin.val_succ, Fin.val_castSucc]
          have hn := Fin.val_ne_of_ne he
          omega
        simp only [this, sub_self]
    _ = _ := by simp

def position (O : Order) (v : Fin 5) (s : Ratios) : E :=
  WithLp.toLp 2 fun d ↦
    partialSum (fun k ↦ gapSize O (d,k) s) (O.place d v) -
    partialSum (fun k ↦ gapSize O (d,k) s) (O.place d 0)

@[simp] theorem position_zero (O : Order) (s : Ratios) : position O 0 s = 0 := by
  ext d
  simp [position]

theorem smoothAt_position (O : Order) (v : Fin 5) {s : Ratios} (hs : ∀ i, 0 < s i) :
    ContDiffAt ℝ ∞ (position O v) s := by
  apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp
  apply contDiffAt_pi.mpr
  intro d
  apply ContDiffAt.sub <;> apply ContDiffAt.sum <;> intro k _ <;> dsimp [partialSum] <;>
    split_ifs <;> first | exact smoothAt_level hs _ _ | exact contDiffAt_const

private theorem prefix_diff (f : Fin 4 → ℝ) (a b : Fin 5) :
    partialSum f b - partialSum f a =
      (if a ≤ b then (1 : ℝ) else -1) *
      ∑ k : Fin 4, if min a.val b.val ≤ k.val ∧ k.val < max a.val b.val then f k else 0 := by
  simp only [partialSum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hab : a ≤ b
  · simp only [hab, ite_true, min_eq_left (show a.val ≤ b.val from hab),
      max_eq_right (show a.val ≤ b.val from hab), one_mul]
    split_ifs <;> first | omega | simp_all
  · have hba : b.val ≤ a.val := (lt_of_not_ge hab).le
    simp only [hab, ite_false, min_eq_right hba, max_eq_left hba, neg_one_mul]
    split_ifs <;> first | omega | simp_all

theorem position_sub (O : Order) (v w : Fin 5) {s : Ratios} (hs : ∀ k, 0 < s k) :
    position O w s - position O v s =
      level (O.rank none) (peak O v w) s • unitVector O v w s := by
  ext d
  change (_ - _) - (_ - _) = _ * unitCoord O v w d s
  rw [sub_sub_sub_cancel_right, prefix_diff]
  unfold unitCoord orient
  rw [mul_left_comm (level _ _ _)]
  apply congrArg ((if O.place d v ≤ O.place d w then (1 : ℝ) else -1) * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : crosses O v w (d,k)
  · unfold gapSize
    rw [ite_eq_left h, ite_eq_left h, level_ratio hs (rank_le_peak O h) (O.rank none), mul_comm]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- The differences of successive sorted vertex coordinates recover
the original gap lengths. -/
theorem position_step (O : Order) (d k : Fin 4) (s : Ratios) :
    position O ((O.place d).symm k.succ) s d -
      position O ((O.place d).symm k.castSucc) s d = gapSize O (d,k) s := by
  change (partialSum _ _ - _) - (partialSum _ _ - _) = _
  rw [sub_sub_sub_cancel_right]
  simp only [Equiv.apply_symm_apply]
  exact prefix_step _ _

/-- On positive ratios the positions of the four moving vertices determine
all sixteen ratios. -/
theorem ratios_eq_of_positions (O : Order) {s t : Ratios}
    (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k)
    (h : ∀ v : Fin 4, position O v.succ s = position O v.succ t) : s = t := by
  have hv (v : Fin 5) : position O v s = position O v t := by
    cases v using Fin.cases with
    | zero => simp
    | succ i => exact h i
  have hg (g : Gap) : gapSize O g s = gapSize O g t := by
    rw [← position_step O g.1 g.2 s, ← position_step O g.1 g.2 t, hv, hv]
  have hl (j : Fin 17) : level (O.rank none) j s = level (O.rank none) j t := by
    obtain ⟨g, rfl⟩ := O.rank.surjective j
    cases g with
    | none => simp only [level_self]
    | some g => exact hg g
  funext k
  have he (u : Ratios) (hu : ∀ i, 0 < u i) :
      level (O.rank none) k.castSucc u = u k * level (O.rank none) k.succ u := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [level_ratio hu (a := k.val) (b := k.val + 1) (Nat.le_succ _) (O.rank none), segment_step]
  have heq := hl k.castSucc
  rw [he s hs, he t ht, hl k.succ] at heq
  exact mul_right_cancel₀ (level_pos ht _ _).ne' heq

abbrev Coords (n : ℕ) := Fin n → ℝ

def front (m : ℕ) (x : Coords (m+16)) (i : Fin m) := x (i.castAdd 16)

def ratios (m : ℕ) (x : Coords (m+16)) (i : Fin 16) := x (i.natAdd m)

def flattened (O : Order) (s : Ratios) (j : Fin 16) : ℝ :=
  let v : Fin 4 × Fin 4 := finProdFinEquiv.symm j
  position O v.1.succ s v.2

/-- A sector map leaves the leading parameters untouched. The remaining
coordinates are four blocks, one for each moving vertex. -/
def chart (m : ℕ) (O : Order) (x : Coords (m+16)) : Coords (m+16) :=
  Fin.append (front m x) (flattened O (ratios m x))

@[simp] theorem chart_front (m : ℕ) (O : Order) (x : Coords (m+16)) (i : Fin m) :
    chart m O x (i.castAdd 16) = front m x i := Fin.append_left ..

@[simp] theorem chart_spatial (m : ℕ) (O : Order) (x : Coords (m+16)) (v d : Fin 4) :
    chart m O x (Fin.natAdd m (finProdFinEquiv (v,d))) = position O v.succ (ratios m x) d := by
  simp [chart, flattened]

theorem smooth_ratios (m : ℕ) : ContDiff ℝ ∞ (ratios m) :=
  contDiff_pi.mpr fun i ↦ contDiff_apply ℝ _ (i.natAdd m)

theorem smoothAt_chart (m : ℕ) (O : Order) {x : Coords (m+16)} (hx : ∀ i, 0 < ratios m x i) :
    ContDiffAt ℝ ∞ (chart m O) x := by
  apply contDiffAt_pi.mpr
  intro j
  cases j using Fin.addCases with
  | left i => simpa only [chart_front, front] using
      (contDiff_apply ℝ (fun _ : Fin (m+16) ↦ ℝ) (i.castAdd 16)).contDiffAt (x := x) (n := ∞)
  | right j =>
    obtain ⟨⟨v,d⟩, rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).surjective j
    simp only [chart_spatial]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (i := d)).contDiff.contDiffAt.comp x
      ((smoothAt_position O v.succ hx).comp x (smooth_ratios m).contDiffAt)

theorem chart_injOn (m : ℕ) (O : Order) :
    InjOn (chart m O) {x | ∀ i, 0 < ratios m x i} := by
  intro x hx y hy he
  have h (v : Fin 4) : position O v.succ (ratios m x) = position O v.succ (ratios m y) := by
    ext d
    simpa only [chart_spatial] using congrFun he (Fin.natAdd m (finProdFinEquiv (v,d)))
  have hr := ratios_eq_of_positions O hx hy h
  funext j
  cases j using Fin.addCases with
  | left i => simpa only [chart_front, front] using congrFun he (i.castAdd 16)
  | right i => exact congrFun hr i

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
