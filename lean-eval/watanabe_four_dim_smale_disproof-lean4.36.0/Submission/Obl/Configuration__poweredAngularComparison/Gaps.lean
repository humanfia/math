import Submission.Lib.TetrahedronIntegral
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sectors for the coordinates of four vertices

Order the five coordinates of the four vertices and the origin separately on
each axis. Order their sixteen consecutive gaps together with the unit scale.
Ratios of consecutive entries in this last order take values in a bounded
positive box. Every pair difference has a leading gap times a vector which
stays nonzero on the entire closed box.
-/

namespace Submission.Obl.Configuration__poweredAngularComparison
namespace GapSector

open Finset
open Submission.Lib.TetrahedronIntegral
open scoped BigOperators ContDiff

noncomputable section

abbrev Ratios := Fin 16 → ℝ
abbrev Gap := Fin 4 × Fin 4

/-- The rank of each vertex in each coordinate order and the rank of each
gap in the common scale order. Label zero is the fixed origin. -/
structure Order where
  place : Fin 4 → Equiv.Perm (Fin 5)
  rank : Option Gap ≃ Fin 17


def interval (a b : ℕ) : Finset (Fin 16) := univ.filter fun k ↦ a ≤ k.val ∧ k.val < b

def segment (a b : ℕ) (s : Ratios) := ∏ k ∈ interval a b, s k

theorem segment_empty {a b : ℕ} (hab : b ≤ a) (s : Ratios) : segment a b s = 1 := by
  have h : interval a b = ∅ := by ext k; simp [interval]; omega
  simp [segment,h]

theorem segment_mul {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (s : Ratios) :
    segment a b s * segment b c s = segment a c s := by
  have hd : Disjoint (interval a b) (interval b c) := by
    rw [Finset.disjoint_left]
    simp only [interval,mem_filter,mem_univ,true_and]
    omega
  have he : interval a b ∪ interval b c = interval a c := by
    ext k
    simp only [interval,mem_union,mem_filter,mem_univ,true_and]
    omega
  simp only [segment,← prod_union hd,he]

theorem segment_step (k : Fin 16) (s : Ratios) : segment k.val (k.val+1) s = s k := by
  have h : interval k.val (k.val+1) = {k} := by
    ext i
    simp only [interval,mem_filter,mem_univ,true_and,mem_singleton,← Fin.val_inj]
    omega
  simp [segment,h]

theorem segment_pos {s : Ratios} (hs : ∀ k, 0 < s k) (a b : ℕ) : 0 < segment a b s :=
  Finset.prod_pos fun k _ ↦ hs k

theorem segment_nonneg {s : Ratios} (hs : ∀ k, 0 ≤ s k) (a b : ℕ) : 0 ≤ segment a b s :=
  Finset.prod_nonneg fun k _ ↦ hs k

theorem smooth_segment (a b : ℕ) : ContDiff ℝ ∞ (segment a b) := by
  unfold segment
  fun_prop

def level (c j : ℕ) (s : Ratios) := segment j c s / segment c j s

theorem level_self (c : ℕ) (s : Ratios) : level c c s = 1 := by simp [level,segment_empty le_rfl]

theorem level_pos {s : Ratios} (hs : ∀ k, 0 < s k) (c i : ℕ) : 0 < level c i s :=
  div_pos (segment_pos hs _ _) (segment_pos hs _ _)

theorem level_ratio {s : Ratios} (hs : ∀ k, 0 < s k) {a b : ℕ} (hab : a ≤ b) (c : ℕ) :
    level c a s = segment a b s * level c b s := by
  unfold level
  rcases le_total b c with h | h
  · rw [segment_empty (hab.trans h),segment_empty h,div_one,div_one,segment_mul hab h]
  · rcases le_total a c with h' | h'
    · rw [segment_empty h',segment_empty h,div_one,← segment_mul h' h]
      field_simp [(segment_pos hs c b).ne']
    · rw [segment_empty h',segment_empty (h'.trans hab),← segment_mul h' hab]
      field_simp [(segment_pos hs c a).ne',(segment_pos hs a b).ne']

theorem smoothAt_level {s : Ratios} (hs : ∀ k, 0 < s k) (c i : ℕ) :
    ContDiffAt ℝ ∞ (level c i) s :=
  (smooth_segment i c).contDiffAt.div (smooth_segment c i).contDiffAt (segment_pos hs c i).ne'

abbrev crosses (O : Order) (v w : Fin 5) (g : Gap) : Prop :=
  min (O.place g.1 v).val (O.place g.1 w).val ≤ g.2.val ∧
    g.2.val < max (O.place g.1 v).val (O.place g.1 w).val

def crossed (O : Order) (v w : Fin 5) := univ.filter (crosses O v w)
def peak (O : Order) (v w : Fin 5) : Fin 17 := (crossed O v w).sup (fun g ↦ O.rank (some g))

theorem crossed_nonempty (O : Order) {v w : Fin 5} (hvw : v ≠ w) : (crossed O v w).Nonempty := by
  have hn : (O.place 0 v).val ≠ (O.place 0 w).val := (O.place 0).injective.ne hvw ∘ Fin.ext
  have ha := (O.place 0 v).isLt
  have hb := (O.place 0 w).isLt
  let k : Fin 4 := ⟨min (O.place 0 v).val (O.place 0 w).val,by omega⟩
  exact ⟨(0,k),Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,by
    change min (O.place 0 v).val (O.place 0 w).val < max (O.place 0 v).val (O.place 0 w).val
    omega⟩⟩

theorem rank_le_peak (O : Order) {v w : Fin 5} {g : Gap} (h : crosses O v w g) :
    O.rank (some g) ≤ peak O v w := Finset.le_sup (f := fun k : Gap ↦ O.rank (some k)) (mem_filter.mpr ⟨mem_univ _,h⟩)

def orient (O : Order) (v w : Fin 5) (d : Fin 4) : ℝ :=
  if O.place d v ≤ O.place d w then 1 else -1

def unitCoord (O : Order) (v w : Fin 5) (d : Fin 4) (s : Ratios) : ℝ :=
  orient O v w d * ∑ k : Fin 4, if crosses O v w (d,k) then segment (O.rank (some (d,k))) (peak O v w) s else 0

def unitVector (O : Order) (v w : Fin 5) (s : Ratios) : E := WithLp.toLp 2 (fun d ↦ unitCoord O v w d s)

theorem smooth_unitCoord (O : Order) (v w : Fin 5) (d : Fin 4) : ContDiff ℝ ∞ (unitCoord O v w d) := by
  unfold unitCoord
  apply contDiff_const.mul
  apply ContDiff.sum
  intro k _
  split_ifs
  · exact smooth_segment _ _
  · exact contDiff_const

theorem smooth_unitVector (O : Order) (v w : Fin 5) : ContDiff ℝ ∞ (unitVector O v w) := by
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr (smooth_unitCoord O v w))

theorem unitVector_ne (O : Order) {v w : Fin 5} (hvw : v ≠ w) {s : Ratios} (hs : ∀ k, 0 ≤ s k) :
    unitVector O v w s ≠ 0 := by
  obtain ⟨⟨d,j⟩,hm,hj⟩ := Finset.exists_mem_eq_sup _ (crossed_nonempty O hvw) (fun g ↦ O.rank (some g))
  have hj' : O.rank (some (d,j)) = peak O v w := hj.symm
  have hc := (Finset.mem_filter.mp hm).2
  let a (k : Fin 4) := if crosses O v w (d,k) then segment (O.rank (some (d,k))) (peak O v w) s else 0
  have ha (k : Fin 4) : 0 ≤ a k := by dsimp [a]; split_ifs; exacts [segment_nonneg hs _ _,le_rfl]
  have he : a j = 1 := by simp [a,hc,hj',segment_empty le_rfl]
  have hpos := lt_of_lt_of_le (by rw [he]; norm_num : 0 < a j)
    (Finset.single_le_sum (f := a) (fun k _ ↦ ha k) (mem_univ j))
  intro h
  have hz : unitCoord O v w d s = 0 := congrArg (fun a : E ↦ a d) h
  change orient O v w d * (∑ k, a k) = 0 at hz
  have hsign : orient O v w d ≠ 0 := by unfold orient; split <;> norm_num
  exact (mul_ne_zero hsign hpos.ne') hz

end
end GapSector
end Submission.Obl.Configuration__poweredAngularComparison
