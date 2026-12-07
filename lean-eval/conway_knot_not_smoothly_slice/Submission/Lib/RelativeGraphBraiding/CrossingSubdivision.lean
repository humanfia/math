-- Adapted from: here:o004
import Submission.Lib.RelativeGraphBraiding.BraidingEdge

namespace Submission.Lib.RelativeGraphBraiding

open LeanEval.KnotTheory Set Function AffineMap
open Submission.Lib.KnotTrace (Plane)
open TriangleVisibility

noncomputable section

/-- Cut an edge between its distinct crossing parameters. The interior cut
points avoid every marked parameter, and each closed piece contains at most one. -/
theorem separate_crossings {C : Set ℝ} (finite : C.Finite) :
    ∃ (N : ℕ) (_ : 0 < N) (p : Fin (N+1) → ℝ), p 0 = 0 ∧ p (Fin.last N) = 1 ∧
      StrictMono p ∧ (∀ i, i ≠ 0 → i ≠ Fin.last N → p i ∉ C) ∧
      ∀ i : Fin N, (C ∩ Icc (p i.castSucc) (p i.succ)).Subsingleton := by
  classical
  obtain ⟨ε,hε,sep⟩ : ∃ ε > (0:ℝ), ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ε ≤ dist x y := by
    by_cases nontriv : C.Nontrivial
    · exact ⟨C.infsep, finite.infsep_pos_iff_nontrivial.mpr nontriv,
        fun _ hx _ hy hne => infsep_le_dist_of_mem hx hy hne⟩
    · exact ⟨1,one_pos,fun _ hx _ hy hne => (hne (not_nontrivial_iff.mp nontriv hx hy)).elim⟩
  obtain ⟨N, hn⟩ := exists_nat_gt (2 / ε)
  have hN : 0 < (N : ℝ) := (div_pos (by norm_num) hε).trans hn
  have pos : 0 < N := by exact_mod_cast hN
  have choosePoint (i : Fin (N+1)) : ∃ t ∈ Ioo ((i.val : ℝ)/N) ((i.val+1:ℝ)/N), t ∉ C :=
    (Ioo_infinite ((div_lt_div_iff_of_pos_right hN).mpr (lt_add_one _))).exists_notMem_finite finite
  choose cut memCut avoid using choosePoint
  let p (i : Fin (N+1)) := if i = 0 then (0:ℝ) else if i = Fin.last N then 1 else cut i
  have last_ne : Fin.last N ≠ 0 := fun he => (Nat.ne_of_gt pos) (congrArg Fin.val he)
  have left : p 0 = 0 := by simp [p]
  have right : p (Fin.last N) = 1 := by simp [p,last_ne]
  have bounds (i : Fin (N+1)) : (i.val:ℝ)/N ≤ p i ∧ p i < (i.val+1:ℝ)/N := by
    rcases eq_or_ne i 0 with rfl | h0
    · simpa [left] using (show (0:ℝ) ≤ 0 ∧ 0 < 1/(N:ℝ) from ⟨le_rfl,one_div_pos.mpr hN⟩)
    rcases eq_or_ne i (Fin.last N) with rfl | he
    · rw [right]
      simp only [Fin.val_last, div_self hN.ne']
      exact ⟨le_rfl,(lt_div_iff₀ hN).mpr (by linarith)⟩
    · simpa [p,h0,he] using ⟨(memCut i).1.le,(memCut i).2⟩
  have mono : StrictMono p := by
    intro i j hij
    have hj : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    exact (bounds i).2.trans_le ((div_le_div_of_nonneg_right hj hN.le).trans (bounds j).1)
  refine ⟨N,pos,p,left,right,mono,fun i h0 he => by simpa [p,h0,he] using avoid i,?_⟩
  intro i x hx y hy
  by_contra ne
  have width : p i.succ - p i.castSucc < ε := by
    have hi := (bounds i.castSucc).1
    have hj := (bounds i.succ).2
    simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at hi hj
    have small := (div_lt_iff₀ hε).mp hn
    rw [div_le_iff₀ hN] at hi
    rw [lt_div_iff₀ hN] at hj
    apply (mul_lt_mul_iff_left₀ hN).mp
    nlinarith only [hi,hj,small]
  have dxy := sep x hx.1 y hy.1 ne
  rw [Real.dist_eq] at dxy
  have : |x-y| < ε := abs_lt.mpr ⟨by linarith [hx.2.1,hy.2.2],by linarith [hx.2.2,hy.2.1]⟩
  exact dxy.not_gt this

/-- The obstructions lying directly over an edge parameter. -/
def atPagePoint {ι : Type*} (first last : ι → R3) (a b : R3) (t : ℝ) (x : R3) : Prop :=
  (∃ i, x ∈ segment ℝ (first i) (last i)) ∧ horizontal x = horizontal (lineMap a b t)

/-- Crossings of distinct heights. An incident endpoint on the spatial edge
imposes no choice of which side to use for a triangle. -/
def crossingTimes {ι : Type*} (first last : ι → R3) (a b : R3) : Set ℝ :=
  {t ∈ Icc (0:ℝ) 1 | ∃ x, atPagePoint first last a b t x ∧ x 2 ≠ (lineMap a b t) 2}

def oneSidedAt {ι : Type*} (first last : ι → R3) (a b : R3) (t : ℝ) : Prop :=
  (∀ x, atPagePoint first last a b t x → x 2 ≤ (lineMap a b t) 2) ∨
  (∀ x, atPagePoint first last a b t x → (lineMap a b t) 2 ≤ x 2)

/-- Transverse projected obstacle edges have only finitely many crossing parameters. -/
theorem finite_crossingTimes {ι : Type*} [Finite ι] (first last : ι → R3) {a b : R3}
    (hne : horizontal a ≠ horizontal b)
    (transverse : ∀ i, (segment ℝ (horizontal a) (horizontal b) ∩
      segment ℝ (horizontal (first i)) (horizontal (last i))).Subsingleton) :
    (crossingTimes first last a b).Finite := by
  let p := horizontal.toLinearMap.toAffineMap
  let K (i : ι) := segment ℝ (p a) (p b) ∩ segment ℝ (p (first i)) (p (last i))
  have finite : (⋃ i, K i).Finite := Set.finite_iUnion (fun i => (transverse i).finite)
  apply (finite.preimage (lineMap_injective (k := ℝ) hne).injOn).subset
  rintro t ⟨ht,x,⟨⟨i,hx⟩,he⟩,_⟩
  refine mem_iUnion.mpr ⟨i,lineMap_mem_segment ℝ _ _ ht,?_⟩
  rw [← image_segment ℝ p]
  exact ⟨x,hx,he.trans (p.apply_lineMap a b t)⟩

/-- At an ordinary double crossing every other point above the same shadow has
the same height, so the old edge passes to just one side of its obstacles. -/
theorem oneSidedAt_of_subsingleton {ι : Type*} {first last : ι → R3} {a b : R3} {t : ℝ}
    (single : {x | atPagePoint first last a b t x ∧ x 2 ≠ (lineMap a b t) 2}.Subsingleton) :
    oneSidedAt first last a b t := by
  by_cases h : ∃ x, atPagePoint first last a b t x ∧ (lineMap a b t) 2 < x 2
  · obtain ⟨x,hx,hgt⟩ := h
    right
    intro y hy
    by_contra! hlt
    have eq := single (show atPagePoint first last a b t x ∧ _ from ⟨hx,hgt.ne'⟩)
      (show atPagePoint first last a b t y ∧ _ from ⟨hy,hlt.ne⟩)
    subst y
    exact hlt.not_gt hgt
  · exact Or.inl fun x hx => le_of_not_gt fun hgt => h ⟨x,hx,hgt⟩

/-- The cuts and the above or below choice for each elementary replacement. -/
structure EdgeCuts {ι : Type*} (first last : ι → R3) (a b : R3) where
  size : ℕ
  positive : 0 < size
  parameter : Fin (size+1) → ℝ
  start : parameter 0 = 0
  finish : parameter (Fin.last size) = 1
  increasing : StrictMono parameter
  unmarked : ∀ i, i ≠ 0 → i ≠ Fin.last size → parameter i ∉ crossingTimes first last a b
  sign : Fin size → ℝ
  unitSign : ∀ i, sign i = 1 ∨ sign i = -1
  crossings : ∀ i j x, x ∈ segment ℝ (first j) (last j) →
    ∀ y ∈ segment ℝ (lineMap a b (parameter i.castSucc)) (lineMap a b (parameter i.succ)),
      horizontal x = horizontal y → sign i * x 2 ≤ sign i * y 2

/-- A regular projected edge decomposes into finitely many one-sided pieces. -/
theorem exists_edgeCuts {ι : Type*} (first last : ι → R3) (a b : R3)
    (finite : (crossingTimes first last a b).Finite)
    (regular : ∀ t ∈ Icc (0:ℝ) 1, oneSidedAt first last a b t) :
    Nonempty (EdgeCuts first last a b) := by
  classical
  let C := crossingTimes first last a b
  obtain ⟨N,hN,p,h0,h1,inc,avoid,small⟩ := separate_crossings finite
  have inside (i : Fin (N+1)) : p i ∈ Icc (0:ℝ) 1 :=
    ⟨h0 ▸ inc.monotone (Fin.zero_le i),h1 ▸ inc.monotone (Fin.le_last i)⟩
  have per (i : Fin N) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ t ∈ Icc (p i.castSucc) (p i.succ), ∀ x,
        atPagePoint first last a b t x → s * x 2 ≤ s * (lineMap a b t) 2 := by
    let J := Icc (p i.castSucc) (p i.succ)
    have sub : J ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (inside _).1 (inside _).2
    by_cases e : (C ∩ J).Nonempty
    · obtain ⟨r,hr,hrJ⟩ := e
      have same {t} (ht : t ∈ J) {x} (hx : atPagePoint first last a b t x)
          (ne : x 2 ≠ (lineMap a b t) 2) : t = r :=
        small i (show t ∈ C ∩ J from ⟨⟨sub ht,x,hx,ne⟩,ht⟩) ⟨hr,hrJ⟩
      rcases regular r (sub hrJ) with low | high
      · refine ⟨1,Or.inl rfl,fun t ht x hx => ?_⟩
        simp only [one_mul]
        rcases eq_or_ne (x 2) ((lineMap a b t) 2) with he | he
        · exact he.le
        · obtain rfl := same ht hx he
          exact low x hx
      · refine ⟨-1,Or.inr rfl,fun t ht x hx => ?_⟩
        simp only [neg_one_mul,neg_le_neg_iff]
        rcases eq_or_ne (x 2) ((lineMap a b t) 2) with he | he
        · exact he.ge
        · obtain rfl := same ht hx he
          exact high x hx
    · refine ⟨1,Or.inl rfl,fun t ht x hx => ?_⟩
      simp only [one_mul]
      exact le_of_not_gt fun hgt => e ⟨t,⟨sub ht,x,hx,hgt.ne'⟩,ht⟩
  choose s unit bound using per
  refine ⟨⟨N,hN,p,h0,h1,inc,avoid,s,unit,fun i j x hx y hy he => ?_⟩⟩
  rw [← image_segment ℝ (lineMap a b),segment_eq_Icc (inc.monotone i.castSucc_le_succ)] at hy
  obtain ⟨t,ht,rfl⟩ := hy
  exact bound i t ht x ⟨⟨j,hx⟩,he⟩

end
end Submission.Lib.RelativeGraphBraiding
