-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, OrderedFiltration.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MarkedLevels
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CriticalPassage

/-! Assemble the pointed filtration through all critical values below a
finite ceiling, keeping a separate mark at each orbit. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MarkedLevels

open Set Topology MorseFiltration StoppedFlow
open Submission.Lib.FiniteMorseApproximation (Parameter)
open scoped Classical

variable {X ι : Type*} [TopologicalSpace X] (S : CappedSystem X) (p : Parameter)

/-- The finite input needed for ordering the levels. The geometrical groups
refer to physical orbits; comparison to the index is only at one puncture. -/
structure Orbits (top : ℝ) (ex rk : ι → ℕ → Prop) where
  all : Finset ι
  value : ι → ℝ
  core : ι → Set (S.Space p)
  compact : ∀ i ∈ all, IsCompact (core i)
  apart : ∀ i ∈ all, ∀ j ∈ all, i ≠ j → Disjoint (core i) (core j)
  center_eq : ∀ c ≤ top, center S p c = cores (all.filter (fun i => value i = c)) core
  rest_value : ∀ x ∈ S.block, Rest S p x → S.action p x ≤ top → ∃ i ∈ all, value i = S.action p x
  clip : ∀ c ≤ top, Nonempty (Clip S p c (center S p c))
  groups : ∀ i ∈ all, ∀ n, (ExactPair (level S p (value i)) (level S p (value i) \ core i) (n+1) ↔ ex i (n+1)) ∧
    (rk i (n+1) → RankPair (level S p (value i)) (level S p (value i) \ core i) (n+1))

variable {S p} [T2Space X] {top : ℝ} {ex rk : ι → ℕ → Prop}
    (O : Orbits S p top ex rk) (strict : Strict S p)

include strict

private theorem advance (R : Finset ι) {r : ℝ} (hr : r ≤ top)
    (remains : ∀ i, i ∈ R ↔ i ∈ O.all ∧ r < O.value i ∧ O.value i ≤ top)
    {A : Set (S.Space p)} {M : Set ι} (F : Chain ex rk A (level S p r) M)
    (fresh : ∀ i ∈ R, i ∉ M) : Nonempty (Chain ex rk A (level S p top) (M ∪ ↑R)) := by
  let : T2Space (S.Space p) := IndexTopology.indexHausdorff S p
  by_cases non : R.Nonempty
  · obtain ⟨i,hi,minimal⟩ := R.exists_min_image O.value non
    let c := O.value i
    obtain ⟨_,hlt,hle⟩ := (remains i).mp hi
    let G := R.filter (fun j => O.value j = c)
    let R' := R.filter (fun j => c < O.value j)
    have hincl {j} (hj : j ∈ G) : j ∈ O.all := ((remains j).mp (Finset.mem_filter.mp hj).1).1
    have heq : O.all.filter (fun j => O.value j = c) = G := by
      ext j
      simp only [G,Finset.mem_filter,remains]
      exact ⟨fun ⟨hj,e⟩ => ⟨⟨hj,e.symm ▸ hlt,e.symm ▸ hle⟩,e⟩,fun ⟨h,e⟩ => ⟨h.1,e⟩⟩
    have hgap (x) (hx : x ∈ S.block) (hrest : Rest S p x) : S.action p x ∉ Ioo r c := by
      rintro ⟨ha,hb⟩
      obtain ⟨j,hj,he⟩ := O.rest_value x hx hrest (hb.le.trans hle)
      have hj' := (remains j).mpr ⟨hj,he.symm ▸ ha,he.symm ▸ hb.le.trans hle⟩
      exact hb.not_ge (he ▸ minimal j hj')
    let P := punctured S p c
    have f := F.blank (level_punctured S p hlt)
      (passage_exact S p hlt strict hgap (O.clip r hr).some)
    have hp : P = level S p c \ cores G O.core := by unfold P punctured; rw [O.center_eq c hle,heq]
    have f' : Chain ex rk A (level S p c \ cores G O.core) M := hp ▸ f
    obtain ⟨g⟩ := restore G (level S p c) O.core (fun j hj => O.compact j (hincl hj))
      (fun j hj k hk => O.apart j (hincl hj) k (hincl hk))
      (fun j hj n => (Finset.mem_filter.mp hj).2 ▸ O.groups j (hincl hj) n) f'
      (fun j hj => fresh j (Finset.mem_filter.mp hj).1)
    have hsmall : R'.card < R.card := Finset.card_lt_card (Finset.ssubset_iff_of_subset
      (Finset.filter_subset _ _ ) |>.mpr ⟨i,hi,fun h => (lt_irrefl c) (Finset.mem_filter.mp h).2⟩)
    have hr' (j) : j ∈ R' ↔ j ∈ O.all ∧ c < O.value j ∧ O.value j ≤ top := by
      simp only [R',Finset.mem_filter,remains]
      exact ⟨fun ⟨h,h'⟩ => ⟨h.1,h',h.2.2⟩,fun ⟨h,h',hv⟩ => ⟨⟨h,hlt.trans h',hv⟩,h'⟩⟩
    have fr (j) (hj : j ∈ R') : j ∉ M ∪ (G : Set ι) := by
      rintro (hh | hh)
      · exact fresh j (Finset.mem_filter.mp hj).1 hh
      · exact ((Finset.mem_filter.mp hj).2).ne' (Finset.mem_filter.mp hh).2
    have result := advance R' hle hr' g fr
    have final : (M ∪ (G : Set ι)) ∪ (R' : Set ι) = M ∪ (R : Set ι) := by
      ext j
      simp only [mem_union,Finset.mem_coe,G,R',Finset.mem_filter]
      constructor
      · tauto
      · rintro (hm | hj)
        · exact Or.inl (Or.inl hm)
        · rcases (minimal j hj).eq_or_lt with h | h
          · exact Or.inl (Or.inr ⟨hj,h.symm⟩)
          · exact Or.inr ⟨hj,h⟩
    rwa [final] at result
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp non
    simp only [Finset.coe_empty,union_empty]
    rcases hr.eq_or_lt with rfl | hlt
    · exact ⟨F⟩
    have absent (x) (hx : x ∈ S.block) (hrest : Rest S p x) (hlo : r < S.action p x)
        (hhi : S.action p x ≤ top) : False := by
      obtain ⟨j,hj,he⟩ := O.rest_value x hx hrest hhi
      exact Finset.notMem_empty j ((remains j).mpr ⟨hj,he.symm ▸ hlo,he.symm ▸ hhi⟩)
    have htop : punctured S p top = level S p top := by
      unfold punctured
      rw [no_center S p (fun x hx hrest he => absent x hx hrest (he.symm ▸ hlt) he.le),sdiff_empty]
    have f := F.blank (level_punctured S p hlt)
      (passage_exact S p hlt strict (fun x hx hrest h => absent x hx hrest h.1 h.2.le) (O.clip r hr).some)
    exact ⟨htop ▸ f⟩
termination_by R.card

/-- The interval is open at the lower endpoint and closed at the upper one. -/
theorem from_level {l : ℝ} (hl : l ≤ top) :
    Nonempty (Chain ex rk (level S p l) (level S p top) {i | i ∈ O.all ∧ l < O.value i ∧ O.value i ≤ top}) := by
  let R := O.all.filter (fun i => l < O.value i ∧ O.value i ≤ top)
  have h := advance O strict R hl (fun i => Finset.mem_filter) (Chain.start _) (by simp)
  simpa [R,Finset.coe_filter] using h

/-- A finite list of critical orbits has a common lower bound. The action
on live block states also has such a bound, so the bottom stage is the exit. -/
theorem from_exit : Nonempty (Chain ex rk {indexPoint S p} (level S p top)
    {i | i ∈ O.all ∧ O.value i ≤ top}) := by
  obtain ⟨a,ha⟩ := exit_level S p
  obtain ⟨b,hb⟩ := (O.all.finite_toSet.image O.value).bddBelow
  let l := min (min a b) top - 1
  have hla : l ≤ a := by dsimp [l]; linarith [min_le_left a b,min_le_left (min a b) top]
  have hlb : l < b := by dsimp [l]; linarith [min_le_right a b,min_le_left (min a b) top]
  have hlt : l ≤ top := by dsimp [l]; linarith [min_le_right (min a b) top]
  have h := from_level O strict hlt
  have hs : {i | i ∈ O.all ∧ l < O.value i ∧ O.value i ≤ top} = {i | i ∈ O.all ∧ O.value i ≤ top} := by
    ext i
    exact ⟨fun ⟨hi,_,hv⟩ => ⟨hi,hv⟩,fun ⟨hi,hv⟩ => ⟨hi,hlb.trans_le (hb ⟨i,hi,rfl⟩),hv⟩⟩
  rwa [hs,ha l hla] at h

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MarkedLevels
