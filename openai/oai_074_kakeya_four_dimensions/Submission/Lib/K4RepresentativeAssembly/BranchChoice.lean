import Mathlib

/-!
Adapted from: here:o114 (session x0383).

A fixed choice of one of the two anchor roots per old source label retains at
least half the successful mass. The choice is a finite table; the eventual
assignment predicates need not compute continuation along a variable path.
-/

namespace Submission.Lib.K4RepresentativeAssembly

open MeasureTheory Set
open scoped ENNReal

/-- A binary table can be fixed independently at every source label with loss
at most two in each label's mass. -/
theorem exists_binary_mass_choice {α : Type*} (mass : α → Bool → ℝ≥0∞) :
    ∃ choice : α → Bool, ∀ a,
      mass a true + mass a false ≤ 2 * mass a (choice a) := by
  classical
  let choice : α → Bool := fun a => if mass a false ≤ mass a true then true else false
  refine ⟨choice, fun a => ?_⟩
  by_cases h : mass a false ≤ mass a true
  · simp only [choice, ite_eq_left h]
    calc
      _ ≤ mass a true + mass a true := add_le_add le_rfl h
      _ = _ := (two_mul _).symm
  · simp only [choice, ite_eq_right h]
    calc
      _ ≤ mass a false + mass a false := add_le_add (le_of_not_ge h) le_rfl
      _ = _ := (two_mul _).symm

/-- Pointwise coverage by two geometric endpoint events is enough to fix a
binary source table. The events may overlap; no family of analytic branch
choices has to be selected before this finite mass comparison. -/
theorem exists_binary_cover_mass_choice {X α : Type*} [MeasurableSpace X]
    (μ : α → Measure X) (S : α → Set X) (G : α → Bool → Set X)
    (hcover : ∀ a, S a ⊆ G a true ∪ G a false) :
    ∃ choice : α → Bool, ∀ a,
      μ a (S a) ≤ 2 * μ a (S a ∩ G a (choice a)) := by
  obtain ⟨choice, hc⟩ := exists_binary_mass_choice (fun a b => μ a (S a ∩ G a b))
  refine ⟨choice, fun a => ?_⟩
  calc
    μ a (S a) ≤ μ a ((S a ∩ G a true) ∪ (S a ∩ G a false)) := by
      apply measure_mono
      intro x hx
      rcases hcover a hx with ht | hf
      · exact Or.inl ⟨hx, ht⟩
      · exact Or.inr ⟨hx, hf⟩
    _ ≤ μ a (S a ∩ G a true) + μ a (S a ∩ G a false) := measure_union_le _ _
    _ ≤ 2 * μ a (S a ∩ G a (choice a)) := hc a

/-- A successful pair's old source label and its analytically reached root. -/
def binarySourceCell {X α : Type*} (S : Set X) (source : X → α) (branch : X → Bool)
    (q : α × Bool) : Set X :=
  S ∩ {p | source p = q.1 ∧ branch p = q.2}

theorem binarySourceCell_pairwise {X α : Type*} (S : Set X) (source : X → α)
    (branch : X → Bool) :
    Pairwise (fun q r => Disjoint (binarySourceCell S source branch q)
      (binarySourceCell S source branch r)) := by
  intro q r hqr
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact hqr (Prod.ext (hp.2.1.symm.trans hq.2.1) (hp.2.2.symm.trans hq.2.2))

/-- Fix a branch table before fixing the source time. Apply this to the averaged
pair law, including its source time among the variables of `X`. -/
theorem exists_source_branch_table {X α : Type*} [MeasurableSpace X] [Fintype α]
    (μ : Measure X) (S : Set X) (source : X → α) (branch : X → Bool)
    (hS : MeasurableSet S)
    (hsource : ∀ a, MeasurableSet {p | source p = a})
    (hbranch : ∀ b, MeasurableSet {p | branch p = b}) :
    ∃ choice : α → Bool,
      μ S ≤ 2 * μ (S ∩ {p | branch p = choice (source p)}) := by
  classical
  let cell : α × Bool → Set X := binarySourceCell S source branch
  have hcell (q : α × Bool) : MeasurableSet (cell q) :=
    hS.inter ((hsource q.1).inter (hbranch q.2))
  have hd : Pairwise (fun q r => Disjoint (cell q) (cell r)) :=
    binarySourceCell_pairwise S source branch
  have hcover : S = ⋃ q, cell q := by
    ext p
    constructor
    · intro hp
      exact Set.mem_iUnion.mpr ⟨(source p, branch p), hp, rfl, rfl⟩
    · intro hp
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hp
      exact hq.1
  have hmass : μ S = ∑ a, (μ (cell (a, true)) + μ (cell (a, false))) := by
    rw [hcover, measure_iUnion hd hcell, tsum_fintype, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
  obtain ⟨choice, hc⟩ := exists_binary_mass_choice (fun a b => μ (cell (a, b)))
  refine ⟨choice, ?_⟩
  have hcover' : S ∩ {p | branch p = choice (source p)} =
      ⋃ a, cell (a, choice a) := by
    ext p
    constructor
    · intro hp
      exact Set.mem_iUnion.mpr ⟨source p, hp.1, rfl, hp.2⟩
    · intro hp
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hp
      refine ⟨ha.1, ?_⟩
      change branch p = choice (source p)
      rw [ha.2.1]
      exact ha.2.2
  have hd' : Pairwise (fun a b => Disjoint (cell (a, choice a)) (cell (b, choice b))) := by
    intro a b hab
    apply hd
    intro heq
    exact hab (congrArg Prod.fst heq)
  rw [hmass, hcover', measure_iUnion hd' (fun a => hcell (a, choice a)),
    tsum_fintype, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => hc a

end Submission.Lib.K4RepresentativeAssembly
