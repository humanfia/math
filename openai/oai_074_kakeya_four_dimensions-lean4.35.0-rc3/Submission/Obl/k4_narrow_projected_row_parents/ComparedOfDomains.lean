import Submission.Obl.k4_narrow_projected_row_parents.ComparedOfLaw

/-!
# A comparison record from a finite domain enumeration

The finite comparison engine (`Cmp.FiniteOriginalComparison`) returns, on a dense retained
law, forward partner lists indexed by an enumeration `code : α × ℝ → Fin nD` of the actual
common domains, whose decoding is the comparison code `ccode`. With pairwise disjoint
projected assignments the projected label of an incidence is a function of its line
(`lineLabel`), and the forward lists become the partner lists of a `Compared` record.
-/

namespace Submission.Obl.k4_narrow_projected_row_parents

open MeasureTheory Set
open Submission.Obl.k4_general_parent_projected_layers

variable {α : Type} [MeasurableSpace α]

open Classical in
/-- The projected label of a line: the assignment containing it (any label if none). -/
noncomputable def lineLabel {n : ℕ} (hn : 0 < n) (C : Fin n → Set α) (l : α) : Fin n :=
  if h : ∃ i, l ∈ C i then Classical.choose h else ⟨0, hn⟩

theorem lineLabel_mem {n : ℕ} (hn : 0 < n) (C : Fin n → Set α) {l : α} (h : ∃ i, l ∈ C i) :
    l ∈ C (lineLabel hn C l) := by
  classical
  rw [lineLabel, dif_pos h]
  exact Classical.choose_spec h

theorem lineLabel_eq {n : ℕ} (hn : 0 < n) (C : Fin n → Set α)
    (hdisj : Pairwise (fun i j => Disjoint (C i) (C j))) {l : α} {i : Fin n} (hi : l ∈ C i) :
    lineLabel hn C l = i := by
  by_contra hne
  exact Set.disjoint_left.mp (hdisj hne) (lineLabel_mem hn C ⟨i, hi⟩) hi

theorem measurable_lineLabel {n : ℕ} (hn : 0 < n) (C : Fin n → Set α)
    (hC : ∀ i, MeasurableSet (C i)) (hdisj : Pairwise (fun i j => Disjoint (C i) (C j))) :
    Measurable (lineLabel hn C) := by
  classical
  refine measurable_to_countable' fun i => ?_
  have hset : lineLabel hn C ⁻¹' {i} =
      C i ∪ ((⋃ j, C j)ᶜ ∩ {_l | (⟨0, hn⟩ : Fin n) = i}) := by
    ext l
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
      mem_iUnion, not_exists, mem_setOf_eq]
    constructor
    · intro hl
      by_cases h : ∃ j, l ∈ C j
      · left
        rw [← hl]
        exact lineLabel_mem hn C h
      · right
        refine ⟨fun j hj => h ⟨j, hj⟩, ?_⟩
        rw [← hl, lineLabel, dif_neg h]
    · rintro (hl | ⟨hnone, h0⟩)
      · exact lineLabel_eq hn C hdisj hl
      · have h : ¬ ∃ j, l ∈ C j := fun ⟨j, hj⟩ => hnone j hj
        rw [lineLabel, dif_neg h, h0]
  rw [hset]
  refine (hC i).union (MeasurableSet.inter (MeasurableSet.iUnion hC).compl ?_)
  by_cases h0 : (⟨0, hn⟩ : Fin n) = i
  · simp [h0]
  · simp [h0]

open Classical in
/-- **Partner lists of a finite domain enumeration.** -/
noncomputable def compared_of_domains {a : PreparedModel α} {k : ℕ} {s q χ g m M : ℝ}
    {n : ℕ} (hn : 0 < n) (C : Fin n → Set α) (hC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (ζ : Measure (α × ℝ)) (hζ : ζ ≤ a.rho k) (hmass : ENNReal.ofReal M⁻¹ ≤ ζ univ)
    (hM : 0 ≤ M) (hb : Measurable (a.b k))
    (hW : ∀ Q, MeasurableSet (a.B k s Q ×ˢ a.block k s Q))
    {nD : ℕ} (code : α × ℝ → Fin nD) (decode : Fin nD → (Fin 5 → ℤ))
    (hdec : Function.Injective decode)
    (tru : α × ℝ → Fin (a.n k s)) (htru : Measurable tru)
    (forward : Fin nD → Fin (a.n k s) → Finset (Fin n))
    (hcard : ∀ i Q, ((forward i Q).card : ℝ) ≤ M)
    (hcurrent : ∀ᵐ z ∂ζ, (∃ i, z.1 ∈ C i) ∧ z ∈ a.B k s (tru z) ×ˢ a.block k s (tru z) ∧
      decode (code z) = ccode q χ g m (a.b k z.1) z.2 ∧
      ∀ i, z.1 ∈ C i → i ∈ forward (code z) (tru z)) :
    Compared a k s C q χ g m M := by
  let partners : Fin (a.n k s) → (Fin 5 → ℤ) → Finset (Fin n) := fun Q c =>
    if h : ∃ i, decode i = c then forward (Classical.choose h) Q else ∅
  have hpcard : ∀ Q c, ((partners Q c).card : ℝ) ≤ M := by
    intro Q c
    simp only [partners]
    split_ifs with h
    · exact hcard _ _
    · simpa using hM
  refine compared_of_ae C hC ζ hζ hmass (lineLabel hn C) (measurable_lineLabel hn C hC hdisj)
    tru htru hW hb partners hpcard ?_
  filter_upwards [hcurrent] with z hz
  obtain ⟨hcov, htz, hcode, hfor⟩ := hz
  have hlab := lineLabel_mem hn C hcov
  refine ⟨hlab, htz, ?_⟩
  have hex : ∃ i, decode i = ccode q χ g m (a.b k z.1) z.2 := ⟨code z, hcode⟩
  have hch : Classical.choose hex = code z := hdec ((Classical.choose_spec hex).trans hcode.symm)
  simp only [partners, dif_pos hex, hch]
  exact hfor _ hlab

end Submission.Obl.k4_narrow_projected_row_parents
