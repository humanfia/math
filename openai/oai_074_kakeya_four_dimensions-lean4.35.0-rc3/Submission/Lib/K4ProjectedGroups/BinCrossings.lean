import Mathlib

/-!
# Cells and bins met by a continuous graph

On an interval `J`, a continuous function `f` meets, in one cell `C ∩ J` (an interval), the
bins `⌊f/a⌋` of an interval image. Every bin boundary `j a` strictly inside the image is a
value of `f` on that cell. Hence the number of bins met in the cell is at most one plus the
number of points of the cell where `f` hits a bin boundary, and summing over cells gives
`#(cell, bin) pairs ≤ #cells + #(boundary hits)`. Used for the support count of projected
groups (paper Section 8.2): along a line a sheet hits each native level boundedly often.

Adapted from: here:o200 (session x0701, Submission/Obl/k4_finite_projected_horizontal_candidates/BinCrossings.lean).
-/

namespace Submission.Lib.K4ProjectedGroups

open Set
open scoped Classical

noncomputable section

/-- The bins `⌊y/a⌋` met by a connected set `S` of values: any two of them, `j < j'`, are
separated by the attained boundary `(j+1) a ∈ S`. -/
theorem bin_boundary_mem {S : Set ℝ} (hS : IsPreconnected S) {a : ℝ} (ha : 0 < a)
    {y y' : ℝ} (hy : y ∈ S) (hy' : y' ∈ S) {j : ℤ}
    (hj1 : ⌊y / a⌋ < j) (hj2 : j ≤ ⌊y' / a⌋) : (j : ℝ) * a ∈ S := by
  apply hS.Icc_subset hy hy'
  constructor
  · have h1 : y / a < j := by
      have := Int.lt_floor_add_one (y / a)
      have : (⌊y / a⌋ : ℝ) + 1 ≤ j := by exact_mod_cast hj1
      linarith
    have := (div_lt_iff₀ ha).mp h1
    linarith
  · have h2 : (j : ℝ) ≤ y' / a := (Int.cast_le.mpr hj2).trans (Int.floor_le _)
    have := (le_div_iff₀ ha).mp h2
    linarith

/-- In one connected set of values, the number of bins met is at most one plus the number of
attained bin boundaries (other than the lowest). -/
theorem card_bins_le {S : Set ℝ} (hS : IsPreconnected S) {a : ℝ} (ha : 0 < a)
    (bins : Finset ℤ) (hbins : ∀ j ∈ bins, ∃ y ∈ S, ⌊y / a⌋ = j) :
    (bins.card : ℝ) ≤ 1 + ((bins.filter (fun j : ℤ => ((j : ℝ) * a) ∈ S)).card : ℝ) := by
  rcases bins.eq_empty_or_nonempty with h | hne
  · simp [h]
  set j₀ := bins.min' hne with hj₀
  have hsub : bins.erase j₀ ⊆ bins.filter (fun j => (j : ℝ) * a ∈ S) := by
    intro j hj
    obtain ⟨hjne, hjb⟩ := Finset.mem_erase.mp hj
    obtain ⟨y, hyS, hy⟩ := hbins j₀ (Finset.min'_mem _ _)
    obtain ⟨y', hy'S, hy'⟩ := hbins j hjb
    have hlt : j₀ < j := lt_of_le_of_ne (Finset.min'_le _ _ hjb) (Ne.symm hjne)
    refine Finset.mem_filter.mpr ⟨hjb, ?_⟩
    exact bin_boundary_mem hS ha hyS hy'S (by rw [hy]; exact hlt) (by rw [hy'])
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)] at hcard
  have : (bins.card : ℝ) - 1 ≤ ((bins.filter (fun j : ℤ => ((j : ℝ) * a) ∈ S)).card : ℝ) := by
    have h1 : 1 ≤ bins.card := Finset.card_pos.mpr hne
    have : ((bins.card - 1 : ℕ) : ℝ) = (bins.card : ℝ) - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [← this]
    exact_mod_cast hcard
  linarith

/-- Cells and bins met by a continuous function on an interval: the number of
(cell, bin) pairs met is at most the number of cells plus `m` times the number of bins, when
`f` hits every bin boundary at most `m` times. -/
theorem card_cell_bin_pairs_le {D : Set ℝ} (hD : D.OrdConnected) {f : ℝ → ℝ}
    (hf : ContinuousOn f D) {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) {m : ℕ}
    (hm : ∀ j : ℤ, {x | x ∈ D ∧ f x = j * a}.Finite ∧ {x | x ∈ D ∧ f x = j * a}.ncard ≤ m)
    (pairs : Finset (ℤ × ℤ))
    (hpairs : ∀ p ∈ pairs, ∃ x ∈ D, ⌊x / σ⌋ = p.1 ∧ ⌊f x / a⌋ = p.2) :
    (pairs.card : ℝ) ≤ ((pairs.image Prod.fst).card : ℝ) +
      (m : ℝ) * ((pairs.image Prod.snd).card : ℝ) := by
  -- the image of one cell is preconnected
  let Dc : ℤ → Set ℝ := fun i => D ∩ {x | ⌊x / σ⌋ = i}
  have hDc : ∀ i, (Dc i).OrdConnected := by
    intro i
    have : {x : ℝ | ⌊x / σ⌋ = i} = Ico ((i : ℝ) * σ) (((i : ℝ) + 1) * σ) := by
      ext x
      simp only [mem_ofPred_eq, mem_Ico, Int.floor_eq_iff, le_div_iff₀ hσ, div_lt_iff₀ hσ]
    show (D ∩ {x : ℝ | ⌊x / σ⌋ = i}).OrdConnected
    rw [this]
    exact hD.inter ordConnected_Ico
  let S : ℤ → Set ℝ := fun i => f '' (Dc i)
  have hS : ∀ i, IsPreconnected (S i) := fun i =>
    ((hDc i).isPreconnected).image f (hf.mono inter_subset_left)
  -- slice the pairs by cell
  let rows : ℤ → Finset ℤ := fun i => (pairs.filter (fun p => p.1 = i)).image Prod.snd
  have hrow : ∀ i, ((rows i).card : ℝ) ≤
      1 + (((rows i).filter (fun j : ℤ => ((j : ℝ) * a) ∈ S i)).card : ℝ) := by
    intro i
    apply card_bins_le (hS i) ha
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hpP, hpi⟩ := Finset.mem_filter.mp hp
    obtain ⟨x, hxD, hx1, hx2⟩ := hpairs p hpP
    exact ⟨f x, ⟨x, ⟨hxD, (show ⌊x / σ⌋ = i from hx1.trans hpi)⟩, rfl⟩, hx2⟩
  have hcard_rows : (pairs.card : ℝ) = ∑ i ∈ pairs.image Prod.fst, ((rows i).card : ℝ) := by
    have h1 : pairs.card = ∑ i ∈ pairs.image Prod.fst, (pairs.filter (fun p => p.1 = i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem _ hp)
    rw [h1, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [Finset.card_image_of_injOn]
    intro p hp q hq hpq
    have hp1 := (Finset.mem_filter.mp hp).2
    have hq1 := (Finset.mem_filter.mp hq).2
    exact Prod.ext (hp1.trans hq1.symm) hpq
  -- boundary hits: one point per (cell, level), distinct for distinct cells
  have hhits : ∀ j : ℤ, (((pairs.image Prod.fst).filter (fun i => ((j : ℝ) * a) ∈ S i)).card : ℝ)
      ≤ m := by
    intro j
    obtain ⟨hfin, hcard⟩ := hm j
    have hchoose : ∀ i ∈ (pairs.image Prod.fst).filter (fun i => ((j : ℝ) * a) ∈ S i),
        ∃ x ∈ Dc i, f x = j * a := by
      intro i hi
      obtain ⟨x, hx, hfx⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨x, hx, hfx⟩
    choose g hg using hchoose
    have hinj : Set.InjOn (fun i : {i // i ∈ (pairs.image Prod.fst).filter
        (fun i => ((j : ℝ) * a) ∈ S i)} => g i.1 i.2) Set.univ := by
      intro i _ i' _ hii'
      have h1 := (hg i.1 i.2).1.2
      have h2 := (hg i'.1 i'.2).1.2
      simp only at hii'
      apply Subtype.ext
      rw [← h1, ← h2, hii']
    have hmaps : ∀ i : {i // i ∈ (pairs.image Prod.fst).filter (fun i => ((j : ℝ) * a) ∈ S i)},
        g i.1 i.2 ∈ {x | x ∈ D ∧ f x = j * a} := fun i =>
      ⟨(hg i.1 i.2).1.1, (hg i.1 i.2).2⟩
    have := Set.ncard_le_ncard_of_injOn _ (fun i _ => hmaps i) hinj hfin
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe] at this
    exact_mod_cast this.trans hcard
  -- assemble
  rw [hcard_rows]
  calc ∑ i ∈ pairs.image Prod.fst, ((rows i).card : ℝ)
      ≤ ∑ i ∈ pairs.image Prod.fst,
          (1 + (((rows i).filter (fun j : ℤ => ((j : ℝ) * a) ∈ S i)).card : ℝ)) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = ((pairs.image Prod.fst).card : ℝ) + ∑ i ∈ pairs.image Prod.fst,
          (((rows i).filter (fun j : ℤ => ((j : ℝ) * a) ∈ S i)).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((pairs.image Prod.fst).card : ℝ) + (m : ℝ) * ((pairs.image Prod.snd).card : ℝ) := by
        gcongr
        -- double count (cell, level) incidences
        have hsub : ∀ i ∈ pairs.image Prod.fst,
            (rows i).filter (fun j : ℤ => ((j : ℝ) * a) ∈ S i) ⊆ pairs.image Prod.snd := by
          intro i _ j hj
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).1
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
        calc ∑ i ∈ pairs.image Prod.fst,
              (((rows i).filter (fun j : ℤ => ((j : ℝ) * a) ∈ S i)).card : ℝ)
            ≤ ∑ i ∈ pairs.image Prod.fst, ∑ j ∈ pairs.image Prod.snd,
                (if ((j : ℝ) * a) ∈ S i then (1 : ℝ) else 0) := by
              apply Finset.sum_le_sum
              intro i hi
              rw [Finset.sum_boole]
              exact_mod_cast Finset.card_le_card (by
                intro j hj
                exact Finset.mem_filter.mpr ⟨hsub i hi hj, (Finset.mem_filter.mp hj).2⟩)
          _ = ∑ j ∈ pairs.image Prod.snd, ∑ i ∈ pairs.image Prod.fst,
                (if ((j : ℝ) * a) ∈ S i then (1 : ℝ) else 0) := Finset.sum_comm
          _ = ∑ j ∈ pairs.image Prod.snd,
                (((pairs.image Prod.fst).filter (fun i => ((j : ℝ) * a) ∈ S i)).card : ℝ) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.sum_boole]
          _ ≤ ∑ _j ∈ pairs.image Prod.snd, (m : ℝ) := Finset.sum_le_sum fun j _ => hhits j
          _ = (m : ℝ) * ((pairs.image Prod.snd).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end

end Submission.Lib.K4ProjectedGroups
