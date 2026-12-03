/- Adapted from this LOT tree, o151, session x0553, commit e007368,
Submission/Lib/BR3CoarseBudget/Budget.lean. Original attributions are retained below.
This candidate is not yet in lib; replace with its accepted import when admitted. -/

import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse.Laws

/-!
Part of `Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse` (x0553, from o151 branch x0553).

# Groups of level classes and the retained incidence relation

Each occupied point cell `c` of side `h` splits its incidences into dyadic level
classes. A level carrying at least a fraction `f` of the cell's incidences is *heavy*.
Heavy (cell, level) pairs are grouped by level `ℓ` and dyadic class size `i`; inside one
group all coarse fibres `levelClass c ℓ` have comparable sizes, so the coarse union
bound applies to the group as soon as it holds a fraction `ϑ` of the points (it is not
sparse). A label is *kept* in its cell if its level is heavy, its group is not sparse,
and it is not rich in its group (more than `M` user cells). The retained relation keeps
exactly the incidences whose line carries a kept label.

This file sets up the definitions and the finite bookkeeping identities.
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)

variable (P : Finset Plane) (T : Plane → Finset Plane) (h : ℝ)

/-- All incidences of the points of a cell. -/
noncomputable def cellTotal (c : ℤ × ℤ) : ℕ := ∑ x ∈ cellPts P h c, (T x).card

/-- Incidence mass of a level class. -/
noncomputable def levelMass (c : ℤ × ℤ) (ℓ : ℕ) : ℕ :=
  ∑ c' ∈ levelClass P T h c ℓ, cellInc P T h c c'

/-- A level carrying at least a fraction `f` of its cell's incidences. -/
def Heavy (f : ℝ) (c : ℤ × ℤ) (ℓ : ℕ) : Prop :=
  f * (cellTotal P T h c : ℝ) ≤ (levelMass P T h c ℓ : ℝ)

/-- Dyadic size index of a level class. -/
noncomputable def levelSize (c : ℤ × ℤ) (ℓ : ℕ) : ℕ :=
  Nat.log 2 (levelClass P T h c ℓ).card

/-- The occupied cells of the group `(ℓ, i)`. -/
noncomputable def groupCells (f : ℝ) (ℓ i : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (P.image (cell h)).filter (fun c => Heavy P T h f c ℓ ∧ levelSize P T h c ℓ = i)

/-- The points of the group `(ℓ, i)`. -/
noncomputable def groupPts (f : ℝ) (ℓ i : ℕ) : Finset Plane := by
  classical
  exact P.filter (fun x => cell h x ∈ groupCells P T h f ℓ i)

/-- The rich labels of the group `(ℓ, i)`. -/
noncomputable def groupRich (f M : ℝ) (ℓ i : ℕ) : Finset (ℤ × ℤ) :=
  richLabels (groupCells P T h f ℓ i) (fun c => levelClass P T h c ℓ) M

/-- A label is kept in its cell. -/
def Kept (f ϑ M : ℝ) (c c' : ℤ × ℤ) : Prop :=
  Heavy P T h f c (Nat.log 2 (cellInc P T h c c')) ∧
    ϑ * (P.card : ℝ) ≤
      ((groupPts P T h f (Nat.log 2 (cellInc P T h c c'))
        (levelSize P T h c (Nat.log 2 (cellInc P T h c c')))).card : ℝ) ∧
    c' ∉ groupRich P T h f M (Nat.log 2 (cellInc P T h c c'))
      (levelSize P T h c (Nat.log 2 (cellInc P T h c c')))

/-- The retained fibres. -/
noncomputable def keptFibre (f ϑ M : ℝ) (x : Plane) : Finset Plane := by
  classical
  exact (T x).filter (fun l => Kept P T h f ϑ M (cell h x) (cell h l))

variable {P T h}

lemma keptFibre_subset (f ϑ M : ℝ) (x : Plane) : keptFibre P T h f ϑ M x ⊆ T x := by
  classical
  unfold keptFibre
  exact Finset.filter_subset _ _

lemma mem_groupCells {f : ℝ} {ℓ i : ℕ} {c : ℤ × ℤ} :
    c ∈ groupCells P T h f ℓ i ↔
      c ∈ P.image (cell h) ∧ Heavy P T h f c ℓ ∧ levelSize P T h c ℓ = i := by
  classical
  unfold groupCells
  exact Finset.mem_filter

lemma mem_groupPts {f : ℝ} {ℓ i : ℕ} {x : Plane} :
    x ∈ groupPts P T h f ℓ i ↔ x ∈ P ∧ cell h x ∈ groupCells P T h f ℓ i := by
  classical
  unfold groupPts
  exact Finset.mem_filter

/-- The group cells are exactly the cells occupied by the group points. -/
lemma groupPts_image (f : ℝ) (ℓ i : ℕ) :
    (groupPts P T h f ℓ i).image (cell h) = groupCells P T h f ℓ i := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact (mem_groupPts.mp hx).2
  · intro hc
    obtain ⟨x, hxP, hxc⟩ := Finset.mem_image.mp (mem_groupCells.mp hc).1
    exact Finset.mem_image.mpr ⟨x, mem_groupPts.mpr ⟨hxP, hxc ▸ hc⟩, hxc⟩

/-- The total incidences of the group cells are those of the group points. -/
lemma sum_groupCells_cellTotal (f : ℝ) (ℓ i : ℕ) :
    (∑ c ∈ groupCells P T h f ℓ i, cellTotal P T h c) =
      ∑ x ∈ groupPts P T h f ℓ i, (T x).card := by
  classical
  rw [← groupPts_image f ℓ i, Finset.sum_image']
  intro x hx
  unfold cellTotal
  apply Finset.sum_congr
  · ext y
    simp only [mem_cellPts, Finset.mem_filter]
    constructor
    · rintro ⟨hyP, hyc⟩
      refine ⟨mem_groupPts.mpr ⟨hyP, ?_⟩, hyc⟩
      rw [hyc]
      exact (mem_groupPts.mp hx).2
    · rintro ⟨hy, hyc⟩
      exact ⟨(mem_groupPts.mp hy).1, hyc⟩
  · intro _ _
    rfl

/-- For a fixed level, the groups of different sizes have disjoint point sets. -/
lemma sum_range_groupPts_card_le (f : ℝ) (ℓ J : ℕ) :
    (∑ i ∈ Finset.range J, (groupPts P T h f ℓ i).card) ≤ P.card := by
  classical
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.mpr
      (fun i _ x hx => (mem_groupPts.mp hx).1))
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    have h1 := (mem_groupCells.mp (mem_groupPts.mp hxi).2).2.2
    have h2 := (mem_groupCells.mp (mem_groupPts.mp hxj).2).2.2
    exact hij (h1.symm.trans h2)

/-- A general double count: families whose lines each lie in at most `K` of them. -/
theorem sum_card_le_of_mult {ι : Type*} [DecidableEq ι] (cells : Finset ι)
    (Lc : ι → Finset Plane) {K : ℝ}
    (hmult : ∀ l ∈ cells.biUnion Lc, ((cells.filter (fun c => l ∈ Lc c)).card : ℝ) ≤ K) :
    (∑ c ∈ cells, ((Lc c).card : ℝ)) ≤ K * (cells.biUnion Lc).card := by
  classical
  have h1 : ∀ c ∈ cells, ((Lc c).card : ℝ) =
      ∑ l ∈ cells.biUnion Lc, (if l ∈ Lc c then (1 : ℝ) else 0) := by
    intro c hc
    rw [Finset.sum_boole]
    congr 2
    ext l
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · intro h'
      exact ⟨⟨c, hc, h'⟩, h'⟩
    · intro h'
      exact h'.2
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  calc
    (∑ l ∈ cells.biUnion Lc, ∑ c ∈ cells, (if l ∈ Lc c then (1 : ℝ) else 0))
        ≤ ∑ _l ∈ cells.biUnion Lc, K := by
          apply Finset.sum_le_sum
          intro l hl
          rw [Finset.sum_boole]
          exact hmult l hl
    _ = K * (cells.biUnion Lc).card := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

/-- Users of a non-rich label in a group are at most `M`. -/
lemma users_le_of_not_rich {f M : ℝ} {ℓ i : ℕ} {c' : ℤ × ℤ}
    (hmem : c' ∈ (groupCells P T h f ℓ i).biUnion (fun c => levelClass P T h c ℓ))
    (hnot : c' ∉ groupRich P T h f M ℓ i) :
    (users (groupCells P T h f ℓ i) (fun c => levelClass P T h c ℓ) c' : ℝ) ≤ M := by
  classical
  unfold groupRich richLabels at hnot
  by_contra hcon
  push Not at hcon
  exact hnot (Finset.mem_filter.mpr ⟨hmem, hcon⟩)

/-- **Kept multiplicity.** If all incidence counts and level classes are below `2^J`, every
kept line lies in the kept families of at most `J^2 M` occupied cells. -/
theorem kept_multiplicity (f ϑ M : ℝ) (hM : 0 ≤ M) {J : ℕ} (hJ : 1 ≤ J)
    (hcount : ∀ c ∈ P.image (cell h), ∀ c' ∈ cellLabels P T h c,
      cellInc P T h c c' < 2 ^ J ∧
        (levelClass P T h c (Nat.log 2 (cellInc P T h c c'))).card < 2 ^ J) :
    ∀ l ∈ (P.image (cell h)).biUnion
        (fun c => (cellPts P h c).biUnion (keptFibre P T h f ϑ M)),
      (((P.image (cell h)).filter
          (fun c => l ∈ (cellPts P h c).biUnion (keptFibre P T h f ϑ M))).card : ℝ) ≤
        (J : ℝ) * J * M := by
  classical
  intro l _
  set c' := cell h l with hc'
  let S : ℕ × ℕ → Finset (ℤ × ℤ) := fun g =>
    (groupCells P T h f g.1 g.2).filter
      (fun c => c' ∈ levelClass P T h c g.1 ∧ c' ∉ groupRich P T h f M g.1 g.2)
  have hS : ∀ g, ((S g).card : ℝ) ≤ M := by
    intro g
    by_cases hrich : c' ∈ groupRich P T h f M g.1 g.2
    · have : S g = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro c _ hc
        exact hc.2 hrich
      rw [this]
      simpa using hM
    · rcases (S g).eq_empty_or_nonempty with hempty | ⟨c₀, hc₀⟩
      · rw [hempty]
        simpa using hM
      · have hc₀' := Finset.mem_filter.mp hc₀
        have hmem : c' ∈ (groupCells P T h f g.1 g.2).biUnion
            (fun c => levelClass P T h c g.1) :=
          Finset.mem_biUnion.mpr ⟨c₀, hc₀'.1, hc₀'.2.1⟩
        have hu := users_le_of_not_rich hmem hrich
        refine le_trans ?_ hu
        unfold users
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro c hc
        obtain ⟨hcg, hcl, -⟩ := Finset.mem_filter.mp hc
        exact Finset.mem_filter.mpr ⟨hcg, hcl⟩
  have hsub : (P.image (cell h)).filter
      (fun c => l ∈ (cellPts P h c).biUnion (keptFibre P T h f ϑ M)) ⊆
      (Finset.range J ×ˢ Finset.range J).biUnion S := by
    intro c hc
    obtain ⟨hcP, hcl⟩ := Finset.mem_filter.mp hc
    obtain ⟨y, hy, hly⟩ := Finset.mem_biUnion.mp hcl
    have hyP := (mem_cellPts.mp hy).1
    have hyc := (mem_cellPts.mp hy).2
    unfold keptFibre at hly
    obtain ⟨hlT, hkept⟩ := Finset.mem_filter.mp hly
    rw [hyc] at hkept
    set ℓ := Nat.log 2 (cellInc P T h c c') with hℓ
    set i := levelSize P T h c ℓ with hi
    have hlab : c' ∈ cellLabels P T h c := by
      unfold cellLabels
      exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image_of_mem _ hlT⟩
    obtain ⟨hinc, hcls⟩ := hcount c hcP c' hlab
    have hℓJ : ℓ < J := Nat.log_lt_of_lt_pow (cellInc_pos hlab).ne' hinc
    have hiJ : i < J := by
      rcases Nat.eq_zero_or_pos (levelClass P T h c ℓ).card with h0 | h0
      · have : i = 0 := by simp [hi, levelSize, h0]
        omega
      · exact Nat.log_lt_of_lt_pow h0.ne' hcls
    refine Finset.mem_biUnion.mpr ⟨(ℓ, i), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hℓJ, Finset.mem_range.mpr hiJ⟩
    · refine Finset.mem_filter.mpr ⟨mem_groupCells.mpr ⟨hcP, hkept.1, rfl⟩, ?_, hkept.2.2⟩
      unfold levelClass
      exact Finset.mem_filter.mpr ⟨hlab, rfl⟩
  calc
    (((P.image (cell h)).filter
        (fun c => l ∈ (cellPts P h c).biUnion (keptFibre P T h f ϑ M))).card : ℝ)
        ≤ (((Finset.range J ×ˢ Finset.range J).biUnion S).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ g ∈ Finset.range J ×ˢ Finset.range J, ((S g).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ Finset.range J ×ˢ Finset.range J, M := Finset.sum_le_sum (fun g _ => hS g)
    _ = (J : ℝ) * J * M := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range]
          push_cast
          ring

/-- **Kept label degree.** For every line-cell label `τ`, at most `J^2 M` occupied cells keep
some line carrying the label `τ` (the line may depend on the cell). -/
theorem kept_label_degree (f ϑ M : ℝ) (hM : 0 ≤ M) {J : ℕ} (hJ : 1 ≤ J)
    (hcount : ∀ c ∈ P.image (cell h), ∀ c' ∈ cellLabels P T h c,
      cellInc P T h c c' < 2 ^ J ∧
        (levelClass P T h c (Nat.log 2 (cellInc P T h c c'))).card < 2 ^ J)
    (τ : ℤ × ℤ) :
    (((P.image (cell h)).filter (fun c => ∃ x ∈ cellPts P h c,
        ∃ l ∈ keptFibre P T h f ϑ M x, cell h l = τ)).card : ℝ) ≤ (J : ℝ) * J * M := by
  classical
  let S : ℕ × ℕ → Finset (ℤ × ℤ) := fun g =>
    (groupCells P T h f g.1 g.2).filter
      (fun c => τ ∈ levelClass P T h c g.1 ∧ τ ∉ groupRich P T h f M g.1 g.2)
  have hS : ∀ g, ((S g).card : ℝ) ≤ M := by
    intro g
    by_cases hrich : τ ∈ groupRich P T h f M g.1 g.2
    · have : S g = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro c _ hc
        exact hc.2 hrich
      rw [this]
      simpa using hM
    · rcases (S g).eq_empty_or_nonempty with hempty | ⟨c₀, hc₀⟩
      · rw [hempty]
        simpa using hM
      · have hc₀' := Finset.mem_filter.mp hc₀
        have hmem : τ ∈ (groupCells P T h f g.1 g.2).biUnion
            (fun c => levelClass P T h c g.1) :=
          Finset.mem_biUnion.mpr ⟨c₀, hc₀'.1, hc₀'.2.1⟩
        have hu := users_le_of_not_rich hmem hrich
        refine le_trans ?_ hu
        unfold users
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro c hc
        obtain ⟨hcg, hcl, -⟩ := Finset.mem_filter.mp hc
        exact Finset.mem_filter.mpr ⟨hcg, hcl⟩
  have hsub : (P.image (cell h)).filter (fun c => ∃ x ∈ cellPts P h c,
      ∃ l ∈ keptFibre P T h f ϑ M x, cell h l = τ) ⊆
      (Finset.range J ×ˢ Finset.range J).biUnion S := by
    intro c hc
    obtain ⟨hcP, y, hy, l, hly, hlτ⟩ := Finset.mem_filter.mp hc
    have hyc := (mem_cellPts.mp hy).2
    unfold keptFibre at hly
    obtain ⟨hlT, hkept⟩ := Finset.mem_filter.mp hly
    rw [hyc, hlτ] at hkept
    set ℓ := Nat.log 2 (cellInc P T h c τ) with hℓ
    set i := levelSize P T h c ℓ with hi
    have hlab : τ ∈ cellLabels P T h c := by
      unfold cellLabels
      exact Finset.mem_biUnion.mpr ⟨y, hy, hlτ ▸ Finset.mem_image_of_mem _ hlT⟩
    obtain ⟨hinc, hcls⟩ := hcount c hcP τ hlab
    have hℓJ : ℓ < J := Nat.log_lt_of_lt_pow (cellInc_pos hlab).ne' hinc
    have hiJ : i < J := by
      rcases Nat.eq_zero_or_pos (levelClass P T h c ℓ).card with h0 | h0
      · have : i = 0 := by simp [hi, levelSize, h0]
        omega
      · exact Nat.log_lt_of_lt_pow h0.ne' hcls
    refine Finset.mem_biUnion.mpr ⟨(ℓ, i), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hℓJ, Finset.mem_range.mpr hiJ⟩
    · refine Finset.mem_filter.mpr ⟨mem_groupCells.mpr ⟨hcP, hkept.1, rfl⟩, ?_, hkept.2.2⟩
      unfold levelClass
      exact Finset.mem_filter.mpr ⟨hlab, rfl⟩
  calc
    (((P.image (cell h)).filter (fun c => ∃ x ∈ cellPts P h c,
        ∃ l ∈ keptFibre P T h f ϑ M x, cell h l = τ)).card : ℝ)
        ≤ (((Finset.range J ×ˢ Finset.range J).biUnion S).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ g ∈ Finset.range J ×ˢ Finset.range J, ((S g).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ Finset.range J ×ˢ Finset.range J, M := Finset.sum_le_sum (fun g _ => hS g)
    _ = (J : ℝ) * J * M := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range]
          push_cast
          ring

/-- **Kept double count.** The kept families of the occupied cells have total size at most
`J^2 M` times the number of kept lines. -/
theorem sum_kept_families_le (f ϑ M : ℝ) (hM : 0 ≤ M) {J : ℕ} (hJ : 1 ≤ J)
    (hcount : ∀ c ∈ P.image (cell h), ∀ c' ∈ cellLabels P T h c,
      cellInc P T h c c' < 2 ^ J ∧
        (levelClass P T h c (Nat.log 2 (cellInc P T h c c'))).card < 2 ^ J) :
    (∑ c ∈ P.image (cell h),
        (((cellPts P h c).biUnion (keptFibre P T h f ϑ M)).card : ℝ)) ≤
      (J : ℝ) * J * M * (P.biUnion (keptFibre P T h f ϑ M)).card := by
  classical
  have hmain := sum_card_le_of_mult (P.image (cell h))
    (fun c => (cellPts P h c).biUnion (keptFibre P T h f ϑ M))
    (kept_multiplicity f ϑ M hM hJ hcount)
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro l hl
  obtain ⟨c, -, hl⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨y, hy, hly⟩ := Finset.mem_biUnion.mp hl
  exact Finset.mem_biUnion.mpr ⟨y, (mem_cellPts.mp hy).1, hly⟩

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse
