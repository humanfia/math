import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.subset_gap`

Pigeonhole and minimal-gap structure. For a nonempty list `l` of positive reals with
sum `1` there are disjoint index sets `G₁`, `G₂` and `r ≥ 0` such that
`r = Σ_{G₁} l - Σ_{G₂} l ≤ 1/(2^(l.length) - 1)`, every entry indexed by `G₁ ∪ G₂` is at
least `r`, and if `r = 0` then both `G₁` and `G₂` are nonempty.
-/

open scoped BigOperators

namespace Submission.Obl.subset_gap

open Finset

variable {n : ℕ}

/-- The total sum over all indices is `1`. -/
lemma sum_univ_eq_one (q : Fin n → ℝ) (hsum : ∑ i, q i = 1) :
    (univ : Finset (Fin n)).sum q = 1 := by
  simpa using hsum

/-- Every subset sum is nonnegative when all entries are positive. -/
lemma sum_subset_nonneg (q : Fin n → ℝ) (hpos : ∀ i, 0 < q i) (T : Finset (Fin n)) :
    0 ≤ T.sum q :=
  Finset.sum_nonneg fun i _ => le_of_lt (hpos i)

/-- Every subset sum is at most `1` when all entries are positive and the total is `1`. -/
lemma sum_subset_le_one (q : Fin n → ℝ) (hpos : ∀ i, 0 < q i) (hsum : ∑ i, q i = 1)
    (T : Finset (Fin n)) : T.sum q ≤ 1 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (fun i _ _ => le_of_lt (hpos i))
  simpa [hsum] using h

/-- A proper subset has strictly smaller sum. -/
lemma sum_subset_lt_one (q : Fin n → ℝ) (hpos : ∀ i, 0 < q i) (hsum : ∑ i, q i = 1)
    {T : Finset (Fin n)} (hT : T ≠ univ) : T.sum q < 1 := by
  have hsub := Finset.sum_sdiff (s₁ := T) (s₂ := (univ : Finset (Fin n))) (f := q)
    (Finset.subset_univ T)
  have hne : (univ \ T).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hT (Finset.eq_univ_of_forall (fun x => h (Finset.mem_univ x)))
  have hpos' : 0 < (univ \ T).sum q := Finset.sum_pos (fun i _ => hpos i) hne
  have huniv : (univ : Finset (Fin n)).sum q = 1 := by simpa using hsum
  linarith

/-- Strict monotonicity of the subset sum under proper inclusion. -/
lemma sum_subset_lt_of_subset_ne (q : Fin n → ℝ) (hpos : ∀ i, 0 < q i)
    {A B : Finset (Fin n)} (hAB : A ⊆ B) (hne : A ≠ B) : A.sum q < B.sum q := by
  have hsub := Finset.sum_sdiff (s₁ := A) (s₂ := B) (f := q) hAB
  have hne' : B \ A ≠ ∅ := by
    intro h
    exact hne (Finset.Subset.antisymm hAB (Finset.sdiff_eq_empty_iff_subset.mp h))
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne'
  have hpos' : 0 < ∑ x ∈ B \ A, q x :=
    Finset.sum_pos' (fun i _ => le_of_lt (hpos i)) ⟨j, hj, hpos j⟩
  linarith

/-- Pigeonhole: among the `2^n` subset sums of a positive family with total `1`, two
distinct subsets have sums differing by at most `1/(2^n - 1)`. -/
lemma exists_pair_sum_gap (hn : 0 < n) (q : Fin n → ℝ) (hpos : ∀ i, 0 < q i)
    (hsum : ∑ i, q i = 1) :
    ∃ U V : Finset (Fin n), U ≠ V ∧ |U.sum q - V.sum q| ≤ 1 / ((2 : ℝ) ^ n - 1) := by
  classical
  have hle : ∀ T : Finset (Fin n), T.sum q ≤ 1 := sum_subset_le_one q hpos hsum
  have hmin : ∀ T : Finset (Fin n), 0 ≤ T.sum q := sum_subset_nonneg q hpos
  have hlt : ∀ T : Finset (Fin n), T ≠ univ → T.sum q < 1 :=
    fun T hT => sum_subset_lt_one q hpos hsum hT
  set c : ℕ := 2 ^ n - 1 with hc_def
  have htwo : 2 ≤ 2 ^ n := by
    have h := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn
    simpa using h
  have hc_ge1 : 1 ≤ c := by omega
  have hcR : (c : ℝ) = (2 : ℝ) ^ n - 1 := by
    rw [hc_def, Nat.cast_sub (by omega : 1 ≤ 2 ^ n), Nat.cast_pow]
    norm_num
  have hc_pos : (0 : ℝ) < (c : ℝ) := by
    rw [hcR]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast htwo
    linarith
  by_cases hA : ∃ T : Finset (Fin n), T ≠ univ ∧ 1 - 1 / (c : ℝ) ≤ T.sum q
  · obtain ⟨T, hT, hTge⟩ := hA
    refine ⟨univ, T, fun h => hT h.symm, ?_⟩
    have huniv : (univ : Finset (Fin n)).sum q = 1 := by simpa using hsum
    have hleT : T.sum q ≤ 1 := hle T
    rw [huniv, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - T.sum q)]
    calc 1 - T.sum q ≤ 1 / (c : ℝ) := by linarith
      _ = 1 / ((2 : ℝ) ^ n - 1) := by rw [hcR]
  · simp only [not_exists, not_and, not_le] at hA
    set P : Finset (Finset (Fin n)) := univ.erase univ with hP_def
    have hP_card : P.card = c := by
      rw [hP_def, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_finset, Fintype.card_fin, hc_def]
    have hg_bound : ∀ T, T ≠ univ → ⌊(c : ℝ) * T.sum q⌋₊ < c - 1 := by
      intro T hT
      have h1 : T.sum q < 1 - 1 / (c : ℝ) := hA T hT
      have hmul : (c : ℝ) * (1 - 1 / (c : ℝ)) = (c : ℝ) - 1 := by
        field_simp
      have h2 : (c : ℝ) * T.sum q < (c : ℝ) - 1 := by
        have h := mul_lt_mul_of_pos_left h1 hc_pos
        rwa [hmul] at h
      have h3 : 0 ≤ (c : ℝ) * T.sum q := mul_nonneg hc_pos.le (hmin T)
      have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
        rw [Nat.cast_sub hc_ge1]
        norm_num
      rw [Nat.floor_lt h3, hcast]
      exact h2
    have hmaps : Set.MapsTo (fun T : Finset (Fin n) => ⌊(c : ℝ) * T.sum q⌋₊) ↑P
        ↑(Finset.range (c - 1)) := by
      intro T hT
      rw [Finset.mem_coe] at hT
      have hTP : T ≠ univ := (Finset.mem_erase.mp hT).1
      exact Finset.mem_range.mpr (hg_bound T hTP)
    have hcard_lt : (Finset.range (c - 1)).card < P.card := by
      rw [Finset.card_range, hP_card]
      omega
    obtain ⟨U, _hU, V, _hV, hUV, hg⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := P) (t := Finset.range (c - 1))
        hcard_lt hmaps
    refine ⟨U, V, hUV, ?_⟩
    have hUnn : 0 ≤ (c : ℝ) * U.sum q := mul_nonneg hc_pos.le (hmin U)
    have hVnn : 0 ≤ (c : ℝ) * V.sum q := mul_nonneg hc_pos.le (hmin V)
    have hU1 : ((⌊(c : ℝ) * U.sum q⌋₊ : ℕ) : ℝ) ≤ (c : ℝ) * U.sum q := Nat.floor_le hUnn
    have hU2 : (c : ℝ) * U.sum q < ((⌊(c : ℝ) * U.sum q⌋₊ : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hV1 : ((⌊(c : ℝ) * V.sum q⌋₊ : ℕ) : ℝ) ≤ (c : ℝ) * V.sum q := Nat.floor_le hVnn
    have hV2 : (c : ℝ) * V.sum q < ((⌊(c : ℝ) * V.sum q⌋₊ : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [hg] at hU1 hU2
    have hdiff1 : (c : ℝ) * (U.sum q - V.sum q) < 1 := by nlinarith
    have hdiff2 : (c : ℝ) * (V.sum q - U.sum q) < 1 := by nlinarith
    have ha : U.sum q - V.sum q < 1 / (c : ℝ) := by
      rw [lt_div_iff₀ hc_pos]
      nlinarith
    have hb : -(1 / (c : ℝ)) < U.sum q - V.sum q := by
      rw [← neg_div, div_lt_iff₀ hc_pos]
      nlinarith
    calc |U.sum q - V.sum q| ≤ 1 / (c : ℝ) := le_of_lt (abs_lt.mpr ⟨hb, ha⟩)
      _ = 1 / ((2 : ℝ) ^ n - 1) := by rw [hcR]

/-- The main combinatorial statement: a minimal gap between distinct subset sums of a
positive family with total `1`. -/
lemma exists_gap (hn : 0 < n) (q : Fin n → ℝ) (hpos : ∀ i, 0 < q i)
    (hsum : ∑ i, q i = 1) :
    ∃ (G₁ G₂ : Finset (Fin n)) (r : ℝ), Disjoint G₁ G₂ ∧ 0 ≤ r ∧
      r ≤ 1 / ((2 : ℝ) ^ n - 1) ∧ G₁.sum q - G₂.sum q = r ∧
      (∀ i ∈ G₁ ∪ G₂, r ≤ q i) ∧ (r = 0 → G₁.Nonempty ∧ G₂.Nonempty) := by
  classical
  have hmin : ∀ T : Finset (Fin n), 0 ≤ T.sum q := sum_subset_nonneg q hpos
  -- the finset of all gaps between sums of distinct subsets
  set D : Finset ℝ :=
    (((Finset.univ : Finset (Finset (Fin n))) ×ˢ
        (Finset.univ : Finset (Finset (Fin n)))).filter
      (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ≠ p.2)).image
      (fun p : Finset (Fin n) × Finset (Fin n) => |p.1.sum q - p.2.sum q|) with hD_def
  have hD_ne : D.Nonempty := by
    refine ⟨|(univ : Finset (Fin n)).sum q - (∅ : Finset (Fin n)).sum q|, ?_⟩
    rw [hD_def]
    refine Finset.mem_image.mpr ⟨((univ, ∅) : Finset (Fin n) × Finset (Fin n)), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    intro h
    have h' : (univ : Finset (Fin n)) = (∅ : Finset (Fin n)) := h
    have h2 : (⟨0, hn⟩ : Fin n) ∈ (univ : Finset (Fin n)) := Finset.mem_univ _
    rw [h'] at h2
    exact Finset.notMem_empty _ h2
  set r : ℝ := D.min' hD_ne with hr_def
  have hr_le : ∀ y ∈ D, r ≤ y := by
    intro y hy
    rw [hr_def]
    exact Finset.min'_le D y hy
  have hr_mem : r ∈ D := by
    rw [hr_def]
    exact Finset.min'_mem D hD_ne
  rw [hD_def] at hr_mem
  obtain ⟨p, hp_mem, hp_eq⟩ := Finset.mem_image.mp hr_mem
  have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp_mem).2
  -- orient the pair so that the first sum is the larger one
  obtain ⟨U, V, hUV, hVU, hval⟩ :
      ∃ U V : Finset (Fin n), U ≠ V ∧ V.sum q ≤ U.sum q ∧ U.sum q - V.sum q = r := by
    by_cases h : p.2.sum q ≤ p.1.sum q
    · exact ⟨p.1, p.2, hp_ne, h, by rw [← hp_eq, abs_of_nonneg (by linarith)]⟩
    · simp only [not_le] at h
      exact ⟨p.2, p.1, fun hh => hp_ne hh.symm, le_of_lt h,
        by rw [← hp_eq, abs_of_neg (by linarith)]; ring⟩
  have hdisj : Disjoint (U \ V) (V \ U) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_sdiff] at hx1 hx2
    exact hx2.2 hx1.1
  have hU_split : U.sum q = (U \ V).sum q + (U ∩ V).sum q := by
    have h := Finset.sum_sdiff (s₁ := U ∩ V) (s₂ := U) (f := q) (Finset.inter_subset_left)
    rw [Finset.sdiff_inter_self_left] at h
    linarith
  have hV_split : V.sum q = (V \ U).sum q + (U ∩ V).sum q := by
    have h := Finset.sum_sdiff (s₁ := V ∩ U) (s₂ := V) (f := q) (Finset.inter_subset_left)
    rw [Finset.sdiff_inter_self_left, Finset.inter_comm] at h
    linarith
  have hgap : (U \ V).sum q - (V \ U).sum q = r := by linarith
  -- the bound on the minimal gap, by pigeonhole
  have hrbound : r ≤ 1 / ((2 : ℝ) ^ n - 1) := by
    obtain ⟨U₀, V₀, hU₀V₀, hgap₀⟩ := exists_pair_sum_gap hn q hpos hsum
    have hmem₀ : |U₀.sum q - V₀.sum q| ∈ D := by
      rw [hD_def]
      refine Finset.mem_image.mpr ⟨(U₀, V₀), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, hU₀V₀⟩
    exact le_trans (hr_le _ hmem₀) hgap₀
  -- every single entry of `U` and of `V` is at least `r`
  have hstep : ∀ (X : Finset (Fin n)) (i : Fin n), i ∈ X → r ≤ q i := by
    intro X i hi
    have hX : X.sum q = q i + (X.erase i).sum q := by
      conv_lhs => rw [← Finset.insert_erase hi]
      rw [Finset.sum_insert (Finset.notMem_erase i X)]
    have hmem : |X.sum q - (X.erase i).sum q| ∈ D := by
      rw [hD_def]
      refine Finset.mem_image.mpr ⟨(X, X.erase i), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      intro h
      have hh : X = X.erase i := h
      have h' : i ∈ X.erase i := hh ▸ hi
      exact Finset.notMem_erase i X h'
    have hle' := hr_le _ hmem
    have hdiff : X.sum q - (X.erase i).sum q = q i := by linarith
    rwa [hdiff, abs_of_pos (hpos i)] at hle'
  have hstruct : ∀ i ∈ U \ V ∪ V \ U, r ≤ q i := by
    intro i hi
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hi
    rcases hi with ⟨hiU, _⟩ | ⟨hiV, _⟩
    · exact hstep U i hiU
    · exact hstep V i hiV
  -- both parts are nonempty when `r = 0`
  have hne1 : r = 0 → (U \ V).Nonempty := by
    intro hr0
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    have hlt' := sum_subset_lt_of_subset_ne q hpos h hUV
    linarith
  have hne2 : r = 0 → (V \ U).Nonempty := by
    intro hr0
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    have hlt' := sum_subset_lt_of_subset_ne q hpos h (fun hh => hUV hh.symm)
    linarith
  exact ⟨U \ V, V \ U, r, hdisj, by linarith, hrbound, hgap, hstruct,
    fun hr0 => ⟨hne1 hr0, hne2 hr0⟩⟩

end Submission.Obl.subset_gap

theorem Submission.subset_gap : ∀ (l : List ℝ), l ≠ [] → (∀ x ∈ l, 0 < x) → l.sum = 1 → ∃ (G₁ G₂ : Finset (Fin l.length)) (r : ℝ), Disjoint G₁ G₂ ∧ 0 ≤ r ∧ r ≤ 1 / ((2 : ℝ) ^ l.length - 1) ∧ (G₁.sum (fun i => l.get i) - G₂.sum (fun i => l.get i) = r) ∧ (∀ i ∈ G₁ ∪ G₂, r ≤ l.get i) ∧ (r = 0 → G₁.Nonempty ∧ G₂.Nonempty) := by
  intro l hl hpos hsum
  have hn : 0 < l.length := List.length_pos_iff.mpr hl
  have hqpos : ∀ i : Fin l.length, 0 < l.get i := fun i => hpos _ (List.get_mem l i)
  have hqsum : ∑ i : Fin l.length, l.get i = 1 := by
    rw [← List.sum_ofFn (f := fun i : Fin l.length => l.get i), List.ofFn_get]
    exact hsum
  obtain ⟨G₁, G₂, r, h1, h2, h3, h4, h5, h6⟩ :=
    Submission.Obl.subset_gap.exists_gap hn l.get hqpos hqsum
  exact ⟨G₁, G₂, r, h1, h2, h3, h4, h5, h6⟩
