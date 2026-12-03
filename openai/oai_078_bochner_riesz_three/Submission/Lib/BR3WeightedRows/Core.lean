-- Adapted from: here:o005
-- Source x0093 1415db7f526a5329ac8bc95dd61536b9c59dd15f, WeightedRowSelection.lean.
import Mathlib

namespace Submission.Lib.BR3WeightedRows

open scoped BigOperators Classical

/-! The finite selection argument is adapted from this LOT tree, o164,
x0608 commit a4a25db71c7c23fd0181eb3757d1158212d13a6c,
MI/Robust.lean, `level_bad_le`. Geometry is an explicit callback. The new
conclusion retains the minimum row size supplied by an atom bound. -/

/-- A weighted level cannot carry much mass if every admissible equal-row
subgraph, including its atom-forced minimum row size, has enough columns. -/
theorem level_mass_le_of_large_row_bound
    {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (P : Finset X) (Sp : X → Finset Y) (ν : X → Y → ℝ) (q : Y → ℝ)
    {τ a δ θ B : ℝ} (hP : P.Nonempty)
    (hτ : 0 < τ) (ha : 0 < a) (hδ : 0 < δ) (hθ : 0 < θ)
    (hν : ∀ x ∈ P, ∀ l ∈ Sp x, 0 ≤ ν x l)
    (htotal : ∀ x ∈ P, ∑ l ∈ Sp x, ν x l ≤ 1)
    (hatom : ∀ x ∈ P, ∀ l ∈ Sp x, ν x l ≤ a)
    (hq : ∀ l ∈ P.biUnion Sp, 0 ≤ q l)
    (hqtotal : ∑ l ∈ P.biUnion Sp, q l ≤ 1)
    (Adm : Finset X → ℕ → (X → Finset Y) → Prop)
    (hadm : ∀ (P' : Finset X) (m : ℕ) (T : X → Finset Y),
      P' ⊆ P → δ / 2 * (P.card : ℝ) ≤ P'.card → 0 < m →
      δ / (4 * τ) ≤ (m : ℝ) →
      (∀ x ∈ P', T x ⊆ Sp x ∧ (T x).card = m ∧
        ∀ l ∈ T x, τ < ν x l ∧ ν x l ≤ 2 * τ) → Adm P' m T)
    (hbound : ∀ (P' : Finset X) (m : ℕ) (T : X → Finset Y),
      Adm P' m T → δ / (4 * a) ≤ (m : ℝ) →
        B * m ≤ ((P'.biUnion T).card : ℝ))
    (hbudget : 4 < δ * B * θ) :
    (∑ x ∈ P, ∑ l ∈ (Sp x).filter
      (fun l => τ < ν x l ∧ ν x l ≤ 2 * τ ∧ θ * τ < q l), ν x l) ≤
      δ * P.card := by
  classical
  by_contra hnot
  let Wt (x : X) := (Sp x).filter
    (fun l => τ < ν x l ∧ ν x l ≤ 2 * τ ∧ θ * τ < q l)
  let w (x : X) := ∑ l ∈ Wt x, ν x l
  have hmass : δ * (P.card : ℝ) < ∑ x ∈ P, w x := lt_of_not_ge hnot
  have hw1 : ∀ x ∈ P, w x ≤ 1 := by
    intro x hx
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun l hl _ => hν x hx l hl)).trans (htotal x hx)
  let P' := P.filter (fun x => δ / 2 ≤ w x)
  have hP'card : δ / 2 * (P.card : ℝ) < P'.card := by
    have hsplit := Finset.sum_filter_add_sum_filter_not P (fun x => δ / 2 ≤ w x) w
    have hgood : ∑ x ∈ P', w x ≤ (P'.card : ℝ) := by
      calc
        _ ≤ ∑ _x ∈ P', (1 : ℝ) :=
          Finset.sum_le_sum fun x hx => hw1 x (Finset.mem_filter.mp hx).1
        _ = _ := by simp
    have hbad : ∑ x ∈ P.filter (fun x => ¬ δ / 2 ≤ w x), w x ≤
        δ / 2 * P.card := by
      calc
        _ ≤ ∑ _x ∈ P.filter (fun x => ¬ δ / 2 ≤ w x), δ / 2 :=
          Finset.sum_le_sum fun x hx => (not_le.mp (Finset.mem_filter.mp hx).2).le
        _ ≤ ∑ _x ∈ P, δ / 2 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = _ := by simp [mul_comm]
    linarith
  have hP'pos : (0 : ℝ) < P'.card :=
    lt_of_lt_of_le (mul_pos (half_pos hδ) (Nat.cast_pos.mpr hP.card_pos)) hP'card.le
  let m : ℕ := ⌈δ / (4 * τ)⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmτ : δ / (4 * τ) ≤ (m : ℝ) := Nat.le_ceil _
  have hWtcard : ∀ x ∈ P', m ≤ (Wt x).card := by
    intro x hx
    have hw := (Finset.mem_filter.mp hx).2
    have hwle : w x ≤ (Wt x).card * (2 * τ) := by
      calc
        _ ≤ ∑ _l ∈ Wt x, 2 * τ := Finset.sum_le_sum fun l hl =>
          (Finset.mem_filter.mp hl).2.2.1
        _ = _ := by simp
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ (by positivity : 0 < 4 * τ)]
    linarith
  have hchoose : ∀ x, ∃ T : Finset Y,
      x ∈ P' → T ⊆ Wt x ∧ T.card = m := by
    intro x
    by_cases hx : x ∈ P'
    · obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (hWtcard x hx)
      exact ⟨T, fun _ => ⟨hT, hcard⟩⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose T hT using hchoose
  have hrows : ∀ x ∈ P', T x ⊆ Sp x ∧ (T x).card = m ∧
      ∀ l ∈ T x, τ < ν x l ∧ ν x l ≤ 2 * τ := by
    intro x hx
    refine ⟨(hT x hx).1.trans (Finset.filter_subset _ _), (hT x hx).2, ?_⟩
    intro l hl
    have hp := (Finset.mem_filter.mp ((hT x hx).1 hl)).2
    exact ⟨hp.1, hp.2.1⟩
  have hma : δ / (4 * a) ≤ (m : ℝ) := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hP'pos)
    have hTpos : (T x).Nonempty := Finset.card_pos.mp (by rw [(hT x hx).2]; exact hm)
    obtain ⟨l, hl⟩ := hTpos
    have hlower := ((hrows x hx).2.2 l hl).1
    have hτa : τ ≤ a := hlower.le.trans
      (hatom x (Finset.mem_filter.mp hx).1 l ((hrows x hx).1 hl))
    have hδm : δ ≤ (m : ℝ) * (4 * τ) := (div_le_iff₀ (by positivity)).mp hmτ
    have hmul := mul_le_mul_of_nonneg_left hτa (Nat.cast_nonneg m)
    apply (div_le_iff₀ (by positivity : 0 < 4 * a)).mpr
    nlinarith
  have hAdm := hadm P' m T (Finset.filter_subset _ _) hP'card.le hm hmτ hrows
  have hB := hbound P' m T hAdm hma
  let H := (P.biUnion Sp).filter (fun l => θ * τ < q l)
  have hsub : P'.biUnion T ⊆ H := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    have hxP := (Finset.mem_filter.mp hx).1
    have hlevel := Finset.mem_filter.mp ((hT x hx).1 hl)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨x, hxP, hlevel.1⟩, hlevel.2.2.2⟩
  have hH : (H.card : ℝ) * (θ * τ) ≤ 1 := by
    calc
      _ = ∑ _l ∈ H, θ * τ := by simp
      _ ≤ ∑ l ∈ H, q l := Finset.sum_le_sum fun l hl =>
        (Finset.mem_filter.mp hl).2.le
      _ ≤ ∑ l ∈ P.biUnion Sp, q l := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun l hl _ => hq l hl)
      _ ≤ 1 := hqtotal
  have hU : ((P'.biUnion T).card : ℝ) * (θ * τ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (mul_nonneg hθ.le hτ.le)).trans hH
  have hBpos : 0 < B := by
    by_contra hn
    have hB0 : B ≤ 0 := le_of_not_gt hn
    have hprod := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hδ.le hB0) hθ.le
    linarith
  have hBm : (B * m) * (θ * τ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hB (by positivity)).trans hU
  have hδm : δ ≤ (m : ℝ) * (4 * τ) := (div_le_iff₀ (by positivity)).mp hmτ
  have hcomp := mul_le_mul_of_nonneg_right hδm (mul_nonneg hBpos.le hθ.le)
  nlinarith

end Submission.Lib.BR3WeightedRows
