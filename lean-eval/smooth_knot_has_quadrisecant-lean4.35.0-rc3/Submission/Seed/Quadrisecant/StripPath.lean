import Mathlib

/-!
# Polygonal paths in a closed strip (B1d helper)

Ported from our team's earlier recursive run (Humanifa gap26 recursive, 2026-09-27, workspace
`smooth_knot_has_quadrisecant`, `Submission.lean` at commit `4ffad00`, node
`...peripheral_null_disk-a1.lifted_strip_avoidance-a1.polygonal_strip_trimming-a1`, proved,
integrated commit `461309e`; Lean v4.34) to the pins (Lean v4.35.0-rc3, Mathlib 5e0c4e5).
Statements and proofs unchanged except for the namespace.

`qsc_strip_polygonal_trimming`: a polygonal chain `v 0, …, v q` in the closed strip
`0 ≤ y ≤ T` that starts on the bottom (`y = 0`), ends on the top (`y = T`) and whose edges lie in
`U` can be trimmed to a continuous path `γ : unitInterval → ℝ × ℝ` in `U` from the bottom to the
top whose interior points lie in the open strip. For B1d take coordinates `(a, b - a - 2δ)`,
`T = 2π - 4δ`, `U = ` the clean chords, and the white top–bottom chain of the Hex lemma.
-/

namespace Submission.Seed.Quadrisecant

/-- An edge directed away from the lower boundary and toward the upper one has interior heights. -/
private theorem qsc_strip_segment_interior (T : ℝ) (a b : ℝ × ℝ)
    (ha : 0 ≤ a.2 ∧ a.2 < T) (hb : 0 < b.2 ∧ b.2 ≤ T)
    (s : unitInterval) (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
    0 < (Path.segment a b s).2 ∧ (Path.segment a b s).2 < T := by
  simp only [Path.segment_apply, AffineMap.lineMap_apply_module, Prod.snd_add]
  change 0 < (1 - (s : ℝ)) * a.2 + (s : ℝ) * b.2 ∧
    (1 - (s : ℝ)) * a.2 + (s : ℝ) * b.2 < T
  constructor
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ha.1) (mul_pos hs0 hb.1)
  · have hleft := mul_pos (sub_pos.mpr hs1) (sub_pos.mpr ha.2)
    have hright := mul_nonneg hs0.le (sub_nonneg.mpr hb.2)
    nlinarith

/-- Concatenation preserves interior heights when the common endpoint is inside the strip. -/
private theorem qsc_strip_trans_interior (T : ℝ) {a b c : ℝ × ℝ}
    (p : Path a b) (r : Path b c) (hb : 0 < b.2 ∧ b.2 < T)
    (hp : ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 →
      0 < (p s).2 ∧ (p s).2 < T)
    (hr : ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 →
      0 < (r s).2 ∧ (r s).2 < T) :
    ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 →
      0 < (p.trans r s).2 ∧ (p.trans r s).2 < T := by
  intro s hs0 hs1
  rw [Path.trans_apply]
  split_ifs with h
  · by_cases heq : (s : ℝ) = 1 / 2
    · have hparam : (⟨2 * (s : ℝ), by constructor <;> linarith⟩ : unitInterval) = 1 := by
        apply Subtype.ext
        change 2 * (s : ℝ) = 1
        linarith
      simpa only [hparam, p.target] using hb
    · have hlt : (s : ℝ) < 1 / 2 := lt_of_le_of_ne h heq
      exact hp _ (by dsimp; linarith) (by dsimp; linarith)
  · exact hr _ (by dsimp; linarith) (by dsimp; linarith)

/-- Interpolate a finite chain whose edges can meet the strip boundaries only at its endpoints. -/
private theorem qsc_strip_polygonal_path (T : ℝ) (U : Set (ℝ × ℝ))
    (n : ℕ) (w : ℕ → ℝ × ℝ) (hn : 0 < n)
    (hedge : ∀ k, k < n →
      (0 ≤ (w k).2 ∧ (w k).2 < T) ∧
      (0 < (w (k + 1)).2 ∧ (w (k + 1)).2 ≤ T) ∧
      segment ℝ (w k) (w (k + 1)) ⊆ U) :
    ∃ p : Path (w 0) (w n),
      (∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 →
        0 < (p s).2 ∧ (p s).2 < T) ∧ Set.range p ⊆ U := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · refine ⟨Path.segment (w 0) (w 1), ?_, ?_⟩
      · exact qsc_strip_segment_interior T _ _ (hedge 0 (by omega)).1
          (hedge 0 (by omega)).2.1
      · simpa only [Path.range_segment] using (hedge 0 (by omega)).2.2
    · obtain ⟨p, hp, hpU⟩ := ih (by omega) (fun k hk => hedge k (by omega))
      let r := Path.segment (w (n + 1)) (w (n + 2))
      have he := hedge (n + 1) (by omega)
      refine ⟨p.trans r, qsc_strip_trans_interior T p r ?_ hp ?_, ?_⟩
      · exact ⟨(hedge n (by omega)).2.1.1, he.1.2⟩
      · exact qsc_strip_segment_interior T _ _ he.1 he.2.1
      · rw [Path.trans_range]
        exact Set.union_subset hpU (by simpa only [r, Path.range_segment] using he.2.2)

/-- Trim a polygonal chain in a closed strip to a path whose interior avoids both boundaries. -/
theorem qsc_strip_polygonal_trimming :
    ∀ (T : ℝ) (U : Set (ℝ × ℝ)) (q : ℕ) (v : Fin (q + 1) → (ℝ × ℝ)),
      0 < T → 0 < q → (∀ r, 0 ≤ (v r).2 ∧ (v r).2 ≤ T) →
      (v 0).2 = 0 → (v (Fin.last q)).2 = T →
      (∀ r : Fin q, segment ℝ (v r.castSucc) (v r.succ) ⊆ U) →
      ∃ γ : unitInterval → (ℝ × ℝ), Continuous γ ∧ (γ 0).2 = 0 ∧ (γ 1).2 = T ∧
        (∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 →
          0 < (γ s).2 ∧ (γ s).2 < T) ∧ (∀ s : unitInterval, γ s ∈ U) := by
  intro T U q v hT _hq hbounds hzero htop hseg
  classical
  -- Keep the first top vertex and the last bottom vertex preceding it.
  let tops := Finset.univ.filter (fun r => (v r).2 = T)
  have htne : tops.Nonempty := ⟨Fin.last q, by simp [tops, htop]⟩
  let j := tops.min' htne
  have hjtop : (v j).2 = T := (Finset.mem_filter.mp (Finset.min'_mem tops htne)).2
  have hjpos : (0 : Fin (q + 1)) < j := by
    by_contra h
    have hjzero : j = 0 := le_antisymm (not_lt.mp h) (Fin.zero_le j)
    rw [hjzero, hzero] at hjtop
    linarith
  have hbelow (r : Fin (q + 1)) (hr : r < j) : (v r).2 < T := by
    apply lt_of_le_of_ne (hbounds r).2
    intro heq
    have hjr : j ≤ r := Finset.min'_le tops r (by simp [tops, heq])
    exact (not_le.mpr hr) hjr
  let bottoms := Finset.univ.filter (fun r => r < j ∧ (v r).2 = 0)
  have hbne : bottoms.Nonempty := ⟨0, by simp [bottoms, hjpos, hzero]⟩
  let i := bottoms.max' hbne
  have hi : i < j ∧ (v i).2 = 0 :=
    (Finset.mem_filter.mp (Finset.max'_mem bottoms hbne)).2
  have habove (r : Fin (q + 1)) (hir : i < r) (hrj : r ≤ j) : 0 < (v r).2 := by
    rcases eq_or_lt_of_le hrj with rfl | hrj
    · simpa only [hjtop] using hT
    · by_contra h
      have heq : (v r).2 = 0 := le_antisymm (not_lt.mp h) (hbounds r).1
      have hri : r ≤ i := Finset.le_max' bottoms r (by simp [bottoms, hrj, heq])
      exact (not_le.mpr hir) hri
  -- Reindex the retained chain; clamping only extends it beyond the indices used below.
  let n := j.val - i.val
  let w : ℕ → ℝ × ℝ := fun k =>
    v ⟨min (i.val + k) q, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hij : i.val < j.val := hi.1
  have hjq : j.val ≤ q := Nat.le_of_lt_succ j.isLt
  have hiq : i.val ≤ q := Nat.le_of_lt_succ i.isLt
  have hw0 : w 0 = v i := by simp [w, Nat.min_eq_left hiq]
  have hwn : w n = v j := by
    simp [w, n, Nat.add_sub_of_le hij.le, Nat.min_eq_left hjq]
  obtain ⟨p, hp, hpU⟩ := qsc_strip_polygonal_path T U n w (by dsimp [n]; omega) (by
    intro k hk
    have hkq : i.val + k < q := by dsimp [n] at hk; omega
    let r : Fin q := ⟨i.val + k, hkq⟩
    have hwk : w k = v r.castSucc := by
      simp only [w, Nat.min_eq_left hkq.le]
      rfl
    have hwk1 : w (k + 1) = v r.succ := by
      have hkq1 : i.val + (k + 1) ≤ q := by omega
      simp only [w, Nat.min_eq_left hkq1]
      rfl
    rw [hwk, hwk1]
    refine ⟨⟨(hbounds _).1, hbelow _ ?_⟩, ⟨habove _ ?_ ?_, (hbounds _).2⟩, hseg r⟩
    · change i.val + k < j.val
      dsimp [n] at hk
      omega
    · change i.val < i.val + k + 1
      omega
    · change i.val + k + 1 ≤ j.val
      dsimp [n] at hk
      omega)
  refine ⟨p, p.continuous, ?_, ?_, hp, fun s => hpU (Set.mem_range_self s)⟩
  · rw [p.source, hw0]
    exact hi.2
  · rw [p.target, hwn]
    exact hjtop

end Submission.Seed.Quadrisecant
