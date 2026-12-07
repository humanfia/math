/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/Selection.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o133, session x0476, branch x0476
at af0f2896985e6bdce002d543f8a78aa79a492903, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/Global/Selection.lean.
The model is imported from accepted o110; these are the inherited finite
composition and selection calculations. The physical contracts are not asserted.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Global.Basic

/-!
# Selection by deficits (Section 10, "What saturation permits one to select")

If a saturated test is split along a finite tag, the tag values whose
conditional laws have a fixed positive deficit carry small probability. This is
the finite Markov selection used in Lemma 10.3 and Proposition 10.4.

We also give the depth bins used to split a law into fixed-shape branches.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators
open Submission.Lib.BR3PacketScore

namespace ScoreTest

/-- The probability of an event of (site, label) pairs. -/
noncomputable def eventProb (T : ScoreTest) (E : Fin T.system.m → Fin T.labels → Prop)
    [∀ O j, Decidable (E O j)] : ℝ :=
  ∑ O, ∑ j, if E O j then T.law O j else 0

/-- **Deficit selection.** Split a test along a finite tag with at most `M` values.
If every conditional law has deficit at least `-ω`, and those with a bad tag
value have deficit at least `c`, then the bad values carry probability at most
`(δ + ω + (3/2) log M / ℓ) / (c + ω)` when the deficit of the test is at most `δ`. -/
theorem bad_tag_prob_le {T : ScoreTest} {B' : ClassBounds} {γ β : ℝ} (hT : T.Valid B' γ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (tag : Fin T.system.m → Fin T.labels → ι)
    (bad : ι → Prop) [DecidablePred bad] {δ ω c : ℝ} (hcω : 0 < c + ω)
    (hdef : T.deficit γ β ≤ δ)
    (hall : ∀ j, 0 < T.tagProb tag j → -ω ≤ (T.condTag tag j).deficit γ β)
    (hbad : ∀ j, bad j → 0 < T.tagProb tag j → c ≤ (T.condTag tag j).deficit γ β) :
    (∑ j, if bad j then T.tagProb tag j else 0) ≤
      (δ + ω + (3 / 2 : ℝ) * Real.log (Fintype.card ι) / T.system.ℓ) / (c + ω) := by
  have hℓ := PacketSystem.ℓ_pos_of_inClass hT.1
  have hsplit := sum_tagProb_deficit_le (β := β) hT tag
  have hH := tagEntropy_le_log_card (B := tag) hT.2.2.1 hT.2.2.2.1
  have hsum := sum_tagProb hT tag
  have hnn := tagProb_nonneg hT tag
  -- pointwise lower bound
  have hpt : ∀ j, (if bad j then T.tagProb tag j * (c + ω) else 0) - ω * T.tagProb tag j ≤
      T.tagProb tag j * (T.condTag tag j).deficit γ β := by
    intro j
    rcases (hnn j).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · split_ifs with hb
      · have := hbad j hb hpos
        nlinarith
      · have := hall j hpos
        nlinarith
  have hlow : (∑ j, if bad j then T.tagProb tag j else 0) * (c + ω) - ω ≤
      ∑ j, T.tagProb tag j * (T.condTag tag j).deficit γ β := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpt j)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one] at h1
    have h2 : (∑ j, if bad j then T.tagProb tag j else 0) * (c + ω) =
        ∑ j, if bad j then T.tagProb tag j * (c + ω) else 0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    rw [h2]
    exact h1
  have hHℓ : (3 / 2 : ℝ) * tagEntropy T.law tag / T.system.ℓ ≤
      (3 / 2 : ℝ) * Real.log (Fintype.card ι) / T.system.ℓ := by
    apply div_le_div_of_nonneg_right _ hℓ.le
    linarith
  rw [le_div_iff₀ hcω]
  linarith

theorem eventProb_eq_bad_tag_sum {T : ScoreTest} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (tag : Fin T.system.m → Fin T.labels → ι) (bad : ι → Prop) [DecidablePred bad] :
    T.eventProb (fun O j => bad (tag O j)) = ∑ j, if bad j then T.tagProb tag j else 0 := by
  unfold eventProb tagProb tagMass
  have h (j : ι) : (if bad j then ∑ O, ∑ l, (if tag O l = j then T.law O l else 0) else 0) =
      ∑ O, ∑ l, if tag O l = j then (if bad j then T.law O l else 0) else 0 := by
    split_ifs with hb
    · rfl
    · simp
  simp_rw [h]
  symm
  calc (∑ x, ∑ O, ∑ l, if tag O l = x then (if bad x then T.law O l else 0) else 0)
      = ∑ O, ∑ x, ∑ l, if tag O l = x then (if bad x then T.law O l else 0) else 0 :=
        Finset.sum_comm
    _ = ∑ O, ∑ l, ∑ x, if tag O l = x then (if bad x then T.law O l else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro O _
        exact Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro O _
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_ite_eq]
        simp

end ScoreTest

end Submission.Obl.br3_critical_packet_forced_root_reduction

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

/-- The bin of width `R` of a depth, clamped to `M`. -/
noncomputable def depthBin (R : ℝ) (M : ℕ) (x : ℝ) : Fin (M + 1) :=
  ⟨min ⌊x / R⌋₊ M, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem depthBin_le {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (M : ℕ) :
    R * ((depthBin R M x : ℕ) : ℝ) ≤ x := by
  unfold depthBin
  simp only
  have h1 : ((min ⌊x / R⌋₊ M : ℕ) : ℝ) ≤ (⌊x / R⌋₊ : ℝ) := by
    exact_mod_cast min_le_left _ _
  have h2 : (⌊x / R⌋₊ : ℝ) ≤ x / R := Nat.floor_le (div_nonneg hx hR.le)
  calc R * ((min ⌊x / R⌋₊ M : ℕ) : ℝ) ≤ R * (x / R) := by
        apply mul_le_mul_of_nonneg_left (h1.trans h2) hR.le
    _ = x := by field_simp

theorem le_depthBin_add {R x : ℝ} (hR : 0 < R) {M : ℕ} (hxM : x ≤ R * M) :
    x ≤ R * ((depthBin R M x : ℕ) : ℝ) + R := by
  unfold depthBin
  simp only
  rcases le_total ⌊x / R⌋₊ M with hle | hle
  · rw [min_eq_left hle]
    have h := Nat.lt_floor_add_one (x / R)
    have : x < R * ((⌊x / R⌋₊ : ℝ) + 1) := by
      rw [div_lt_iff₀ hR] at h
      linarith
    linarith
  · rw [min_eq_right hle]
    linarith

end Submission.Obl.br3_critical_packet_forced_root_reduction
