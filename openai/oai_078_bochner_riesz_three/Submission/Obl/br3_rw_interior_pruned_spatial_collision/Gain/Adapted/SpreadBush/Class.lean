import Mathlib
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/Adapted/SpreadBush/Class.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0620; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o141 (br3_rw_ahlfors_two_scale_gain), branch x0514, file Submission/Lib/BR3SpreadBush/Class.lean (commit 2e096d0, x0514's pending lib contribution Submission.Lib.BR3SpreadBush; own code of session x0514, first written under Submission/Obl/br3_rw_ahlfors_two_scale_gain/). Only the namespace was changed; to be replaced by an import once it is in lib.


/-!
# Class extraction for the spread-bush step

Adapted from: here:o141 (own code of session x0514, first written on o141 branch x0514
under `Submission/Obl/br3_rw_ahlfors_two_scale_gain/`).

Two finite measure lemmas.

* `chebyshev_light_part`: if at every grid scale `r j` the collision
  `∑ₙ ν(Iⱼₙ)²` of a weight `ν` over the intervals `Iⱼₙ = [n rⱼ, (n+1) rⱼ)` is at most
  `c j`, then outside a set of weight `≤ ∑ⱼ c j / λ j` every direction lies in
  intervals of weight `≤ λ j` at all grid scales.
* `heavy_dyadic_class`: a positive weight bounded between `w₀` and `1` has a dyadic
  level class carrying a `1/(K+1)` share of the mass, `K = ⌈log₂(1/w₀)⌉`, and the
  counting measure of that class is dominated by twice the weight divided by the
  level, so any upper bound for the weight of a set transfers to the class with the
  factor `2 (K+1) / mass`.
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush

open Finset

theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s ∪ t, 0 ≤ f a) : ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  have h := sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h0 : 0 ≤ ∑ a ∈ s ∩ t, f a :=
    sum_nonneg (fun a ha => hf a (mem_union_left _ (mem_inter.mp ha).1))
  linarith

theorem sum_biUnion_le_of_nonneg {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (J : Finset ι) (H : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ J.biUnion H, f a ≤ ∑ j ∈ J, ∑ a ∈ H j, f a := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [biUnion_insert, sum_insert hj]
    calc ∑ a ∈ H j ∪ J.biUnion H, f a ≤ ∑ a ∈ H j, f a + ∑ a ∈ J.biUnion H, f a :=
          sum_union_le_of_nonneg _ _ f (fun a _ => hf a)
      _ ≤ ∑ a ∈ H j, f a + ∑ j ∈ J, ∑ a ∈ H j, f a := by linarith

/-- The index of the `r`-interval containing `x`. -/
noncomputable def ival (r x : ℝ) : ℤ := ⌊x / r⌋

/-- Weight of the `r`-interval with index `n`. -/
noncomputable def ivWeight {α : Type*} (D : Finset α) (θ : α → ℝ) (ν : α → ℝ)
    (r : ℝ) (n : ℤ) : ℝ :=
  ∑ a ∈ D.filter (fun a => ival r (θ a) = n), ν a

/-- Collision of the weight at scale `r`. -/
noncomputable def collision {α : Type*} (D : Finset α) (θ : α → ℝ) (ν : α → ℝ) (r : ℝ) : ℝ :=
  ∑ n ∈ D.image (fun a => ival r (θ a)), (ivWeight D θ ν r n) ^ 2

/-- Chebyshev: the directions lying in heavy intervals at scale `r` carry at most
`collision / λ`. -/
theorem heavy_weight_le {α : Type*} (D : Finset α) (θ : α → ℝ) (ν : α → ℝ)
    (hν : ∀ a ∈ D, 0 ≤ ν a) (r lam : ℝ) (hlam : 0 < lam) :
    ∑ a ∈ D.filter (fun a => lam < ivWeight D θ ν r (ival r (θ a))), ν a ≤
      collision D θ ν r / lam := by
  set N := D.image (fun a => ival r (θ a))
  -- group by intervals
  have hgroup : ∑ a ∈ D.filter (fun a => lam < ivWeight D θ ν r (ival r (θ a))), ν a =
      ∑ n ∈ N.filter (fun n => lam < ivWeight D θ ν r n), ivWeight D θ ν r n := by
    have h1 : ∑ a ∈ D.filter (fun a => lam < ivWeight D θ ν r (ival r (θ a))), ν a =
        ∑ n ∈ N, ∑ a ∈ (D.filter (fun a => lam < ivWeight D θ ν r (ival r (θ a)))).filter
          (fun a => ival r (θ a) = n), ν a :=
      (sum_fiberwise_of_maps_to (t := N) (g := fun a => ival r (θ a))
        (fun a ha => mem_image.mpr ⟨a, (mem_filter.mp ha).1, rfl⟩) ν).symm
    have h2 : ∀ n ∈ N, ∑ a ∈ (D.filter (fun a => lam < ivWeight D θ ν r (ival r (θ a)))).filter
          (fun a => ival r (θ a) = n), ν a =
        if lam < ivWeight D θ ν r n then ivWeight D θ ν r n else 0 := by
      intro n _
      rw [filter_filter, sum_filter]
      split_ifs with h
      · rw [ivWeight, sum_filter]
        apply sum_congr rfl
        intro a _
        by_cases hn : ival r (θ a) = n
        · have hc : lam < ivWeight D θ ν r (ival r (θ a)) ∧ ival r (θ a) = n :=
            ⟨by rw [hn]; exact h, hn⟩
          rw [if_pos hc, if_pos hn]
        · simp [hn]
      · apply sum_eq_zero
        intro a _
        have : ¬ (lam < ivWeight D θ ν r (ival r (θ a)) ∧ ival r (θ a) = n) := by
          rintro ⟨hP, hn⟩
          rw [hn] at hP
          exact h hP
        simp [this]
    rw [h1, sum_congr rfl h2, sum_filter]
  rw [hgroup, le_div_iff₀ hlam]
  unfold collision
  calc (∑ n ∈ N.filter (fun n => lam < ivWeight D θ ν r n), ivWeight D θ ν r n) * lam
      ≤ ∑ n ∈ N.filter (fun n => lam < ivWeight D θ ν r n), (ivWeight D θ ν r n) ^ 2 := by
        rw [sum_mul]
        apply sum_le_sum
        intro n hn
        have h1 := (mem_filter.mp hn).2
        have h0 : 0 ≤ ivWeight D θ ν r n := by
          unfold ivWeight; exact sum_nonneg (fun a ha => hν a (mem_filter.mp ha).1)
        nlinarith
    _ ≤ ∑ n ∈ N, (ivWeight D θ ν r n) ^ 2 := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro n _ _; positivity

/-- Directions that are light at every grid scale carry all but `∑ⱼ c j / λ j` of the
weight. -/
theorem chebyshev_light_part {α : Type*} (D : Finset α) (θ : α → ℝ) (ν : α → ℝ)
    (hν : ∀ a ∈ D, 0 ≤ ν a) (J : Finset ℕ) (r c lam : ℕ → ℝ)
    (hlam : ∀ j ∈ J, 0 < lam j) (hcoll : ∀ j ∈ J, collision D θ ν (r j) ≤ c j) :
    ∑ a ∈ D, ν a - ∑ j ∈ J, c j / lam j ≤
      ∑ a ∈ D.filter (fun a => ∀ j ∈ J, ivWeight D θ ν (r j) (ival (r j) (θ a)) ≤ lam j),
        ν a := by
  classical
  set G := D.filter (fun a => ∀ j ∈ J, ivWeight D θ ν (r j) (ival (r j) (θ a)) ≤ lam j)
  set H : ℕ → Finset α := fun j =>
    D.filter (fun a => lam j < ivWeight D θ ν (r j) (ival (r j) (θ a)))
  have hcover : D ⊆ G ∪ J.biUnion H := by
    intro a ha
    by_cases hg : ∀ j ∈ J, ivWeight D θ ν (r j) (ival (r j) (θ a)) ≤ lam j
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, hg⟩)
    · push Not at hg
      obtain ⟨j, hj, hlt⟩ := hg
      exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨ha, hlt⟩⟩)
  have hsplit : ∑ a ∈ D, ν a ≤ ∑ a ∈ G, ν a + ∑ j ∈ J, ∑ a ∈ H j, ν a := by
    calc ∑ a ∈ D, ν a ≤ ∑ a ∈ G ∪ J.biUnion H, ν a := by
          apply sum_le_sum_of_subset_of_nonneg hcover
          intro a ha _
          rcases mem_union.mp ha with h | h
          · exact hν a (mem_filter.mp h).1
          · obtain ⟨j, _, hj⟩ := mem_biUnion.mp h; exact hν a (mem_filter.mp hj).1
      _ ≤ ∑ a ∈ G, ν a + ∑ a ∈ J.biUnion H, ν a := by
          apply sum_union_le_of_nonneg
          intro a ha
          rcases mem_union.mp ha with h | h
          · exact hν a (mem_filter.mp h).1
          · obtain ⟨j, _, hj⟩ := mem_biUnion.mp h; exact hν a (mem_filter.mp hj).1
      _ ≤ ∑ a ∈ G, ν a + ∑ j ∈ J, ∑ a ∈ H j, ν a := by
          have := sum_biUnion_le_of_nonneg J H (fun a => if a ∈ D then ν a else 0)
            (fun a => by split_ifs with h; exact hν a h; exact le_rfl)
          have e1 : ∑ a ∈ J.biUnion H, ν a =
              ∑ a ∈ J.biUnion H, (if a ∈ D then ν a else 0) := by
            apply sum_congr rfl; intro a ha
            obtain ⟨j, _, hj⟩ := mem_biUnion.mp ha
            simp [(mem_filter.mp hj).1]
          have e2 : ∀ j ∈ J, ∑ a ∈ H j, (if a ∈ D then ν a else 0) = ∑ a ∈ H j, ν a := by
            intro j _; apply sum_congr rfl; intro a ha; simp [(mem_filter.mp ha).1]
          rw [e1]
          rw [sum_congr rfl e2] at this
          linarith
  have hH : ∀ j ∈ J, ∑ a ∈ H j, ν a ≤ c j / lam j := by
    intro j hj
    exact (heavy_weight_le D θ ν hν (r j) (lam j) (hlam j hj)).trans
      (div_le_div_of_nonneg_right (hcoll j hj) (hlam j hj).le)
  have := sum_le_sum hH
  linarith

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush

open Finset

/-- A weight between `w₀ > 0` and `1` has a dyadic level carrying a
`1/(|log₂ w₀| + 1)` share of its mass. -/
theorem heavy_dyadic_class {α : Type*} (D : Finset α) (w : α → ℝ) {w0 : ℝ} (hw0 : 0 < w0)
    (hw01 : w0 ≤ 1) (hw : ∀ a ∈ D, w0 ≤ w a ∧ w a ≤ 1) :
    ∃ k : ℤ, (∑ a ∈ D, w a) ≤
      (((Int.log 2 w0).natAbs + 1 : ℕ) : ℝ) *
        ∑ a ∈ D.filter (fun a => Int.log 2 (w a) = k), w a := by
  set L := Finset.Icc (Int.log 2 w0) 0
  have hmaps : ∀ a ∈ D, Int.log 2 (w a) ∈ L := by
    intro a ha
    have h1 := (hw a ha).1
    have h2 := (hw a ha).2
    refine Finset.mem_Icc.mpr ⟨Int.log_mono_right hw0 h1, ?_⟩
    have := Int.log_mono_right (b := 2) (lt_of_lt_of_le hw0 h1) h2
    simpa using this
  have hlog0 : Int.log 2 w0 ≤ 0 := by
    have := Int.log_mono_right (b := 2) hw0 hw01
    simpa using this
  have hLcard : L.card = (Int.log 2 w0).natAbs + 1 := by
    simp only [L, Int.card_Icc]
    omega
  have hsum : ∑ a ∈ D, w a = ∑ k ∈ L, ∑ a ∈ D.filter (fun a => Int.log 2 (w a) = k), w a :=
    (sum_fiberwise_of_maps_to hmaps w).symm
  by_contra hno
  push Not at hno
  have hlt : ∑ k ∈ L, (((Int.log 2 w0).natAbs + 1 : ℕ) : ℝ) *
      ∑ a ∈ D.filter (fun a => Int.log 2 (w a) = k), w a < ∑ _k ∈ L, ∑ a ∈ D, w a := by
    apply sum_lt_sum_of_nonempty
    · exact ⟨0, Finset.mem_Icc.mpr ⟨hlog0, le_rfl⟩⟩
    · intro k _; exact hno k
  rw [← mul_sum, ← hsum, sum_const, hLcard, nsmul_eq_mul] at hlt
  linarith

/-- Counting measure of a dyadic class against the weight: a set `S` meets the class
in at most `2 #C (∑_S w) / (∑_C w)` elements. -/
theorem class_count_le {α : Type*} [DecidableEq α] (C S : Finset α) (w : α → ℝ) (k : ℤ)
    (hC : ∀ a ∈ C, (2 : ℝ) ^ k ≤ w a ∧ w a < 2 ^ (k + 1)) (hS : ∀ a ∈ S, 0 ≤ w a) :
    ((C ∩ S).card : ℝ) * (∑ a ∈ C, w a) ≤ 2 * C.card * ∑ a ∈ S, w a := by
  have h2k : (0 : ℝ) < 2 ^ k := zpow_pos (by norm_num) k
  have hlow : ((C ∩ S).card : ℝ) * 2 ^ k ≤ ∑ a ∈ S, w a := by
    calc ((C ∩ S).card : ℝ) * 2 ^ k = ∑ _a ∈ C ∩ S, (2 : ℝ) ^ k := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ C ∩ S, w a := sum_le_sum (fun a ha => (hC a (mem_inter.mp ha).1).1)
      _ ≤ ∑ a ∈ S, w a := by
          apply sum_le_sum_of_subset_of_nonneg inter_subset_right
          intro a ha _; exact hS a ha
  have hup : ∑ a ∈ C, w a ≤ (C.card : ℝ) * 2 ^ (k + 1) := by
    calc ∑ a ∈ C, w a ≤ ∑ _a ∈ C, (2 : ℝ) ^ (k + 1) :=
          sum_le_sum (fun a ha => (hC a ha).2.le)
      _ = (C.card : ℝ) * 2 ^ (k + 1) := by rw [sum_const, nsmul_eq_mul]
  have hpow : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
  have hcard0 : (0 : ℝ) ≤ ((C ∩ S).card : ℝ) := Nat.cast_nonneg _
  calc ((C ∩ S).card : ℝ) * (∑ a ∈ C, w a)
      ≤ ((C ∩ S).card : ℝ) * ((C.card : ℝ) * 2 ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hup hcard0
    _ = 2 * C.card * (((C ∩ S).card : ℝ) * 2 ^ k) := by rw [hpow]; ring
    _ ≤ 2 * C.card * ∑ a ∈ S, w a := by
        apply mul_le_mul_of_nonneg_left hlow; positivity

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush
