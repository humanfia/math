import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Conditioning
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/HeavyRemoval.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0618; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).

set_option linter.unusedSectionVars false

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain

open scoped BigOperators

section Counts

variable {X Y K I : Type*} [DecidableEq X] [DecidableEq Y]
  [DecidableEq K] [DecidableEq I]

/-- Summing original tag counts over a set of labels counts actual incidences. -/
theorem sum_tagCount_on (P : Finset X) (T : X → Finset Y) (p : Y → K) (J : Finset K) :
    ∑ k ∈ J, tagCount P T p k = ∑ x ∈ P, (((T x).filter (fun l => p l ∈ J)).card : ℝ) := by
  classical
  unfold tagCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter (T x) J p

theorem heavy_tag_mass_eq_count {P : Finset X} {m : ℕ} {T : X → Finset Y}
    (p : Y → K) (θ : ℝ) :
    (∑ k ∈ ((P.biUnion T).image p).filter (fun k => θ ≤ tagMass P m T p k),
      tagMass P m T p k) =
    (∑ x ∈ P, (((T x).filter (fun l => θ ≤ tagMass P m T p (p l))).card : ℝ)) /
      ((P.card : ℝ) * m) := by
  classical
  unfold tagMass
  rw [← Finset.sum_div, sum_tagCount_on]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  apply congrArg Finset.card
  ext l
  simp only [Finset.mem_filter]
  constructor
  · exact fun hl => ⟨hl.1, hl.2.2⟩
  · intro hl
    exact ⟨hl.1, Finset.mem_image.mpr
      ⟨l, Finset.mem_biUnion.mpr ⟨x, hx, hl.1⟩, rfl⟩, hl.2⟩

/-- Total original incidences removed by the cellwise heavy-atom deletion. -/
noncomputable def removedCount (P : Finset X) (m : ℕ) (T : X → Finset Y)
    (p : Y → K) (q : X → I) (θ : ℝ) : ℝ :=
  ∑ x ∈ P, (((T x).filter (fun l =>
    θ ≤ tagMass (P.filter (fun y => q y = q x)) m T p (p l))).card : ℝ)

theorem conditionalHeavyMass_eq_removedCount {P : Finset X} {m : ℕ}
    (T : X → Finset Y) (p : Y → K) (q : X → I) (θ : ℝ)
    (hP : P.Nonempty) (hm : 0 < m) :
    conditionalHeavyMass P m T p q θ = removedCount P m T p q θ / ((P.card : ℝ) * m) := by
  classical
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  unfold conditionalHeavyMass removedCount
  simp_rw [heavy_tag_mass_eq_count p θ]
  have hterm (i : I) (hi : i ∈ P.image q) :
      (((P.filter (fun x => q x = i)).card : ℝ) / P.card) *
        ((∑ x ∈ P.filter (fun x => q x = i), (((T x).filter (fun l =>
          θ ≤ tagMass (P.filter (fun y => q y = i)) m T p (p l))).card : ℝ)) /
          (((P.filter (fun x => q x = i)).card : ℝ) * m)) =
      (∑ x ∈ P.filter (fun x => q x = i), (((T x).filter (fun l =>
        θ ≤ tagMass (P.filter (fun y => q y = q x)) m T p (p l))).card : ℝ)) /
          ((P.card : ℝ) * m) := by
    have hipos : 0 < ((P.filter (fun x => q x = i)).card : ℝ) :=
      Nat.cast_pos.mpr (cell_nonempty hi).card_pos
    have heq : (∑ x ∈ P.filter (fun x => q x = i), (((T x).filter (fun l =>
        θ ≤ tagMass (P.filter (fun y => q y = q x)) m T p (p l))).card : ℝ)) =
      ∑ x ∈ P.filter (fun x => q x = i), (((T x).filter (fun l =>
        θ ≤ tagMass (P.filter (fun y => q y = i)) m T p (p l))).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    rw [heq]
    field_simp
  simp_rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_div]
  congr 1
  exact Finset.sum_fiberwise_of_maps_to
    (s := P) (t := P.image q) (g := q)
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩) _

/-- The small conditional collision controls the number of deleted ORIGINAL
incidences, with their original uniform row weights. -/
theorem removedCount_le {P : Finset X} {m : ℕ} (T : X → Finset Y)
    (p : Y → K) (q : X → I) {θ : ℝ} (hθ : 0 < θ)
    (hP : P.Nonempty) (hm : 0 < m) :
    removedCount P m T p q θ ≤
      (conditionalCollision P m T p q / θ) * ((P.card : ℝ) * m) := by
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  apply (div_le_iff₀ (mul_pos hPpos hmpos)).mp
  rw [← conditionalHeavyMass_eq_removedCount T p q θ hP hm]
  exact conditionalHeavyMass_le p q hθ

end Counts

section SeveralScales

variable {X Y K I J : Type*} [DecidableEq X] [DecidableEq Y]
  [DecidableEq K] [DecidableEq I] [DecidableEq J]

/-- Delete the heavy angular atoms at every member of one finite scale grid.
The thresholds always refer to the ORIGINAL conditional incidence laws. -/
noncomputable def trimHeavy (P : Finset X) (m : ℕ) (T : X → Finset Y)
    (p : J → Y → K) (q : J → X → I) (θ : J → ℝ) (S : Finset J) (x : X) : Finset Y :=
  (T x).filter (fun l => ∀ j ∈ S,
    tagMass (P.filter (fun y => q j y = q j x)) m T (p j) (p j l) < θ j)

theorem trimHeavy_subset (P : Finset X) (m : ℕ) (T : X → Finset Y)
    (p : J → Y → K) (q : J → X → I) (θ : J → ℝ) (S : Finset J) (x : X) :
    trimHeavy P m T p q θ S x ⊆ T x := Finset.filter_subset _ _

theorem trimHeavy_removed_le {P : Finset X} {m : ℕ} (T : X → Finset Y)
    (p : J → Y → K) (q : J → X → I) (θ : J → ℝ) (S : Finset J)
    (hP : P.Nonempty) (hm : 0 < m) (hθ : ∀ j ∈ S, 0 < θ j) :
    (∑ x ∈ P, (((T x) \ trimHeavy P m T p q θ S x).card : ℝ)) ≤
      (∑ j ∈ S, conditionalCollision P m T (p j) (q j) / θ j) * ((P.card : ℝ) * m) := by
  classical
  have hrow (x : X) : (T x) \ trimHeavy P m T p q θ S x =
      S.biUnion (fun j => (T x).filter (fun l =>
        θ j ≤ tagMass (P.filter (fun y => q j y = q j x)) m T (p j) (p j l))) := by
    ext l
    simp only [Finset.mem_sdiff, trimHeavy, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hl, h⟩
      have hbad : ¬ ∀ j ∈ S,
          tagMass (P.filter (fun y => q j y = q j x)) m T (p j) (p j l) < θ j := by
        exact fun hall => h ⟨hl, hall⟩
      push Not at hbad
      obtain ⟨j, hj, hbad⟩ := hbad
      exact ⟨j, hj, hl, hbad⟩
    · rintro ⟨j, hj, hl, hbad⟩
      exact ⟨hl, fun h => (not_lt_of_ge hbad) (h.2 j hj)⟩
  calc
    _ ≤ ∑ x ∈ P, ∑ j ∈ S, (((T x).filter (fun l =>
        θ j ≤ tagMass (P.filter (fun y => q j y = q j x)) m T (p j) (p j l))).card : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [hrow x]
      exact_mod_cast Finset.card_biUnion_le
    _ = ∑ j ∈ S, removedCount P m T (p j) (q j) (θ j) := Finset.sum_comm
    _ ≤ ∑ j ∈ S, (conditionalCollision P m T (p j) (q j) / θ j) *
        ((P.card : ℝ) * m) :=
      Finset.sum_le_sum (fun j hj => removedCount_le T (p j) (q j) (hθ j hj) hP hm)
    _ = _ := (Finset.sum_mul ..).symm

end SeveralScales

section RowRetention

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- A small original incidence deletion leaves many points whose actual rows
retain at least half the original common population. -/
theorem retain_half_rows (P : Finset X) (T V : X → Finset Y) {m : ℕ} {δ : ℝ}
    (hcard : ∀ x ∈ P, (T x).card = m) (hm : 0 < m)
    (hsub : ∀ x ∈ P, V x ⊆ T x)
    (hremoved : (∑ x ∈ P, (((T x) \ V x).card : ℝ)) ≤ δ * P.card * m) :
    ∃ Q ⊆ P, (1 - 2 * δ) * (P.card : ℝ) ≤ Q.card ∧
      ∀ x ∈ Q, (m : ℝ) / 2 ≤ (V x).card := by
  classical
  let Q := P.filter (fun x => (m : ℝ) / 2 ≤ (V x).card)
  let B := P.filter (fun x => ((V x).card : ℝ) < m / 2)
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpartition : (Q.card : ℝ) + B.card = P.card := by
    exact_mod_cast (by simpa only [not_le] using
      P.card_filter_add_card_filter_not (fun x => (m : ℝ) / 2 ≤ (V x).card))
  have hbad : (m : ℝ) / 2 * B.card ≤ ∑ x ∈ P, (((T x) \ V x).card : ℝ) := by
    calc
      _ = ∑ x ∈ P, if ((V x).card : ℝ) < m / 2 then (m : ℝ) / 2 else 0 := by
        rw [← Finset.sum_filter]
        simp only [B, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        split_ifs with hxV
        · have hcount : (((T x) \ V x).card : ℝ) + (V x).card = m := by
            exact_mod_cast (Finset.card_sdiff_add_card_eq_card (hsub x hx)).trans (hcard x hx)
          linarith
        · exact Nat.cast_nonneg _
  have hb : (B.card : ℝ) ≤ 2 * δ * P.card := by
    apply (mul_le_mul_iff_left₀ hmpos).mp
    nlinarith [hbad.trans hremoved]
  refine ⟨Q, Finset.filter_subset _ _, ?_, fun x hx => (Finset.mem_filter.mp hx).2⟩
  nlinarith

end RowRetention

section RetainedSystem

variable {X Y K I J : Type*} [DecidableEq X] [DecidableEq Y]
  [DecidableEq K] [DecidableEq I] [DecidableEq J]

/-- The multiscale collision budget produces actual retained points and rows.
Every surviving incidence avoids all the original heavy conditional atoms. -/
theorem exists_trimHeavy_rows (P : Finset X) (m : ℕ) (T : X → Finset Y)
    (p : J → Y → K) (q : J → X → I) (θ : J → ℝ) (S : Finset J)
    (hP : P.Nonempty) (hm : 0 < m) (hcard : ∀ x ∈ P, (T x).card = m)
    (hθ : ∀ j ∈ S, 0 < θ j) {δ : ℝ} (hδ : δ < 1 / 2)
    (hbudget : (∑ j ∈ S, conditionalCollision P m T (p j) (q j) / θ j) ≤ δ) :
    ∃ Q ⊆ P, Q.Nonempty ∧ (1 - 2 * δ) * (P.card : ℝ) ≤ Q.card ∧
      ∀ x ∈ Q, trimHeavy P m T p q θ S x ⊆ T x ∧
        (m : ℝ) / 2 ≤ (trimHeavy P m T p q θ S x).card ∧
        ∀ l ∈ trimHeavy P m T p q θ S x, ∀ j ∈ S,
          tagMass (P.filter (fun y => q j y = q j x)) m T (p j) (p j l) < θ j := by
  have hremoved := (trimHeavy_removed_le T p q θ S hP hm hθ).trans
    (mul_le_mul_of_nonneg_right hbudget (show 0 ≤ (P.card : ℝ) * m by positivity))
  obtain ⟨Q, hQP, hQret, hVret⟩ := retain_half_rows P T (trimHeavy P m T p q θ S)
    hcard hm (fun x _ => trimHeavy_subset P m T p q θ S x)
    (by simpa only [mul_assoc] using hremoved)
  have hQpos : 0 < (Q.card : ℝ) := lt_of_lt_of_le
    (mul_pos (show 0 < 1 - 2 * δ by linarith) (Nat.cast_pos.mpr hP.card_pos)) hQret
  refine ⟨Q, hQP, Finset.card_pos.mp (Nat.cast_pos.mp hQpos), hQret, ?_⟩
  intro x hx
  exact ⟨trimHeavy_subset P m T p q θ S x, hVret x hx,
    fun l hl => (Finset.mem_filter.mp hl).2⟩

theorem tagCount_mono_system {P Q : Finset X} {T U : X → Finset Y}
    (p : Y → K) (hQP : Q ⊆ P) (hUT : ∀ x ∈ Q, U x ⊆ T x) (k : K) :
    tagCount Q U p k ≤ tagCount P T p k := by
  unfold tagCount
  calc
    _ ≤ ∑ x ∈ Q, (((T x).filter (fun l => p l = k)).card : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      exact Nat.cast_le.mpr (Finset.card_le_card
        (Finset.filter_subset_filter _ (hUT x hx)))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hQP (fun _ _ _ => Nat.cast_nonneg _)

/-- Restriction changes any original angular atom by at most the inverse
retained incidence population. The same lemma applies separately in a cell. -/
theorem tagMass_le_of_retention {P Q : Finset X} {m n : ℕ} {T U : X → Finset Y}
    (p : Y → K) (hQP : Q ⊆ P) (hUT : ∀ x ∈ Q, U x ⊆ T x)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hm : 0 < m) (hn : 0 < n)
    {τ : ℝ} (hτ : 0 < τ) (hret : τ * ((P.card : ℝ) * m) ≤ (Q.card : ℝ) * n) (k : K) :
    tagMass Q n U p k ≤ tagMass P m T p k / τ := by
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hQpos : 0 < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold tagMass
  calc
    _ ≤ tagCount P T p k / ((Q.card : ℝ) * n) :=
      div_le_div_of_nonneg_right (tagCount_mono_system p hQP hUT k) (by positivity)
    _ ≤ tagCount P T p k / (τ * ((P.card : ℝ) * m)) :=
      div_le_div_of_nonneg_left (tagCount_nonneg P T p k) (by positivity) hret
    _ = _ := by field_simp

end RetainedSystem

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain
