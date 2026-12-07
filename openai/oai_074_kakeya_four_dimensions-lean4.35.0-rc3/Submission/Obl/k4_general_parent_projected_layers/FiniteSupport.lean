import Submission.Obl.k4_horizontal_supercritical_three_projections.Parent.Grid

namespace Submission.Obl.k4_general_parent_projected_layers

open Set MeasureTheory
open Submission.Obl.k4_horizontal_supercritical_three_projections.Parent

noncomputable section

/-- Finitely many branches with bounded signal oscillation in each scalar cell
provide a finite terminal support table. No probability law is renormalized. -/
theorem finite_support_of_branch_oscillation {Ω Z : Type*} [DecidableEq Z]
    (E : Set Ω) (cell : Ω → Z) (value : Ω → ℝ) {r : ℕ}
    (branch : Ω → Fin r) (Q : Finset Z) {a H : ℝ} (ha : 0 < a) (hH : 0 ≤ H)
    (hosc : ∀ p ∈ E, ∀ q ∈ E, cell p = cell q → branch p = branch q →
      |value p - value q| ≤ H * a) :
    ∃ F : Finset (Z × ℤ), (F.card : ℝ) ≤ (Q.card : ℝ) * r * (2 * H + 5) ∧
      ∀ p ∈ E, cell p ∈ Q → (cell p, ⌊value p / a⌋) ∈ F := by
  classical
  have hlocal (z : Z) (i : Fin r) : ∃ J : Finset ℤ,
      (J.card : ℝ) ≤ 2 * H + 5 ∧
      ∀ p ∈ E, cell p = z → branch p = i → ⌊value p / a⌋ ∈ J := by
    by_cases hne : ∃ p ∈ E, cell p = z ∧ branch p = i
    · obtain ⟨p₀, hp₀, hz₀, hi₀⟩ := hne
      refine ⟨intervalBins a (value p₀) (H * a), ?_, ?_⟩
      · have H' := card_intervalBins ha (mul_nonneg hH ha.le) (value p₀)
        have heq : 2 * (H * a) / a + 5 = 2 * H + 5 := by field_simp <;> ring
        simpa only [heq] using H'
      · intro p hp hz hi
        apply mem_intervalBins ha
        exact hosc p hp p₀ hp₀ (hz.trans hz₀.symm) (hi.trans hi₀.symm)
    · refine ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; linarith, ?_⟩
      intro p hp hz hi
      exact (hne ⟨p, hp, hz, hi⟩).elim
  choose J hJ hcover using hlocal
  let bins (z : Z) := Finset.univ.biUnion (J z)
  let F := Q.biUnion fun z => (bins z).image fun j => (z, j)
  have hbins (z : Z) : ((bins z).card : ℝ) ≤ r * (2 * H + 5) := by
    calc
      _ ≤ ∑ i : Fin r, ((J z i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin r, (2 * H + 5) := Finset.sum_le_sum fun i _ => hJ z i
      _ = _ := by simp [mul_add]
  refine ⟨F, ?_, ?_⟩
  · calc
      _ ≤ ∑ z ∈ Q, (((bins z).image fun j => (z, j)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ z ∈ Q, ((bins z).card : ℝ) := by
        apply Finset.sum_le_sum
        intro z _
        exact_mod_cast Finset.card_image_le
      _ ≤ ∑ _z ∈ Q, (r * (2 * H + 5)) := Finset.sum_le_sum fun z _ => hbins z
      _ = _ := by simp; ring
  · intro p hp hQ
    refine Finset.mem_biUnion.mpr ⟨cell p, hQ, Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩
    exact Finset.mem_biUnion.mpr ⟨branch p, Finset.mem_univ _, hcover _ _ p hp rfl rfl⟩

/-- Version indexed by original branch sets, allowing a point to occur in
more than one supplied branch set. -/
theorem finite_support_of_sets_oscillation {Ω Z : Type*} [DecidableEq Z] {r : ℕ}
    (E : Fin r → Set Ω) (cell : Ω → Z) (value : Ω → ℝ) (Q : Finset Z)
    {a H : ℝ} (ha : 0 < a) (hH : 0 ≤ H)
    (hosc : ∀ i p, p ∈ E i → ∀ q, q ∈ E i → cell p = cell q →
      |value p - value q| ≤ H * a) :
    ∃ F : Finset (Z × ℤ), (F.card : ℝ) ≤ (Q.card : ℝ) * r * (2 * H + 5) ∧
      ∀ i p, p ∈ E i → cell p ∈ Q → (cell p, ⌊value p / a⌋) ∈ F := by
  obtain ⟨F, hcard, hmem⟩ := finite_support_of_branch_oscillation
    {p : Fin r × Ω | p.2 ∈ E p.1} (fun p => cell p.2) (fun p => value p.2)
    Prod.fst Q ha hH (by
      rintro ⟨i, p⟩ hp ⟨j, q⟩ hq hcell hbranch
      change i = j at hbranch
      subst j
      exact hosc i p hp q hq hcell)
  exact ⟨F, hcard, fun i p hp hQ => hmem (i, p) hp hQ⟩

/-- The weighted support of the union of true-entry contributions is bounded
by the sum of their original contributions. -/
theorem weighted_support_union {I G Z : Type*} [DecidableEq Z] [Fintype G]
    (S : Finset I) (F : I → G → Finset Z) (w : G → ℝ) (hw : ∀ g, 0 ≤ w g) :
    (∑ g, w g * ((S.biUnion (fun i => F i g)).card : ℝ)) ≤
      ∑ i ∈ S, ∑ g, w g * ((F i g).card : ℝ) := by
  calc
    _ ≤ ∑ g, w g * ∑ i ∈ S, ((F i g).card : ℝ) := by
      apply Finset.sum_le_sum
      intro g _
      apply mul_le_mul_of_nonneg_left _ (hw g)
      exact_mod_cast Finset.card_biUnion_le
    _ = ∑ g, ∑ i ∈ S, w g * ((F i g).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro g _
      exact Finset.mul_sum _ _ _
    _ = _ := Finset.sum_comm

/-- A global weighted support budget deletes only a small amount of original
prior when groups with excessive support relative to that prior are removed. -/
theorem oversized_support_prior_bound {G : Type*} [Fintype G]
    (prior cost : G → ℝ) (_hprior : ∀ g, 0 ≤ prior g) (hcost : ∀ g, 0 ≤ cost g)
    {B H : ℝ} (hH : 0 < H) (hbudget : ∑ g, cost g ≤ B) :
    ∑ g ∈ Finset.univ.filter (fun g => H * prior g < cost g), prior g ≤ B / H := by
  classical
  apply (le_div_iff₀ hH).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ g ∈ Finset.univ.filter (fun g => H * prior g < cost g), cost g := by
      apply Finset.sum_le_sum
      intro g hg
      have hg' := (Finset.mem_filter.mp hg).2
      linarith
    _ ≤ ∑ g, cost g := Finset.sum_le_sum_of_subset_of_nonneg (by intro g _; simp)
      (fun g _ _ => hcost g)
    _ ≤ B := hbudget

/-- Charge a finite menu by its unchanged tags. Disjointness follows from the
fact that every member of a menu carries that menu's tag. -/
theorem tagged_menu_sum_bound {I J : Type*} [DecidableEq I] [DecidableEq J]
    (S : Finset I) (V : Finset J) (menu : J → Finset I) (tag : I → J)
    (weight : J → ℝ) (hw : ∀ j, 0 ≤ weight j) (cost : I → ℝ)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hS : S ⊆ V.biUnion menu)
    (htags : ∀ j ∈ V, ∀ i ∈ menu j, tag i = j)
    (hcard : ∀ j ∈ V, ((menu j).card : ℝ) ≤ C)
    (hcost : ∀ i ∈ S, cost i ≤ B) (hweights : ∑ j ∈ V, weight j ≤ 1) :
    ∑ i ∈ S, weight (tag i) * cost i ≤ B * C := by
  have hdisj : Set.PairwiseDisjoint (↑V : Set J) menu := by
    intro j hj j' hj' hne
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    exact hne ((htags j hj i hi).symm.trans (htags j' hj' i hi'))
  have hsum : ∑ i ∈ S, weight (tag i) ≤ C := by
    calc
      _ ≤ ∑ i ∈ V.biUnion menu, weight (tag i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => hw (tag i))
      _ = ∑ j ∈ V, ∑ i ∈ menu j, weight (tag i) := by
        rw [Finset.sum_biUnion hdisj]
      _ = ∑ j ∈ V, ((menu j).card : ℝ) * weight j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.sum_congr rfl (fun i hi => congrArg weight (htags j hj i hi)),
          Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ V, C * weight j := Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (hcard j hj) (hw j)
      _ = C * ∑ j ∈ V, weight j := (Finset.mul_sum _ _ _).symm
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hweights hC
      _ = C := mul_one C
  calc
    _ ≤ ∑ i ∈ S, weight (tag i) * B := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hcost i hi) (hw (tag i))
    _ = B * ∑ i ∈ S, weight (tag i) := by rw [← Finset.sum_mul]; ring
    _ ≤ B * C := mul_le_mul_of_nonneg_left hsum hB

end

end Submission.Obl.k4_general_parent_projected_layers
