import Submission.Obl.FixedPriceModels.PermutationCounts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Bounds for finitely many prescribed entries of independent permutations. -/

namespace Submission.Obl.FixedPriceModels

open scoped BigOperators

lemma descFactorial_lower (n t r : ℕ) (hr : r ≤ t) :
    ((n - t : ℕ) : ℝ) ^ r ≤ (n.descFactorial r : ℝ) := by
  exact_mod_cast (le_trans (Nat.pow_le_pow_left (show n - t ≤ n + 1 - r by omega) r)
    (Nat.pow_sub_le_descFactorial n r))

lemma probability_constraints_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n t : ℕ} (l : Fin t → ι) (s d : Fin t → Fin n)
    (hinj : Function.Injective (fun j => (l j, s j))) (hnt : t < n) :
    probability (fun p : ι → Equiv.Perm (Fin n) => ∀ j, p (l j) (s j) = d j) ≤
      (1 / ((n - t : ℕ) : ℝ)) ^ t := by
  classical
  by_cases hex : ∃ p : ι → Equiv.Perm (Fin n), ∀ j, p (l j) (s j) = d j
  · obtain ⟨p₀, hp₀⟩ := hex
    let S : ι → Finset (Fin n) := fun i =>
      (Finset.univ.filter (fun j => l j = i)).image s
    have hS (i : ι) : (S i).card = (Finset.univ.filter (fun j => l j = i)).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      apply hinj
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Prod.ext (ha'.trans hb'.symm) hab
    have hsum : ∑ i, (S i).card = t := by
      simp_rw [hS]
      simpa using (Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ : Finset (Fin t)) (Finset.univ : Finset ι) l)
    have hSt (i : ι) : (S i).card ≤ t := by
      rw [hS]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hevent (p : ι → Equiv.Perm (Fin n)) :
        (∀ j, p (l j) (s j) = d j) ↔
          ∀ i, (Function.Embedding.subtype (fun v => v ∈ S i)).trans (p i).toEmbedding =
            (Function.Embedding.subtype (fun v => v ∈ S i)).trans (p₀ i).toEmbedding := by
      constructor
      · intro h i
        apply Function.Embedding.ext
        intro x
        obtain ⟨j, hj, hx⟩ := Finset.mem_image.mp x.property
        have hji := (Finset.mem_filter.mp hj).2
        change p i x = p₀ i x
        rw [← hx, ← hji, h j, hp₀ j]
      · intro h j
        have hmem : s j ∈ S (l j) := Finset.mem_image.mpr ⟨j, by simp, rfl⟩
        have hj := congrArg (fun e : (S (l j)) ↪ Fin n => e ⟨s j, hmem⟩) (h (l j))
        exact hj.trans (hp₀ j)
    rw [probability_congr hevent,
      probability_forall_pi (fun i (q : Equiv.Perm (Fin n)) =>
        (Function.Embedding.subtype (fun v => v ∈ S i)).trans q.toEmbedding =
          (Function.Embedding.subtype (fun v => v ∈ S i)).trans (p₀ i).toEmbedding)]
    simp_rw [probability_restriction_eq, Fintype.card_fin, Fintype.card_coe]
    calc
      (∏ i, 1 / (n.descFactorial (S i).card : ℝ)) ≤
          ∏ i, (1 / ((n - t : ℕ) : ℝ)) ^ (S i).card := by
        apply Finset.prod_le_prod₀
        · intros; positivity
        · intro i hi
          rw [one_div_pow]
          apply one_div_le_one_div_of_le
          · exact pow_pos (by exact_mod_cast (show 0 < n - t by omega)) _
          · exact descFactorial_lower n t (S i).card (hSt i)
      _ = (1 / ((n - t : ℕ) : ℝ)) ^ t := by
        rw [Finset.prod_pow_eq_pow_sum, hsum]
  · have hz : probability (fun p : ι → Equiv.Perm (Fin n) =>
        ∀ j, p (l j) (s j) = d j) = 0 := by
      unfold probability
      apply Finset.expect_eq_zero
      intro p hp
      rw [if_neg (fun h => hex ⟨p, h⟩)]
    rw [hz]
    positivity

end Submission.Obl.FixedPriceModels
