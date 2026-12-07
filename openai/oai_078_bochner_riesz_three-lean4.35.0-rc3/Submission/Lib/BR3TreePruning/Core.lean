/-
Signed finite subtree pruning and controlled branching profiles.

Adapted from: here:o192
Own session x0732 proofs in WeightedPruning.lean (commit2b85af5) and
BranchingSchedule.lean, prepared for the common slope-thinning step.
-/

import Mathlib

namespace Submission.Lib.BR3TreePruning

open scoped BigOperators

/-- Keeping a prescribed number of the largest weights preserves at least
that fraction of their sum. The weights may have either sign. -/
theorem exists_subset_card_weight {X : Type*} [DecidableEq X]
    (S : Finset X) (w : X → ℝ) (k : ℕ) (hk : k ≤ S.card) :
    ∃ T ⊆ S, T.card = k ∧
      (k : ℝ) * (∑ x ∈ S, w x) ≤ (S.card : ℝ) * ∑ x ∈ T, w x := by
  classical
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
    by_cases hk0 : k = 0
    · exact ⟨∅, Finset.empty_subset _, by simp [hk0], by simp [hk0]⟩
    by_cases hkeq : k = S.card
    · exact ⟨S, Finset.Subset.refl _, hkeq.symm, by rw [hkeq]⟩
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha, hminimum⟩ := S.exists_max_image (fun x => -w x) hS
    have hmin : ∀ x ∈ S, w a ≤ w x := by
      intro x hx
      have hh := hminimum x hx
      linarith
    have hsmall : (S.erase a).card < S.card := Finset.card_erase_lt_of_mem ha
    have hkerase : k ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨T, hT, hcard, hsum⟩ := ih (S.erase a) (Finset.erase_ssubset ha) k hkerase
    have htotal : (S.card : ℝ) * w a ≤ ∑ x ∈ S, w x := by
      simpa using Finset.sum_le_sum (fun x hx => hmin x hx)
    have hsplit : (∑ x ∈ S.erase a, w x) + w a = ∑ x ∈ S, w x :=
      Finset.sum_erase_add _ _ ha
    have hNat : (0 : ℝ) < (S.erase a).card := Nat.cast_pos.mpr (by omega)
    have hcardS : (S.card : ℝ) = (S.erase a).card + 1 := by
      exact_mod_cast (Finset.card_erase_add_one ha).symm
    have hstep : ((S.erase a).card : ℝ) * (∑ x ∈ S, w x) ≤
        (S.card : ℝ) * (∑ x ∈ S.erase a, w x) := by
      rw [← hsplit, hcardS] at htotal ⊢
      nlinarith only [htotal]
    refine ⟨T, hT.trans (Finset.erase_subset _ _), hcard, ?_⟩
    have hstep' := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    have hsum' := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)
    apply (mul_le_mul_iff_of_pos_left hNat).mp
    nlinarith only [hstep', hsum']

/-- A finite rooted tree with the same number of children at each occupied
node of a level. The leaves can carry arbitrary real scores. -/
structure Regular {X Y : Type*} [DecidableEq Y]
    (n : ℕ) (q : ℕ → X → Y) (B : ℕ → ℕ) (S : Finset X) : Prop where
  root : ∀ x ∈ S, ∀ y ∈ S, q 0 x = q 0 y
  nested : ∀ k l : ℕ, k ≤ l → l ≤ n →
    ∀ x ∈ S, ∀ y ∈ S, q l x = q l y → q k x = q k y
  branch : ∀ k : ℕ, k < n → ∀ x ∈ S,
    ((S.filter (fun y => q k y = q k x)).image (q (k + 1))).card = B k

theorem Regular.child {X Y : Type*} [DecidableEq Y]
    {n : ℕ} {q : ℕ → X → Y} {B : ℕ → ℕ} {S : Finset X}
    (h : Regular (n + 1) q B S) (i : Y) :
    Regular n (fun k => q (k + 1)) (fun k => B (k + 1))
      (S.filter (fun x => q 1 x = i)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  · intro k l hkl hln x hx y hy heq
    exact h.nested (k + 1) (l + 1) (by omega) (by omega)
      x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 heq
  · intro k hk x hx
    have hxS := (Finset.mem_filter.mp hx).1
    have hxq := (Finset.mem_filter.mp hx).2
    have heq : (S.filter (fun y => q 1 y = i)).filter
        (fun y => q (k + 1) y = q (k + 1) x) =
        S.filter (fun y => q (k + 1) y = q (k + 1) x) := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · exact fun hh => ⟨hh.1.1, hh.2⟩
      · rintro ⟨hy, hyq⟩
        exact ⟨⟨hy, (h.nested 1 (k + 1) (by omega) (by omega)
          y hy x hxS hyq).trans hxq⟩, hyq⟩
    simpa only [heq, Nat.add_assoc] using h.branch (k + 1) (by omega) x hxS

/-- A prescribed smaller branching profile admits a subtree retaining its
uniform leaf fraction of any signed score. -/
theorem exists_regular_subtree {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (n : ℕ) (S : Finset X) (q : ℕ → X → Y) (B C : ℕ → ℕ) (w : X → ℝ)
    (hS : S.Nonempty) (hreg : Regular n q B S)
    (hC : ∀ k < n, 0 < C k ∧ C k ≤ B k) :
    ∃ T ⊆ S, T.Nonempty ∧ Regular n q C T ∧
      (∏ k ∈ Finset.range n, (C k : ℝ) / B k) * (∑ x ∈ S, w x) ≤
        ∑ x ∈ T, w x := by
  classical
  induction n generalizing S q B C with
  | zero =>
    refine ⟨S, Finset.Subset.refl _, hS, ⟨hreg.root, hreg.nested, ?_⟩, ?_⟩
    · intro k hk
      omega
    · simp
  | succ n ih =>
    let I := S.image (q 1)
    have hI : I.Nonempty := hS.image _
    have hIcard : I.card = B 0 := by
      obtain ⟨x, hx⟩ := hS
      have hroot : S.filter (fun y => q 0 y = q 0 x) = S := by
        apply Finset.filter_true_of_mem
        exact fun y hy => hreg.root y hy x hx
      simpa only [hroot] using hreg.branch 0 (by omega) x hx
    have hlocal : ∀ i : I, ∃ T ⊆ S.filter (fun x => q 1 x = i.1),
        T.Nonempty ∧ Regular n (fun k => q (k + 1)) (fun k => C (k + 1)) T ∧
          (∏ k ∈ Finset.range n, (C (k + 1) : ℝ) / B (k + 1)) *
            (∑ x ∈ S.filter (fun x => q 1 x = i.1), w x) ≤ ∑ x ∈ T, w x := by
      intro i
      have hi : (S.filter (fun x => q 1 x = i.1)).Nonempty := by
        obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp i.2
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩
      exact ih _ (fun k => q (k + 1)) (fun k => B (k + 1))
        (fun k => C (k + 1)) hi (hreg.child i.1)
        (fun k hk => hC (k + 1) (by omega))
    choose A hAS hAne hAreg hAscore using hlocal
    have hJsize : C 0 ≤ (Finset.univ : Finset I).card := by
      simpa only [Finset.card_univ, Fintype.card_coe, hIcard] using (hC 0 (by omega)).2
    obtain ⟨J, _, hJcard, hJscore⟩ := exists_subset_card_weight
      (Finset.univ : Finset I) (fun i => ∑ x ∈ A i, w x) (C 0) hJsize
    have hJne : J.Nonempty := Finset.card_pos.mp (by rw [hJcard]; exact (hC 0 (by omega)).1)
    let T := J.biUnion A
    have hTS : T ⊆ S := by
      intro x hx
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp (hAS i hxi)).1
    have hTne : T.Nonempty := by
      obtain ⟨i, hi⟩ := hJne
      obtain ⟨x, hx⟩ := hAne i
      exact ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩
    have hAq (i : I) {x : X} (hx : x ∈ A i) : q 1 x = i.1 :=
      (Finset.mem_filter.mp (hAS i hx)).2
    have hfiber (i : I) (hi : i ∈ J) : T.filter (fun x => q 1 x = i.1) = A i := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxT, hxq⟩ := Finset.mem_filter.mp hx
        obtain ⟨j, hj, hxA⟩ := Finset.mem_biUnion.mp hxT
        have hji : j = i := Subtype.ext ((hAq j hxA).symm.trans hxq)
        simpa only [hji] using hxA
      · intro hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, hx⟩, hAq i hx⟩
    have hTimage : T.image (q 1) = J.image Subtype.val := by
      ext i
      constructor
      · intro hi
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨j, hj, hxA⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_image.mpr ⟨j, hj, (hAq j hxA).symm⟩
      · intro hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨x, hx⟩ := hAne j
        exact Finset.mem_image.mpr ⟨x, Finset.mem_biUnion.mpr ⟨j, hj, hx⟩, hAq j hx⟩
    have hTreg : Regular (n + 1) q C T := by
      refine ⟨fun x hx y hy => hreg.root x (hTS hx) y (hTS hy),
        fun k l hkl hln x hx y hy => hreg.nested k l hkl hln x (hTS hx) y (hTS hy), ?_⟩
      intro k hk x hx
      cases k with
      | zero =>
        have hroot : T.filter (fun y => q 0 y = q 0 x) = T := by
          apply Finset.filter_true_of_mem
          exact fun y hy => hreg.root y (hTS hy) x (hTS hx)
        rw [hroot, hTimage, Finset.card_image_of_injective _ Subtype.val_injective, hJcard]
      | succ k =>
        obtain ⟨i, hi, hxA⟩ := Finset.mem_biUnion.mp hx
        have heq : T.filter (fun y => q (k + 1) y = q (k + 1) x) =
            (A i).filter (fun y => q (k + 1) y = q (k + 1) x) := by
          rw [← hfiber i hi]
          ext y
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hy, hyq⟩
            exact ⟨⟨hy, (hreg.nested 1 (k + 1) (by omega) (by omega)
              y (hTS hy) x (hTS hx) hyq).trans (hAq i hxA)⟩, hyq⟩
          · exact fun hh => ⟨hh.1.1, hh.2⟩
        simpa only [heq, Nat.add_assoc] using (hAreg i).branch k (by omega) x hxA
    have hAdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (A i) (A j) := by
      intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro x hxi hxj
      exact hij (Subtype.ext ((hAq i hxi).symm.trans (hAq j hxj)))
    have hsumT : ∑ x ∈ T, w x = ∑ i ∈ J, ∑ x ∈ A i, w x :=
      Finset.sum_biUnion hAdisj
    have hpartition : (∑ i : I, ∑ x ∈ S.filter (fun x => q 1 x = i.1), w x) =
        ∑ x ∈ S, w x := by
      rw [Finset.sum_coe_sort I (fun i : Y => ∑ x ∈ S.filter (fun x => q 1 x = i), w x)]
      exact Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem _ hx) _
    have hptail : 0 ≤ ∏ k ∈ Finset.range n, (C (k + 1) : ℝ) / B (k + 1) := by positivity
    have hBpos : (0 : ℝ) < B 0 := Nat.cast_pos.mpr (by have := hC 0 (by omega); omega)
    have havg : (C 0 : ℝ) / B 0 * (∑ i : I, ∑ x ∈ A i, w x) ≤
        ∑ i ∈ J, ∑ x ∈ A i, w x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hBpos]
      simpa only [Finset.card_univ, Fintype.card_coe, hIcard, mul_comm] using hJscore
    refine ⟨T, hTS, hTne, hTreg, ?_⟩
    rw [Finset.prod_range_succ', hsumT]
    calc
      _ = (C 0 : ℝ) / B 0 *
          ((∏ k ∈ Finset.range n, (C (k + 1) : ℝ) / B (k + 1)) * ∑ x ∈ S, w x) := by ring
      _ ≤ (C 0 : ℝ) / B 0 * (∑ i : I, ∑ x ∈ A i, w x) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← hpartition, Finset.mul_sum]
        exact Finset.sum_le_sum (fun i _ => hAscore i)
      _ ≤ _ := havg

/-- When the final partition separates the original leaves, the prescribed
branching profile determines the cardinality exactly. -/
theorem Regular.card {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {n : ℕ} {q : ℕ → X → Y} {B : ℕ → ℕ} {S : Finset X}
    (h : Regular n q B S) (hS : S.Nonempty)
    (hleaf : Set.InjOn (q n) (S : Set X)) :
    S.card = ∏ k ∈ Finset.range n, B k := by
  classical
  induction n generalizing S q B with
  | zero =>
    obtain ⟨x, hx⟩ := hS
    have hsingle : S = {x} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hx, fun y hy => hleaf hy hx (h.root y hy x hx)⟩
    simp [hsingle]
  | succ n ih =>
    let I := S.image (q 1)
    have hIcard : I.card = B 0 := by
      obtain ⟨x, hx⟩ := hS
      have hroot : S.filter (fun y => q 0 y = q 0 x) = S := by
        apply Finset.filter_true_of_mem
        exact fun y hy => h.root y hy x hx
      simpa only [hroot] using h.branch 0 (by omega) x hx
    have hchild : ∀ i ∈ I, (S.filter (fun x => q 1 x = i)).card =
        ∏ k ∈ Finset.range n, B (k + 1) := by
      intro i hi
      obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp hi
      apply ih (h.child i) ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩
      intro y hy z hz hyz
      exact hleaf (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hz).1 hyz
    calc
      S.card = ∑ i ∈ I, (S.filter (fun x => q 1 x = i)).card :=
        Finset.card_eq_sum_card_image _ _
      _ = I.card * ∏ k ∈ Finset.range n, B (k + 1) := by
        simp_rw [Finset.sum_congr rfl hchild]
        simp
      _ = _ := by rw [hIcard, Finset.prod_range_succ']; exact mul_comm _ _

/-- One signed-score inequality controls both retained mass and retained
cost, provided the selected population has an a priori mass cap. -/
theorem mass_and_cost_of_signed_score {A L p K a b : ℝ}
    (hA : 0 < A) (hL : 0 < L) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hscore : p * A / 2 ≤ a - (A / (2 * L)) * b)
    (hcap : a ≤ K * p * A) :
    p * A / 2 ≤ a ∧ b ≤ 2 * K * p * L := by
  have hθ : 0 < A / (2 * L) := by positivity
  have hmass : p * A / 2 ≤ a := by nlinarith [mul_nonneg hθ.le hb]
  refine ⟨hmass, ?_⟩
  apply (mul_le_mul_iff_of_pos_left hθ).mp
  calc
    _ ≤ K * p * A := by nlinarith [mul_nonneg hp hA.le]
    _ = (A / (2 * L)) * (2 * K * p * L) := by field_simp

end Submission.Lib.BR3TreePruning
