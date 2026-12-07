import Mathlib

open Polynomial
open scoped BigOperators
open Filter

noncomputable section

private def putnam_2022_b5_fiberCard {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (v : Ω → ℤ) (t : ℤ) : ℝ :=
  (((Finset.univ : Finset Ω).filter (fun x => v x = t)).card : ℝ)

private lemma putnam_2022_b5_fiberCard_eq_zero_of_not_mem_range
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (v : Ω → ℤ) {t : ℤ}
    (ht : t ∉ Finset.univ.image v) :
    putnam_2022_b5_fiberCard v t = 0 := by
  classical
  unfold putnam_2022_b5_fiberCard
  have h : (Finset.univ.filter (fun x : Ω => v x = t)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x _ hx
    exact ht (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
  simp [h]

private lemma putnam_2022_b5_shifted_fiber_sq_sum_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (v : Ω → ℤ) (b : ℤ) :
    ∑ t ∈ (Finset.univ.image v), (putnam_2022_b5_fiberCard v (t - b)) ^ 2 ≤
      ∑ t ∈ (Finset.univ.image v), (putnam_2022_b5_fiberCard v t) ^ 2 := by
  classical
  let R : Finset ℤ := Finset.univ.image v
  let Rpre : Finset ℤ := R.filter (fun t => t - b ∈ R)
  have hpre_subset : Rpre ⊆ R := by
    intro t ht
    exact (Finset.mem_filter.mp ht).1
  have hleft_eq :
      ∑ t ∈ R, (putnam_2022_b5_fiberCard v (t - b)) ^ 2 =
        ∑ t ∈ Rpre, (putnam_2022_b5_fiberCard v (t - b)) ^ 2 := by
    exact (Finset.sum_subset hpre_subset (by
      intro t htR htNot
      have hnot : t - b ∉ R := by
        intro hmem
        exact htNot (by simp [Rpre, htR, hmem])
      simp [putnam_2022_b5_fiberCard_eq_zero_of_not_mem_range v hnot])).symm
  rw [hleft_eq]
  let e : ℤ ↪ ℤ := ⟨fun t => t - b, sub_left_injective⟩
  have hmap_subset : Rpre.map e ⊆ R := by
    intro y hy
    rw [Finset.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).2
  calc
    ∑ t ∈ Rpre, (putnam_2022_b5_fiberCard v (t - b)) ^ 2 =
        ∑ y ∈ Rpre.map e, (putnam_2022_b5_fiberCard v y) ^ 2 := by
      exact (Finset.sum_map Rpre e
        (fun y => (putnam_2022_b5_fiberCard v y) ^ 2)).symm
    _ ≤ ∑ y ∈ R, (putnam_2022_b5_fiberCard v y) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hmap_subset
      intro x hxR hxnot
      positivity

private lemma putnam_2022_b5_pair_diff_count_eq_sum
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (v : Ω → ℤ) (b : ℤ) :
    (((Finset.univ : Finset (Ω × Ω)).filter
        (fun uv => v uv.1 - v uv.2 = b)).card : ℝ) =
      ∑ t ∈ (Finset.univ.image v),
        putnam_2022_b5_fiberCard v t * putnam_2022_b5_fiberCard v (t - b) := by
  classical
  let S : Finset (Ω × Ω) :=
    Finset.univ.filter (fun uv => v uv.1 - v uv.2 = b)
  let R : Finset ℤ := Finset.univ.image v
  have hmaps : ∀ uv ∈ S, v uv.1 ∈ R := by
    intro uv huv
    simp [R]
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := S) (t := R)
    (g := fun uv : Ω × Ω => v uv.1) hmaps (fun _ : Ω × Ω => (1 : ℝ))
  change (S.card : ℝ) =
    ∑ t ∈ R, putnam_2022_b5_fiberCard v t * putnam_2022_b5_fiberCard v (t - b)
  calc
    (S.card : ℝ) = ∑ i ∈ S, (1 : ℝ) := by simp
    _ = ∑ t ∈ R, ∑ i ∈ S with v i.1 = t, (1 : ℝ) := hfiber.symm
    _ = ∑ t ∈ R,
        putnam_2022_b5_fiberCard v t * putnam_2022_b5_fiberCard v (t - b) := by
      apply Finset.sum_congr rfl
      intro t ht
      let A : Finset Ω := Finset.univ.filter (fun x => v x = t)
      let B : Finset Ω := Finset.univ.filter (fun x => v x = t - b)
      have hset : (S.filter (fun i : Ω × Ω => v i.1 = t)) = A ×ˢ B := by
        ext uv
        constructor
        · intro huv
          simp [S, A, B] at huv ⊢
          rcases huv with ⟨hdiff, hfirst⟩
          refine ⟨hfirst, ?_⟩
          omega
        · intro huv
          simp [S, A, B] at huv ⊢
          rcases huv with ⟨hfirst, hsecond⟩
          constructor
          · omega
          · exact hfirst
      rw [hset]
      simp [putnam_2022_b5_fiberCard, A, B, Finset.card_product]

private lemma putnam_2022_b5_pair_diff_count_le_zero
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (v : Ω → ℤ) (b : ℤ) :
    (((Finset.univ : Finset (Ω × Ω)).filter
        (fun uv => v uv.1 - v uv.2 = b)).card : ℝ) ≤
      (((Finset.univ : Finset (Ω × Ω)).filter
        (fun uv => v uv.1 - v uv.2 = 0)).card : ℝ) := by
  classical
  let R : Finset ℤ := Finset.univ.image v
  rw [putnam_2022_b5_pair_diff_count_eq_sum v b,
    putnam_2022_b5_pair_diff_count_eq_sum v 0]
  simp only [sub_zero]
  let A : ℝ := ∑ t ∈ R, (putnam_2022_b5_fiberCard v t) ^ 2
  let B : ℝ := ∑ t ∈ R, (putnam_2022_b5_fiberCard v (t - b)) ^ 2
  have hcs :
      ∑ t ∈ R,
          putnam_2022_b5_fiberCard v t * putnam_2022_b5_fiberCard v (t - b) ≤
        √A * √B := by
    simpa [A, B, R] using
      Real.sum_mul_le_sqrt_mul_sqrt R
        (fun t => putnam_2022_b5_fiberCard v t)
        (fun t => putnam_2022_b5_fiberCard v (t - b))
  have hBA : B ≤ A := by
    simpa [A, B, R] using putnam_2022_b5_shifted_fiber_sq_sum_le v b
  have hAnonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  calc
    ∑ t ∈ R,
        putnam_2022_b5_fiberCard v t * putnam_2022_b5_fiberCard v (t - b) ≤
        √A * √B := hcs
    _ ≤ √A * √A := by
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBA) (Real.sqrt_nonneg A)
    _ = A := by
      rw [← pow_two, Real.sq_sqrt hAnonneg]
    _ = ∑ t ∈ R, putnam_2022_b5_fiberCard v t * putnam_2022_b5_fiberCard v t := by
      simp [A, pow_two]

private def putnam_2022_b5_bit (u : Bool) : ℤ :=
  if u then 1 else 0

private def putnam_2022_b5_expandedVal {n : ℕ} (a : Fin n → ℤ)
    (E U : Fin n → Bool) : ℤ :=
  ∑ i : Fin n, if E i then a i * putnam_2022_b5_bit (U i) else 0

private def putnam_2022_b5_expandedWeight {n : ℕ} (p : ℝ) (E : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if E i then p else (1 - 4 * p) / 4

private def putnam_2022_b5_expandedMass {n : ℕ}
    (p : ℝ) (a : Fin n → ℤ) (b : ℤ) : ℝ :=
  ∑ E : Fin n → Bool,
    putnam_2022_b5_expandedWeight p E *
      (((Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))).filter
        (fun UV => putnam_2022_b5_expandedVal a E UV.1 -
          putnam_2022_b5_expandedVal a E UV.2 = b)).card : ℝ)

private lemma putnam_2022_b5_expandedWeight_nonneg
    {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp4 : p ≤ 1 / 4) (E : Fin n → Bool) :
    0 ≤ putnam_2022_b5_expandedWeight p E := by
  unfold putnam_2022_b5_expandedWeight
  apply Finset.prod_nonneg
  intro i hi
  by_cases hE : E i
  · simp [hE, hp0]
  · have hnonneg : 0 ≤ (1 - 4 * p) / 4 := by nlinarith
    simp [hE, hnonneg]

private lemma putnam_2022_b5_expandedMass_mode
    {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp4 : p ≤ 1 / 4)
    (a : Fin n → ℤ) (b : ℤ) :
    putnam_2022_b5_expandedMass p a b ≤ putnam_2022_b5_expandedMass p a 0 := by
  classical
  unfold putnam_2022_b5_expandedMass
  apply Finset.sum_le_sum
  intro E hE
  have hcount := putnam_2022_b5_pair_diff_count_le_zero
    (fun U : Fin n → Bool => putnam_2022_b5_expandedVal a E U) b
  exact mul_le_mul_of_nonneg_left hcount
    (putnam_2022_b5_expandedWeight_nonneg hp0 hp4 E)

private abbrev putnam_2022_b5_Choice :=
  Bool × Bool × Bool

private def putnam_2022_b5_localDiff (c : putnam_2022_b5_Choice) : ℤ :=
  if c.1 then putnam_2022_b5_bit c.2.1 - putnam_2022_b5_bit c.2.2 else 0

private def putnam_2022_b5_localWeight (p : ℝ) (c : putnam_2022_b5_Choice) : ℝ :=
  if c.1 then p else (1 - 4 * p) / 4

private def putnam_2022_b5_choiceX {n : ℕ}
    (C : Fin n → putnam_2022_b5_Choice) : Fin n → ℤ :=
  fun i => putnam_2022_b5_localDiff (C i)

private def putnam_2022_b5_sumX {n : ℕ} (a X : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, a i * X i

private def putnam_2022_b5_choiceWeight {n : ℕ}
    (p : ℝ) (C : Fin n → putnam_2022_b5_Choice) : ℝ :=
  ∏ i : Fin n, putnam_2022_b5_localWeight p (C i)

private def putnam_2022_b5_choiceMass {n : ℕ}
    (p : ℝ) (a : Fin n → ℤ) (b : ℤ) : ℝ :=
  ∑ C ∈ (Finset.univ : Finset (Fin n → putnam_2022_b5_Choice)).filter
      (fun C => putnam_2022_b5_sumX a (putnam_2022_b5_choiceX C) = b),
    putnam_2022_b5_choiceWeight p C

private def putnam_2022_b5_ternaryWeight {n : ℕ}
    (p : ℝ) (X : Fin n → ℤ) : ℝ :=
  ∏ i : Fin n, if X i = 1 ∨ X i = -1 then p else 1 - 2 * p

private def putnam_2022_b5_ternaryFinset (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n => ({1, -1, 0} : Finset ℤ)

private def putnam_2022_b5_ternaryMass {n : ℕ}
    (p : ℝ) (a : Fin n → ℤ) (b : ℤ) : ℝ :=
  ∑ X ∈ (putnam_2022_b5_ternaryFinset n).filter
      (fun X => putnam_2022_b5_sumX a X = b),
    putnam_2022_b5_ternaryWeight p X

private lemma putnam_2022_b5_localDiff_spec (c : putnam_2022_b5_Choice) :
    putnam_2022_b5_localDiff c = 1 ∨
      putnam_2022_b5_localDiff c = -1 ∨
      putnam_2022_b5_localDiff c = 0 := by
  rcases c with ⟨e, u, v⟩
  cases e <;> cases u <;> cases v <;> simp [putnam_2022_b5_localDiff, putnam_2022_b5_bit]

private lemma putnam_2022_b5_local_sum_zero (p : ℝ) :
    (∑ c : putnam_2022_b5_Choice,
        if putnam_2022_b5_localDiff c = 0 then putnam_2022_b5_localWeight p c else 0) =
      1 - 2 * p := by
  simp [Fintype.sum_prod_type, putnam_2022_b5_localDiff, putnam_2022_b5_localWeight,
    putnam_2022_b5_bit]
  ring

private lemma putnam_2022_b5_local_sum_one (p : ℝ) :
    (∑ c : putnam_2022_b5_Choice,
        if putnam_2022_b5_localDiff c = 1 then putnam_2022_b5_localWeight p c else 0) =
      p := by
  simp [Fintype.sum_prod_type, putnam_2022_b5_localDiff, putnam_2022_b5_localWeight,
    putnam_2022_b5_bit]

private lemma putnam_2022_b5_local_sum_neg_one (p : ℝ) :
    (∑ c : putnam_2022_b5_Choice,
        if putnam_2022_b5_localDiff c = -1 then putnam_2022_b5_localWeight p c else 0) =
      p := by
  simp [Fintype.sum_prod_type, putnam_2022_b5_localDiff, putnam_2022_b5_localWeight,
    putnam_2022_b5_bit]

private lemma putnam_2022_b5_local_sum (p : ℝ) {x : ℤ}
    (hx : x = 1 ∨ x = -1 ∨ x = 0) :
    (∑ c : putnam_2022_b5_Choice,
        if putnam_2022_b5_localDiff c = x then putnam_2022_b5_localWeight p c else 0) =
      if (x = 1 ∨ x = -1) then p else 1 - 2 * p := by
  rcases hx with rfl | rfl | rfl
  · simp [putnam_2022_b5_local_sum_one]
  · simp [putnam_2022_b5_local_sum_neg_one]
  · simp [putnam_2022_b5_local_sum_zero]

private lemma putnam_2022_b5_choice_fiber_weight_sum
    {n : ℕ} (p : ℝ) (X : Fin n → ℤ)
    (hX : ∀ i, X i = 1 ∨ X i = -1 ∨ X i = 0) :
    ∑ C ∈ Fintype.piFinset (fun i : Fin n =>
        (Finset.univ : Finset putnam_2022_b5_Choice).filter
          (fun c => putnam_2022_b5_localDiff c = X i)),
        putnam_2022_b5_choiceWeight p C = putnam_2022_b5_ternaryWeight p X := by
  classical
  unfold putnam_2022_b5_choiceWeight putnam_2022_b5_ternaryWeight
  rw [← Finset.prod_univ_sum]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.sum_filter]
  exact putnam_2022_b5_local_sum p (hX i)

private lemma putnam_2022_b5_mem_ternary_iff {n : ℕ} {X : Fin n → ℤ} :
    X ∈ putnam_2022_b5_ternaryFinset n ↔
      ∀ i, X i = 1 ∨ X i = -1 ∨ X i = 0 := by
  unfold putnam_2022_b5_ternaryFinset
  rw [Fintype.mem_piFinset]
  constructor
  · intro h i
    simpa using h i
  · intro h i
    simpa using h i

private lemma putnam_2022_b5_choiceMass_eq_ternaryMass
    {n : ℕ} (p : ℝ) (a : Fin n → ℤ) (b : ℤ) :
    putnam_2022_b5_choiceMass p a b = putnam_2022_b5_ternaryMass p a b := by
  classical
  unfold putnam_2022_b5_choiceMass putnam_2022_b5_ternaryMass
  let S : Finset (Fin n → putnam_2022_b5_Choice) :=
    (Finset.univ : Finset (Fin n → putnam_2022_b5_Choice)).filter
      (fun C => putnam_2022_b5_sumX a (putnam_2022_b5_choiceX C) = b)
  let R : Finset (Fin n → ℤ) :=
    (putnam_2022_b5_ternaryFinset n).filter (fun X => putnam_2022_b5_sumX a X = b)
  have hmaps : ∀ C ∈ S, putnam_2022_b5_choiceX C ∈ R := by
    intro C hC
    simp [S, R, putnam_2022_b5_mem_ternary_iff, putnam_2022_b5_choiceX,
      putnam_2022_b5_localDiff_spec] at hC ⊢
    exact hC
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := S) (t := R)
    (g := fun C : Fin n → putnam_2022_b5_Choice => putnam_2022_b5_choiceX C)
    hmaps (fun C => putnam_2022_b5_choiceWeight p C)
  change ∑ C ∈ S, putnam_2022_b5_choiceWeight p C =
    ∑ X ∈ R, putnam_2022_b5_ternaryWeight p X
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro X hXR
  have hXtern : ∀ i, X i = 1 ∨ X i = -1 ∨ X i = 0 := by
    have hx : X ∈ putnam_2022_b5_ternaryFinset n := (Finset.mem_filter.mp hXR).1
    exact putnam_2022_b5_mem_ternary_iff.mp hx
  have hsumX : putnam_2022_b5_sumX a X = b := (Finset.mem_filter.mp hXR).2
  have hset : (S.filter (fun C : Fin n → putnam_2022_b5_Choice =>
      putnam_2022_b5_choiceX C = X)) =
      Fintype.piFinset (fun i : Fin n =>
        (Finset.univ : Finset putnam_2022_b5_Choice).filter
          (fun c => putnam_2022_b5_localDiff c = X i)) := by
    ext C
    constructor
    · intro hC
      rw [Finset.mem_filter] at hC
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, congrFun hC.2 i⟩
    · intro hC
      rw [Fintype.mem_piFinset] at hC
      rw [Finset.mem_filter]
      have hCX : putnam_2022_b5_choiceX C = X := by
        funext i
        exact (Finset.mem_filter.mp (hC i)).2
      refine ⟨?_, hCX⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [hCX] using hsumX
  rw [hset]
  exact putnam_2022_b5_choice_fiber_weight_sum p X hXtern

private def putnam_2022_b5_choiceTripleEquiv (n : ℕ) :
    ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ≃
      (Fin n → putnam_2022_b5_Choice) where
  toFun T := fun i => (T.1 i, T.2.1 i, T.2.2 i)
  invFun C := (fun i => (C i).1, fun i => (C i).2.1, fun i => (C i).2.2)
  left_inv T := by ext i <;> rfl
  right_inv C := by ext i <;> rfl

private lemma putnam_2022_b5_expanded_diff_eq_sumX_choice
    {n : ℕ} (a : Fin n → ℤ) (E U V : Fin n → Bool) :
    putnam_2022_b5_expandedVal a E U - putnam_2022_b5_expandedVal a E V =
      putnam_2022_b5_sumX a
        (putnam_2022_b5_choiceX (putnam_2022_b5_choiceTripleEquiv n (E, U, V))) := by
  unfold putnam_2022_b5_expandedVal putnam_2022_b5_sumX putnam_2022_b5_choiceX
    putnam_2022_b5_localDiff putnam_2022_b5_bit putnam_2022_b5_choiceTripleEquiv
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hE : E i
  · by_cases hU : U i <;> by_cases hV : V i <;> simp [hE, hU, hV]
  · simp [hE]

private lemma putnam_2022_b5_choiceWeight_eq_expandedWeight
    {n : ℕ} (p : ℝ) (E U V : Fin n → Bool) :
    putnam_2022_b5_choiceWeight p (putnam_2022_b5_choiceTripleEquiv n (E, U, V)) =
      putnam_2022_b5_expandedWeight p E := by
  unfold putnam_2022_b5_choiceWeight putnam_2022_b5_expandedWeight
    putnam_2022_b5_localWeight putnam_2022_b5_choiceTripleEquiv
  rfl

private lemma putnam_2022_b5_choiceMass_eq_expandedMass
    {n : ℕ} (p : ℝ) (a : Fin n → ℤ) (b : ℤ) :
    putnam_2022_b5_choiceMass p a b = putnam_2022_b5_expandedMass p a b := by
  classical
  unfold putnam_2022_b5_choiceMass putnam_2022_b5_expandedMass
  simp_rw [Finset.sum_filter]
  rw [← (putnam_2022_b5_choiceTripleEquiv n).sum_comp
    (fun C : Fin n → putnam_2022_b5_Choice =>
      if putnam_2022_b5_sumX a (putnam_2022_b5_choiceX C) = b then
        putnam_2022_b5_choiceWeight p C else 0)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  simp_rw [← putnam_2022_b5_expanded_diff_eq_sumX_choice a]
  simp_rw [putnam_2022_b5_choiceWeight_eq_expandedWeight p]
  apply Finset.sum_congr rfl
  intro E hE
  rw [← Fintype.sum_prod_type
    (fun UV : (Fin n → Bool) × (Fin n → Bool) =>
      if putnam_2022_b5_expandedVal a E UV.1 -
          putnam_2022_b5_expandedVal a E UV.2 = b then
        putnam_2022_b5_expandedWeight p E else 0)]
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma putnam_2022_b5_ternaryMass_mode
    {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp4 : p ≤ 1 / 4)
    (a : Fin n → ℤ) (b : ℤ) :
    putnam_2022_b5_ternaryMass p a b ≤ putnam_2022_b5_ternaryMass p a 0 := by
  calc
    putnam_2022_b5_ternaryMass p a b = putnam_2022_b5_choiceMass p a b :=
      (putnam_2022_b5_choiceMass_eq_ternaryMass p a b).symm
    _ = putnam_2022_b5_expandedMass p a b :=
      putnam_2022_b5_choiceMass_eq_expandedMass p a b
    _ ≤ putnam_2022_b5_expandedMass p a 0 :=
      putnam_2022_b5_expandedMass_mode hp0 hp4 a b
    _ = putnam_2022_b5_choiceMass p a 0 :=
      (putnam_2022_b5_choiceMass_eq_expandedMass p a 0).symm
    _ = putnam_2022_b5_ternaryMass p a 0 :=
      putnam_2022_b5_choiceMass_eq_ternaryMass p a 0

private lemma putnam_2022_b5_P_eq_ternaryMass
    (p : ℝ)
    (Xset : (n : ℕ) → Set (Fin n → ℤ))
    (Xprob : (n : ℕ) → (Fin n → ℤ) → ℝ)
    (P : (n : ℕ) → ℤ → (Fin n → ℤ) → ℝ)
    (hXset : ∀ n > 0,
      Xset n = {X : Fin n → ℤ | ∀ i : Fin n, X i = 1 ∨ X i = -1 ∨ X i = 0})
    (hXprob : ∀ n > 0, ∀ X : Fin n → ℤ,
      Xprob n X = ∏ i : Fin n, if (X i = 1 ∨ X i = -1) then p else (1 - 2 * p))
    (hP : ∀ n > 0, ∀ (b : ℤ) (a : Fin n → ℤ),
      P n b a = ∑' X : {X' ∈ Xset n | (∑ i : Fin n, a i * X' i) = b}, Xprob n X)
    {n : ℕ} (hn : n > 0) (b : ℤ) (a : Fin n → ℤ) :
    P n b a = putnam_2022_b5_ternaryMass p a b := by
  classical
  rw [hP n hn b a]
  let R : Finset (Fin n → ℤ) :=
    (putnam_2022_b5_ternaryFinset n).filter (fun X => putnam_2022_b5_sumX a X = b)
  let S : Set (Fin n → ℤ) := {X' ∈ Xset n | putnam_2022_b5_sumX a X' = b}
  let e : {X // X ∈ R} ≃ S :=
    { toFun := fun XR => ⟨XR.1, by
        have hXR := Finset.mem_filter.mp XR.2
        constructor
        · rw [hXset n hn]
          exact putnam_2022_b5_mem_ternary_iff.mp hXR.1
        · exact hXR.2⟩
      invFun := fun Y => ⟨Y.1, by
        have hY : Y.1 ∈ Xset n ∧ putnam_2022_b5_sumX a Y.1 = b := Y.2
        rw [Finset.mem_filter]
        constructor
        · rw [putnam_2022_b5_mem_ternary_iff]
          have hmem :
              Y.1 ∈ {X : Fin n → ℤ | ∀ i : Fin n,
                X i = 1 ∨ X i = -1 ∨ X i = 0} := by
            rw [← hXset n hn]
            exact hY.1
          simpa using hmem
        · exact hY.2⟩
      left_inv := by intro XR; rfl
      right_inv := by intro Y; rfl }
  calc
    (∑' X : S, Xprob n X) =
        ∑' XR : {X // X ∈ R}, Xprob n (e XR) := by
      exact (e.tsum_eq (fun X : S => Xprob n X)).symm
    _ = ∑ XR : {X // X ∈ R}, Xprob n (e XR) := by
      rw [tsum_fintype]
    _ = ∑ X ∈ R, Xprob n X := by
      simpa [e] using (Finset.sum_attach R (fun X => Xprob n X))
    _ = ∑ X ∈ R, putnam_2022_b5_ternaryWeight p X := by
      apply Finset.sum_congr rfl
      intro X hXR
      simp [putnam_2022_b5_ternaryWeight, hXprob n hn X]
    _ = putnam_2022_b5_ternaryMass p a b := by
      rfl

private def putnam_2022_b5_powA (n : ℕ) (i : Fin n) : ℤ :=
  (2 : ℤ) ^ i.1

private def putnam_2022_b5_carryX {n : ℕ} (k : Fin n) : Fin n → ℤ :=
  fun i => if i.1 < k.1 then -1 else if i.1 = k.1 then 1 else 0

private lemma putnam_2022_b5_binary_zero_unique :
    ∀ n (X : Fin n → ℤ),
      (∀ i, X i = 1 ∨ X i = -1 ∨ X i = 0) →
      (∑ i : Fin n, (2 : ℤ) ^ (i.1) * X i) = 0 →
      ∀ i, X i = 0 := by
  intro n
  induction n with
  | zero =>
      intro X hX hsum i
      exact Fin.elim0 i
  | succ n ih =>
      intro X hX hsum
      let T : ℤ := ∑ i : Fin n, (2 : ℤ) ^ (i.1) * X i.succ
      have hsplit :
          (∑ i : Fin (n + 1), (2 : ℤ) ^ (i.1) * X i) = X 0 + 2 * T := by
        rw [Fin.sum_univ_succ]
        simp [T, pow_succ, Fin.succ]
        calc
          ∑ x : Fin n, 2 ^ ↑x * 2 * X ⟨↑x + 1, by omega⟩ =
              ∑ x : Fin n, 2 * (2 ^ ↑x * X ⟨↑x + 1, by omega⟩) := by
            apply Finset.sum_congr rfl
            intro x hx
            ring
          _ = 2 * ∑ x : Fin n, 2 ^ ↑x * X ⟨↑x + 1, by omega⟩ := by
            rw [Finset.mul_sum]
      have hx0zero : X 0 = 0 := by
        have hmain : X 0 + 2 * T = 0 := by linarith
        rcases hX 0 with h1 | hm1 | h0 <;> omega
      have htail : (∑ i : Fin n, (2 : ℤ) ^ (i.1) * X i.succ) = 0 := by
        change T = 0
        have hmain : X 0 + 2 * T = 0 := by linarith
        omega
      have ihtail := ih (fun i : Fin n => X i.succ) (fun i => hX i.succ) htail
      intro i
      cases i using Fin.cases with
      | zero => exact hx0zero
      | succ j => exact ihtail j

private lemma putnam_2022_b5_carry_sum :
    ∀ n (k : Fin n),
      putnam_2022_b5_sumX (putnam_2022_b5_powA n) (putnam_2022_b5_carryX k) = 1 := by
  intro n
  induction n with
  | zero =>
      intro k
      exact Fin.elim0 k
  | succ n ih =>
      intro k
      cases k using Fin.cases with
      | zero =>
          unfold putnam_2022_b5_sumX
          rw [Fin.sum_univ_succ]
          simp [putnam_2022_b5_powA, putnam_2022_b5_carryX]
      | succ k' =>
          unfold putnam_2022_b5_sumX
          rw [Fin.sum_univ_succ]
          simp [putnam_2022_b5_powA, putnam_2022_b5_carryX]
          have htail :
              (∑ x : Fin n,
                if x < k' then -2 ^ (x.1 + 1 : ℕ)
                else if x.1 = k'.1 then 2 ^ (x.1 + 1 : ℕ) else (0 : ℤ)) =
                2 * ∑ x : Fin n,
                  if x < k' then -2 ^ x.1
                  else if x.1 = k'.1 then 2 ^ x.1 else (0 : ℤ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            by_cases hlt : x < k'
            · simp [hlt, pow_succ]
              ring
            · by_cases heq : x.1 = k'.1
              · simp [hlt, heq, pow_succ]
                ring
              · simp [hlt, heq]
          rw [htail]
          have ih' := ih k'
          simp [putnam_2022_b5_sumX, putnam_2022_b5_powA,
            putnam_2022_b5_carryX] at ih'
          rw [ih']
          norm_num

private lemma putnam_2022_b5_carry_weight (p : ℝ) :
    ∀ n (k : Fin n),
      putnam_2022_b5_ternaryWeight p (putnam_2022_b5_carryX k) =
        p ^ (k.1 + 1) * (1 - 2 * p) ^ (n - k.1 - 1) := by
  intro n
  induction n with
  | zero =>
      intro k
      exact Fin.elim0 k
  | succ n ih =>
      intro k
      cases k using Fin.cases with
      | zero =>
          unfold putnam_2022_b5_ternaryWeight putnam_2022_b5_carryX
          rw [Fin.prod_univ_succ]
          simp
      | succ k' =>
          unfold putnam_2022_b5_ternaryWeight
          rw [Fin.prod_univ_succ]
          have htail :
              (∏ i : Fin n,
                if putnam_2022_b5_carryX k'.succ i.succ = 1 ∨
                    putnam_2022_b5_carryX k'.succ i.succ = -1 then p else 1 - 2 * p) =
                putnam_2022_b5_ternaryWeight p (putnam_2022_b5_carryX k') := by
            unfold putnam_2022_b5_ternaryWeight putnam_2022_b5_carryX
            apply Finset.prod_congr rfl
            intro i hi
            by_cases hlt : i < k'
            · simp [hlt, Fin.succ]
            · by_cases heq : i.1 = k'.1
              · simp [heq, Fin.succ]
              · simp [hlt, heq, Fin.succ]
          rw [htail]
          simp [putnam_2022_b5_carryX, ih k']
          ring_nf

private lemma putnam_2022_b5_zero_mass_powA (p : ℝ) (n : ℕ) :
    putnam_2022_b5_ternaryMass p (putnam_2022_b5_powA n) 0 = (1 - 2 * p) ^ n := by
  classical
  unfold putnam_2022_b5_ternaryMass
  have hfilter :
      (putnam_2022_b5_ternaryFinset n).filter
        (fun X => putnam_2022_b5_sumX (putnam_2022_b5_powA n) X = 0) =
        {fun _ : Fin n => (0 : ℤ)} := by
    ext X
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro h
      apply _root_.funext
      exact putnam_2022_b5_binary_zero_unique n X
        (putnam_2022_b5_mem_ternary_iff.mp h.1)
        (by simpa [putnam_2022_b5_sumX, putnam_2022_b5_powA] using h.2)
    · intro hX
      subst X
      constructor
      · rw [putnam_2022_b5_mem_ternary_iff]
        intro i
        simp
      · simp [putnam_2022_b5_sumX]
  rw [hfilter]
  simp [putnam_2022_b5_ternaryWeight]

private lemma putnam_2022_b5_carry_ternary {n : ℕ} (k : Fin n) :
    putnam_2022_b5_carryX k ∈ putnam_2022_b5_ternaryFinset n := by
  rw [putnam_2022_b5_mem_ternary_iff]
  intro i
  unfold putnam_2022_b5_carryX
  by_cases hlt : i.1 < k.1
  · simp [hlt]
  · by_cases heq : i.1 = k.1 <;> simp [hlt, heq]

private lemma putnam_2022_b5_carry_injective {n : ℕ} :
    Set.InjOn (fun k : Fin n => putnam_2022_b5_carryX k) Set.univ := by
  intro k hk l hl h
  by_contra hne
  have hlt_or : k.1 < l.1 ∨ l.1 < k.1 := by omega
  rcases hlt_or with hlt | hlt
  · have hv := congrFun h k
    simp [putnam_2022_b5_carryX, hlt] at hv
  · have hv := congrFun h l
    simp [putnam_2022_b5_carryX, hlt] at hv

private lemma putnam_2022_b5_ternaryWeight_nonneg
    {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (X : Fin n → ℤ) :
    0 ≤ putnam_2022_b5_ternaryWeight p X := by
  unfold putnam_2022_b5_ternaryWeight
  apply Finset.prod_nonneg
  intro i hi
  by_cases h : X i = 1 ∨ X i = -1
  · simp [h, hp0]
  · have hq : 0 ≤ 1 - 2 * p := by nlinarith
    simp [h, hq]

private lemma putnam_2022_b5_selected_lower
    {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) :
    (∑ k : Fin n, p ^ (k.1 + 1) * (1 - 2 * p) ^ (n - k.1 - 1)) ≤
      putnam_2022_b5_ternaryMass p (putnam_2022_b5_powA n) 1 := by
  classical
  unfold putnam_2022_b5_ternaryMass
  let R : Finset (Fin n → ℤ) :=
    (putnam_2022_b5_ternaryFinset n).filter
      (fun X => putnam_2022_b5_sumX (putnam_2022_b5_powA n) X = 1)
  let C : Finset (Fin n → ℤ) :=
    (Finset.univ : Finset (Fin n)).image (fun k => putnam_2022_b5_carryX k)
  have hsubset : C ⊆ R := by
    intro X hX
    rw [Finset.mem_image] at hX
    rcases hX with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨putnam_2022_b5_carry_ternary k, putnam_2022_b5_carry_sum n k⟩
  calc
    (∑ k : Fin n, p ^ (k.1 + 1) * (1 - 2 * p) ^ (n - k.1 - 1)) =
        ∑ X ∈ C, putnam_2022_b5_ternaryWeight p X := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro k hk
        exact (putnam_2022_b5_carry_weight p n k).symm
      · simpa using (putnam_2022_b5_carry_injective (n := n))
    _ ≤ ∑ X ∈ R, putnam_2022_b5_ternaryWeight p X := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro X hXR hnot
      exact putnam_2022_b5_ternaryWeight_nonneg hp0 hp2 X

private lemma putnam_2022_b5_factor_term {p q : ℝ} (hq : q ≠ 0)
    {n : ℕ} (k : Fin n) :
    p ^ (k.1 + 1) * q ^ (n - k.1 - 1) =
      q ^ n * (p / q) ^ (k.1 + 1) := by
  rw [div_pow]
  field_simp [hq]
  have hsum : n - k.1 - 1 + (k.1 + 1) = n := by omega
  calc
    p ^ (k.1 + 1) * q ^ (n - k.1 - 1) * q ^ (k.1 + 1) =
        p ^ (k.1 + 1) * (q ^ (n - k.1 - 1) * q ^ (k.1 + 1)) := by
      ring
    _ = p ^ (k.1 + 1) * q ^ n := by
      rw [← pow_add, hsum]

private lemma putnam_2022_b5_selected_sum_factor {p q : ℝ} (hq : q ≠ 0) (n : ℕ) :
    (∑ k : Fin n, p ^ (k.1 + 1) * q ^ (n - k.1 - 1)) =
      q ^ n * ∑ k : Fin n, (p / q) ^ (k.1 + 1) := by
  calc
    (∑ k : Fin n, p ^ (k.1 + 1) * q ^ (n - k.1 - 1)) =
        ∑ k : Fin n, q ^ n * (p / q) ^ (k.1 + 1) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact putnam_2022_b5_factor_term hq k
    _ = q ^ n * ∑ k : Fin n, (p / q) ^ (k.1 + 1) := by
      rw [Finset.mul_sum]

private lemma putnam_2022_b5_exists_one_lt_geom {r : ℝ}
    (hrhalf : 1 / 2 < r) (hr1 : r < 1) :
    ∃ n : ℕ, 0 < n ∧ 1 < ∑ k : Fin n, r ^ (k.1 + 1) := by
  have hr0 : 0 ≤ r := by linarith
  have hdelta : 0 < 2 * r - 1 := by linarith
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hev : ∀ᶠ m : ℕ in atTop, r ^ m < 2 * r - 1 :=
    htend.eventually_lt_const hdelta
  rcases (eventually_atTop.mp hev) with ⟨M, hM⟩
  let n := M + 1
  refine ⟨n, by omega, ?_⟩
  have hpow : r ^ (n + 1) < 2 * r - 1 := hM (n + 1) (by omega)
  have hpos1 : 0 < 1 - r := by linarith
  have hgeom : (∑ k : Fin n, r ^ (k.1 + 1)) * (1 - r) = r * (1 - r ^ n) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => r ^ (k + 1)) n]
    calc
      (∑ k ∈ Finset.range n, r ^ (k + 1)) * (1 - r) =
          (r * ∑ k ∈ Finset.range n, r ^ k) * (1 - r) := by
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [← pow_succ']
      _ = r * ((∑ k ∈ Finset.range n, r ^ k) * (1 - r)) := by
        ring
      _ = r * (1 - r ^ n) := by
        rw [geom_sum_mul_neg]
  have hmul : 1 - r < (∑ k : Fin n, r ^ (k.1 + 1)) * (1 - r) := by
    rw [hgeom]
    have hcalc : r * (1 - r ^ n) = r - r ^ (n + 1) := by
      rw [pow_succ']
      ring
    rw [hcalc]
    nlinarith
  have hdiv := (div_lt_iff₀ hpos1).mpr hmul
  simpa [div_self (ne_of_gt hpos1)] using hdiv

abbrev putnam_2022_b5_solution : Set ℝ := Set.Icc 0 (1 / 4)
-- Set.Icc 0 (1 / 4)
/--
For $0 \leq p \leq 1/2$, let $X_1,X_2,\dots$ be independent random variables such that
$X_i=\begin{cases}
1 & \text{with probability $p$,} \\
-1 & \text{with probability $p$,} \\
0 & \text{with probability $1-2p$,}
\end{cases}$
for all $i \geq 1$. Given a positive integer $n$ and integers $b,a_1,\dots,a_n$, let $P(b,a_1,\dots,a_n)$ denote the probability that $a_1X_1+\dots+a_nX_n=b$. For which values of $p$ is it the case that $P(0,a_1,\dots,a_n) \geq P(b,a_1,\dots,a_n)$ for all positive integers $n$ and all integers $b,a_1,\dots,a_n$?
-/
theorem putnam_2022_b5
(p : ℝ)
(Xset : (n : ℕ) → Set (Fin n → ℤ))
(Xprob : (n : ℕ) → (Fin n → ℤ) → ℝ)
(P : (n : ℕ) → ℤ → (Fin n → ℤ) → ℝ)
(hXset : ∀ n > 0, Xset n = {X : Fin n → ℤ | ∀ i : Fin n, X i = 1 ∨ X i = -1 ∨ X i = 0})
(hXprob : ∀ n > 0, ∀ X : Fin n → ℤ, Xprob n X = ∏ i : Fin n, if (X i = 1 ∨ X i = -1) then p else (1 - 2 * p))
(hP : ∀ n > 0, ∀ (b : ℤ) (a : Fin n → ℤ), P n b a = ∑' X : {X' ∈ Xset n | (∑ i : Fin n, a i * X' i) = b}, Xprob n X)
: (0 ≤ p ∧ p ≤ 1 / 2 ∧ (∀ n > 0, ∀ (b : ℤ) (a : Fin n → ℤ), P n 0 a ≥ P n b a)) ↔ p ∈ putnam_2022_b5_solution :=
by
  classical
  rw [putnam_2022_b5_solution]
  constructor
  · rintro ⟨hp0, hp2, hmodeP⟩
    refine ⟨hp0, ?_⟩
    by_contra hpnot
    have hpgt : 1 / 4 < p := lt_of_not_ge hpnot
    let q : ℝ := 1 - 2 * p
    have hmodeT :
        ∀ n > 0, ∀ (b : ℤ) (a : Fin n → ℤ),
          putnam_2022_b5_ternaryMass p a 0 ≥ putnam_2022_b5_ternaryMass p a b := by
      intro n hn b a
      have h0 := putnam_2022_b5_P_eq_ternaryMass p Xset Xprob P hXset hXprob hP hn 0 a
      have hb := putnam_2022_b5_P_eq_ternaryMass p Xset Xprob P hXset hXprob hP hn b a
      simpa [h0, hb] using hmodeP n hn b a
    have hp_le_q : p ≤ q := by
      have hsel := putnam_2022_b5_selected_lower (n := 1) hp0 hp2
      have hm := hmodeT 1 (by norm_num) 1 (putnam_2022_b5_powA 1)
      have hz := putnam_2022_b5_zero_mass_powA p 1
      have hp_le_mass : p ≤ putnam_2022_b5_ternaryMass p (putnam_2022_b5_powA 1) 1 := by
        simpa [q] using hsel
      have hmass_le_q :
          putnam_2022_b5_ternaryMass p (putnam_2022_b5_powA 1) 1 ≤ q := by
        have hle : putnam_2022_b5_ternaryMass p (putnam_2022_b5_powA 1) 1 ≤
            putnam_2022_b5_ternaryMass p (putnam_2022_b5_powA 1) 0 := hm
        simpa [q] using hle.trans_eq hz
      exact hp_le_mass.trans hmass_le_q
    by_cases hpq : p = q
    · have hsel := putnam_2022_b5_selected_lower (n := 2) hp0 hp2
      have hm := hmodeT 2 (by norm_num) 1 (putnam_2022_b5_powA 2)
      have hz := putnam_2022_b5_zero_mass_powA p 2
      have hle : p * q + p ^ 2 ≤ q ^ 2 := by
        have hsel' : p * q + p ^ 2 ≤
            putnam_2022_b5_ternaryMass p (putnam_2022_b5_powA 2) 1 := by
          simpa [q, Fin.sum_univ_two] using hsel
        have hmass_le : putnam_2022_b5_ternaryMass p (putnam_2022_b5_powA 2) 1 ≤
            putnam_2022_b5_ternaryMass p (putnam_2022_b5_powA 2) 0 := hm
        have hzero : putnam_2022_b5_ternaryMass p (putnam_2022_b5_powA 2) 0 = q ^ 2 := by
          simpa [q] using hz
        exact hsel'.trans (hmass_le.trans_eq hzero)
      have hp_pos : 0 < p := by nlinarith
      nlinarith
    · have hp_lt_q : p < q := lt_of_le_of_ne hp_le_q hpq
      have hqpos : 0 < q := by nlinarith
      let r : ℝ := p / q
      have hrhalf : 1 / 2 < r := by
        rw [show r = p / q by rfl]
        rw [lt_div_iff₀ hqpos]
        nlinarith
      have hr1 : r < 1 := by
        rw [show r = p / q by rfl]
        rw [div_lt_one hqpos]
        exact hp_lt_q
      rcases putnam_2022_b5_exists_one_lt_geom hrhalf hr1 with ⟨n, hnpos, hgeom⟩
      have hsel := putnam_2022_b5_selected_lower (n := n) hp0 hp2
      have hm := hmodeT n hnpos 1 (putnam_2022_b5_powA n)
      have hz := putnam_2022_b5_zero_mass_powA p n
      have hineq :
          (∑ k : Fin n, p ^ (k.1 + 1) * q ^ (n - k.1 - 1)) ≤ q ^ n := by
        have hle : (∑ k : Fin n, p ^ (k.1 + 1) * (1 - 2 * p) ^ (n - k.1 - 1)) ≤
            putnam_2022_b5_ternaryMass p (putnam_2022_b5_powA n) 0 :=
          hsel.trans hm
        simpa [q] using hle.trans_eq hz
      have hfactor := putnam_2022_b5_selected_sum_factor (p := p) (q := q)
        (ne_of_gt hqpos) n
      rw [hfactor] at hineq
      have hqpow : 0 < q ^ n := pow_pos hqpos n
      have hsum_le : (∑ k : Fin n, (p / q) ^ (k.1 + 1)) ≤ 1 := by
        nlinarith
      have hgeom' : 1 < ∑ k : Fin n, (p / q) ^ (k.1 + 1) := by
        simpa [r] using hgeom
      nlinarith
  · intro hp
    rcases hp with ⟨hp0, hp4⟩
    refine ⟨hp0, by linarith, ?_⟩
    intro n hn b a
    have h0 := putnam_2022_b5_P_eq_ternaryMass p Xset Xprob P hXset hXprob hP hn 0 a
    have hb := putnam_2022_b5_P_eq_ternaryMass p Xset Xprob P hXset hXprob hP hn b a
    rw [h0, hb]
    exact putnam_2022_b5_ternaryMass_mode hp0 hp4 a b
