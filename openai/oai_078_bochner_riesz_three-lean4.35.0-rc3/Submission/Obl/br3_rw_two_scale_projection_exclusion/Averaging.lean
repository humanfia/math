import Submission.Obl.br3_rw_two_scale_projection_exclusion.Overlap

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open Finset

/-- A positive average is retained, after normalization, in one label fiber. -/
theorem exists_fiber_retention {K I : Type*} [DecidableEq I]
    (C : Finset K) (ω d : K → ℝ) (f : K → I)
    (hω : ∀ k ∈ C, 0 ≤ ω k) (hprob : ∑ k ∈ C, ω k = 1)
    (hd : ∀ k ∈ C, d k ≤ 1) {q : ℝ} (hq : 0 < q)
    (hmean : q ≤ ∑ k ∈ C, ω k * d k) :
    ∃ i ∈ C.image f, 0 < ∑ k ∈ C.filter (fun k => f k = i), ω k ∧
      q / 2 * (∑ k ∈ C.filter (fun k => f k = i), ω k) <
        ∑ k ∈ C.filter (fun k => f k = i), ω k * d k := by
  classical
  let m (i : I) := ∑ k ∈ C.filter (fun k => f k = i), ω k
  let e (i : I) := ∑ k ∈ C.filter (fun k => f k = i), ω k * d k
  have hm (i : I) : 0 ≤ m i := sum_nonneg fun k hk => hω k (mem_filter.mp hk).1
  have he (i : I) : e i ≤ m i := by
    apply sum_le_sum
    intro k hk
    exact mul_le_of_le_one_right (hω k (mem_filter.mp hk).1) (hd k (mem_filter.mp hk).1)
  have hmaps : Set.MapsTo f (C : Set K) (C.image f : Set I) :=
    fun k hk => mem_image_of_mem f hk
  have hmsum : ∑ i ∈ C.image f, m i = 1 := by
    dsimp only [m]
    rw [sum_fiberwise_of_maps_to hmaps]
    exact hprob
  have hesum : ∑ i ∈ C.image f, e i = ∑ k ∈ C, ω k * d k :=
    sum_fiberwise_of_maps_to hmaps _
  obtain ⟨i, hi, _, hmi, hei⟩ := exists_weighted_ratio_gt (C.image f)
    (fun _ => 1) m e (by positivity : 0 ≤ q / 2)
    (fun _ _ => by norm_num) (fun i _ => hm i) (fun i _ => he i) (by
      simp only [one_mul]
      rw [hmsum, hesum, mul_one]
      linarith)
  exact ⟨i, hi, hmi, hei⟩

/-- Select a base direction and one of its original label fibers, retaining
a definite conditional average of a family of good-point predicates. -/
theorem exists_base_fiber {X K I : Type*} [DecidableEq I]
    (S : Finset X) (C : Finset K) (μ : X → ℝ) (ω w : K → ℝ)
    (F : K → Finset X) (label : K → X → I) (Good : K → K → X → Prop)
    [∀ k l x, Decidable (Good k l x)]
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hpoint : ∑ x ∈ S, μ x = 1)
    (hω : ∀ k ∈ C, 0 ≤ ω k) (hdir : ∑ k ∈ C, ω k = 1)
    (hF : ∀ k ∈ C, F k ⊆ S) {t : ℝ} (ht : 0 < t)
    (havg : t ≤ ∑ k ∈ C, ω k *
      (∑ l ∈ C.filter (fun l => w l ≤ w k),
        ω l * (∑ x ∈ (F k).filter (Good k l), μ x))) :
    ∃ k ∈ C, 0 < ω k ∧ ∃ i ∈ (F k).image (label k),
      0 < ∑ x ∈ (F k).filter (fun x => label k x = i), μ x ∧
      t / 4 * (∑ x ∈ (F k).filter (fun x => label k x = i), μ x) <
        ∑ l ∈ C.filter (fun l => w l ≤ w k), ω l *
          (∑ x ∈ ((F k).filter (fun x => label k x = i)).filter (Good k l), μ x) := by
  classical
  let M (A : Finset X) := ∑ x ∈ A, μ x
  have hM (A : Finset X) (hA : A ⊆ S) : 0 ≤ M A :=
    sum_nonneg fun x hx => hμ x (hA hx)
  have hMle (A B : Finset X) (hAB : A ⊆ B) (hB : B ⊆ S) : M A ≤ M B :=
    sum_le_sum_of_subset_of_nonneg hAB (fun x hx _ => hμ x (hB hx))
  have hbound (A : Finset X) (hA : A ⊆ S) (k : K) :
      (∑ l ∈ C.filter (fun l => w l ≤ w k), ω l * M (A.filter (Good k l))) ≤ M A := by
    have hwle : (∑ l ∈ C.filter (fun l => w l ≤ w k), ω l) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun l hl _ => hω l hl)).trans_eq hdir
    calc
      _ ≤ ∑ l ∈ C.filter (fun l => w l ≤ w k), ω l * M A :=
        sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
          (hMle _ _ (filter_subset _ _) hA) (hω l (mem_filter.mp hl).1)
      _ = (∑ l ∈ C.filter (fun l => w l ≤ w k), ω l) * M A := (sum_mul _ _ _).symm
      _ ≤ M A := mul_le_of_le_one_left (hM A hA) hwle
  let m (k : K) := M (F k)
  let d (k : K) := ∑ l ∈ C.filter (fun l => w l ≤ w k), ω l * M ((F k).filter (Good k l))
  have hmle : (∑ k ∈ C, ω k * m k) ≤ 1 := by
    calc
      _ ≤ ∑ k ∈ C, ω k * 1 := by
        apply sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ (hω k hk)
        exact (hMle _ _ (hF k hk) (Subset.rfl)).trans_eq hpoint
      _ = 1 := by simp only [mul_one, hdir]
  obtain ⟨k, hk, hωk, hmk, hdk⟩ := exists_weighted_ratio_gt C ω m d
    (by positivity : 0 ≤ t / 2) hω (fun k hk => hM _ (hF k hk))
    (fun k hk => hbound _ (hF k hk) k) (by
      have hh := mul_le_mul_of_nonneg_left hmle (by positivity : 0 ≤ t / 2)
      change t ≤ ∑ k ∈ C, ω k * d k at havg
      nlinarith)
  let B := (F k).image (label k)
  let m' (i : I) := M ((F k).filter (fun x => label k x = i))
  let d' (i : I) := ∑ l ∈ C.filter (fun l => w l ≤ w k), ω l *
    M (((F k).filter (fun x => label k x = i)).filter (Good k l))
  have hm' (i : I) : 0 ≤ m' i := hM _ ((filter_subset _ _).trans (hF k hk))
  have hd' (i : I) : d' i ≤ m' i := hbound _
    ((filter_subset _ _).trans (hF k hk)) k
  have hmsum : ∑ i ∈ B, m' i = m k :=
    sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem (label k) hx) μ
  have hdsum : ∑ i ∈ B, d' i = d k := by
    dsimp only [d', d]
    rw [sum_comm]
    apply sum_congr rfl
    intro l hl
    rw [← mul_sum]
    congr 1
    have hmaps : Set.MapsTo (label k) ((F k).filter (Good k l) : Set X) (B : Set I) :=
      fun x hx => mem_image_of_mem (label k) (mem_filter.mp hx).1
    have hh := sum_fiberwise_of_maps_to hmaps μ
    convert hh using 1
    apply sum_congr rfl
    intro i hi
    exact congrArg M (filter_comm _ _ _)
  obtain ⟨i, hi, _, hmi, hdi⟩ := exists_weighted_ratio_gt B (fun _ => 1) m' d'
    (by positivity : 0 ≤ t / 4) (fun _ _ => by norm_num)
    (fun i _ => hm' i) (fun i _ => hd' i) (by
      simp only [one_mul]
      rw [hmsum, hdsum]
      nlinarith)
  exact ⟨k, hk, hωk, i, hi, hmi, hdi⟩

end Submission.Obl.br3_rw_two_scale_projection_exclusion
