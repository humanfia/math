import WangZahlLot.Obl.wz_tower_balanced_refinement.Regularize

namespace Submission.Obl.k4_matching_homogeneous_records

noncomputable section

attribute [local instance] Classical.propDecidable

open Finset
open WangZahlLot.Obl.wz_tower_balanced_refinement

lemma sum_card_fibers {α β : Type*} (U : Finset α) (p : α → β) :
    (∑ b ∈ U.image p, ((U.filter (fun x => p x = b)).card : ℝ)) = U.card := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to (s := U) (t := U.image p)
    (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩) (fun _ => (1 : ℝ))
  simpa using h

lemma balanced_fiber_average {α β : Type*} [DecidableEq α]
    (U : Finset α) (p : α → β) {R : ℝ} (hb : Balanced U p R)
    {i : α} (hi : i ∈ U) :
    ((U.image p).card : ℝ) * (leafFiber U p i).card ≤ R * U.card ∧
      (U.card : ℝ) ≤ R * (U.image p).card * (leafFiber U p i).card := by
  classical
  have hs := sum_card_fibers U p
  constructor
  · calc
      _ = ∑ b ∈ U.image p, ((leafFiber U p i).card : ℝ) := by simp
      _ ≤ ∑ b ∈ U.image p, R * ((U.filter (fun x => p x = b)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro b hbb
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hbb
        exact hb i hi i' hi'
      _ = R * U.card := by rw [← Finset.mul_sum, hs]
  · calc
      _ = ∑ b ∈ U.image p, ((U.filter (fun x => p x = b)).card : ℝ) := hs.symm
      _ ≤ ∑ _b ∈ U.image p, R * ((leafFiber U p i).card : ℝ) := by
        apply Finset.sum_le_sum
        intro b hbb
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hbb
        exact hb i' hi' i hi
      _ = _ := by simp; ring

lemma balanced_descendant_count {α β γ : Type*}
    [DecidableEq α]
    (U : Finset α) (a : α → β) (b : α → γ) {R : ℝ} (hR : 0 ≤ R)
    (ha : Balanced U a R) (hb : Balanced U b R)
    (hnest : ∀ x ∈ U, ∀ y ∈ U, b x = b y → a x = a y)
    {i : α} (hi : i ∈ U) :
    (((leafFiber U a i).image b).card : ℝ) * (U.image a).card ≤
      R ^ 2 * (U.image b).card := by
  classical
  let V := leafFiber U a i
  have hVU : V ⊆ U := by exact Finset.filter_subset _ _
  have hfiber (c : γ) (hc : c ∈ V.image b) :
      V.filter (fun x => b x = c) = U.filter (fun x => b x = c) := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    have hya : a y = a i := (Finset.mem_filter.mp hy).2
    ext x
    simp only [V, leafFiber, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, _⟩, hxy⟩
      exact ⟨hx, hxy⟩
    · rintro ⟨hx, hxy⟩
      exact ⟨⟨hx, (hnest x hx y (hVU hy) hxy).trans hya⟩, hxy⟩
  have hs : (∑ c ∈ V.image b, ((U.filter (fun x => b x = c)).card : ℝ)) = V.card := by
    calc
      _ = ∑ c ∈ V.image b, ((V.filter (fun x => b x = c)).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [hfiber c hc]
      _ = _ := sum_card_fibers V b
  have h1 : ((V.image b).card : ℝ) * U.card ≤
      R * (U.image b).card * V.card := by
    calc
      _ = ∑ _c ∈ V.image b, (U.card : ℝ) := by simp
      _ ≤ ∑ c ∈ V.image b, (R * (U.image b).card) * ((U.filter (fun x => b x = c)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro c hc
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
        exact (balanced_fiber_average U b hb (hVU hy)).2
      _ = _ := by rw [← Finset.mul_sum, hs]
  have h2 := (balanced_fiber_average U a ha hi).1
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (U.image a).card by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ R * (U.image b).card by positivity)
  have hUp : (0 : ℝ) < U.card := by exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩)
  apply (mul_le_mul_iff_of_pos_right hUp).1
  change ((V.image b).card : ℝ) * (U.image a).card * U.card ≤
    (R ^ 2 * (U.image b).card) * U.card
  change ((U.image a).card : ℝ) * V.card ≤ R * U.card at h2
  change (R * (U.image b).card) * (((U.image a).card : ℝ) * V.card) ≤
    (R * (U.image b).card) * (R * U.card) at h4
  nlinarith

end

end Submission.Obl.k4_matching_homogeneous_records
