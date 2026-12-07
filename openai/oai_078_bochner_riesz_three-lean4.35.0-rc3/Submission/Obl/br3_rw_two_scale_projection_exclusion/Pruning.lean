import Mathlib
import Submission.Obl.br3_isotropic_grid_projections.Counting

namespace Submission.Obl.br3_rw_two_scale_projection_exclusion

open Finset

/-- The contrapositive form of a robust image lower bound. -/
theorem mass_lt_of_image_card_lt {X I : Type*} [DecidableEq I]
    (F Q : Finset X) (μ : X → ℝ) (f : X → I) {τ L : ℝ}
    (hrobust : ∀ Q : Finset X, Q ⊆ F → τ ≤ ∑ x ∈ Q, μ x →
      L ≤ ((Q.image f).card : ℝ))
    (hQ : Q ⊆ F) (hcard : ((Q.image f).card : ℝ) < L) :
    ∑ x ∈ Q, μ x < τ := by
  by_contra h
  exact (not_le_of_gt hcard) (hrobust Q hQ (le_of_not_gt h))

/-- Count all distinct pairs by first fixing the second label. -/
theorem card_pair_image_eq_sum {X I J : Type*} [DecidableEq I] [DecidableEq J]
    (S : Finset X) (f : X → I) (g : X → J) :
    ((S.image (fun x => (f x, g x))).card : ℝ) =
      ∑ j ∈ S.image g, (((S.filter (fun x => g x = j)).image f).card : ℝ) := by
  classical
  let P := S.image (fun x => (f x, g x))
  have hlabels : P.image Prod.snd = S.image g := by
    simp only [P, image_image, Function.comp_def]
  have hfiber (j : J) : P.filter (fun p => p.2 = j) =
      ((S.filter (fun x => g x = j)).image f).image (fun i => (i, j)) := by
    ext p
    simp only [P, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxj⟩
      exact ⟨f x, ⟨x, ⟨hx, hxj⟩, rfl⟩, Prod.ext rfl hxj.symm⟩
    · rintro ⟨i, ⟨x, ⟨hx, hxj⟩, rfl⟩, rfl⟩
      exact ⟨⟨x, hx, Prod.ext rfl hxj⟩, rfl⟩
  have hcount := card_eq_sum_card_image Prod.snd P
  rw [hlabels] at hcount
  have hcount' : (P.card : ℝ) =
      ∑ j ∈ S.image g, ((P.filter (fun p => p.2 = j)).card : ℝ) := by
    exact_mod_cast hcount
  rw [hcount']
  apply sum_congr rfl
  intro j hj
  rw [hfiber, card_image_of_injective _ (fun i i' h => Prod.mk.inj h |>.1)]

/-- A bound on the number of second labels over each first label controls
the sum of the distinct first labels over second-label fibers. -/
theorem sum_image_card_fibers_le {X I J : Type*} [DecidableEq I] [DecidableEq J]
    (S : Finset X) (f : X → I) (g : X → J) {K : ℝ}
    (hK : ∀ i, (((S.filter (fun x => f x = i)).image g).card : ℝ) ≤ K) :
    (∑ j ∈ S.image g, (((S.filter (fun x => g x = j)).image f).card : ℝ)) ≤
      K * (S.image f).card := by
  rw [← card_pair_image_eq_sum]
  apply Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers
    S (fun x => (f x, g x)) f
  intro i
  have hpair : (S.filter (fun x => f x = i)).image (fun x => (f x, g x)) =
      ((S.filter (fun x => f x = i)).image g).image (fun j => (i, j)) := by
    ext p
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hxi⟩, rfl⟩
      exact ⟨g x, ⟨x, ⟨hx, hxi⟩, rfl⟩, by simp only [hxi]⟩
    · rintro ⟨j, ⟨x, ⟨hx, hxi⟩, rfl⟩, rfl⟩
      exact ⟨x, ⟨hx, hxi⟩, by simp only [hxi]⟩
  rw [hpair, card_image_of_injective _ (fun j j' h => Prod.mk.inj h |>.2)]
  exact hK i

/-- Few coarse fibers can have a large fine image. The fine-to-coarse
overlap is kept explicit, so the meshes need not be nested. -/
theorem large_image_fibers_bound {X I J : Type*} [DecidableEq I] [DecidableEq J]
    (S : Finset X) (f : X → I) (g : X → J) {K T : ℝ}
    (_hT : 0 < T)
    (hK : ∀ i, (((S.filter (fun x => f x = i)).image g).card : ℝ) ≤ K) :
    T * ((S.image g |>.filter
      (fun j => T < (((S.filter (fun x => g x = j)).image f).card : ℝ))).card : ℝ) ≤
        K * (S.image f).card := by
  classical
  let B := (S.image g).filter
    (fun j => T < (((S.filter (fun x => g x = j)).image f).card : ℝ))
  calc
    T * (B.card : ℝ) = ∑ _j ∈ B, T := by simp [mul_comm]
    _ ≤ ∑ j ∈ B, (((S.filter (fun x => g x = j)).image f).card : ℝ) :=
      sum_le_sum fun j hj => (mem_filter.mp hj).2.le
    _ ≤ ∑ j ∈ S.image g,
        (((S.filter (fun x => g x = j)).image f).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ K * (S.image f).card := sum_image_card_fibers_le S f g hK

/-- Robust coarse images permit deletion of all strips with excessive fine
population. Every retained strip is kept in full. -/
theorem prune_large_image_fibers {X I J : Type*} [DecidableEq X]
    [DecidableEq I] [DecidableEq J]
    (S : Finset X) (μ : X → ℝ) (f : X → I) (g : X → J) {K T L τ : ℝ}
    (hT : 0 < T)
    (hK : ∀ i, (((S.filter (fun x => f x = i)).image g).card : ℝ) ≤ K)
    (hbudget : K * (S.image f).card < L * T)
    (hrobust : ∀ Q : Finset X, Q ⊆ S → τ ≤ ∑ x ∈ Q, μ x →
      L ≤ ((Q.image g).card : ℝ)) :
    ∃ G : Finset X, G ⊆ S ∧ (∑ x ∈ S \ G, μ x) < τ ∧
      (∀ j, (((G.filter (fun x => g x = j)).image f).card : ℝ) ≤ T) ∧
      (∀ x ∈ G, ∀ y ∈ S, g y = g x → y ∈ G) := by
  classical
  let G := S.filter (fun x =>
    (((S.filter (fun y => g y = g x)).image f).card : ℝ) ≤ T)
  let B := (S.image g).filter (fun j =>
    T < (((S.filter (fun x => g x = j)).image f).card : ℝ))
  have hB : (B.card : ℝ) < L := by
    have hh := large_image_fibers_bound S f g hT hK
    change T * (B.card : ℝ) ≤ K * (S.image f).card at hh
    nlinarith
  have hsub : (S \ G).image g ⊆ B := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    obtain ⟨hxS, hxG⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨mem_image_of_mem g hxS, ?_⟩
    exact lt_of_not_ge (fun h => hxG (mem_filter.mpr ⟨hxS, h⟩))
  have hsmall : (((S \ G).image g).card : ℝ) < L :=
    (Nat.cast_le.mpr (card_le_card hsub)).trans_lt hB
  refine ⟨G, filter_subset _ _,
    mass_lt_of_image_card_lt S (S \ G) μ g hrobust sdiff_subset hsmall, ?_, ?_⟩
  · intro j
    by_cases hj : (((S.filter (fun x => g x = j)).image f).card : ℝ) ≤ T
    · exact (Nat.cast_le.mpr (card_le_card (image_subset_image
        (filter_subset_filter _ (filter_subset _ _))))).trans hj
    · have hempty : G.filter (fun x => g x = j) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxG, hxj⟩ := mem_filter.mp hx
        have hh := (mem_filter.mp hxG).2
        rw [hxj] at hh
        exact hj hh
      simp only [hempty, image_empty, card_empty, Nat.cast_zero]
      exact hT.le
  · intro x hx y hy hxy
    refine mem_filter.mpr ⟨hy, ?_⟩
    simpa only [hxy] using (mem_filter.mp hx).2

end Submission.Obl.br3_rw_two_scale_projection_exclusion
