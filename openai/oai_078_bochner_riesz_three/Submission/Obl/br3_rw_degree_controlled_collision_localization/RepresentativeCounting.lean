import Submission.Obl.br3_rw_degree_controlled_collision_localization.Residues
import Submission.Obl.br3_isotropic_grid_projections.Counting

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open scoped BigOperators

/-- Charge distinct labels to disjoint original fibers. -/
theorem label_mass_budget {X K : Type*} [DecidableEq K]
    (T : Finset X) (tag : X → K) (B : Finset K) {M : ℝ}
    (hfloor : ∀ c ∈ B, M ≤ ((T.filter (fun l => tag l = c)).card : ℝ)) :
    M * B.card ≤ (T.card : ℝ) := by
  classical
  calc
    _ = ∑ _c ∈ B, M := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ c ∈ B, ((T.filter (fun l => tag l = c)).card : ℝ) :=
      Finset.sum_le_sum hfloor
    _ = ((T.filter (fun l => tag l ∈ B)).card : ℝ) := by
      exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter T B tag
    _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))

/-- The same charge restricted to a predicate on representatives. -/
theorem representative_filter_budget {X K Z : Type*}
    [DecidableEq K] [DecidableEq Z] (T : Finset X) (tag : X → K)
    (B : Finset K) (rep : K → Z) (p : Z → Prop) [DecidablePred p]
    {M : ℝ} (hM : 0 ≤ M) (hinj : Set.InjOn rep B)
    (hfloor : ∀ c ∈ B, M ≤ ((T.filter (fun l => tag l = c)).card : ℝ)) :
    M * (((B.image rep).filter p).card : ℝ) ≤
      ((T.filter (fun l => p (rep (tag l)))).card : ℝ) := by
  classical
  let C := B.filter (fun c => p (rep c))
  have he : (B.image rep).filter p = C.image rep := by
    rw [Finset.filter_image]
  have hcard : ((B.image rep).filter p).card = C.card := by
    rw [he, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
  rw [hcard]
  apply label_mass_budget (T.filter (fun l => p (rep (tag l)))) tag C
  intro c hc
  have hp : p (rep c) := (Finset.mem_filter.mp hc).2
  have hf : (T.filter (fun l => p (rep (tag l)))).filter (fun l => tag l = c) =
      T.filter (fun l => tag l = c) := by
    ext l
    simp only [Finset.mem_filter]
    constructor
    · tauto
    · rintro ⟨hl, htag⟩
      exact ⟨⟨hl, by simpa only [htag] using hp⟩, htag⟩
  rw [hf]
  exact hfloor c (Finset.mem_filter.mp hc).1

/-- Deleting original classes below a mass floor has only its explicit
threshold-times-label-count cost, even inside a previously retained subset. -/
theorem original_heavy_classes {X K : Type*} [DecidableEq X] [DecidableEq K]
    (T V : Finset X) (tag : X → K) (hVT : V ⊆ T)
    {M N A R : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hlabels : ((T.image tag).card : ℝ) ≤ N)
    (hcap : ∀ c : K, ((T.filter (fun l => tag l = c)).card : ℝ) ≤ A)
    (hret : R ≤ (V.card : ℝ)) (hsmall : M * N ≤ R / 2) :
    ∃ B : Finset K,
      B ⊆ T.image tag ∧
      (∀ c ∈ B, M ≤ ((T.filter (fun l => tag l = c)).card : ℝ) ∧
        ∃ l ∈ V, tag l = c) ∧ R / 2 ≤ A * B.card := by
  classical
  let H := V.filter (fun l => M ≤ ((T.filter (fun u => tag u = tag l)).card : ℝ))
  let L := V.filter (fun l => ¬ M ≤ ((T.filter (fun u => tag u = tag l)).card : ℝ))
  have hH : H ⊆ T := (Finset.filter_subset _ _).trans hVT
  have hL : L ⊆ T := (Finset.filter_subset _ _).trans hVT
  have hlight : (L.card : ℝ) ≤ M * N := by
    have hc : (L.card : ℝ) ≤ M * (L.image tag).card := by
      apply Submission.Obl.br3_isotropic_grid_projections.card_le_of_fibers L tag
      intro c
      by_cases hc : (L.filter (fun l => tag l = c)).Nonempty
      · obtain ⟨l, hl⟩ := hc
        have htag := (Finset.mem_filter.mp hl).2
        have hlo := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
        change ¬ M ≤ ((T.filter (fun u => tag u = tag l)).card : ℝ) at hlo
        rw [htag] at hlo
        exact (Nat.cast_le.mpr (Finset.card_le_card
          (Finset.filter_subset_filter _ hL))).trans (le_of_lt (lt_of_not_ge hlo))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hc, Finset.card_empty, Nat.cast_zero]
        exact hM
    exact hc.trans (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hL))).trans hlabels) hM)
  have hheavy : (H.card : ℝ) ≤ A * (H.image tag).card := by
    apply Submission.Obl.br3_isotropic_grid_projections.card_le_of_fibers H tag
    intro c
    exact (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.filter_subset_filter _ hH))).trans (hcap c)
  have hcard : (H.card : ℝ) + L.card = V.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not
      (s := V) (p := fun l => M ≤ ((T.filter (fun u => tag u = tag l)).card : ℝ))
  refine ⟨H.image tag, Finset.image_subset_image hH, ?_, ?_⟩
  · intro c hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨(Finset.mem_filter.mp hl).2, ⟨l, (Finset.mem_filter.mp hl).1, rfl⟩⟩
  · linarith

end Submission.Obl.br3_rw_degree_controlled_collision_localization
