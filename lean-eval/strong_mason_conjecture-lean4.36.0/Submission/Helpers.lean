import ChallengeDeps

open LeanEval.Combinatorics.StrongMason

namespace Submission.Helpers

/-- Independent finsets of a prescribed cardinality. -/
noncomputable def independentFinsets {α : Type*} (M : Matroid α) [M.Finite]
    (k : ℕ) : Finset (Finset α) := by
  classical
  exact (M.ground_finite.toFinset.powersetCard k).filter fun I ↦ M.Indep I

theorem mem_independentFinsets {α : Type*} (M : Matroid α) [M.Finite]
    (k : ℕ) (I : Finset α) :
    I ∈ independentFinsets M k ↔ I.card = k ∧ M.Indep I := by
  classical
  simp only [independentFinsets, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hcard⟩, hI⟩
    exact ⟨hcard, hI⟩
  · rintro ⟨hcard, hI⟩
    refine ⟨⟨?_, hcard⟩, hI⟩
    intro e he
    rw [M.ground_finite.mem_toFinset]
    exact hI.subset_ground he

theorem independentSetCount_eq_card {α : Type*} (M : Matroid α) [M.Finite]
    (k : ℕ) : independentSetCount M k = (independentFinsets M k).card := by
  classical
  unfold independentSetCount
  rw [show {I ∈ Set.powersetCard α k | M.Indep I} =
      (independentFinsets M k : Set (Finset α)) by
    ext I
    simp only [Set.mem_setOf_eq, Set.powersetCard.mem_iff, Finset.mem_coe,
      mem_independentFinsets]]
  exact Set.ncard_coe_finset _

/-- Passing to the ground-set subtype does not change the number of
independent sets of any given cardinality. -/
theorem independentSetCount_restrictSubtype_ground {α : Type*}
    (M : Matroid α) [M.Finite] (k : ℕ) :
    independentSetCount (M.restrictSubtype M.E) k = independentSetCount M k := by
  classical
  let groundEmb : M.E ↪ α :=
    ⟨Subtype.val, Subtype.val_injective⟩
  have groundEmb_image (S : Set M.E) :
      (groundEmb : M.E → α) '' S = Subtype.val '' S := by
    ext e
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [independentSetCount_eq_card, independentSetCount_eq_card]
  apply Finset.card_bij
      (s := independentFinsets (M.restrictSubtype M.E) k)
      (t := independentFinsets M k)
      (fun J _ ↦ J.map groundEmb)
  · intro J hJ
    rw [mem_independentFinsets] at hJ ⊢
    refine ⟨?_, ?_⟩
    · rw [Finset.card_map]
      exact hJ.1
    rw [Matroid.restrictSubtype_indep_iff] at hJ
    rw [Finset.coe_map, groundEmb_image]
    exact hJ.2
  · intro J₁ hJ₁ J₂ hJ₂ hEq
    exact Finset.map_injective groundEmb hEq
  · intro I hI
    have hI' := (mem_independentFinsets M k I).mp hI
    let emb : ↥I ↪ M.E :=
      ⟨fun e ↦ ⟨e.1, hI'.2.subset_ground e.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun e : M.E ↦ e.1) h)⟩
    let J : Finset M.E := I.attach.map emb
    have hmap : J.map groundEmb = I := by
      ext e
      constructor
      · intro he
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
        change (x : α) ∈ I
        change x ∈ I.attach.map emb at hx
        obtain ⟨y, -, hxy⟩ := Finset.mem_map.mp hx
        have hyx : (y : α) = (x : α) :=
          congrArg (fun z : M.E ↦ (z : α)) hxy
        rw [← hyx]
        exact y.property
      · intro he
        let y : ↥I := ⟨e, he⟩
        have hy : y ∈ I.attach := by simp [y]
        have hyJ : emb y ∈ J := by
          change emb y ∈ I.attach.map emb
          exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
        exact Finset.mem_map.mpr ⟨emb y, hyJ, rfl⟩
    have hcardJ : J.card = I.card := by
      calc
        J.card = (J.map groundEmb).card :=
          (Finset.card_map _).symm
        _ = I.card := congrArg Finset.card hmap
    have hJ : J ∈ independentFinsets (M.restrictSubtype M.E) k := by
      rw [mem_independentFinsets]
      refine ⟨by simpa only [hcardJ] using hI'.1, ?_⟩
      rw [Matroid.restrictSubtype_indep_iff]
      have hcoe : ((J.map groundEmb : Finset α) : Set α) =
          (I : Set α) := congrArg (fun K : Finset α ↦ (K : Set α)) hmap
      rw [Finset.coe_map, groundEmb_image] at hcoe
      rw [hcoe]
      exact hI'.2
    exact ⟨J, hJ, hmap⟩

end Submission.Helpers
