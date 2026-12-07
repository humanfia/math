import Submission.DensityHalesJewett.Tiling

open Combinatorics

namespace Submission.Helpers

lemma map_subspacePullback {k r n : ℕ}
    (subspace : Subspace (Fin r) (Fin k) (Fin n))
    (words : Finset (Fin n → Fin k)) :
    (subspacePullback subspace words).map (subspaceEmbedding subspace) =
      subspaceImage subspace ∩ words := by
  ext word
  constructor
  · intro hword
    simp only [Finset.mem_map] at hword
    obtain ⟨parameters, hparameters, rfl⟩ := hword
    rw [Finset.mem_inter]
    exact ⟨mem_subspaceImage.mpr ⟨parameters, rfl⟩,
      mem_subspacePullback.mp hparameters⟩
  · intro hword
    rw [Finset.mem_inter] at hword
    obtain ⟨parameters, rfl⟩ := mem_subspaceImage.mp hword.1
    simp only [Finset.mem_map]
    exact ⟨parameters, mem_subspacePullback.mpr hword.2, rfl⟩

lemma card_inter_subspaceImage {k r n : ℕ}
    (subspace : Subspace (Fin r) (Fin k) (Fin n))
    (words : Finset (Fin n → Fin k)) :
    (words ∩ subspaceImage subspace).card = (subspacePullback subspace words).card := by
  rw [Finset.inter_comm, ← map_subspacePullback subspace words, Finset.card_map]

lemma card_inter_union_eq_sum_pullback {k r n : ℕ}
    (words : Finset (Fin n → Fin k))
    {tiles : List (Subspace (Fin r) (Fin k) (Fin n))}
    (htiles : PairwiseDisjointSubspaceImages tiles) :
    (words ∩ subspaceImagesUnion tiles).card =
      (tiles.map fun tile => (subspacePullback tile words).card).sum := by
  rw [Submission.Helpers.card_inter_subspaceImagesUnion words htiles]
  apply congrArg List.sum
  apply List.map_congr_left
  intro tile htile
  exact card_inter_subspaceImage tile words

lemma exists_tile_density_ge_of_union_correlation {k r n : ℕ} (hk : 1 ≤ k)
    (factor : ℚ) (words : Finset (Fin n → Fin k))
    {tiles : List (Subspace (Fin r) (Fin k) (Fin n))}
    (htiles : PairwiseDisjointSubspaceImages tiles)
    (hcorrelation : factor * wordDensity k n (subspaceImagesUnion tiles) <
      wordDensity k n (words ∩ subspaceImagesUnion tiles)) :
    ∃ tile ∈ tiles, factor ≤ wordDensity k r (subspacePullback tile words) := by
  by_contra h
  push Not at h
  have htilesNonempty : tiles ≠ [] := by
    intro hempty
    subst tiles
    simp [wordDensity] at hcorrelation
  have hpower : (0 : ℚ) < k ^ r := by positivity
  have hpoint : ∀ tile ∈ tiles,
      ((subspacePullback tile words).card : ℚ) < factor * (k ^ r : ℚ) := by
    intro tile htile
    have hdensity := h tile htile
    rw [wordDensity, div_lt_iff₀ hpower] at hdensity
    simpa [mul_comm] using hdensity
  obtain ⟨witness, hwitness⟩ := List.exists_mem_of_ne_nil tiles htilesNonempty
  have hsum :
      ((tiles.map fun tile => ((subspacePullback tile words).card : ℚ)).sum) <
        (tiles.map fun _tile => factor * (k ^ r : ℚ)).sum := by
    apply List.sum_lt_sum _ _
    · intro tile htile
      exact (hpoint tile htile).le
    · exact ⟨witness, hwitness, hpoint witness hwitness⟩
  have hcardIntersection :
      (((words ∩ subspaceImagesUnion tiles).card : ℕ) : ℚ) =
        (tiles.map fun tile => ((subspacePullback tile words).card : ℚ)).sum := by
    rw [card_inter_union_eq_sum_pullback words htiles]
    rw [Nat.cast_list_sum]
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro tile htile
    rfl
  have hcardUnion :
      (((subspaceImagesUnion tiles).card : ℕ) : ℚ) =
        tiles.length * (k ^ r : ℚ) := by
    rw [card_subspaceImagesUnion htiles]
    norm_cast
  have hsumConst :
      (tiles.map fun _tile => factor * (k ^ r : ℚ)).sum =
        factor * (tiles.length * (k ^ r : ℚ)) := by
    change (tiles.map (Function.const _ (factor * (k ^ r : ℚ)))).sum = _
    rw [List.map_const, List.sum_replicate]
    simp [nsmul_eq_mul]
    ring
  have hcards :
      (((words ∩ subspaceImagesUnion tiles).card : ℕ) : ℚ) <
        factor * (((subspaceImagesUnion tiles).card : ℕ) : ℚ) := by
    rw [hcardIntersection, hcardUnion]
    exact hsum.trans_eq hsumConst
  have hglobalCards :=
    (mul_wordDensity_lt_wordDensity_iff hk factor
      (subspaceImagesUnion tiles) (words ∩ subspaceImagesUnion tiles)).mp hcorrelation
  exact (not_lt_of_ge hcards.le) hglobalCards

lemma wordDensity_mono {k n : ℕ} (hk : 1 ≤ k)
    {first second : Finset (Fin n → Fin k)} (hsubset : first ⊆ second) :
    wordDensity k n first ≤ wordDensity k n second := by
  have hpower : (0 : ℚ) < k ^ n := by positivity
  unfold wordDensity
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Finset.card_le_card hsubset) hpower.le

lemma wordDensity_le_add_of_subset_union {k n : ℕ} (hk : 1 ≤ k)
    {first second third : Finset (Fin n → Fin k)}
    (hsubset : first ⊆ second ∪ third) :
    wordDensity k n first ≤ wordDensity k n second + wordDensity k n third := by
  have hcard : first.card ≤ second.card + third.card :=
    (Finset.card_le_card hsubset).trans (Finset.card_union_le second third)
  have hpower : (0 : ℚ) < k ^ n := by positivity
  unfold wordDensity
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hpower.le

lemma inter_subset_inter_union_sdiff {α : Type*} [DecidableEq α]
    {selected structured covered : Finset α} :
    selected ∩ structured ⊆ (selected ∩ covered) ∪ (structured \ covered) := by
  intro point hpoint
  rw [Finset.mem_inter] at hpoint
  by_cases hpointCovered : point ∈ covered
  · rw [Finset.mem_union, Finset.mem_inter]
    exact Or.inl ⟨hpoint.1, hpointCovered⟩
  · rw [Finset.mem_union, Finset.mem_sdiff]
    exact Or.inr ⟨hpoint.2, hpointCovered⟩

def HasPrescribedDensityIncrement (k r n : ℕ)
    (_density increment : ℚ) (words : Finset (Fin n → Fin (k + 1))) : Prop :=
  ∃ subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n),
    wordDensity (k + 1) n words + increment ≤
      wordDensity (k + 1) r (subspacePullback subspace words)

def PrescribedDensityIncrement (k : ℕ) : Prop :=
  ∀ density : ℚ, 0 < density →
    ∃ increment : ℚ, 0 < increment ∧ ∀ r : ℕ,
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ words : Finset (Fin n → Fin (k + 1)),
          density ≤ wordDensity (k + 1) n words → LineFree words →
            HasPrescribedDensityIncrement k r n density increment words

set_option maxHeartbeats 400000 in
theorem prescribedDensityIncrement (k : ℕ) (hk : 2 ≤ k)
    (hDHJ : DensityHalesJewettFor k) : PrescribedDensityIncrement k := by
  intro density hdensity
  obtain ⟨correlationGain, hcorrelationGain, hcorrelation⟩ :=
    structuredInsensitiveCorrelation k hk hDHJ density hdensity
  let eta : ℚ := min correlationGain 1
  have heta : 0 < eta := by
    dsimp [eta]
    exact lt_min hcorrelationGain zero_lt_one
  have hetaCorrelation : eta ≤ correlationGain := by
    exact min_le_left _ _
  have hetaOne : eta ≤ 1 := by
    exact min_le_right _ _
  let increment : ℚ := eta / 2
  have hincrement : 0 < increment := by
    dsimp [increment]
    positivity
  refine ⟨increment, hincrement, fun r => ?_⟩
  let error : ℚ := eta ^ 2 / (4 * k : ℕ)
  have herror : 0 < error := by
    dsimp [error]
    positivity
  obtain ⟨tilingMinimum, htiling⟩ :=
    insensitiveIntersectionTiling k hk hDHJ error herror r
  obtain ⟨N, hN⟩ := hcorrelation tilingMinimum
  refine ⟨N, fun n hn words hwords hfree => ?_⟩
  obtain ⟨m, hmTiling, outer, families, hproperties⟩ :=
    hN n hn words hwords hfree
  dsimp only at hproperties
  let pulled := subspacePullback outer words
  let structured := insensitiveIntersection Finset.univ families
  let currentDensity := wordDensity (k + 1) n words
  have hpulledFree : LineFree pulled := hproperties.1
  have hfamilies : ∀ index,
      IsLastSymbolInsensitive k m index (families index) := hproperties.2.1
  have hstructuredDensity : correlationGain ≤
      wordDensity (k + 1) m structured := hproperties.2.2.1
  have hcorrelated :
      (currentDensity + correlationGain) * wordDensity (k + 1) m structured <
        wordDensity (k + 1) m (pulled ∩ structured) := hproperties.2.2.2
  have hetaSquared : eta ^ 2 ≤ eta := by
    nlinarith [sq_nonneg eta]
  have htilingDensity :
      2 * (k : ℚ) * error ≤ wordDensity (k + 1) m structured := by
    calc
      2 * (k : ℚ) * error = eta ^ 2 / 2 := by
        dsimp [error]
        norm_num only [Nat.cast_mul, Nat.cast_ofNat]
        field_simp
        ring
      _ ≤ eta := by nlinarith
      _ ≤ correlationGain := hetaCorrelation
      _ ≤ _ := hstructuredDensity
  obtain ⟨tiles, htilesPairwise, htilesSubset, hresidual⟩ :=
    htiling m hmTiling families hfamilies htilingDensity
  let covered := subspaceImagesUnion tiles
  have hcoveredDensity :
      wordDensity (k + 1) m covered ≤ wordDensity (k + 1) m structured :=
    wordDensity_mono (by omega) htilesSubset
  have hintersectionSplit :
      wordDensity (k + 1) m (pulled ∩ structured) ≤
        wordDensity (k + 1) m (pulled ∩ covered) +
          wordDensity (k + 1) m (structured \ covered) := by
    apply wordDensity_le_add_of_subset_union (by omega)
    exact inter_subset_inter_union_sdiff
  have hresidualEta :
      wordDensity (k + 1) m (structured \ covered) < eta ^ 2 / 4 := by
    have herrorIdentity : (k : ℚ) * error = eta ^ 2 / 4 := by
      dsimp [error]
      norm_num only [Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    exact hresidual.trans_eq herrorIdentity
  have hstructuredEta : eta ≤ wordDensity (k + 1) m structured :=
    hetaCorrelation.trans hstructuredDensity
  have hcorrelatedEta :
      (currentDensity + eta) * wordDensity (k + 1) m structured <
        wordDensity (k + 1) m (pulled ∩ structured) := by
    have hstructuredNonneg :
        0 ≤ wordDensity (k + 1) m structured := by
      unfold wordDensity
      positivity
    have hfactor : currentDensity + eta ≤ currentDensity + correlationGain :=
      by linarith
    exact (mul_le_mul_of_nonneg_right hfactor hstructuredNonneg).trans_lt hcorrelated
  have hresidualSmall :
      wordDensity (k + 1) m (structured \ covered) <
        (eta / 2) * wordDensity (k + 1) m structured := by
    have hhalfEta : eta ^ 2 / 4 < eta ^ 2 / 2 := by
      nlinarith [sq_pos_of_pos heta]
    have hhalfStructured : eta ^ 2 / 2 ≤
        (eta / 2) * wordDensity (k + 1) m structured := by
      have := mul_le_mul_of_nonneg_left hstructuredEta (show 0 ≤ eta / 2 by positivity)
      nlinarith
    exact hresidualEta.trans (hhalfEta.trans_le hhalfStructured)
  have hfactorNonneg : 0 ≤ currentDensity + increment := by
    dsimp [currentDensity, wordDensity]
    positivity
  have hcoveredFactor :
      (currentDensity + increment) * wordDensity (k + 1) m covered ≤
        (currentDensity + increment) * wordDensity (k + 1) m structured :=
    mul_le_mul_of_nonneg_left hcoveredDensity hfactorNonneg
  have hunionCorrelation :
      (currentDensity + increment) * wordDensity (k + 1) m covered <
        wordDensity (k + 1) m (pulled ∩ covered) := by
    have hincrementIdentity : increment = eta / 2 := rfl
    rw [hincrementIdentity] at hcoveredFactor ⊢
    nlinarith [hcorrelatedEta, hintersectionSplit, hresidualSmall]
  obtain ⟨tile, htile, htileDensity⟩ :=
    exists_tile_density_ge_of_union_correlation (by omega)
      (currentDensity + increment) pulled htilesPairwise hunionCorrelation
  refine ⟨composeSubspace outer tile, ?_⟩
  rw [subspacePullback_composeSubspace]
  simpa only [pulled, currentDensity] using htileDensity

end Submission.Helpers
