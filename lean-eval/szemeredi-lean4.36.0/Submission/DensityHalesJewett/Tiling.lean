import Submission.DensityHalesJewett.Correlation

open Combinatorics

namespace Submission.Helpers

lemma lastSymbolEquivalent_subspace {k r n : ℕ} {i : Fin k}
    (subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n))
    {first second : Fin r → Fin (k + 1)}
    (heq : LastSymbolEquivalent k r i first second) :
    LastSymbolEquivalent k n i (subspace first) (subspace second) := by
  unfold LastSymbolEquivalent at heq ⊢
  funext coordinate
  cases hcoordinate : subspace.idxFun coordinate with
  | inl value =>
      simp [replaceLastSymbol, Subspace.coe_apply, hcoordinate]
  | inr parameter =>
      simpa [replaceLastSymbol, Subspace.coe_apply, hcoordinate] using congrFun heq parameter

lemma insensitive_subspacePullback_any {k r n : ℕ} {i : Fin k}
    (subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n))
    {words : Finset (Fin n → Fin (k + 1))}
    (hwords : IsLastSymbolInsensitive k n i words) :
    IsLastSymbolInsensitive k r i (subspacePullback subspace words) := by
  intro first second heq
  rw [mem_subspacePullback, mem_subspacePullback]
  exact hwords (lastSymbolEquivalent_subspace subspace heq)

def lowerLastReplacement {k n : ℕ} (i : Fin k) (word : Fin n → Fin (k + 1)) :
    Fin n → Fin k := fun coordinate =>
  if hlast : word coordinate = Fin.last k then i
  else ⟨word coordinate, by
    have hle : (word coordinate).val ≤ k := Nat.le_of_lt_succ (word coordinate).isLt
    have hne : (word coordinate).val ≠ k := by
      intro heq
      apply hlast
      exact Fin.ext heq
    omega⟩

lemma lowerLastReplacement_castSucc {k n : ℕ} (i : Fin k)
    (word : Fin n → Fin (k + 1)) :
    (fun coordinate => (lowerLastReplacement i word coordinate).castSucc) =
      replaceLastSymbol k n i word := by
  funext coordinate
  by_cases hlast : word coordinate = Fin.last k
  · simp [lowerLastReplacement, replaceLastSymbol, hlast]
  · apply Fin.ext
    simp [lowerLastReplacement, replaceLastSymbol, hlast]

def subspaceImage {k r n : ℕ}
    (subspace : Subspace (Fin r) (Fin k) (Fin n)) : Finset (Fin n → Fin k) :=
  Finset.univ.image subspace

@[simp] lemma mem_subspaceImage {k r n : ℕ}
    {subspace : Subspace (Fin r) (Fin k) (Fin n)} {word : Fin n → Fin k} :
    word ∈ subspaceImage subspace ↔ ∃ parameters, subspace parameters = word := by
  simp [subspaceImage]

@[simp] lemma card_subspaceImage {k r n : ℕ}
    (subspace : Subspace (Fin r) (Fin k) (Fin n)) :
    (subspaceImage subspace).card = k ^ r := by
  rw [subspaceImage, Finset.card_image_of_injective _ (subspace_injective subspace)]
  simp

lemma exists_subspaceImage_subset_of_containsLowerAlphabetSubspace {k r n : ℕ}
    (i : Fin k) {words : Finset (Fin n → Fin (k + 1))}
    (hwords : IsLastSymbolInsensitive k n i words)
    (hcontains : ContainsLowerAlphabetSubspace k r n words) :
    ∃ subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n),
      SubspaceConstantsAvoidLast subspace ∧ subspaceImage subspace ⊆ words := by
  obtain ⟨subspace, hconstants, hlower⟩ :=
    exists_constantsAvoidLast_of_containsLowerAlphabetSubspace i hwords hcontains
  refine ⟨subspace, hconstants, fun word hword => ?_⟩
  obtain ⟨parameters, rfl⟩ := mem_subspaceImage.mp hword
  let lower := lowerLastReplacement i parameters
  have hlowerMem : subspace (fun parameter => (lower parameter).castSucc) ∈ words :=
    hlower lower
  apply (hwords (lastSymbolEquivalent_replaceLastSymbol k n i _)).mpr
  rw [← commutesWithLastReplacement_of_constantsAvoidLast i hconstants]
  rw [← lowerLastReplacement_castSucc i parameters]
  exact hlowerMem

def subspaceImagesUnion {k r n : ℕ}
    (tiles : List (Subspace (Fin r) (Fin k) (Fin n))) : Finset (Fin n → Fin k) :=
  (tiles.map subspaceImage).foldr (· ∪ ·) ∅

@[simp] lemma subspaceImagesUnion_nil {k r n : ℕ} :
    subspaceImagesUnion (k := k) (r := r) (n := n) [] = ∅ := rfl

@[simp] lemma subspaceImagesUnion_cons {k r n : ℕ}
    (tile : Subspace (Fin r) (Fin k) (Fin n)) (tiles : List (Subspace (Fin r) (Fin k) (Fin n))) :
    subspaceImagesUnion (tile :: tiles) =
      subspaceImage tile ∪ subspaceImagesUnion tiles := rfl

def PairwiseDisjointSubspaceImages {k r n : ℕ}
    (tiles : List (Subspace (Fin r) (Fin k) (Fin n))) : Prop :=
  (tiles.map subspaceImage).Pairwise Disjoint

@[simp] lemma pairwiseDisjointSubspaceImages_nil {k r n : ℕ} :
    PairwiseDisjointSubspaceImages (k := k) (r := r) (n := n) [] := by
  simp [PairwiseDisjointSubspaceImages]

@[simp] lemma pairwiseDisjointSubspaceImages_cons {k r n : ℕ}
    {tile : Subspace (Fin r) (Fin k) (Fin n)}
    {tiles : List (Subspace (Fin r) (Fin k) (Fin n))} :
    PairwiseDisjointSubspaceImages (tile :: tiles) ↔
      (∀ other ∈ tiles, Disjoint (subspaceImage tile) (subspaceImage other)) ∧
        PairwiseDisjointSubspaceImages tiles := by
  simp [PairwiseDisjointSubspaceImages]

lemma mem_subspaceImagesUnion_of_mem {k r n : ℕ}
    {tile : Subspace (Fin r) (Fin k) (Fin n)}
    {tiles : List (Subspace (Fin r) (Fin k) (Fin n))}
    (htile : tile ∈ tiles) : subspaceImage tile ⊆ subspaceImagesUnion tiles := by
  induction tiles with
  | nil => simp at htile
  | cons head tail ih =>
      simp only [List.mem_cons] at htile
      rw [subspaceImagesUnion_cons]
      rcases htile with rfl | htile
      · exact Finset.subset_union_left
      · exact Finset.Subset.trans (ih htile) Finset.subset_union_right

@[simp] lemma mem_subspaceImagesUnion {k r n : ℕ}
    {word : Fin n → Fin k} {tiles : List (Subspace (Fin r) (Fin k) (Fin n))} :
    word ∈ subspaceImagesUnion tiles ↔
      ∃ tile ∈ tiles, word ∈ subspaceImage tile := by
  induction tiles with
  | nil => simp
  | cons tile tiles ih => simp [ih]

lemma card_subspaceImagesUnion {k r n : ℕ}
    {tiles : List (Subspace (Fin r) (Fin k) (Fin n))}
    (htiles : PairwiseDisjointSubspaceImages tiles) :
    (subspaceImagesUnion tiles).card = tiles.length * k ^ r := by
  induction tiles with
  | nil => simp
  | cons tile tiles ih =>
      rw [pairwiseDisjointSubspaceImages_cons] at htiles
      rw [subspaceImagesUnion_cons,
        Finset.card_union_of_disjoint, card_subspaceImage, ih htiles.2]
      · simp only [List.length_cons, Nat.add_mul, one_mul]
        ac_rfl
      · rw [Finset.disjoint_left]
        intro word hword hrest
        obtain ⟨other, hother, hwordOther⟩ := mem_subspaceImagesUnion.mp hrest
        exact Finset.disjoint_left.mp (htiles.1 other hother) hword hwordOther

noncomputable def identitySubspace (k n : ℕ) : Subspace (Fin n) (Fin k) (Fin n) where
  idxFun := Sum.inr
  proper parameter := ⟨parameter, rfl⟩

@[simp] lemma identitySubspace_apply (k n : ℕ) (word : Fin n → Fin k) :
    identitySubspace k n word = word := by
  funext coordinate
  simp [identitySubspace, Subspace.coe_apply]

lemma wordSuffixFiber_eq_subspacePullback {k m n : ℕ}
    (words : Finset (Fin (m + n) → Fin k)) (head : Fin m → Fin k) :
    wordSuffixFiber k m n words head =
      subspacePullback (fixedPrefixSubspace head (identitySubspace k n)) words := by
  ext tail
  simp [fixedPrefixSubspace_apply]

lemma insensitive_wordSuffixFiber {k m n : ℕ} {i : Fin k}
    {words : Finset (Fin (m + n) → Fin (k + 1))}
    (hwords : IsLastSymbolInsensitive k (m + n) i words) (head : Fin m → Fin (k + 1)) :
    IsLastSymbolInsensitive k n i (wordSuffixFiber (k + 1) m n words head) := by
  rw [wordSuffixFiber_eq_subspacePullback]
  exact insensitive_subspacePullback_any _ hwords

lemma subspaceImage_fixedPrefixSubspace_subset {k m r n : ℕ}
    {words : Finset (Fin (m + n) → Fin k)} (head : Fin m → Fin k)
    {subspace : Subspace (Fin r) (Fin k) (Fin n)}
    (hsubspace : subspaceImage subspace ⊆ wordSuffixFiber k m n words head) :
    subspaceImage (fixedPrefixSubspace head subspace) ⊆ words := by
  intro word hword
  obtain ⟨parameters, rfl⟩ := mem_subspaceImage.mp hword
  rw [fixedPrefixSubspace_apply]
  exact mem_wordSuffixFiber.mp (hsubspace (mem_subspaceImage.mpr ⟨parameters, rfl⟩))

lemma disjoint_subspaceImage_fixedPrefixSubspace {k m r n : ℕ}
    {firstHead secondHead : Fin m → Fin k} (hne : firstHead ≠ secondHead)
    (firstSubspace secondSubspace : Subspace (Fin r) (Fin k) (Fin n)) :
    Disjoint (subspaceImage (fixedPrefixSubspace firstHead firstSubspace))
      (subspaceImage (fixedPrefixSubspace secondHead secondSubspace)) := by
  rw [Finset.disjoint_left]
  intro word hfirst hsecond
  obtain ⟨firstParameters, hfirstParameters⟩ := mem_subspaceImage.mp hfirst
  obtain ⟨secondParameters, hsecondParameters⟩ := mem_subspaceImage.mp hsecond
  apply hne
  have hword :
      (wordBlockEquiv k m n).symm (firstHead, firstSubspace firstParameters) =
        (wordBlockEquiv k m n).symm (secondHead, secondSubspace secondParameters) := by
    simpa only [fixedPrefixSubspace_apply] using hfirstParameters.trans hsecondParameters.symm
  exact congrArg Prod.fst ((wordBlockEquiv k m n).symm.injective hword)

noncomputable def lowerAlphabetTileSubspace {k q r n : ℕ} (i : Fin k)
    (hq : 1 ≤ q) (hAt : LowerAlphabetDensityHalesJewettAt k q r n)
    (words : Finset (Fin n → Fin (k + 1))) :
    Subspace (Fin r) (Fin (k + 1)) (Fin n) :=
  let dense : Finset (Fin n → Fin (k + 1)) :=
    if (k + 1) ^ n ≤ q * words.card then words else Finset.univ
  sanitizeSubspaceConstants i (Classical.choose
    (containsLowerAlphabetSubspace_iff.mp (hAt dense (by
      dsimp only [dense]
      split_ifs with h
      · exact h
      · simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        exact Nat.le_mul_of_pos_left _ (by omega)))))

lemma lowerAlphabetTileSubspace_spec {k q r n : ℕ} (i : Fin k)
    (hq : 1 ≤ q) (hAt : LowerAlphabetDensityHalesJewettAt k q r n)
    {words : Finset (Fin n → Fin (k + 1))}
    (hdense : (k + 1) ^ n ≤ q * words.card)
    (hwords : IsLastSymbolInsensitive k n i words) :
    SubspaceConstantsAvoidLast (lowerAlphabetTileSubspace i hq hAt words) ∧
      subspaceImage (lowerAlphabetTileSubspace i hq hAt words) ⊆ words := by
  let raw := Classical.choose (containsLowerAlphabetSubspace_iff.mp (hAt words hdense))
  have hraw := Classical.choose_spec (containsLowerAlphabetSubspace_iff.mp (hAt words hdense))
  have heq : lowerAlphabetTileSubspace i hq hAt words = sanitizeSubspaceConstants i raw := by
    apply Subspace.ext
    simp only [lowerAlphabetTileSubspace, hdense, if_true, raw]
  rw [heq]
  constructor
  · exact constantsAvoidLast_sanitizeSubspaceConstants i raw
  · intro word hword
    obtain ⟨parameters, rfl⟩ := mem_subspaceImage.mp hword
    let lower := lowerLastReplacement i parameters
    have hlowerMem :
        sanitizeSubspaceConstants i raw
            (fun parameter => (lower parameter).castSucc) ∈ words := by
      rw [sanitizeSubspaceConstants_apply_lower]
      exact (hwords (lastSymbolEquivalent_replaceLastSymbol k n i _)).mp (hraw lower)
    apply (hwords (lastSymbolEquivalent_replaceLastSymbol k n i _)).mpr
    rw [← commutesWithLastReplacement_of_constantsAvoidLast i
      (constantsAvoidLast_sanitizeSubspaceConstants i raw)]
    rw [← lowerLastReplacement_castSucc i parameters]
    exact hlowerMem

noncomputable def denseFiberTiles (k q m n : ℕ) (i : Fin k)
    (hq : 1 ≤ q) (hAt : LowerAlphabetDensityHalesJewettAt k (2 * q) m n)
    (words : Finset (Fin (m + n) → Fin (k + 1))) :
    List (Subspace (Fin m) (Fin (k + 1)) (Fin (m + n))) :=
  (denseWordHeads (k + 1) m n q words).toList.map fun head =>
    fixedPrefixSubspace head
      (lowerAlphabetTileSubspace i (by omega) hAt
        (wordSuffixFiber (k + 1) m n words head))

lemma denseFiberTiles_pairwise (k q m n : ℕ) (i : Fin k)
    (hq : 1 ≤ q) (hAt : LowerAlphabetDensityHalesJewettAt k (2 * q) m n)
    (words : Finset (Fin (m + n) → Fin (k + 1))) :
    PairwiseDisjointSubspaceImages (denseFiberTiles k q m n i hq hAt words) := by
  let heads := (denseWordHeads (k + 1) m n q words).toList
  have hheads : heads.Nodup := Finset.nodup_toList _
  have hpair : List.Pairwise (fun first second => first ≠ second) heads :=
    List.nodup_iff_pairwise_ne.mp hheads
  have hdisjoint := hpair.imp fun {first second} hne =>
    disjoint_subspaceImage_fixedPrefixSubspace hne
      (lowerAlphabetTileSubspace i (by omega) hAt
        (wordSuffixFiber (k + 1) m n words first))
      (lowerAlphabetTileSubspace i (by omega) hAt
        (wordSuffixFiber (k + 1) m n words second))
  simp only [denseFiberTiles, PairwiseDisjointSubspaceImages, List.map_map,
    Function.comp_def, List.pairwise_map]
  exact hdisjoint

lemma denseFiberTiles_subset (k q m n : ℕ) (i : Fin k)
    (hq : 1 ≤ q) (hAt : LowerAlphabetDensityHalesJewettAt k (2 * q) m n)
    {words : Finset (Fin (m + n) → Fin (k + 1))}
    (hwords : IsLastSymbolInsensitive k (m + n) i words) :
    subspaceImagesUnion (denseFiberTiles k q m n i hq hAt words) ⊆ words := by
  intro word hword
  obtain ⟨tile, htile, hwordTile⟩ := mem_subspaceImagesUnion.mp hword
  simp only [denseFiberTiles, List.mem_map, Finset.mem_toList] at htile
  obtain ⟨head, hhead, rfl⟩ := htile
  exact (subspaceImage_fixedPrefixSubspace_subset head
    (lowerAlphabetTileSubspace_spec i (by omega) hAt
      (mem_denseWordHeads.mp hhead) (insensitive_wordSuffixFiber hwords head)).2) hwordTile

lemma card_denseFiberTiles_union (k q m n : ℕ) (i : Fin k)
    (hq : 1 ≤ q) (hAt : LowerAlphabetDensityHalesJewettAt k (2 * q) m n)
    (words : Finset (Fin (m + n) → Fin (k + 1))) :
    (subspaceImagesUnion (denseFiberTiles k q m n i hq hAt words)).card =
      (denseWordHeads (k + 1) m n q words).card * (k + 1) ^ m := by
  rw [card_subspaceImagesUnion (denseFiberTiles_pairwise k q m n i hq hAt words)]
  simp [denseFiberTiles]

noncomputable def fixedSuffixSubspace {k r m n : ℕ}
    (subspace : Subspace (Fin r) (Fin k) (Fin m)) (tail : Fin n → Fin k) :
    Subspace (Fin r) (Fin k) (Fin (m + n)) where
  idxFun := Fin.addCases subspace.idxFun (fun coordinate => Sum.inl (tail coordinate))
  proper parameter := by
    obtain ⟨coordinate, hcoordinate⟩ := subspace.proper parameter
    exact ⟨Fin.castAdd n coordinate, by simp [hcoordinate]⟩

@[simp] lemma fixedSuffixSubspace_apply {k r m n : ℕ}
    (subspace : Subspace (Fin r) (Fin k) (Fin m)) (tail : Fin n → Fin k)
    (parameters : Fin r → Fin k) :
    fixedSuffixSubspace subspace tail parameters =
      (wordBlockEquiv k m n).symm (subspace parameters, tail) := by
  apply (wordBlockEquiv k m n).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext coordinate
    cases hcoordinate : subspace.idxFun coordinate <;>
      simp [wordBlockEquiv, fixedSuffixSubspace, Subspace.coe_apply, hcoordinate]
  · funext coordinate
    simp [wordBlockEquiv, fixedSuffixSubspace, Subspace.coe_apply]

noncomputable def sandwichSubspace {k p r m s : ℕ}
    (head : Fin p → Fin k) (subspace : Subspace (Fin r) (Fin k) (Fin m))
    (tail : Fin s → Fin k) : Subspace (Fin r) (Fin k) (Fin (p + m + s)) :=
  fixedSuffixSubspace (fixedPrefixSubspace head subspace) tail

@[simp] lemma sandwichSubspace_apply {k p r m s : ℕ}
    (head : Fin p → Fin k) (subspace : Subspace (Fin r) (Fin k) (Fin m))
    (tail : Fin s → Fin k) (parameters : Fin r → Fin k) :
    sandwichSubspace head subspace tail parameters =
      (wordBlockEquiv k (p + m) s).symm
        ((wordBlockEquiv k p m).symm (head, subspace parameters), tail) := by
  simp [sandwichSubspace, fixedSuffixSubspace_apply, fixedPrefixSubspace_apply]

noncomputable def wordMiddleFiber (k p m s : ℕ)
    (words : Finset (Fin (p + m + s) → Fin k))
    (head : Fin p → Fin k) (tail : Fin s → Fin k) : Finset (Fin m → Fin k) :=
  wordSuffixFiber k p m (wordPrefixSection k (p + m) s words tail) head

@[simp] lemma mem_wordMiddleFiber {k p m s : ℕ}
    {words : Finset (Fin (p + m + s) → Fin k)}
    {head : Fin p → Fin k} {middle : Fin m → Fin k} {tail : Fin s → Fin k} :
    middle ∈ wordMiddleFiber k p m s words head tail ↔
      (wordBlockEquiv k (p + m) s).symm
          ((wordBlockEquiv k p m).symm (head, middle), tail) ∈ words := by
  simp [wordMiddleFiber]

def SectionallyInsensitive (k p s : ℕ) (i : Fin k)
    (words : Finset (Fin (p + s) → Fin (k + 1))) : Prop :=
  ∀ tail : Fin s → Fin (k + 1),
    IsLastSymbolInsensitive k p i (wordPrefixSection (k + 1) p s words tail)

lemma sectionallyInsensitive_zeroTail {k p : ℕ} {i : Fin k}
    {words : Finset (Fin (p + 0) → Fin (k + 1))}
    (hwords : IsLastSymbolInsensitive k (p + 0) i words) :
    SectionallyInsensitive k p 0 i words := by
  intro tail
  let subspace : Subspace (Fin p) (Fin (k + 1)) (Fin (p + 0)) :=
    fixedSuffixSubspace (identitySubspace (k + 1) p) tail
  have hpull : subspacePullback subspace words =
      wordPrefixSection (k + 1) p 0 words tail := by
    ext parameters
    simp only [mem_subspacePullback, mem_wordPrefixSection, subspace,
      fixedSuffixSubspace_apply, identitySubspace_apply]
  rw [← hpull]
  exact insensitive_subspacePullback_any subspace hwords

lemma insensitive_wordMiddleFiber {k p m s : ℕ} {i : Fin k}
    {words : Finset (Fin (p + m + s) → Fin (k + 1))}
    (hwords : SectionallyInsensitive k (p + m) s i words)
    (head : Fin p → Fin (k + 1)) (tail : Fin s → Fin (k + 1)) :
    IsLastSymbolInsensitive k m i (wordMiddleFiber (k + 1) p m s words head tail) := by
  have hsection := hwords tail
  have hfiber := insensitive_wordSuffixFiber hsection head
  simpa only [wordMiddleFiber] using hfiber

noncomputable def middleWordEquiv (k p m s : ℕ) :
    (Fin (p + m + s) → Fin k) ≃
      (((Fin p → Fin k) × (Fin s → Fin k)) × (Fin m → Fin k)) where
  toFun word :=
    let outer := wordBlockEquiv k (p + m) s word
    let inner := wordBlockEquiv k p m outer.1
    ((inner.1, outer.2), inner.2)
  invFun parts :=
    (wordBlockEquiv k (p + m) s).symm
      ((wordBlockEquiv k p m).symm (parts.1.1, parts.2), parts.1.2)
  left_inv word := by
    simp
  right_inv parts := by
    rcases parts with ⟨⟨head, tail⟩, middle⟩
    simp

@[simp] lemma middleWordEquiv_sandwichSubspace_apply {k p r m s : ℕ}
    (head : Fin p → Fin k) (subspace : Subspace (Fin r) (Fin k) (Fin m))
    (tail : Fin s → Fin k) (parameters : Fin r → Fin k) :
    middleWordEquiv k p m s (sandwichSubspace head subspace tail parameters) =
      ((head, tail), subspace parameters) := by
  rw [sandwichSubspace_apply]
  simp [middleWordEquiv]

@[simp] lemma middleWordEquiv_assemble {k p m s : ℕ}
    (head : Fin p → Fin k) (middle : Fin m → Fin k) (tail : Fin s → Fin k) :
    middleWordEquiv k p m s
        ((wordBlockEquiv k (p + m) s).symm
          ((wordBlockEquiv k p m).symm (head, middle), tail)) =
      ((head, tail), middle) := by
  exact (middleWordEquiv k p m s).apply_symm_apply ((head, tail), middle)

noncomputable def wordMiddlePairs (k p m s : ℕ)
    (words : Finset (Fin (p + m + s) → Fin k)) :
    Finset (((Fin p → Fin k) × (Fin s → Fin k)) × (Fin m → Fin k)) :=
  words.map (middleWordEquiv k p m s).toEmbedding

@[simp] lemma wordMiddlePairs_suffixFiber {k p m s : ℕ}
    (words : Finset (Fin (p + m + s) → Fin k))
    (context : (Fin p → Fin k) × (Fin s → Fin k)) :
    suffixFiber (wordMiddlePairs k p m s words) context =
      wordMiddleFiber k p m s words context.1 context.2 := by
  ext middle
  simp [wordMiddlePairs, middleWordEquiv]

noncomputable def denseMiddleContexts (k p m s q : ℕ)
    (words : Finset (Fin (p + m + s) → Fin k)) :
    Finset ((Fin p → Fin k) × (Fin s → Fin k)) :=
  denseHeads q (wordMiddlePairs k p m s words)

@[simp] lemma mem_denseMiddleContexts {k p m s q : ℕ}
    {words : Finset (Fin (p + m + s) → Fin k)}
    {context : (Fin p → Fin k) × (Fin s → Fin k)} :
    context ∈ denseMiddleContexts k p m s q words ↔
      k ^ m ≤ 2 * q * (wordMiddleFiber k p m s words context.1 context.2).card := by
  simp [denseMiddleContexts]

lemma card_denseMiddleContexts (k p m s q : ℕ) (hk : 1 ≤ k)
    (words : Finset (Fin (p + m + s) → Fin k))
    (hdense : k ^ (p + m + s) ≤ q * words.card) :
    k ^ (p + s) ≤ 2 * q * (denseMiddleContexts k p m s q words).card := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hpairs :
      Fintype.card ((Fin p → Fin k) × (Fin s → Fin k)) *
          Fintype.card (Fin m → Fin k) ≤
        q * (wordMiddlePairs k p m s words).card := by
    simpa [wordMiddlePairs, Fintype.card_fun, pow_add, mul_assoc, mul_left_comm,
      mul_comm] using hdense
  have h := card_le_two_mul_card_denseHeads q (wordMiddlePairs k p m s words) hpairs
  simpa [denseMiddleContexts, Fintype.card_fun, pow_add, mul_assoc, mul_left_comm,
    mul_comm] using h

lemma subspaceImage_sandwichSubspace_subset {k p r m s : ℕ}
    {words : Finset (Fin (p + m + s) → Fin k)}
    (head : Fin p → Fin k) (tail : Fin s → Fin k)
    {subspace : Subspace (Fin r) (Fin k) (Fin m)}
    (hsubspace : subspaceImage subspace ⊆ wordMiddleFiber k p m s words head tail) :
    subspaceImage (sandwichSubspace head subspace tail) ⊆ words := by
  intro word hword
  obtain ⟨parameters, rfl⟩ := mem_subspaceImage.mp hword
  rw [sandwichSubspace_apply]
  exact mem_wordMiddleFiber.mp (hsubspace (mem_subspaceImage.mpr ⟨parameters, rfl⟩))

lemma disjoint_subspaceImage_sandwichSubspace {k p r m s : ℕ}
    {firstHead secondHead : Fin p → Fin k} {firstTail secondTail : Fin s → Fin k}
    (hne : (firstHead, firstTail) ≠ (secondHead, secondTail))
    (firstSubspace secondSubspace : Subspace (Fin r) (Fin k) (Fin m)) :
    Disjoint (subspaceImage (sandwichSubspace firstHead firstSubspace firstTail))
      (subspaceImage (sandwichSubspace secondHead secondSubspace secondTail)) := by
  rw [Finset.disjoint_left]
  intro word hfirst hsecond
  obtain ⟨firstParameters, hfirstParameters⟩ := mem_subspaceImage.mp hfirst
  obtain ⟨secondParameters, hsecondParameters⟩ := mem_subspaceImage.mp hsecond
  apply hne
  have hword := congrArg (fun word => (middleWordEquiv k p m s word).1)
    (hfirstParameters.trans hsecondParameters.symm)
  simpa only [middleWordEquiv_sandwichSubspace_apply] using hword

noncomputable def denseMiddleTiles (k p q r m s : ℕ) (i : Fin k)
    (hq : 1 ≤ q) (hAt : LowerAlphabetDensityHalesJewettAt k (2 * q) r m)
    (words : Finset (Fin (p + m + s) → Fin (k + 1))) :
    List (Subspace (Fin r) (Fin (k + 1)) (Fin (p + m + s))) :=
  (denseMiddleContexts (k + 1) p m s q words).toList.map fun context =>
    sandwichSubspace context.1
      (lowerAlphabetTileSubspace i (by omega) hAt
        (wordMiddleFiber (k + 1) p m s words context.1 context.2)) context.2

lemma denseMiddleTiles_pairwise (k p q r m s : ℕ) (i : Fin k)
    (hq : 1 ≤ q) (hAt : LowerAlphabetDensityHalesJewettAt k (2 * q) r m)
    (words : Finset (Fin (p + m + s) → Fin (k + 1))) :
    PairwiseDisjointSubspaceImages (denseMiddleTiles k p q r m s i hq hAt words) := by
  let contexts := (denseMiddleContexts (k + 1) p m s q words).toList
  have hcontexts : List.Pairwise (fun first second => first ≠ second) contexts :=
    List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList _)
  have hdisjoint := hcontexts.imp fun {first second} hne =>
    disjoint_subspaceImage_sandwichSubspace hne
      (lowerAlphabetTileSubspace i (by omega) hAt
        (wordMiddleFiber (k + 1) p m s words first.1 first.2))
      (lowerAlphabetTileSubspace i (by omega) hAt
        (wordMiddleFiber (k + 1) p m s words second.1 second.2))
  simp only [denseMiddleTiles, PairwiseDisjointSubspaceImages, List.map_map,
    Function.comp_def, List.pairwise_map]
  exact hdisjoint

lemma denseMiddleTiles_subset (k p q r m s : ℕ) (i : Fin k)
    (hq : 1 ≤ q) (hAt : LowerAlphabetDensityHalesJewettAt k (2 * q) r m)
    {words : Finset (Fin (p + m + s) → Fin (k + 1))}
    (hwords : SectionallyInsensitive k (p + m) s i words) :
    subspaceImagesUnion (denseMiddleTiles k p q r m s i hq hAt words) ⊆ words := by
  intro word hword
  obtain ⟨tile, htile, hwordTile⟩ := mem_subspaceImagesUnion.mp hword
  simp only [denseMiddleTiles, List.mem_map, Finset.mem_toList] at htile
  obtain ⟨context, hcontext, rfl⟩ := htile
  exact (subspaceImage_sandwichSubspace_subset context.1 context.2
    (lowerAlphabetTileSubspace_spec i (by omega) hAt
      (mem_denseMiddleContexts.mp hcontext)
      (insensitive_wordMiddleFiber hwords context.1 context.2)).2) hwordTile

lemma card_denseMiddleTiles_union (k p q r m s : ℕ) (i : Fin k)
    (hq : 1 ≤ q) (hAt : LowerAlphabetDensityHalesJewettAt k (2 * q) r m)
    (words : Finset (Fin (p + m + s) → Fin (k + 1))) :
    (subspaceImagesUnion (denseMiddleTiles k p q r m s i hq hAt words)).card =
      (denseMiddleContexts (k + 1) p m s q words).card * (k + 1) ^ r := by
  rw [card_subspaceImagesUnion (denseMiddleTiles_pairwise k p q r m s i hq hAt words)]
  simp [denseMiddleTiles]

lemma denseMiddleTiles_gain (k p q r m s : ℕ) (i : Fin k)
    (hq : 1 ≤ q) (hAt : LowerAlphabetDensityHalesJewettAt k (2 * q) r m)
    (words : Finset (Fin (p + m + s) → Fin (k + 1)))
    (hdense : (k + 1) ^ (p + m + s) ≤ q * words.card) :
    (k + 1) ^ (p + m + s) ≤
      (2 * q * (k + 1) ^ m) *
        (subspaceImagesUnion (denseMiddleTiles k p q r m s i hq hAt words)).card := by
  have hcontexts := card_denseMiddleContexts (k + 1) p m s q (by omega) words hdense
  rw [card_denseMiddleTiles_union k p q r m s i hq hAt words]
  have hpower : 1 ≤ (k + 1) ^ r := one_le_pow₀ (by omega)
  calc
    (k + 1) ^ (p + m + s) =
        (k + 1) ^ (p + s) * (k + 1) ^ m := by
      rw [show p + m + s = p + s + m by omega, pow_add]
    _ ≤ (2 * q * (denseMiddleContexts (k + 1) p m s q words).card) *
        (k + 1) ^ m := Nat.mul_le_mul_right _ hcontexts
    _ = 2 * q * (denseMiddleContexts (k + 1) p m s q words).card *
        (k + 1) ^ m := by ring
    _ ≤ (2 * q * (denseMiddleContexts (k + 1) p m s q words).card *
        (k + 1) ^ m) * (k + 1) ^ r :=
      Nat.le_mul_of_pos_right _ (by omega)
    _ = (2 * q * (k + 1) ^ m) *
        ((denseMiddleContexts (k + 1) p m s q words).card * (k + 1) ^ r) := by ring

@[simp] lemma mem_denseMiddleTiles_union {k p q r m s : ℕ} {i : Fin k}
    {hq : 1 ≤ q} {hAt : LowerAlphabetDensityHalesJewettAt k (2 * q) r m}
    {words : Finset (Fin (p + m + s) → Fin (k + 1))}
    {word : Fin (p + m + s) → Fin (k + 1)} :
    word ∈ subspaceImagesUnion (denseMiddleTiles k p q r m s i hq hAt words) ↔
      let parts := middleWordEquiv (k + 1) p m s word
      parts.1 ∈ denseMiddleContexts (k + 1) p m s q words ∧
        parts.2 ∈ subspaceImage
          (lowerAlphabetTileSubspace i (by omega) hAt
            (wordMiddleFiber (k + 1) p m s words parts.1.1 parts.1.2)) := by
  constructor
  · intro hword
    obtain ⟨tile, htile, hwordTile⟩ := mem_subspaceImagesUnion.mp hword
    simp only [denseMiddleTiles, List.mem_map, Finset.mem_toList] at htile
    obtain ⟨context, hcontext, rfl⟩ := htile
    obtain ⟨parameters, rfl⟩ := mem_subspaceImage.mp hwordTile
    rw [middleWordEquiv_sandwichSubspace_apply]
    exact ⟨hcontext, mem_subspaceImage.mpr ⟨parameters, rfl⟩⟩
  · dsimp only
    intro hword
    let parts := middleWordEquiv (k + 1) p m s word
    obtain ⟨hcontext, hmiddle⟩ := hword
    obtain ⟨parameters, hparameters⟩ := mem_subspaceImage.mp hmiddle
    apply mem_subspaceImagesUnion.mpr
    refine ⟨sandwichSubspace parts.1.1
      (lowerAlphabetTileSubspace i (by omega) hAt
        (wordMiddleFiber (k + 1) p m s words parts.1.1 parts.1.2)) parts.1.2, ?_, ?_⟩
    · simp only [denseMiddleTiles, List.mem_map, Finset.mem_toList]
      exact ⟨parts.1, hcontext, rfl⟩
    · apply mem_subspaceImage.mpr
      refine ⟨parameters, ?_⟩
      apply (middleWordEquiv (k + 1) p m s).injective
      rw [middleWordEquiv_sandwichSubspace_apply, hparameters]

lemma wordMiddleFiber_eq_of_lastSymbolEquivalent_head {k p m s : ℕ} {i : Fin k}
    {words : Finset (Fin (p + m + s) → Fin (k + 1))}
    (hwords : SectionallyInsensitive k (p + m) s i words)
    {firstHead secondHead : Fin p → Fin (k + 1)}
    (heq : LastSymbolEquivalent k p i firstHead secondHead)
    (tail : Fin s → Fin (k + 1)) :
    wordMiddleFiber (k + 1) p m s words firstHead tail =
      wordMiddleFiber (k + 1) p m s words secondHead tail := by
  ext middle
  simp only [wordMiddleFiber, mem_wordSuffixFiber]
  apply hwords tail
  let subspace : Subspace (Fin p) (Fin (k + 1)) (Fin (p + m)) :=
    fixedSuffixSubspace (identitySubspace (k + 1) p) middle
  have hsubspace := lastSymbolEquivalent_subspace subspace heq
  simpa only [subspace, fixedSuffixSubspace_apply, identitySubspace_apply] using hsubspace

def finThreeAssoc (p m s : ℕ) : Fin (p + m + s) ≃ Fin (p + (m + s)) :=
  finSumFinEquiv.symm |>.trans
    ((finSumFinEquiv.symm).sumCongr (Equiv.refl _)) |>.trans
      (Equiv.sumAssoc (Fin p) (Fin m) (Fin s)) |>.trans
        ((Equiv.refl _).sumCongr finSumFinEquiv) |>.trans finSumFinEquiv

lemma wordReindex_finThreeAssoc_apply (k p m s : ℕ)
    (head : Fin p → Fin k) (middle : Fin m → Fin k) (tail : Fin s → Fin k) :
    wordReindexEquiv (finThreeAssoc p m s) (Equiv.refl _)
        ((wordBlockEquiv k (p + m) s).symm
          ((wordBlockEquiv k p m).symm (head, middle), tail)) =
      (wordBlockEquiv k p (m + s)).symm
        (head, (wordBlockEquiv k m s).symm (middle, tail)) := by
  apply (wordBlockEquiv k p (m + s)).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext coordinate
    simp [wordBlockEquiv, wordReindexEquiv, finThreeAssoc]
  · apply (wordBlockEquiv k m s).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext <;> funext coordinate <;>
      simp [wordBlockEquiv, wordReindexEquiv, finThreeAssoc]

noncomputable def moveMiddleToTailWords (k p m s : ℕ)
    (words : Finset (Fin (p + m + s) → Fin k)) :
    Finset (Fin (p + (m + s)) → Fin k) :=
  reindexWords (finThreeAssoc p m s) (Equiv.refl _) words

@[simp] lemma card_moveMiddleToTailWords (k p m s : ℕ)
    (words : Finset (Fin (p + m + s) → Fin k)) :
    (moveMiddleToTailWords k p m s words).card = words.card := by
  simp [moveMiddleToTailWords]

lemma mem_wordPrefixSection_moveMiddleToTailWords {k p m s : ℕ}
    {words : Finset (Fin (p + m + s) → Fin k)}
    (head : Fin p → Fin k) (middle : Fin m → Fin k) (tail : Fin s → Fin k) :
    head ∈ wordPrefixSection k p (m + s) (moveMiddleToTailWords k p m s words)
        ((wordBlockEquiv k m s).symm (middle, tail)) ↔
      (wordBlockEquiv k (p + m) s).symm
          ((wordBlockEquiv k p m).symm (head, middle), tail) ∈ words := by
  rw [mem_wordPrefixSection]
  change (wordBlockEquiv k p (m + s)).symm
      (head, (wordBlockEquiv k m s).symm (middle, tail)) ∈
        reindexWords (finThreeAssoc p m s) (Equiv.refl _) words ↔ _
  rw [mem_reindexWords]
  rw [← wordReindex_finThreeAssoc_apply k p m s head middle tail]
  simp

lemma lastSymbolEquivalent_leftBlock {k p m : ℕ} {i : Fin k}
    {firstHead secondHead : Fin p → Fin (k + 1)}
    (heq : LastSymbolEquivalent k p i firstHead secondHead)
    (middle : Fin m → Fin (k + 1)) :
    LastSymbolEquivalent k (p + m) i
      ((wordBlockEquiv (k + 1) p m).symm (firstHead, middle))
      ((wordBlockEquiv (k + 1) p m).symm (secondHead, middle)) := by
  let subspace : Subspace (Fin p) (Fin (k + 1)) (Fin (p + m)) :=
    fixedSuffixSubspace (identitySubspace (k + 1) p) middle
  have hsubspace := lastSymbolEquivalent_subspace subspace heq
  simpa only [subspace, fixedSuffixSubspace_apply, identitySubspace_apply] using hsubspace

lemma denseMiddleTiles_mem_congr_head {k p q r m s : ℕ} {i : Fin k}
    {hq : 1 ≤ q} {hAt : LowerAlphabetDensityHalesJewettAt k (2 * q) r m}
    {words : Finset (Fin (p + m + s) → Fin (k + 1))}
    (hwords : SectionallyInsensitive k (p + m) s i words)
    {firstHead secondHead : Fin p → Fin (k + 1)}
    (heq : LastSymbolEquivalent k p i firstHead secondHead)
    (middle : Fin m → Fin (k + 1)) (tail : Fin s → Fin (k + 1)) :
    (wordBlockEquiv (k + 1) (p + m) s).symm
          ((wordBlockEquiv (k + 1) p m).symm (firstHead, middle), tail) ∈
        subspaceImagesUnion (denseMiddleTiles k p q r m s i hq hAt words) ↔
      (wordBlockEquiv (k + 1) (p + m) s).symm
          ((wordBlockEquiv (k + 1) p m).symm (secondHead, middle), tail) ∈
        subspaceImagesUnion (denseMiddleTiles k p q r m s i hq hAt words) := by
  have hfiber := wordMiddleFiber_eq_of_lastSymbolEquivalent_head hwords heq tail
  simp only [mem_denseMiddleTiles_union]
  simp only [middleWordEquiv_assemble]
  rw [mem_denseMiddleContexts, mem_denseMiddleContexts, hfiber]

lemma words_mem_congr_head {k p m s : ℕ} {i : Fin k}
    {words : Finset (Fin (p + m + s) → Fin (k + 1))}
    (hwords : SectionallyInsensitive k (p + m) s i words)
    {firstHead secondHead : Fin p → Fin (k + 1)}
    (heq : LastSymbolEquivalent k p i firstHead secondHead)
    (middle : Fin m → Fin (k + 1)) (tail : Fin s → Fin (k + 1)) :
    (wordBlockEquiv (k + 1) (p + m) s).symm
          ((wordBlockEquiv (k + 1) p m).symm (firstHead, middle), tail) ∈ words ↔
      (wordBlockEquiv (k + 1) (p + m) s).symm
          ((wordBlockEquiv (k + 1) p m).symm (secondHead, middle), tail) ∈ words := by
  simpa only [mem_wordPrefixSection] using
    hwords tail (lastSymbolEquivalent_leftBlock heq middle)

noncomputable def denseMiddleResidual (k p q r m s : ℕ) (i : Fin k)
    (hq : 1 ≤ q) (hAt : LowerAlphabetDensityHalesJewettAt k (2 * q) r m)
    (words : Finset (Fin (p + m + s) → Fin (k + 1))) :=
  words \ subspaceImagesUnion (denseMiddleTiles k p q r m s i hq hAt words)

lemma denseMiddleResidual_sectionallyInsensitive (k p q r m s : ℕ) (i : Fin k)
    (hq : 1 ≤ q) (hAt : LowerAlphabetDensityHalesJewettAt k (2 * q) r m)
    {words : Finset (Fin (p + m + s) → Fin (k + 1))}
    (hwords : SectionallyInsensitive k (p + m) s i words) :
    SectionallyInsensitive k p (m + s) i
      (moveMiddleToTailWords (k + 1) p m s
        (denseMiddleResidual k p q r m s i hq hAt words)) := by
  intro newTail firstHead secondHead heq
  let parts := wordBlockEquiv (k + 1) m s newTail
  have htail : (wordBlockEquiv (k + 1) m s).symm (parts.1, parts.2) = newTail := by
    exact (wordBlockEquiv (k + 1) m s).symm_apply_apply newTail
  rw [← htail]
  rw [mem_wordPrefixSection_moveMiddleToTailWords,
    mem_wordPrefixSection_moveMiddleToTailWords]
  simp only [denseMiddleResidual, Finset.mem_sdiff]
  exact and_congr (words_mem_congr_head hwords heq parts.1 parts.2)
    (not_congr (denseMiddleTiles_mem_congr_head hwords heq parts.1 parts.2))

noncomputable def reindexSubspaceTiles {k r n n' : ℕ} (e : Fin n ≃ Fin n')
    (tiles : List (Subspace (Fin r) (Fin k) (Fin n))) :
    List (Subspace (Fin r) (Fin k) (Fin n')) :=
  tiles.map fun tile => tile.reindex (Equiv.refl _) (Equiv.refl _) e

lemma subspaceImage_reindex {k r n n' : ℕ} (e : Fin n ≃ Fin n')
    (subspace : Subspace (Fin r) (Fin k) (Fin n)) :
    subspaceImage (subspace.reindex (Equiv.refl _) (Equiv.refl _) e) =
      reindexWords e (Equiv.refl _) (subspaceImage subspace) := by
  ext word
  simp only [mem_subspaceImage, mem_reindexWords]
  constructor
  · rintro ⟨parameters, rfl⟩
    refine ⟨parameters, ?_⟩
    funext coordinate
    simp
  · rintro ⟨parameters, hparameters⟩
    refine ⟨parameters, ?_⟩
    have := congrArg (wordReindexEquiv e (Equiv.refl _)) hparameters
    funext coordinate
    simpa using congrFun this coordinate

lemma subspaceImagesUnion_reindex {k r n n' : ℕ} (e : Fin n ≃ Fin n')
    (tiles : List (Subspace (Fin r) (Fin k) (Fin n))) :
    subspaceImagesUnion (reindexSubspaceTiles e tiles) =
      reindexWords e (Equiv.refl _) (subspaceImagesUnion tiles) := by
  induction tiles with
  | nil => simp [reindexSubspaceTiles, reindexWords]
  | cons tile tiles ih =>
      simp only [reindexSubspaceTiles, List.map_cons, subspaceImagesUnion_cons,
        subspaceImage_reindex]
      change reindexWords e (Equiv.refl _) (subspaceImage tile) ∪
          subspaceImagesUnion (reindexSubspaceTiles e tiles) = _
      rw [ih]
      simpa only [reindexWords] using
        (Finset.map_union (f := (wordReindexEquiv e (Equiv.refl _)).toEmbedding)
          (subspaceImage tile) (subspaceImagesUnion tiles)).symm

lemma reindexWords_symm_reindexWords {k n n' : ℕ} (e : Fin n ≃ Fin n')
    (words : Finset (Fin n → Fin k)) :
    reindexWords e.symm (Equiv.refl _) (reindexWords e (Equiv.refl _) words) = words := by
  ext word
  simp only [mem_reindexWords]
  have hword :
      (wordReindexEquiv e (Equiv.refl _)).symm
          ((wordReindexEquiv e.symm (Equiv.refl _)).symm word) = word := by
    funext coordinate
    simp only [wordReindexEquiv_symm_apply, Equiv.refl_symm, Equiv.refl_apply]
    rw [e.symm_apply_apply]
  rw [hword]

lemma reindexWords_sdiff {k n n' : ℕ} (e : Fin n ≃ Fin n')
    (first second : Finset (Fin n → Fin k)) :
    reindexWords e (Equiv.refl _) (first \ second) =
      reindexWords e (Equiv.refl _) first \ reindexWords e (Equiv.refl _) second := by
  exact Finset.map_sdiff first second

lemma pairwiseDisjointSubspaceImages_reindex {k r n n' : ℕ} (e : Fin n ≃ Fin n')
    {tiles : List (Subspace (Fin r) (Fin k) (Fin n))}
    (htiles : PairwiseDisjointSubspaceImages tiles) :
    PairwiseDisjointSubspaceImages (reindexSubspaceTiles e tiles) := by
  induction tiles with
  | nil => simp [reindexSubspaceTiles]
  | cons tile tiles ih =>
      rw [pairwiseDisjointSubspaceImages_cons] at htiles
      rw [reindexSubspaceTiles, List.map_cons, pairwiseDisjointSubspaceImages_cons]
      constructor
      · intro other hother
        simp only [List.mem_map] at hother
        obtain ⟨oldOther, holdOther, rfl⟩ := hother
        rw [subspaceImage_reindex, subspaceImage_reindex]
        exact (Finset.disjoint_map _).mpr (htiles.1 oldOther holdOther)
      · exact ih htiles.2

@[simp] lemma subspaceImagesUnion_append {k r n : ℕ}
    (first second : List (Subspace (Fin r) (Fin k) (Fin n))) :
    subspaceImagesUnion (first ++ second) =
      subspaceImagesUnion first ∪ subspaceImagesUnion second := by
  induction first with
  | nil => simp
  | cons tile first ih =>
      simp only [List.cons_append, subspaceImagesUnion_cons, ih]
      ext word
      simp

lemma pairwiseDisjointSubspaceImages_append {k r n : ℕ}
    {first second : List (Subspace (Fin r) (Fin k) (Fin n))}
    (hfirst : PairwiseDisjointSubspaceImages first)
    (hsecond : PairwiseDisjointSubspaceImages second)
    (hcross : Disjoint (subspaceImagesUnion first) (subspaceImagesUnion second)) :
    PairwiseDisjointSubspaceImages (first ++ second) := by
  unfold PairwiseDisjointSubspaceImages at hfirst hsecond ⊢
  rw [List.map_append, List.pairwise_append]
  refine ⟨hfirst, hsecond, fun firstImage hfirstImage secondImage hsecondImage => ?_⟩
  rw [List.mem_map] at hfirstImage hsecondImage
  obtain ⟨firstTile, hfirstTile, rfl⟩ := hfirstImage
  obtain ⟨secondTile, hsecondTile, rfl⟩ := hsecondImage
  exact hcross.mono (mem_subspaceImagesUnion_of_mem hfirstTile)
    (mem_subspaceImagesUnion_of_mem hsecondTile)

def iteratedBlockDimension : ℕ → ℕ → ℕ
  | 0, _ => 0
  | stages + 1, block => iteratedBlockDimension stages block + block

theorem exists_sectionalTilingStages (k q r m stages : ℕ) (i : Fin k)
    (hq : 1 ≤ q) (hAt : LowerAlphabetDensityHalesJewettAt k (2 * q) r m) :
    ∀ s : ℕ, ∀ words : Finset
        (Fin (iteratedBlockDimension stages m + s) → Fin (k + 1)),
      SectionallyInsensitive k (iteratedBlockDimension stages m) s i words →
      ∃ tiles : List (Subspace (Fin r) (Fin (k + 1))
          (Fin (iteratedBlockDimension stages m + s))),
        PairwiseDisjointSubspaceImages tiles ∧
          subspaceImagesUnion tiles ⊆ words ∧
          ((k + 1) ^ (iteratedBlockDimension stages m + s) ≤
              q * (words \ subspaceImagesUnion tiles).card →
            stages * (k + 1) ^ (iteratedBlockDimension stages m + s) ≤
              (2 * q * (k + 1) ^ m) * (subspaceImagesUnion tiles).card) := by
  induction stages with
  | zero =>
      intro s words hwords
      refine ⟨[], by simp, by simp, fun hdense => ?_⟩
      simp
  | succ stages ih =>
      intro s words hwords
      simp only [iteratedBlockDimension] at words hwords ⊢
      let prefixDim := iteratedBlockDimension stages m
      let batch := denseMiddleTiles k prefixDim q r m s i hq hAt words
      let batchUnion := subspaceImagesUnion batch
      let residual := denseMiddleResidual k prefixDim q r m s i hq hAt words
      let moved := moveMiddleToTailWords (k + 1) prefixDim m s residual
      have hmoved : SectionallyInsensitive k prefixDim (m + s) i moved := by
        exact denseMiddleResidual_sectionallyInsensitive k prefixDim q r m s i hq hAt hwords
      obtain ⟨rest, hrestPairwise, hrestSubset, hrestQuantitative⟩ :=
        ih (m + s) moved hmoved
      let restOld := reindexSubspaceTiles (finThreeAssoc prefixDim m s).symm rest
      let restUnion := subspaceImagesUnion restOld
      have hrestUnion : restUnion =
          reindexWords (finThreeAssoc prefixDim m s).symm (Equiv.refl _)
            (subspaceImagesUnion rest) := by
        exact subspaceImagesUnion_reindex (finThreeAssoc prefixDim m s).symm rest
      have hrestOldSubset : restUnion ⊆ residual := by
        rw [hrestUnion]
        calc
          reindexWords (finThreeAssoc prefixDim m s).symm (Equiv.refl _)
              (subspaceImagesUnion rest) ⊆
              reindexWords (finThreeAssoc prefixDim m s).symm (Equiv.refl _) moved := by
            exact (Finset.map_subset_map).mpr hrestSubset
          _ = residual := by
            exact reindexWords_symm_reindexWords (finThreeAssoc prefixDim m s) residual
      have hbatchPairwise : PairwiseDisjointSubspaceImages batch :=
        denseMiddleTiles_pairwise k prefixDim q r m s i hq hAt words
      have hrestOldPairwise : PairwiseDisjointSubspaceImages restOld :=
        pairwiseDisjointSubspaceImages_reindex (finThreeAssoc prefixDim m s).symm
          hrestPairwise
      have hcross : Disjoint batchUnion restUnion := by
        rw [Finset.disjoint_left]
        intro word hbatchWord hrestWord
        have hresidualWord : word ∈ words ∧ word ∉ batchUnion := by
          simpa only [residual, denseMiddleResidual, Finset.mem_sdiff] using
            hrestOldSubset hrestWord
        exact hresidualWord.2 hbatchWord
      let tiles := batch ++ restOld
      have htilesUnion : subspaceImagesUnion tiles = batchUnion ∪ restUnion := by
        exact subspaceImagesUnion_append batch restOld
      refine ⟨tiles, ?_, ?_, ?_⟩
      · exact pairwiseDisjointSubspaceImages_append hbatchPairwise hrestOldPairwise hcross
      · change subspaceImagesUnion tiles ⊆ words
        rw [htilesUnion]
        exact Finset.union_subset
          (denseMiddleTiles_subset k prefixDim q r m s i hq hAt hwords)
          (hrestOldSubset.trans Finset.sdiff_subset)
      · intro hfinalDense
        have hfinalDense' : (k + 1) ^ (prefixDim + m + s) ≤
            q * (words \ (batchUnion ∪ restUnion)).card := by
          change (k + 1) ^ (prefixDim + m + s) ≤
            q * (words \ subspaceImagesUnion tiles).card at hfinalDense
          rw [htilesUnion] at hfinalDense
          exact hfinalDense
        have hfinalOld :
            words \ (batchUnion ∪ restUnion) = residual \ restUnion := by
          ext word
          simp only [Finset.mem_sdiff, Finset.mem_union, residual, denseMiddleResidual]
          tauto
        have hfinalMoved :
            (moved \ subspaceImagesUnion rest).card =
              (words \ (batchUnion ∪ restUnion)).card := by
          rw [hfinalOld]
          rw [← card_reindexWords (finThreeAssoc prefixDim m s).symm (Equiv.refl _)
            (moved \ subspaceImagesUnion rest)]
          congr 1
          rw [reindexWords_sdiff]
          dsimp only [moved, moveMiddleToTailWords]
          rw [reindexWords_symm_reindexWords]
          rw [← hrestUnion]
        have hcurrentDense : (k + 1) ^ (prefixDim + m + s) ≤ q * words.card := by
          calc
            (k + 1) ^ (prefixDim + m + s) ≤
                q * (words \ (batchUnion ∪ restUnion)).card := by
              exact hfinalDense'
            _ ≤ q * words.card := Nat.mul_le_mul_left q (Finset.card_le_card Finset.sdiff_subset)
        have hbatchGain : (k + 1) ^ (prefixDim + m + s) ≤
            (2 * q * (k + 1) ^ m) * batchUnion.card := by
          exact denseMiddleTiles_gain k prefixDim q r m s i hq hAt words hcurrentDense
        have hrestDense : (k + 1) ^ (prefixDim + (m + s)) ≤
            q * (moved \ subspaceImagesUnion rest).card := by
          rw [hfinalMoved]
          simpa only [show prefixDim + (m + s) = prefixDim + m + s by omega,
            tiles, htilesUnion] using hfinalDense'
        have hrestGain := hrestQuantitative hrestDense
        have hrestCard : (subspaceImagesUnion rest).card = restUnion.card := by
          rw [hrestUnion, card_reindexWords]
        have hunionCard : (batchUnion ∪ restUnion).card =
            batchUnion.card + restUnion.card := Finset.card_union_of_disjoint hcross
        rw [htilesUnion, hunionCard]
        calc
          (stages + 1) * (k + 1) ^ (prefixDim + m + s) =
              stages * (k + 1) ^ (prefixDim + m + s) +
                (k + 1) ^ (prefixDim + m + s) := by ring
          _ ≤ (2 * q * (k + 1) ^ m) * restUnion.card +
                (2 * q * (k + 1) ^ m) * batchUnion.card := by
            apply Nat.add_le_add
            · simpa only [prefixDim, Nat.add_assoc, hrestCard] using hrestGain
            · exact hbatchGain
          _ = (2 * q * (k + 1) ^ m) *
              (batchUnion.card + restUnion.card) := by ring

def OneInsensitiveTilingAt (k q r n : ℕ) : Prop :=
  ∀ i : Fin k, ∀ words : Finset (Fin n → Fin (k + 1)),
    IsLastSymbolInsensitive k n i words →
      ∃ tiles : List (Subspace (Fin r) (Fin (k + 1)) (Fin n)),
        PairwiseDisjointSubspaceImages tiles ∧
          subspaceImagesUnion tiles ⊆ words ∧
          q * (words \ subspaceImagesUnion tiles).card < (k + 1) ^ n

theorem oneInsensitiveTilingExact (k q r : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hDHJ : DensityHalesJewettFor k) :
    ∃ n : ℕ, OneInsensitiveTilingAt k q r n := by
  have htwoQ : 1 ≤ 2 * q := by omega
  obtain ⟨blockDimension, hblock⟩ :=
    lowerAlphabetDensityHalesJewett k (2 * q) r hk htwoQ hDHJ
  let gainDenominator := 2 * q * (k + 1) ^ blockDimension
  let stages := gainDenominator + 1
  let n := iteratedBlockDimension stages blockDimension
  refine ⟨n, fun i words hwords => ?_⟩
  have hsectional : SectionallyInsensitive k n 0 i words := by
    exact sectionallyInsensitive_zeroTail hwords
  obtain ⟨tiles, hpairwise, hsubset, hquantitative⟩ :=
    exists_sectionalTilingStages k q r blockDimension stages i hq hblock 0 words hsectional
  refine ⟨tiles, hpairwise, hsubset, ?_⟩
  by_contra hsmall
  push Not at hsmall
  have hlarge := hquantitative hsmall
  have hcovered : (subspaceImagesUnion tiles).card ≤ (k + 1) ^ n := by
    simpa only [n, Nat.add_zero, Fintype.card_fun, Fintype.card_fin] using
      Finset.card_le_univ (subspaceImagesUnion tiles)
  have hupper : gainDenominator * (subspaceImagesUnion tiles).card ≤
      gainDenominator * (k + 1) ^ n := Nat.mul_le_mul_left _ hcovered
  have htotalPos : 0 < (k + 1) ^ n := pow_pos (by omega) _
  have hstrict : gainDenominator * (k + 1) ^ n <
      stages * (k + 1) ^ n := by
    dsimp only [stages]
    nlinarith
  have : stages * (k + 1) ^ n ≤
      gainDenominator * (subspaceImagesUnion tiles).card := by
    simpa only [n, stages, gainDenominator, Nat.add_zero] using hlarge
  omega

noncomputable def oneInsensitiveTilesAt {k q r n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r n) (i : Fin k)
    (words : Finset (Fin n → Fin (k + 1)))
    (hwords : IsLastSymbolInsensitive k n i words) :
    List (Subspace (Fin r) (Fin (k + 1)) (Fin n)) :=
  Classical.choose (hAt i words hwords)

lemma oneInsensitiveTilesAt_pairwise {k q r n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r n) (i : Fin k)
    (words : Finset (Fin n → Fin (k + 1)))
    (hwords : IsLastSymbolInsensitive k n i words) :
    PairwiseDisjointSubspaceImages (oneInsensitiveTilesAt hAt i words hwords) :=
  (Classical.choose_spec (hAt i words hwords)).1

lemma oneInsensitiveTilesAt_subset {k q r n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r n) (i : Fin k)
    (words : Finset (Fin n → Fin (k + 1)))
    (hwords : IsLastSymbolInsensitive k n i words) :
    subspaceImagesUnion (oneInsensitiveTilesAt hAt i words hwords) ⊆ words :=
  (Classical.choose_spec (hAt i words hwords)).2.1

lemma oneInsensitiveTilesAt_residual {k q r n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r n) (i : Fin k)
    (words : Finset (Fin n → Fin (k + 1)))
    (hwords : IsLastSymbolInsensitive k n i words) :
    q * (words \ subspaceImagesUnion (oneInsensitiveTilesAt hAt i words hwords)).card <
      (k + 1) ^ n :=
  (Classical.choose_spec (hAt i words hwords)).2.2

noncomputable def fixedPrefixTiles {k p r n : ℕ} (head : Fin p → Fin k)
    (tiles : List (Subspace (Fin r) (Fin k) (Fin n))) :
    List (Subspace (Fin r) (Fin k) (Fin (p + n))) :=
  tiles.map (fixedPrefixSubspace head)

@[simp] lemma mem_subspaceImagesUnion_fixedPrefixTiles {k p r n : ℕ}
    (head : Fin p → Fin k) (tiles : List (Subspace (Fin r) (Fin k) (Fin n)))
    (word : Fin (p + n) → Fin k) :
    word ∈ subspaceImagesUnion (fixedPrefixTiles head tiles) ↔
      (wordBlockEquiv k p n word).1 = head ∧
        (wordBlockEquiv k p n word).2 ∈ subspaceImagesUnion tiles := by
  constructor
  · intro hword
    obtain ⟨tile, htile, hwordTile⟩ := mem_subspaceImagesUnion.mp hword
    simp only [fixedPrefixTiles, List.mem_map] at htile
    obtain ⟨inner, hinner, rfl⟩ := htile
    obtain ⟨parameters, rfl⟩ := mem_subspaceImage.mp hwordTile
    rw [fixedPrefixSubspace_apply, Equiv.apply_symm_apply]
    exact ⟨rfl, mem_subspaceImagesUnion.mpr
      ⟨inner, hinner, mem_subspaceImage.mpr ⟨parameters, rfl⟩⟩⟩
  · rintro ⟨hhead, htail⟩
    obtain ⟨inner, hinner, hwordInner⟩ := mem_subspaceImagesUnion.mp htail
    obtain ⟨parameters, hparameters⟩ := mem_subspaceImage.mp hwordInner
    apply mem_subspaceImagesUnion.mpr
    refine ⟨fixedPrefixSubspace head inner, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨inner, hinner, rfl⟩
    · apply mem_subspaceImage.mpr
      refine ⟨parameters, ?_⟩
      rw [fixedPrefixSubspace_apply]
      apply (wordBlockEquiv k p n).injective
      rw [Equiv.apply_symm_apply, hparameters]
      exact Prod.ext hhead.symm rfl

lemma pairwiseDisjointSubspaceImages_fixedPrefixTiles {k p r n : ℕ}
    (head : Fin p → Fin k) {tiles : List (Subspace (Fin r) (Fin k) (Fin n))}
    (htiles : PairwiseDisjointSubspaceImages tiles) :
    PairwiseDisjointSubspaceImages (fixedPrefixTiles head tiles) := by
  unfold PairwiseDisjointSubspaceImages at htiles ⊢
  unfold fixedPrefixTiles
  simp only [List.map_map, Function.comp_def, List.pairwise_map]
  rw [List.pairwise_map] at htiles
  exact htiles.imp fun {first second} hdisjoint => by
    rw [Finset.disjoint_left] at hdisjoint ⊢
    intro word hfirst hsecond
    obtain ⟨firstParameters, hfirstParameters⟩ := mem_subspaceImage.mp hfirst
    obtain ⟨secondParameters, hsecondParameters⟩ := mem_subspaceImage.mp hsecond
    have hfull := hfirstParameters.trans hsecondParameters.symm
    have hparts := congrArg (wordBlockEquiv k p n) hfull
    have htails : first firstParameters = second secondParameters := by
      simpa only [fixedPrefixSubspace_apply, Equiv.apply_symm_apply] using congrArg Prod.snd hparts
    exact hdisjoint (mem_subspaceImage.mpr ⟨firstParameters, rfl⟩)
      (mem_subspaceImage.mpr ⟨secondParameters, htails.symm⟩)

noncomputable def allFiberTiles {k q p r n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r n) (i : Fin k)
    (words : Finset (Fin (p + n) → Fin (k + 1)))
    (hwords : IsLastSymbolInsensitive k (p + n) i words) :
    List (Subspace (Fin r) (Fin (k + 1)) (Fin (p + n))) :=
  (Finset.univ : Finset (Fin p → Fin (k + 1))).toList.flatMap fun head =>
    fixedPrefixTiles head
      (oneInsensitiveTilesAt hAt i (wordSuffixFiber (k + 1) p n words head)
        (insensitive_wordSuffixFiber hwords head))

@[simp] lemma mem_subspaceImagesUnion_allFiberTiles {k q p r n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r n) (i : Fin k)
    (words : Finset (Fin (p + n) → Fin (k + 1)))
    (hwords : IsLastSymbolInsensitive k (p + n) i words)
    (word : Fin (p + n) → Fin (k + 1)) :
    word ∈ subspaceImagesUnion (allFiberTiles hAt i words hwords) ↔
      (wordBlockEquiv (k + 1) p n word).2 ∈
        subspaceImagesUnion
          (oneInsensitiveTilesAt hAt i
            (wordSuffixFiber (k + 1) p n words (wordBlockEquiv (k + 1) p n word).1)
            (insensitive_wordSuffixFiber hwords (wordBlockEquiv (k + 1) p n word).1)) := by
  constructor
  · intro hword
    obtain ⟨tile, htile, hwordTile⟩ := mem_subspaceImagesUnion.mp hword
    rw [allFiberTiles, List.mem_flatMap] at htile
    obtain ⟨head, hhead, htile⟩ := htile
    have hfixed := mem_subspaceImagesUnion_fixedPrefixTiles head
      (oneInsensitiveTilesAt hAt i (wordSuffixFiber (k + 1) p n words head)
        (insensitive_wordSuffixFiber hwords head)) word
    have hmember : word ∈ subspaceImagesUnion
        (fixedPrefixTiles head
          (oneInsensitiveTilesAt hAt i (wordSuffixFiber (k + 1) p n words head)
            (insensitive_wordSuffixFiber hwords head))) :=
      mem_subspaceImagesUnion.mpr ⟨tile, htile, hwordTile⟩
    have hparts := hfixed.mp hmember
    simpa only [← hparts.1] using hparts.2
  · intro htail
    let head := (wordBlockEquiv (k + 1) p n word).1
    have hfixed := (mem_subspaceImagesUnion_fixedPrefixTiles head
      (oneInsensitiveTilesAt hAt i (wordSuffixFiber (k + 1) p n words head)
        (insensitive_wordSuffixFiber hwords head)) word).mpr ⟨rfl, htail⟩
    obtain ⟨tile, htile, hwordTile⟩ := mem_subspaceImagesUnion.mp hfixed
    apply mem_subspaceImagesUnion.mpr
    refine ⟨tile, ?_, hwordTile⟩
    rw [allFiberTiles, List.mem_flatMap]
    exact ⟨head, Finset.mem_toList.mpr (Finset.mem_univ head), htile⟩

lemma pairwise_flatMap_fixedPrefixTiles {k p r n : ℕ}
    (heads : List (Fin p → Fin k)) (hheads : heads.Nodup)
    (tiles : (Fin p → Fin k) → List (Subspace (Fin r) (Fin k) (Fin n)))
    (htiles : ∀ head ∈ heads, PairwiseDisjointSubspaceImages (tiles head)) :
    PairwiseDisjointSubspaceImages (heads.flatMap fun head => fixedPrefixTiles head (tiles head)) := by
  induction heads with
  | nil => simp
  | cons head heads ih =>
      rw [List.nodup_cons] at hheads
      rw [List.flatMap_cons]
      apply pairwiseDisjointSubspaceImages_append
      · exact pairwiseDisjointSubspaceImages_fixedPrefixTiles head (htiles head (by simp))
      · exact ih hheads.2 (fun other hother => htiles other (by simp [hother]))
      · rw [Finset.disjoint_left]
        intro word hheadWord hrestWord
        have hheadParts := (mem_subspaceImagesUnion_fixedPrefixTiles head (tiles head) word).mp
          hheadWord
        obtain ⟨tile, htile, hwordTile⟩ := mem_subspaceImagesUnion.mp hrestWord
        rw [List.mem_flatMap] at htile
        obtain ⟨other, hother, htile⟩ := htile
        have hotherWord : word ∈ subspaceImagesUnion (fixedPrefixTiles other (tiles other)) :=
          mem_subspaceImagesUnion.mpr ⟨tile, htile, hwordTile⟩
        have hotherParts :=
          (mem_subspaceImagesUnion_fixedPrefixTiles other (tiles other) word).mp hotherWord
        have heq : head = other := hheadParts.1.symm.trans hotherParts.1
        exact hheads.1 (heq ▸ hother)

lemma allFiberTiles_pairwise {k q p r n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r n) (i : Fin k)
    (words : Finset (Fin (p + n) → Fin (k + 1)))
    (hwords : IsLastSymbolInsensitive k (p + n) i words) :
    PairwiseDisjointSubspaceImages (allFiberTiles hAt i words hwords) := by
  apply pairwise_flatMap_fixedPrefixTiles
  · exact Finset.nodup_toList _
  · intro head hhead
    exact oneInsensitiveTilesAt_pairwise hAt i _ _

lemma allFiberTiles_subset {k q p r n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r n) (i : Fin k)
    (words : Finset (Fin (p + n) → Fin (k + 1)))
    (hwords : IsLastSymbolInsensitive k (p + n) i words) :
    subspaceImagesUnion (allFiberTiles hAt i words hwords) ⊆ words := by
  intro word hword
  have htail := (mem_subspaceImagesUnion_allFiberTiles hAt i words hwords word).mp hword
  have htailFiber := oneInsensitiveTilesAt_subset hAt i
    (wordSuffixFiber (k + 1) p n words (wordBlockEquiv (k + 1) p n word).1)
    (insensitive_wordSuffixFiber hwords (wordBlockEquiv (k + 1) p n word).1) htail
  have hassembled := mem_wordSuffixFiber.mp htailFiber
  change (wordBlockEquiv (k + 1) p n).symm
    (wordBlockEquiv (k + 1) p n word) ∈ words at hassembled
  rw [Equiv.symm_apply_apply] at hassembled
  exact hassembled

lemma wordSuffixFiber_allFiberResidual {k q p r n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r n) (i : Fin k)
    (words : Finset (Fin (p + n) → Fin (k + 1)))
    (hwords : IsLastSymbolInsensitive k (p + n) i words)
    (head : Fin p → Fin (k + 1)) :
    wordSuffixFiber (k + 1) p n
        (words \ subspaceImagesUnion (allFiberTiles hAt i words hwords)) head =
      wordSuffixFiber (k + 1) p n words head \
        subspaceImagesUnion
          (oneInsensitiveTilesAt hAt i (wordSuffixFiber (k + 1) p n words head)
            (insensitive_wordSuffixFiber hwords head)) := by
  ext tail
  simp only [Finset.mem_sdiff, mem_wordSuffixFiber]
  rw [mem_subspaceImagesUnion_allFiberTiles]
  simp only [Equiv.apply_symm_apply]

lemma allFiberTiles_residual (k q p r n : ℕ)
    (hAt : OneInsensitiveTilingAt k q r n) (i : Fin k)
    (words : Finset (Fin (p + n) → Fin (k + 1)))
    (hwords : IsLastSymbolInsensitive k (p + n) i words) :
    q * (words \ subspaceImagesUnion (allFiberTiles hAt i words hwords)).card <
      (k + 1) ^ (p + n) := by
  let residual := words \ subspaceImagesUnion (allFiberTiles hAt i words hwords)
  have hsum : residual.card =
      ∑ head : Fin p → Fin (k + 1),
        (wordSuffixFiber (k + 1) p n words head \
          subspaceImagesUnion
            (oneInsensitiveTilesAt hAt i (wordSuffixFiber (k + 1) p n words head)
              (insensitive_wordSuffixFiber hwords head))).card := by
    rw [card_eq_sum_card_wordSuffixFiber (k + 1) p n residual]
    apply Finset.sum_congr rfl
    intro head hhead
    rw [wordSuffixFiber_allFiberResidual]
  have hstrict :
      (∑ head : Fin p → Fin (k + 1),
          q * (wordSuffixFiber (k + 1) p n words head \
            subspaceImagesUnion
              (oneInsensitiveTilesAt hAt i (wordSuffixFiber (k + 1) p n words head)
                (insensitive_wordSuffixFiber hwords head))).card) <
        ∑ _head : Fin p → Fin (k + 1), (k + 1) ^ n := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro head hhead
    exact oneInsensitiveTilesAt_residual hAt i _ _
  calc
    q * residual.card =
        ∑ head : Fin p → Fin (k + 1),
          q * (wordSuffixFiber (k + 1) p n words head \
            subspaceImagesUnion
              (oneInsensitiveTilesAt hAt i (wordSuffixFiber (k + 1) p n words head)
                (insensitive_wordSuffixFiber hwords head))).card := by
      rw [hsum, Finset.mul_sum]
    _ < ∑ _head : Fin p → Fin (k + 1), (k + 1) ^ n := hstrict
    _ = (k + 1) ^ (p + n) := by
      simp [pow_add]

def OneInsensitiveTiling (k q r : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → OneInsensitiveTilingAt k q r n

theorem oneInsensitiveTiling (k q r : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hDHJ : DensityHalesJewettFor k) : OneInsensitiveTiling k q r := by
  obtain ⟨N, hN⟩ := oneInsensitiveTilingExact k q r hk hq hDHJ
  refine ⟨N, fun n hn i words hwords => ?_⟩
  obtain ⟨extra, hextra⟩ : ∃ extra, extra + N = n := by
    exact ⟨n - N, by omega⟩
  subst n
  let tiles := allFiberTiles hN i words hwords
  refine ⟨tiles, allFiberTiles_pairwise hN i words hwords,
    allFiberTiles_subset hN i words hwords, ?_⟩
  exact allFiberTiles_residual k q extra r N hN i words hwords

noncomputable def composeSubspaceTiles {k r m n : ℕ}
    (outer : Subspace (Fin m) (Fin k) (Fin n))
    (inner : List (Subspace (Fin r) (Fin k) (Fin m))) :
    List (Subspace (Fin r) (Fin k) (Fin n)) :=
  inner.map (composeSubspace outer)

lemma subspaceImage_composeSubspace_subset {k r m n : ℕ}
    (outer : Subspace (Fin m) (Fin k) (Fin n))
    (inner : Subspace (Fin r) (Fin k) (Fin m)) :
    subspaceImage (composeSubspace outer inner) ⊆ subspaceImage outer := by
  intro word hword
  obtain ⟨parameters, rfl⟩ := mem_subspaceImage.mp hword
  rw [composeSubspace_apply]
  exact mem_subspaceImage.mpr ⟨inner parameters, rfl⟩

@[simp] lemma mem_subspaceImagesUnion_composeSubspaceTiles {k r m n : ℕ}
    (outer : Subspace (Fin m) (Fin k) (Fin n))
    (inner : List (Subspace (Fin r) (Fin k) (Fin m)))
    (word : Fin n → Fin k) :
    word ∈ subspaceImagesUnion (composeSubspaceTiles outer inner) ↔
      ∃ parameters ∈ subspaceImagesUnion inner, outer parameters = word := by
  constructor
  · intro hword
    obtain ⟨tile, htile, hwordTile⟩ := mem_subspaceImagesUnion.mp hword
    simp only [composeSubspaceTiles, List.mem_map] at htile
    obtain ⟨innerTile, hinnerTile, rfl⟩ := htile
    obtain ⟨innerParameters, rfl⟩ := mem_subspaceImage.mp hwordTile
    rw [composeSubspace_apply]
    exact ⟨innerTile innerParameters,
      mem_subspaceImagesUnion.mpr
        ⟨innerTile, hinnerTile, mem_subspaceImage.mpr ⟨innerParameters, rfl⟩⟩, rfl⟩
  · rintro ⟨parameters, hparameters, rfl⟩
    obtain ⟨innerTile, hinnerTile, hparametersTile⟩ := mem_subspaceImagesUnion.mp hparameters
    obtain ⟨innerParameters, hinnerParameters⟩ := mem_subspaceImage.mp hparametersTile
    apply mem_subspaceImagesUnion.mpr
    refine ⟨composeSubspace outer innerTile, List.mem_map.mpr ⟨innerTile, hinnerTile, rfl⟩, ?_⟩
    apply mem_subspaceImage.mpr
    refine ⟨innerParameters, ?_⟩
    rw [composeSubspace_apply, hinnerParameters]

lemma pairwiseDisjointSubspaceImages_composeSubspaceTiles {k r m n : ℕ}
    (outer : Subspace (Fin m) (Fin k) (Fin n))
    {inner : List (Subspace (Fin r) (Fin k) (Fin m))}
    (hinner : PairwiseDisjointSubspaceImages inner) :
    PairwiseDisjointSubspaceImages (composeSubspaceTiles outer inner) := by
  unfold PairwiseDisjointSubspaceImages at hinner ⊢
  unfold composeSubspaceTiles
  simp only [List.map_map, Function.comp_def, List.pairwise_map]
  rw [List.pairwise_map] at hinner
  exact hinner.imp fun {first second} hdisjoint => by
    rw [Finset.disjoint_left] at hdisjoint ⊢
    intro word hfirst hsecond
    obtain ⟨firstParameters, houterFirst⟩ := mem_subspaceImage.mp hfirst
    obtain ⟨secondParameters, houterSecond⟩ := mem_subspaceImage.mp hsecond
    rw [composeSubspace_apply] at houterFirst houterSecond
    have hparameters : first firstParameters = second secondParameters :=
      subspace_injective outer (houterFirst.trans houterSecond.symm)
    exact hdisjoint (mem_subspaceImage.mpr ⟨firstParameters, rfl⟩)
      (mem_subspaceImage.mpr ⟨secondParameters, hparameters.symm⟩)

noncomputable def refinedTiles {k q r m n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r m) (index : Fin k)
    (family : Finset (Fin n → Fin (k + 1)))
    (hfamily : IsLastSymbolInsensitive k n index family)
    (outer : List (Subspace (Fin m) (Fin (k + 1)) (Fin n))) :
    List (Subspace (Fin r) (Fin (k + 1)) (Fin n)) :=
  outer.flatMap fun subspace =>
    composeSubspaceTiles subspace
      (oneInsensitiveTilesAt hAt index (subspacePullback subspace family)
        (insensitive_subspacePullback_any subspace hfamily))

lemma refinedTiles_pairwise {k q r m n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r m) (index : Fin k)
    (family : Finset (Fin n → Fin (k + 1)))
    (hfamily : IsLastSymbolInsensitive k n index family)
    {outer : List (Subspace (Fin m) (Fin (k + 1)) (Fin n))}
    (houter : PairwiseDisjointSubspaceImages outer) :
    PairwiseDisjointSubspaceImages (refinedTiles hAt index family hfamily outer) := by
  induction outer with
  | nil => simp [refinedTiles]
  | cons subspace outer ih =>
      rw [pairwiseDisjointSubspaceImages_cons] at houter
      rw [refinedTiles, List.flatMap_cons]
      apply pairwiseDisjointSubspaceImages_append
      · exact pairwiseDisjointSubspaceImages_composeSubspaceTiles subspace
          (oneInsensitiveTilesAt_pairwise hAt index _ _)
      · exact ih houter.2
      · rw [Finset.disjoint_left]
        intro word hfirst hrest
        have hfirstOuter : word ∈ subspaceImage subspace := by
          obtain ⟨parameters, hparameters, houterWord⟩ :=
            (mem_subspaceImagesUnion_composeSubspaceTiles subspace _ word).mp hfirst
          exact mem_subspaceImage.mpr ⟨parameters, houterWord⟩
        obtain ⟨tile, htile, hwordTile⟩ := mem_subspaceImagesUnion.mp hrest
        rw [List.mem_flatMap] at htile
        obtain ⟨other, hother, htile⟩ := htile
        have hwordOther : word ∈ subspaceImagesUnion
            (composeSubspaceTiles other
              (oneInsensitiveTilesAt hAt index (subspacePullback other family)
                (insensitive_subspacePullback_any other hfamily))) :=
          mem_subspaceImagesUnion.mpr ⟨tile, htile, hwordTile⟩
        obtain ⟨innerWord, hinnerWord, hotherWord⟩ :=
          (mem_subspaceImagesUnion_composeSubspaceTiles other _ word).mp hwordOther
        exact Finset.disjoint_left.mp (houter.1 other hother) hfirstOuter
          (mem_subspaceImage.mpr ⟨innerWord, hotherWord⟩)

lemma refinedTiles_subset_family {k q r m n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r m) (index : Fin k)
    (family : Finset (Fin n → Fin (k + 1)))
    (hfamily : IsLastSymbolInsensitive k n index family)
    (outer : List (Subspace (Fin m) (Fin (k + 1)) (Fin n))) :
    subspaceImagesUnion (refinedTiles hAt index family hfamily outer) ⊆ family := by
  intro word hword
  obtain ⟨tile, htile, hwordTile⟩ := mem_subspaceImagesUnion.mp hword
  rw [refinedTiles, List.mem_flatMap] at htile
  obtain ⟨subspace, hsubspace, htile⟩ := htile
  have hwordRefined : word ∈ subspaceImagesUnion
      (composeSubspaceTiles subspace
        (oneInsensitiveTilesAt hAt index (subspacePullback subspace family)
          (insensitive_subspacePullback_any subspace hfamily))) :=
    mem_subspaceImagesUnion.mpr ⟨tile, htile, hwordTile⟩
  obtain ⟨parameters, hparameters, rfl⟩ :=
    (mem_subspaceImagesUnion_composeSubspaceTiles subspace _ word).mp hwordRefined
  exact mem_subspacePullback.mp
    (oneInsensitiveTilesAt_subset hAt index _ _ hparameters)

lemma refinedTiles_subset_outer {k q r m n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r m) (index : Fin k)
    (family : Finset (Fin n → Fin (k + 1)))
    (hfamily : IsLastSymbolInsensitive k n index family)
    (outer : List (Subspace (Fin m) (Fin (k + 1)) (Fin n))) :
    subspaceImagesUnion (refinedTiles hAt index family hfamily outer) ⊆
      subspaceImagesUnion outer := by
  intro word hword
  obtain ⟨tile, htile, hwordTile⟩ := mem_subspaceImagesUnion.mp hword
  rw [refinedTiles, List.mem_flatMap] at htile
  obtain ⟨subspace, hsubspace, htile⟩ := htile
  apply mem_subspaceImagesUnion.mpr
  refine ⟨subspace, hsubspace, ?_⟩
  have hwordRefined : word ∈ subspaceImagesUnion
      (composeSubspaceTiles subspace
        (oneInsensitiveTilesAt hAt index (subspacePullback subspace family)
          (insensitive_subspacePullback_any subspace hfamily))) :=
    mem_subspaceImagesUnion.mpr ⟨tile, htile, hwordTile⟩
  obtain ⟨parameters, hparameters, houterWord⟩ :=
    (mem_subspaceImagesUnion_composeSubspaceTiles subspace _ word).mp hwordRefined
  exact mem_subspaceImage.mpr ⟨parameters, houterWord⟩

def subspaceEmbedding {k m n : ℕ}
    (subspace : Subspace (Fin m) (Fin k) (Fin n)) :
    (Fin m → Fin k) ↪ (Fin n → Fin k) :=
  ⟨subspace, subspace_injective subspace⟩

lemma map_subspaceResidual {k q r m n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r m) (index : Fin k)
    (family : Finset (Fin n → Fin (k + 1)))
    (hfamily : IsLastSymbolInsensitive k n index family)
    (outer : Subspace (Fin m) (Fin (k + 1)) (Fin n)) :
    (subspacePullback outer family \
        subspaceImagesUnion
          (oneInsensitiveTilesAt hAt index (subspacePullback outer family)
            (insensitive_subspacePullback_any outer hfamily))).map
        (subspaceEmbedding outer) =
      (subspaceImage outer ∩ family) \
        subspaceImagesUnion
          (composeSubspaceTiles outer
            (oneInsensitiveTilesAt hAt index (subspacePullback outer family)
              (insensitive_subspacePullback_any outer hfamily))) := by
  ext word
  constructor
  · intro hword
    simp only [Finset.mem_map] at hword
    obtain ⟨parameters, hparameters, rfl⟩ := hword
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hparameters ⊢
    refine ⟨⟨mem_subspaceImage.mpr ⟨parameters, rfl⟩,
      mem_subspacePullback.mp hparameters.1⟩, ?_⟩
    intro hrefined
    obtain ⟨innerParameters, hinnerParameters, houterParameters⟩ :=
      (mem_subspaceImagesUnion_composeSubspaceTiles outer _ _).mp hrefined
    have : innerParameters = parameters := subspace_injective outer houterParameters
    subst innerParameters
    exact hparameters.2 hinnerParameters
  · intro hword
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hword
    obtain ⟨parameters, rfl⟩ := mem_subspaceImage.mp hword.1.1
    simp only [Finset.mem_map]
    refine ⟨parameters, ?_, rfl⟩
    simp only [Finset.mem_sdiff]
    refine ⟨mem_subspacePullback.mpr hword.1.2, ?_⟩
    intro hinner
    apply hword.2
    apply (mem_subspaceImagesUnion_composeSubspaceTiles outer _ _).mpr
    exact ⟨parameters, hinner, rfl⟩

lemma card_localRefinedResidual {k q r m n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r m) (index : Fin k)
    (family : Finset (Fin n → Fin (k + 1)))
    (hfamily : IsLastSymbolInsensitive k n index family)
    (outer : Subspace (Fin m) (Fin (k + 1)) (Fin n)) :
    ((subspaceImage outer ∩ family) \
        subspaceImagesUnion
          (composeSubspaceTiles outer
            (oneInsensitiveTilesAt hAt index (subspacePullback outer family)
              (insensitive_subspacePullback_any outer hfamily)))).card =
      (subspacePullback outer family \
        subspaceImagesUnion
          (oneInsensitiveTilesAt hAt index (subspacePullback outer family)
            (insensitive_subspacePullback_any outer hfamily))).card := by
  rw [← map_subspaceResidual hAt index family hfamily outer, Finset.card_map]

lemma card_inter_subspaceImagesUnion {k r n : ℕ}
    (words : Finset (Fin n → Fin k))
    {tiles : List (Subspace (Fin r) (Fin k) (Fin n))}
    (htiles : PairwiseDisjointSubspaceImages tiles) :
    (words ∩ subspaceImagesUnion tiles).card =
      (tiles.map fun tile => (words ∩ subspaceImage tile).card).sum := by
  induction tiles with
  | nil => simp
  | cons tile tiles ih =>
      rw [pairwiseDisjointSubspaceImages_cons] at htiles
      rw [subspaceImagesUnion_cons]
      have hdisjoint : Disjoint (words ∩ subspaceImage tile)
          (words ∩ subspaceImagesUnion tiles) := by
        rw [Finset.disjoint_left]
        intro word hfirst hrest
        simp only [Finset.mem_inter] at hfirst hrest
        obtain ⟨other, hother, hwordOther⟩ :=
          mem_subspaceImagesUnion.mp hrest.2
        exact Finset.disjoint_left.mp (htiles.1 other hother) hfirst.2 hwordOther
      rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisjoint,
        ih htiles.2]
      simp

lemma eq_of_mem_pairwiseDisjointSubspaceImages {k r n : ℕ}
    {tiles : List (Subspace (Fin r) (Fin k) (Fin n))}
    (htiles : PairwiseDisjointSubspaceImages tiles)
    {first second : Subspace (Fin r) (Fin k) (Fin n)}
    (hfirst : first ∈ tiles) (hsecond : second ∈ tiles)
    {word : Fin n → Fin k} (hwordFirst : word ∈ subspaceImage first)
    (hwordSecond : word ∈ subspaceImage second) : first = second := by
  induction tiles with
  | nil => simp at hfirst
  | cons head tail ih =>
      rw [pairwiseDisjointSubspaceImages_cons] at htiles
      simp only [List.mem_cons] at hfirst hsecond
      rcases hfirst with rfl | hfirst <;> rcases hsecond with rfl | hsecond
      · rfl
      · exact False.elim
          (Finset.disjoint_left.mp (htiles.1 second hsecond) hwordFirst hwordSecond)
      · exact False.elim
          (Finset.disjoint_left.mp (htiles.1 first hfirst) hwordSecond hwordFirst)
      · exact ih htiles.2 hfirst hsecond

lemma refinedTiles_inter_outer {k q r m n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r m) (index : Fin k)
    (family : Finset (Fin n → Fin (k + 1)))
    (hfamily : IsLastSymbolInsensitive k n index family)
    {outer : List (Subspace (Fin m) (Fin (k + 1)) (Fin n))}
    (houter : PairwiseDisjointSubspaceImages outer)
    {subspace : Subspace (Fin m) (Fin (k + 1)) (Fin n)} (hsubspace : subspace ∈ outer) :
    subspaceImage subspace ∩ subspaceImagesUnion (refinedTiles hAt index family hfamily outer) =
      subspaceImagesUnion
        (composeSubspaceTiles subspace
          (oneInsensitiveTilesAt hAt index (subspacePullback subspace family)
            (insensitive_subspacePullback_any subspace hfamily))) := by
  ext word
  constructor
  · intro hword
    rw [Finset.mem_inter] at hword
    obtain ⟨hwordSubspace, hwordRefined⟩ := hword
    obtain ⟨tile, htile, hwordTile⟩ := mem_subspaceImagesUnion.mp hwordRefined
    rw [refinedTiles, List.mem_flatMap] at htile
    obtain ⟨other, hother, htile⟩ := htile
    have hwordOther : word ∈ subspaceImage other := by
      have hwordComposed : word ∈ subspaceImagesUnion
          (composeSubspaceTiles other
            (oneInsensitiveTilesAt hAt index (subspacePullback other family)
              (insensitive_subspacePullback_any other hfamily))) :=
        mem_subspaceImagesUnion.mpr ⟨tile, htile, hwordTile⟩
      obtain ⟨parameters, hparameters, houterWord⟩ :=
        (mem_subspaceImagesUnion_composeSubspaceTiles other _ word).mp hwordComposed
      exact mem_subspaceImage.mpr ⟨parameters, houterWord⟩
    have heq : other = subspace := by
      exact eq_of_mem_pairwiseDisjointSubspaceImages houter hother hsubspace
        hwordOther hwordSubspace
    subst other
    exact mem_subspaceImagesUnion.mpr ⟨tile, htile, hwordTile⟩
  · intro hword
    rw [Finset.mem_inter]
    refine ⟨?_, ?_⟩
    · obtain ⟨parameters, hparameters, houterWord⟩ :=
        (mem_subspaceImagesUnion_composeSubspaceTiles subspace _ word).mp hword
      exact mem_subspaceImage.mpr ⟨parameters, houterWord⟩
    · obtain ⟨tile, htile, hwordTile⟩ := mem_subspaceImagesUnion.mp hword
      apply mem_subspaceImagesUnion.mpr
      refine ⟨tile, ?_, hwordTile⟩
      rw [refinedTiles, List.mem_flatMap]
      exact ⟨subspace, hsubspace, htile⟩

lemma card_globalRefinedResidual {k q r m n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r m) (index : Fin k)
    (family : Finset (Fin n → Fin (k + 1)))
    (hfamily : IsLastSymbolInsensitive k n index family)
    {outer : List (Subspace (Fin m) (Fin (k + 1)) (Fin n))}
    (houter : PairwiseDisjointSubspaceImages outer) :
    ((subspaceImagesUnion outer ∩ family) \
        subspaceImagesUnion (refinedTiles hAt index family hfamily outer)).card =
      (outer.map fun subspace =>
        (subspacePullback subspace family \
          subspaceImagesUnion
            (oneInsensitiveTilesAt hAt index (subspacePullback subspace family)
              (insensitive_subspacePullback_any subspace hfamily))).card).sum := by
  let refined := subspaceImagesUnion (refinedTiles hAt index family hfamily outer)
  have hglobal :
      ((subspaceImagesUnion outer ∩ family) \ refined).card =
        ((family \ refined) ∩ subspaceImagesUnion outer).card := by
    congr 1
    ext word
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [hglobal, card_inter_subspaceImagesUnion (family \ refined) houter]
  apply congrArg List.sum
  apply List.map_congr_left
  intro subspace hsubspace
  rw [← card_localRefinedResidual hAt index family hfamily subspace]
  congr 1
  have hinter := refinedTiles_inter_outer hAt index family hfamily houter hsubspace
  ext word
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  have hinterWord :
      (word ∈ subspaceImage subspace ∧ word ∈ refined) ↔
        word ∈ subspaceImagesUnion
          (composeSubspaceTiles subspace
            (oneInsensitiveTilesAt hAt index (subspacePullback subspace family)
              (insensitive_subspacePullback_any subspace hfamily))) := by
    simpa only [refined, Finset.mem_inter] using Finset.ext_iff.mp hinter word
  tauto

lemma refinedResidual_bound {k q r m n : ℕ}
    (hAt : OneInsensitiveTilingAt k q r m) (index : Fin k)
    (family : Finset (Fin n → Fin (k + 1)))
    (hfamily : IsLastSymbolInsensitive k n index family)
    {outer : List (Subspace (Fin m) (Fin (k + 1)) (Fin n))}
    (houter : PairwiseDisjointSubspaceImages outer) :
    q * ((subspaceImagesUnion outer ∩ family) \
        subspaceImagesUnion (refinedTiles hAt index family hfamily outer)).card ≤
      (subspaceImagesUnion outer).card := by
  rw [card_globalRefinedResidual hAt index family hfamily houter]
  rw [card_subspaceImagesUnion houter]
  calc
    q * (outer.map fun subspace =>
        (subspacePullback subspace family \
          subspaceImagesUnion
            (oneInsensitiveTilesAt hAt index (subspacePullback subspace family)
              (insensitive_subspacePullback_any subspace hfamily))).card).sum =
        (outer.map fun subspace =>
          q * (subspacePullback subspace family \
            subspaceImagesUnion
              (oneInsensitiveTilesAt hAt index (subspacePullback subspace family)
                (insensitive_subspacePullback_any subspace hfamily))).card).sum := by
      rw [List.sum_map_mul_left]
    _ ≤ (outer.map fun _subspace => (k + 1) ^ m).sum := by
      apply List.sum_le_sum
      intro subspace hsubspace
      exact (oneInsensitiveTilesAt_residual hAt index _ _).le
    _ = outer.length * (k + 1) ^ m := by
      change (outer.map (Function.const _ ((k + 1) ^ m))).sum = _
      rw [List.map_const, List.sum_const_nat]

def initialInsensitiveIntersection {k t n : ℕ}
    (families : Fin k → Finset (Fin n → Fin (k + 1))) :
    Finset (Fin n → Fin (k + 1)) :=
  insensitiveIntersection (Finset.univ.filter fun index : Fin k => index.val < t) families

@[simp] lemma mem_initialInsensitiveIntersection {k t n : ℕ}
    {families : Fin k → Finset (Fin n → Fin (k + 1))}
    {word : Fin n → Fin (k + 1)} :
    word ∈ initialInsensitiveIntersection (t := t) families ↔
      ∀ index : Fin k, index.val < t → word ∈ families index := by
  simp [initialInsensitiveIntersection]

lemma initialInsensitiveIntersection_one {k n : ℕ} (hk : 1 ≤ k)
    (families : Fin k → Finset (Fin n → Fin (k + 1))) :
    initialInsensitiveIntersection (t := 1) families = families ⟨0, hk⟩ := by
  ext word
  simp only [mem_initialInsensitiveIntersection]
  constructor
  · intro h
    exact h ⟨0, hk⟩ (by simp)
  · intro h index hindex
    have : index = ⟨0, hk⟩ := by
      apply Fin.ext
      simp
      omega
    simpa only [this] using h

lemma initialInsensitiveIntersection_succ {k t n : ℕ} (ht : t < k)
    (families : Fin k → Finset (Fin n → Fin (k + 1))) :
    initialInsensitiveIntersection (t := t + 1) families =
      initialInsensitiveIntersection (t := t) families ∩ families ⟨t, ht⟩ := by
  ext word
  simp only [mem_initialInsensitiveIntersection, Finset.mem_inter]
  constructor
  · intro h
    exact ⟨fun index hindex => h index (by omega), h ⟨t, ht⟩ (by simp)⟩
  · rintro ⟨hprevious, hlast⟩ index hindex
    by_cases hlt : index.val < t
    · exact hprevious index hlt
    · have heq : index = ⟨t, ht⟩ := by
        apply Fin.ext
        simp
        omega
      simpa only [heq] using hlast

def InitialIntersectionTiling (k q t r : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ families : Fin k → Finset (Fin n → Fin (k + 1)),
      (∀ index : Fin k, index.val < t →
        IsLastSymbolInsensitive k n index (families index)) →
      ∃ tiles : List (Subspace (Fin r) (Fin (k + 1)) (Fin n)),
        PairwiseDisjointSubspaceImages tiles ∧
          subspaceImagesUnion tiles ⊆ initialInsensitiveIntersection (t := t) families ∧
          q * (initialInsensitiveIntersection (t := t) families \
            subspaceImagesUnion tiles).card < t * (k + 1) ^ n

theorem initialIntersectionTiling (k q t r : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (ht : 1 ≤ t) (htk : t ≤ k) (hDHJ : DensityHalesJewettFor k) :
    InitialIntersectionTiling k q t r := by
  induction t using Nat.strong_induction_on generalizing r with
  | ind t ih =>
      by_cases htOne : t = 1
      · subst t
        obtain ⟨N, hN⟩ := oneInsensitiveTiling k q r hk hq hDHJ
        refine ⟨N, fun n hn families hfamilies => ?_⟩
        let index : Fin k := ⟨0, by omega⟩
        have hfamily : IsLastSymbolInsensitive k n index (families index) :=
          hfamilies index (by simp [index])
        obtain ⟨tiles, hpairwise, hsubset, hresidual⟩ := hN n hn index (families index) hfamily
        refine ⟨tiles, hpairwise, ?_, ?_⟩
        · rw [initialInsensitiveIntersection_one (by omega) families]
          exact hsubset
        · rw [initialInsensitiveIntersection_one (by omega) families]
          simpa only [one_mul] using hresidual
      · have htTwo : 2 ≤ t := by omega
        let previous := t - 1
        have hpreviousPos : 1 ≤ previous := by omega
        have hpreviousLt : previous < t := by omega
        have hpreviousK : previous < k := by omega
        obtain ⟨innerDimension, hinnerDimension⟩ :=
          oneInsensitiveTiling k q r hk hq hDHJ
        obtain ⟨N, hN⟩ :=
          ih previous hpreviousLt innerDimension hpreviousPos (by omega)
        refine ⟨N, fun n hn families hfamilies => ?_⟩
        have hpreviousFamilies : ∀ index : Fin k, index.val < previous →
            IsLastSymbolInsensitive k n index (families index) := by
          intro index hindex
          exact hfamilies index (by omega)
        obtain ⟨outer, houterPairwise, houterSubset, houterResidual⟩ :=
          hN n hn families hpreviousFamilies
        let nextIndex : Fin k := ⟨previous, hpreviousK⟩
        have hnextFamily : IsLastSymbolInsensitive k n nextIndex (families nextIndex) :=
          hfamilies nextIndex (by simp [nextIndex, previous]; omega)
        have hinnerAt := hinnerDimension innerDimension (le_refl _)
        let tiles := refinedTiles hinnerAt nextIndex (families nextIndex) hnextFamily outer
        have hpairwise : PairwiseDisjointSubspaceImages tiles :=
          refinedTiles_pairwise hinnerAt nextIndex (families nextIndex) hnextFamily
            houterPairwise
        have htilesPrevious : subspaceImagesUnion tiles ⊆
            initialInsensitiveIntersection (t := previous) families :=
          (refinedTiles_subset_outer hinnerAt nextIndex (families nextIndex) hnextFamily outer).trans
            houterSubset
        have htilesNext : subspaceImagesUnion tiles ⊆ families nextIndex :=
          refinedTiles_subset_family hinnerAt nextIndex (families nextIndex) hnextFamily outer
        have htEq : previous + 1 = t := by omega
        have hstructured : initialInsensitiveIntersection (t := t) families =
            initialInsensitiveIntersection (t := previous) families ∩ families nextIndex := by
          rw [← htEq]
          exact initialInsensitiveIntersection_succ hpreviousK families
        refine ⟨tiles, hpairwise, ?_, ?_⟩
        · rw [hstructured]
          exact Finset.subset_inter htilesPrevious htilesNext
        · let previousWords := initialInsensitiveIntersection (t := previous) families
          let outerUnion := subspaceImagesUnion outer
          let insideResidual :=
            (outerUnion ∩ families nextIndex) \ subspaceImagesUnion tiles
          let previousResidual := previousWords \ outerUnion
          have hinside : q * insideResidual.card ≤ outerUnion.card := by
            exact refinedResidual_bound hinnerAt nextIndex (families nextIndex) hnextFamily
              houterPairwise
          have houterCard : outerUnion.card ≤ (k + 1) ^ n := by
            simpa only [Fintype.card_fun, Fintype.card_fin] using
              Finset.card_le_univ outerUnion
          have hcover :
              (initialInsensitiveIntersection (t := t) families \
                  subspaceImagesUnion tiles) ⊆
                previousResidual ∪ insideResidual := by
            intro word hword
            dsimp only [previousResidual, insideResidual]
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hword ⊢
            rw [hstructured] at hword
            simp only [Finset.mem_inter] at hword
            by_cases houterWord : word ∈ outerUnion
            · exact Or.inr ⟨⟨houterWord, hword.1.2⟩, hword.2⟩
            · exact Or.inl ⟨hword.1.1, houterWord⟩
          have hcardCover := Finset.card_le_card hcover
          have hcardUnion := Finset.card_union_le previousResidual insideResidual
          have htotalCard :
              (initialInsensitiveIntersection (t := t) families \
                subspaceImagesUnion tiles).card ≤
                  previousResidual.card + insideResidual.card := hcardCover.trans hcardUnion
          have hsum : q * previousResidual.card + q * insideResidual.card <
              previous * (k + 1) ^ n + (k + 1) ^ n :=
            Nat.add_lt_add_of_lt_of_le houterResidual (hinside.trans houterCard)
          calc
            q * (initialInsensitiveIntersection (t := t) families \
                subspaceImagesUnion tiles).card ≤
                q * (previousResidual.card + insideResidual.card) :=
              Nat.mul_le_mul_left q htotalCard
            _ = q * previousResidual.card + q * insideResidual.card := by ring
            _ < previous * (k + 1) ^ n + (k + 1) ^ n := hsum
            _ = t * (k + 1) ^ n := by rw [← htEq]; ring

lemma initialInsensitiveIntersection_all {k n : ℕ}
    (families : Fin k → Finset (Fin n → Fin (k + 1))) :
    initialInsensitiveIntersection (t := k) families =
      insensitiveIntersection Finset.univ families := by
  ext word
  simp only [mem_initialInsensitiveIntersection, mem_insensitiveIntersection,
    Finset.mem_univ, forall_const]
  constructor
  · intro h index
    exact h index index.isLt
  · intro h index hindex
    exact h index

def ReciprocalInsensitiveIntersectionTiling (k q r : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ families : Fin k → Finset (Fin n → Fin (k + 1)),
      (∀ index, IsLastSymbolInsensitive k n index (families index)) →
      ∃ tiles : List (Subspace (Fin r) (Fin (k + 1)) (Fin n)),
        PairwiseDisjointSubspaceImages tiles ∧
          subspaceImagesUnion tiles ⊆ insensitiveIntersection Finset.univ families ∧
          q * (insensitiveIntersection Finset.univ families \
            subspaceImagesUnion tiles).card < k * (k + 1) ^ n

theorem reciprocalInsensitiveIntersectionTiling (k q r : ℕ)
    (hk : 2 ≤ k) (hq : 1 ≤ q) (hDHJ : DensityHalesJewettFor k) :
    ReciprocalInsensitiveIntersectionTiling k q r := by
  obtain ⟨N, hN⟩ := initialIntersectionTiling k q k r hk hq (by omega) (le_refl _) hDHJ
  refine ⟨N, fun n hn families hfamilies => ?_⟩
  have hinitialFamilies : ∀ index : Fin k, index.val < k →
      IsLastSymbolInsensitive k n index (families index) := by
    intro index hindex
    exact hfamilies index
  obtain ⟨tiles, hpairwise, hsubset, hresidual⟩ := hN n hn families hinitialFamilies
  refine ⟨tiles, hpairwise, ?_, ?_⟩
  · rw [← initialInsensitiveIntersection_all families]
    exact hsubset
  · rw [← initialInsensitiveIntersection_all families]
    exact hresidual

def HasInsensitiveIntersectionTiling (k r n : ℕ) (error : ℚ)
    (families : Fin k → Finset (Fin n → Fin (k + 1))) : Prop :=
  ∃ tiles : List (Subspace (Fin r) (Fin (k + 1)) (Fin n)),
    PairwiseDisjointSubspaceImages tiles ∧
      subspaceImagesUnion tiles ⊆ insensitiveIntersection Finset.univ families ∧
      wordDensity (k + 1) n
        (insensitiveIntersection Finset.univ families \ subspaceImagesUnion tiles) <
          (k : ℚ) * error

def InsensitiveIntersectionTiling (k : ℕ) : Prop :=
  ∀ error : ℚ, 0 < error → ∀ r : ℕ,
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ families : Fin k → Finset (Fin n → Fin (k + 1)),
        (∀ index, IsLastSymbolInsensitive k n index (families index)) →
        2 * (k : ℚ) * error ≤
            wordDensity (k + 1) n (insensitiveIntersection Finset.univ families) →
          HasInsensitiveIntersectionTiling k r n error families

theorem insensitiveIntersectionTiling (k : ℕ) (hk : 2 ≤ k)
    (hDHJ : DensityHalesJewettFor k) : InsensitiveIntersectionTiling k := by
  intro error herror r
  obtain ⟨q, hq⟩ := exists_nat_gt ((1 : ℚ) / error)
  have honeDivPos : 0 < (1 : ℚ) / error := by positivity
  have hqPos : 0 < q := by
    exact_mod_cast honeDivPos.trans hq
  have hqOne : 1 ≤ q := hqPos
  have hreciprocal : (1 : ℚ) / q ≤ error := by
    apply (one_div_le (by exact_mod_cast hqPos) herror).2
    exact hq.le
  obtain ⟨N, hN⟩ := reciprocalInsensitiveIntersectionTiling k q r hk hqOne hDHJ
  refine ⟨N, fun n hn families hfamilies hdensity => ?_⟩
  obtain ⟨tiles, hpairwise, hsubset, hresidual⟩ := hN n hn families hfamilies
  refine ⟨tiles, hpairwise, hsubset, ?_⟩
  have hpower : (0 : ℚ) < (k + 1) ^ n := by positivity
  have hresidualRat :
      (q : ℚ) *
          ((insensitiveIntersection Finset.univ families \
            subspaceImagesUnion tiles).card : ℚ) <
        (k : ℚ) * ((k + 1 : ℚ) ^ n) := by
    exact_mod_cast hresidual
  have hdivide :
      (((insensitiveIntersection Finset.univ families \
          subspaceImagesUnion tiles).card : ℚ) / ((k + 1 : ℚ) ^ n)) <
        (k : ℚ) * ((1 : ℚ) / q) := by
    have hqPos : (0 : ℚ) < q := by positivity
    rw [div_lt_iff₀ hpower]
    calc
      ((insensitiveIntersection Finset.univ families \
          subspaceImagesUnion tiles).card : ℚ) <
          (k : ℚ) * ((k + 1 : ℚ) ^ n) / q := by
        exact (lt_div_iff₀ hqPos).2 (by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hresidualRat)
      _ = (k : ℚ) * ((1 : ℚ) / q) * ((k + 1 : ℚ) ^ n) := by ring
  simpa only [wordDensity, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
    hdivide.trans_le (mul_le_mul_of_nonneg_left hreciprocal (by positivity))

end Submission.Helpers
