import Submission.DensityHalesJewett

open Combinatorics

namespace Submission.Helpers

def subspacePullback {k r n : ℕ} (subspace : Subspace (Fin r) (Fin k) (Fin n))
    (words : Finset (Fin n → Fin k)) : Finset (Fin r → Fin k) :=
  Finset.univ.filter fun parameters => subspace parameters ∈ words

@[simp] lemma mem_subspacePullback {k r n : ℕ}
    {subspace : Subspace (Fin r) (Fin k) (Fin n)}
    {words : Finset (Fin n → Fin k)} {parameters : Fin r → Fin k} :
    parameters ∈ subspacePullback subspace words ↔ subspace parameters ∈ words := by
  simp [subspacePullback]

lemma subspace_injective {η α ι : Type*} (subspace : Subspace η α ι) :
    Function.Injective subspace := by
  intro first second heq
  funext e
  obtain ⟨i, hi⟩ := subspace.proper e
  have hvalue := congrFun heq i
  simpa [Subspace.coe_apply, hi] using hvalue

noncomputable def composeLine {α η ι : Type*} (subspace : Subspace η α ι)
    (line : Line α η) : Line α ι where
  idxFun i :=
    match subspace.idxFun i with
    | Sum.inl value => some value
    | Sum.inr e => line.idxFun e
  proper := by
    obtain ⟨e, he⟩ := line.proper
    obtain ⟨i, hi⟩ := subspace.proper e
    refine ⟨i, ?_⟩
    simp [hi, he]

@[simp] lemma composeLine_apply {α η ι : Type*} (subspace : Subspace η α ι)
    (line : Line α η) (value : α) :
    composeLine subspace line value = subspace (line value) := by
  funext i
  cases hi : subspace.idxFun i <;>
    simp [composeLine, Line.coe_apply, Subspace.coe_apply, hi]

lemma containsLine_of_subspacePullback {k r n : ℕ}
    (subspace : Subspace (Fin r) (Fin k) (Fin n))
    (words : Finset (Fin n → Fin k))
    (hline : ContainsLine (subspacePullback subspace words)) :
    ContainsLine words := by
  obtain ⟨line, hline⟩ := hline
  refine ⟨composeLine subspace line, fun value => ?_⟩
  rw [composeLine_apply]
  exact mem_subspacePullback.mp (hline value)

def LineFree {k n : ℕ} (words : Finset (Fin n → Fin k)) : Prop :=
  ¬ContainsLine words

lemma lineFree_subspacePullback {k r n : ℕ}
    (subspace : Subspace (Fin r) (Fin k) (Fin n))
    (words : Finset (Fin n → Fin k)) (hfree : LineFree words) :
    LineFree (subspacePullback subspace words) := by
  intro hline
  exact hfree (containsLine_of_subspacePullback subspace words hline)

theorem exists_monochromatic_subspace_fin (α κ : Type*) [Finite α] [Finite κ]
    (r : ℕ) :
    ∃ n : ℕ, ∀ color : (Fin n → α) → κ,
      ∃ subspace : Subspace (Fin r) α (Fin n),
        ∃ value : κ, ∀ parameters, color (subspace parameters) = value := by
  simpa [Subspace.IsMono] using
    Subspace.exists_mono_in_high_dimension_fin α κ (Fin r)

def colorClass {α κ : Type*} [Fintype α] [DecidableEq κ] {n : ℕ}
    (color : (Fin n → α) → κ) (value : κ) : Finset (Fin n → α) :=
  Finset.univ.filter fun word => color word = value

@[simp] lemma mem_colorClass {α κ : Type*} [Fintype α] [DecidableEq κ] {n : ℕ}
    {color : (Fin n → α) → κ} {value : κ} {word : Fin n → α} :
    word ∈ colorClass color value ↔ color word = value := by
  simp [colorClass]

lemma subspacePullback_colorClass_eq_univ {k r n : ℕ} {κ : Type*} [DecidableEq κ]
    (color : (Fin n → Fin k) → κ) (value : κ)
    (subspace : Subspace (Fin r) (Fin k) (Fin n))
    (hmono : ∀ parameters, color (subspace parameters) = value) :
    subspacePullback subspace (colorClass color value) = Finset.univ := by
  ext parameters
  simp [hmono]

noncomputable def composeSubspace {η' η α ι : Type*}
    (outer : Subspace η α ι) (inner : Subspace η' α η) : Subspace η' α ι where
  idxFun i :=
    match outer.idxFun i with
    | Sum.inl value => Sum.inl value
    | Sum.inr e => inner.idxFun e
  proper e' := by
    obtain ⟨e, he⟩ := inner.proper e'
    obtain ⟨i, hi⟩ := outer.proper e
    refine ⟨i, ?_⟩
    simp [hi, he]

@[simp] lemma composeSubspace_apply {η' η α ι : Type*}
    (outer : Subspace η α ι) (inner : Subspace η' α η) (parameters : η' → α) :
    composeSubspace outer inner parameters = outer (inner parameters) := by
  funext i
  cases hi : outer.idxFun i <;>
    simp [composeSubspace, Subspace.coe_apply, hi]

lemma subspacePullback_composeSubspace {k r s n : ℕ}
    (outer : Subspace (Fin r) (Fin k) (Fin n))
    (inner : Subspace (Fin s) (Fin k) (Fin r))
    (words : Finset (Fin n → Fin k)) :
    subspacePullback (composeSubspace outer inner) words =
      subspacePullback inner (subspacePullback outer words) := by
  ext parameters
  simp

noncomputable def fixedPrefixSubspace {k m r n : ℕ} (head : Fin m → Fin k)
    (subspace : Subspace (Fin r) (Fin k) (Fin n)) :
    Subspace (Fin r) (Fin k) (Fin (m + n)) where
  idxFun := Fin.addCases (fun coordinate => Sum.inl (head coordinate)) subspace.idxFun
  proper parameter := by
    obtain ⟨coordinate, hcoordinate⟩ := subspace.proper parameter
    exact ⟨Fin.natAdd m coordinate, by simp [hcoordinate]⟩

@[simp] lemma fixedPrefixSubspace_apply_castAdd {k m r n : ℕ}
    (head : Fin m → Fin k) (subspace : Subspace (Fin r) (Fin k) (Fin n))
    (parameters : Fin r → Fin k) (coordinate : Fin m) :
    fixedPrefixSubspace head subspace parameters (Fin.castAdd n coordinate) =
      head coordinate := by
  simp [fixedPrefixSubspace, Subspace.coe_apply]

@[simp] lemma fixedPrefixSubspace_apply_natAdd {k m r n : ℕ}
    (head : Fin m → Fin k) (subspace : Subspace (Fin r) (Fin k) (Fin n))
    (parameters : Fin r → Fin k) (coordinate : Fin n) :
    fixedPrefixSubspace head subspace parameters (Fin.natAdd m coordinate) =
      subspace parameters coordinate := by
  cases hcoordinate : subspace.idxFun coordinate <;>
    simp [fixedPrefixSubspace, Subspace.coe_apply, hcoordinate]

lemma fixedPrefixSubspace_apply {k m r n : ℕ} (head : Fin m → Fin k)
    (subspace : Subspace (Fin r) (Fin k) (Fin n)) (parameters : Fin r → Fin k) :
    fixedPrefixSubspace head subspace parameters =
      (wordBlockEquiv k m n).symm (head, subspace parameters) := by
  apply (wordBlockEquiv k m n).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext coordinate
    exact fixedPrefixSubspace_apply_castAdd head subspace parameters coordinate
  · funext coordinate
    exact fixedPrefixSubspace_apply_natAdd head subspace parameters coordinate

def wordReindexEquiv {ι α ι' α' : Type*} (eι : ι ≃ ι') (eα : α ≃ α') :
    (ι → α) ≃ (ι' → α') :=
  eι.arrowCongr eα

@[simp] lemma wordReindexEquiv_apply {ι α ι' α' : Type*}
    (eι : ι ≃ ι') (eα : α ≃ α') (word : ι → α) (i : ι') :
    wordReindexEquiv eι eα word i = eα (word (eι.symm i)) := rfl

@[simp] lemma wordReindexEquiv_symm_apply {ι α ι' α' : Type*}
    (eι : ι ≃ ι') (eα : α ≃ α') (word : ι' → α') (i : ι) :
    (wordReindexEquiv eι eα).symm word i = eα.symm (word (eι i)) := rfl

noncomputable def reindexWords {ι α ι' α' : Type*} [DecidableEq ι] [DecidableEq α]
    [DecidableEq ι'] [DecidableEq α'] (eι : ι ≃ ι') (eα : α ≃ α')
    (words : Finset (ι → α)) : Finset (ι' → α') :=
  words.map (wordReindexEquiv eι eα).toEmbedding

@[simp] lemma mem_reindexWords {ι α ι' α' : Type*} [DecidableEq ι] [DecidableEq α]
    [DecidableEq ι'] [DecidableEq α'] {eι : ι ≃ ι'} {eα : α ≃ α'}
    {words : Finset (ι → α)} {word : ι' → α'} :
    word ∈ reindexWords eι eα words ↔
      (wordReindexEquiv eι eα).symm word ∈ words := by
  simp [reindexWords]

@[simp] lemma card_reindexWords {ι α ι' α' : Type*} [DecidableEq ι] [DecidableEq α]
    [DecidableEq ι'] [DecidableEq α'] (eι : ι ≃ ι') (eα : α ≃ α')
    (words : Finset (ι → α)) :
    (reindexWords eι eα words).card = words.card := by
  simp [reindexWords]

noncomputable def reindexLine {ι α ι' α' : Type*} (line : Line α ι)
    (eα : α ≃ α') (eι : ι ≃ ι') : Line α' ι' where
  idxFun i := (line.idxFun (eι.symm i)).map eα
  proper := by
    obtain ⟨i, hi⟩ := line.proper
    exact ⟨eι i, by simp [hi]⟩

@[simp] lemma reindexLine_apply {ι α ι' α' : Type*} (line : Line α ι)
    (eα : α ≃ α') (eι : ι ≃ ι') (value : α') (i : ι') :
    reindexLine line eα eι value i = eα (line (eα.symm value) (eι.symm i)) := by
  cases hi : line.idxFun (eι.symm i) <;>
    simp [reindexLine, Line.coe_apply, hi]

lemma containsLine_reindexWords_iff {n k n' k' : ℕ}
    (eι : Fin n ≃ Fin n') (eα : Fin k ≃ Fin k')
    (words : Finset (Fin n → Fin k)) :
    ContainsLine (reindexWords eι eα words) ↔ ContainsLine words := by
  constructor
  · rintro ⟨line, hline⟩
    refine ⟨reindexLine line eα.symm eι.symm, fun value => ?_⟩
    have := hline (eα value)
    have heval : reindexLine line eα.symm eι.symm value =
        (wordReindexEquiv eι eα).symm (line (eα value)) := by
      funext i
      rw [reindexLine_apply, wordReindexEquiv_symm_apply]
      simp
    rw [heval]
    exact mem_reindexWords.mp this
  · rintro ⟨line, hline⟩
    refine ⟨reindexLine line eα eι, fun value => ?_⟩
    apply mem_reindexWords.mpr
    have heval : (wordReindexEquiv eι eα).symm (reindexLine line eα eι value) =
        line (eα.symm value) := by
      funext i
      rw [wordReindexEquiv_symm_apply, reindexLine_apply]
      simp
    rw [heval]
    exact hline (eα.symm value)

lemma lineFree_reindexWords_iff {n k n' k' : ℕ}
    (eι : Fin n ≃ Fin n') (eα : Fin k ≃ Fin k')
    (words : Finset (Fin n → Fin k)) :
    (¬ContainsLine (reindexWords eι eα words)) ↔ ¬ContainsLine words := by
  rw [containsLine_reindexWords_iff]

lemma subspacePullback_reindex {k r n r' n' : ℕ}
    (subspace : Subspace (Fin r) (Fin k) (Fin n))
    (words : Finset (Fin n → Fin k)) (er : Fin r ≃ Fin r') (en : Fin n ≃ Fin n') :
    subspacePullback (subspace.reindex er (Equiv.refl _) en)
        (reindexWords en (Equiv.refl _) words) =
      reindexWords er (Equiv.refl _) (subspacePullback subspace words) := by
  ext parameters
  simp only [mem_subspacePullback, mem_reindexWords]
  have heval :
      (wordReindexEquiv en (Equiv.refl _)).symm
          (subspace.reindex er (Equiv.refl _) en parameters) =
        subspace ((wordReindexEquiv er (Equiv.refl _)).symm parameters) := by
    funext i
    rw [wordReindexEquiv_symm_apply, Subspace.reindex_apply]
    simp only [Equiv.refl_apply, Equiv.symm_apply_apply]
    apply congrArg (fun values => subspace values i)
    funext e
    rw [wordReindexEquiv_symm_apply]
    rfl
  rw [heval]

lemma reindexWords_colorClass {n k n' k' : ℕ} {κ : Type*} [DecidableEq κ]
    (eι : Fin n ≃ Fin n') (eα : Fin k ≃ Fin k')
    (color : (Fin n → Fin k) → κ) (value : κ) :
    reindexWords eι eα (colorClass color value) =
      colorClass (fun word => color ((wordReindexEquiv eι eα).symm word)) value := by
  ext word
  simp

lemma subspacePullback_reindex_colorClass_eq_univ {k r n r' n' : ℕ}
    {κ : Type*} [DecidableEq κ] (color : (Fin n → Fin k) → κ) (value : κ)
    (subspace : Subspace (Fin r) (Fin k) (Fin n))
    (hmono : ∀ parameters, color (subspace parameters) = value)
    (er : Fin r ≃ Fin r') (en : Fin n ≃ Fin n') :
    subspacePullback (subspace.reindex er (Equiv.refl _) en)
        (colorClass
          (fun word => color ((wordReindexEquiv en (Equiv.refl _)).symm word)) value) =
      Finset.univ := by
  rw [← reindexWords_colorClass, subspacePullback_reindex,
    subspacePullback_colorClass_eq_univ color value subspace hmono]
  ext parameters
  simp

lemma lineFree_subspacePullback_reindex {k r n r' n' : ℕ}
    (subspace : Subspace (Fin r) (Fin k) (Fin n))
    (words : Finset (Fin n → Fin k)) (hfree : LineFree words)
    (er : Fin r ≃ Fin r') (en : Fin n ≃ Fin n') :
    LineFree
      (subspacePullback (subspace.reindex er (Equiv.refl _) en)
        (reindexWords en (Equiv.refl _) words)) := by
  rw [subspacePullback_reindex]
  exact (lineFree_reindexWords_iff er (Equiv.refl _) _).2
    (lineFree_subspacePullback subspace words hfree)

end Submission.Helpers
