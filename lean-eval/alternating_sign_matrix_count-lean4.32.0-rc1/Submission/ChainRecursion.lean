import Submission.SortedRows

open scoped BigOperators

namespace Submission.Helpers

lemma subsetChain_heq_of_rows_eq {N m : ℕ}
    {bottom₁ bottom₂ : SizedSubset N m}
    (T₁ : SubsetChain N m bottom₁) (T₂ : SubsetChain N m bottom₂)
    (hrows : T₁.1 = T₂.1) :
    T₁ ≍ T₂ := by
  have hbottom : bottom₁ = bottom₂ := by
    exact T₁.property.1.symm.trans
      ((congrFun hrows (Fin.last m)).trans T₂.property.1)
  subst bottom₂
  exact heq_of_eq (Subtype.ext hrows)

abbrev subsetChainTopRow {N m : ℕ} {bottom : SizedSubset N (m + 1)}
    (T : SubsetChain N (m + 1) bottom) :
    InterlacingSubset bottom :=
  ⟨T.1 (Fin.last m).castSucc, by
    simpa [T.property.1] using T.property.2 (Fin.last m)⟩

abbrev subsetChainInit {N m : ℕ} {bottom : SizedSubset N (m + 1)}
    (T : SubsetChain N (m + 1) bottom) :
    SubsetChain N m (subsetChainTopRow T).1 :=
  ⟨fun r => T.1 r.castSucc, by
    constructor
    · rfl
    · intro i
      simpa using T.property.2 i.castSucc⟩

abbrev peelSubsetChainRows {N m : ℕ} {bottom : SizedSubset N (m + 1)}
    (data : (upper : InterlacingSubset bottom) ×
      SubsetChain N m upper.1) :
    (r : Fin (m + 2)) → SizedSubset N r.1 :=
  fun r =>
    Fin.lastCases (motive := fun r => SizedSubset N r.1)
      bottom
      (fun q =>
        Fin.lastCases (motive := fun q => SizedSubset N q.1)
          data.1.1 (fun i => data.2.1 i.castSucc) q)
      r

@[simp]
lemma peelSubsetChainRows_castSucc {N m : ℕ}
    {bottom : SizedSubset N (m + 1)}
    (data : (upper : InterlacingSubset bottom) ×
      SubsetChain N m upper.1) (r : Fin (m + 1)) :
    peelSubsetChainRows data r.castSucc = data.2.1 r := by
  refine Fin.lastCases ?_ (fun i => ?_) r
  · simpa [peelSubsetChainRows] using data.2.property.1.symm
  · simp [peelSubsetChainRows]

@[simp]
lemma peelSubsetChainRows_castSucc_succ {N m : ℕ}
    {bottom : SizedSubset N (m + 1)}
    (data : (upper : InterlacingSubset bottom) ×
      SubsetChain N m upper.1) (r : Fin m) :
    peelSubsetChainRows data r.castSucc.succ = data.2.1 r.succ := by
  change peelSubsetChainRows data r.succ.castSucc = data.2.1 r.succ
  exact peelSubsetChainRows_castSucc data r.succ

abbrev subsetChainCons {N m : ℕ} {bottom : SizedSubset N (m + 1)}
    (data : (upper : InterlacingSubset bottom) ×
      SubsetChain N m upper.1) :
    SubsetChain N (m + 1) bottom :=
  ⟨peelSubsetChainRows data, by
    constructor
    · simp [peelSubsetChainRows]
    · intro i
      refine Fin.lastCases
        (motive := fun i =>
          SubsetInterlaces
            (peelSubsetChainRows data i.castSucc)
            (peelSubsetChainRows data i.succ))
        ?_ (fun q => ?_) i
      · simpa [peelSubsetChainRows] using data.1.property
      · rw [peelSubsetChainRows_castSucc,
          peelSubsetChainRows_castSucc_succ]
        exact data.2.property.2 q⟩

def subsetChainPeelEquiv {N m : ℕ} (bottom : SizedSubset N (m + 1)) :
    SubsetChain N (m + 1) bottom ≃
      (upper : InterlacingSubset bottom) × SubsetChain N m upper.1 where
  toFun T := ⟨subsetChainTopRow T, subsetChainInit T⟩
  invFun := subsetChainCons
  left_inv T := by
    apply Subtype.ext
    funext r
    cases r using Fin.lastCases with
    | last =>
        simpa [subsetChainCons, peelSubsetChainRows] using T.property.1.symm
    | cast r =>
        refine Fin.lastCases ?_ (fun i => ?_) r
        · simp [peelSubsetChainRows]
        · simp [peelSubsetChainRows]
  right_inv data := by
    rcases data with ⟨upper, chain⟩
    change
      (⟨subsetChainTopRow (subsetChainCons ⟨upper, chain⟩),
          subsetChainInit (subsetChainCons ⟨upper, chain⟩)⟩ :
        (upper : InterlacingSubset bottom) ×
          SubsetChain N m upper.1) = ⟨upper, chain⟩
    apply Sigma.ext
    ·
      apply Subtype.ext
      simp [peelSubsetChainRows]
    ·
      change subsetChainInit (subsetChainCons ⟨upper, chain⟩) ≍ chain
      apply subsetChain_heq_of_rows_eq
      funext r
      exact peelSubsetChainRows_castSucc ⟨upper, chain⟩ r

lemma card_subsetChain_succ {N m : ℕ} (bottom : SizedSubset N (m + 1)) :
    Fintype.card (SubsetChain N (m + 1) bottom) =
      ∑ upper : InterlacingSubset bottom,
        Fintype.card (SubsetChain N m upper.1) := by
  rw [Fintype.card_congr (subsetChainPeelEquiv bottom)]
  exact Fintype.card_sigma
    (ι := InterlacingSubset bottom)
    (α := fun upper => SubsetChain N m upper.1)

end Submission.Helpers
