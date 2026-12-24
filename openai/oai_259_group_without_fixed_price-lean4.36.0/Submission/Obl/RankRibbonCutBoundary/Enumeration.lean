import Submission.Obl.RankRibbonCutBoundary.Ports

namespace Submission.Obl.RankRibbonCutBoundary

/-- The three pieces belonging to one conjugating spoke. -/
def tagBlock {K : ℕ} (b : Option (Fin K) → ℕ) (c : Fin K → ℕ)
    (i : Fin K) : List (Tag K b c) :=
  List.ofFn (fun j : Fin (c i) => Sum.inr ⟨i, (j, false)⟩) ++
  List.ofFn (fun j : Fin (b (some i)) => Sum.inl ⟨some i, j⟩) ++
  (List.ofFn (fun j : Fin (c i) => Sum.inr ⟨i, (j, true)⟩)).reverse

/-- Each spoke's tags occur exactly once. -/
theorem tagBlock_nodup {K : ℕ} (b : Option (Fin K) → ℕ) (c : Fin K → ℕ)
    (i : Fin K) : (tagBlock b c i).Nodup := by
  classical
  simp only [tagBlock, List.nodup_append', List.nodup_reverse]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact List.nodup_ofFn.mpr (by intro j k h; cases h; rfl)
  · exact List.nodup_ofFn.mpr (by intro j k h; cases h; rfl)
  · intro t ht hs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hs
    cases hk
  · exact List.nodup_ofFn.mpr (by intro j k h; cases h; rfl)
  · intro t ht hs
    have hs' := List.mem_ofFn.mp (List.mem_reverse.mp hs)
    obtain ⟨j, hj⟩ := hs'
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
      have := congrArg (fun t : Tag K b c => match t with
        | Sum.inl _ => false | Sum.inr z => z.2.2) hj
      cases this
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
      cases hj

/-- Every tag in a spoke records that spoke's boundary index. -/
def tagOwner {K : ℕ} {b : Option (Fin K) → ℕ} {c : Fin K → ℕ} :
    Tag K b c → Option (Fin K)
  | Sum.inl z => z.1
  | Sum.inr z => some z.1

theorem tagBlock_owner {K : ℕ} (b : Option (Fin K) → ℕ) (c : Fin K → ℕ)
    (i : Fin K) (t : Tag K b c) (ht : t ∈ tagBlock b c i) :
    tagOwner t = some i := by
  simp only [tagBlock, List.mem_append, List.mem_reverse, List.mem_ofFn] at ht
  rcases ht with (⟨j, hj⟩ | ⟨j, hj⟩) | ⟨j, hj⟩ <;> subst t <;> rfl

theorem tagList_nodup (K : ℕ) (b : Option (Fin K) → ℕ) (c : Fin K → ℕ) :
    (tagList K b c).Nodup := by
  classical
  change (List.ofFn (fun j : Fin (b none) => (Sum.inl ⟨none, j⟩ : Tag K b c)) ++
    (List.finRange K).reverse.flatMap (tagBlock b c)).Nodup
  apply List.nodup_append'.mpr
  refine ⟨List.nodup_ofFn.mpr (by intro j k h; cases h; rfl), ?_, ?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => tagBlock_nodup b c i, ?_⟩
    apply (List.nodup_reverse.mpr (List.nodup_finRange K)).imp
    intro i j hij t hti htj
    apply hij
    exact Option.some.inj ((tagBlock_owner b c i t hti).symm.trans
      (tagBlock_owner b c j t htj))
  · intro t ht hs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hs
    have hh := tagBlock_owner b c i _ hi
    cases hh

theorem mem_tagList (K : ℕ) (b : Option (Fin K) → ℕ) (c : Fin K → ℕ)
    (t : Tag K b c) : t ∈ tagList K b c := by
  classical
  change t ∈ List.ofFn (fun j : Fin (b none) => (Sum.inl ⟨none, j⟩ : Tag K b c)) ++
    (List.finRange K).reverse.flatMap (tagBlock b c)
  cases t with
  | inl z =>
    rcases z with ⟨v, j⟩
    cases v with
    | none => exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    | some i =>
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨i, by simp, ?_⟩
      simp only [tagBlock, List.mem_append]
      exact Or.inl (Or.inr (List.mem_ofFn.mpr ⟨j, rfl⟩))
  | inr z =>
    rcases z with ⟨i, j, side⟩
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨i, by simp, ?_⟩
    cases side
    · simp only [tagBlock, List.mem_append]
      exact Or.inl (Or.inl (List.mem_ofFn.mpr ⟨j, rfl⟩))
    · simp only [tagBlock, List.mem_append, List.mem_reverse]
      exact Or.inr (List.mem_ofFn.mpr ⟨j, rfl⟩)

/-- The enumeration of tags in the cut word. -/
noncomputable def tagEquiv (K : ℕ) (b : Option (Fin K) → ℕ) (c : Fin K → ℕ) :
    Tag K b c ≃ Fin (tagList K b c).length := by
  classical
  exact (List.Nodup.getEquivOfForallMemList _ (tagList_nodup K b c)
    (mem_tagList K b c)).symm

theorem tagEquiv_get (K : ℕ) (b : Option (Fin K) → ℕ) (c : Fin K → ℕ)
    (t : Tag K b c) : (tagList K b c).get (tagEquiv K b c t) = t := by
  classical
  exact (tagEquiv K b c).symm_apply_apply t

/-- Enumerate the cut word and each of its boundary cycles simultaneously. -/
theorem taggedPorts (K : ℕ) (b : Option (Fin K) → ℕ) (c : Fin K → ℕ)
    (X : Type*) (L : Tag K b c → X) (hb : ∀ v, 0 < b v) :
    ∃ (W : List X) (d : ℕ) (u : Tag K b c ≃ Fin W.length)
      (r : Boundary K b ≃ Fin d) (q : Fin d → Option (Fin K))
      (p : Option (Fin K) → List (Fin d)) (ρ : Equiv.Perm (Fin d)),
      W = (tagList K b c).map L ∧
      List.ofFn u.symm = tagList K b c ∧
      (∀ v, (p v).Nodup ∧ 0 < (p v).length ∧
        (p v).rotate 1 = (p v).map ρ ∧ ∀ i, i ∈ p v ↔ q i = v) ∧
      (∀ v, p v = List.ofFn (fun j : Fin (b v) => r ⟨v, j⟩)) ∧
      (∀ v j, ρ (r ⟨v, j⟩) = r ⟨v, finRotate (b v) j⟩) ∧
      ∀ t, W.get (u t) = L t := by
  classical
  obtain ⟨d, r, q, p, ρ, hp, hspell, hρ⟩ := boundaryPorts K b hb
  let W := (tagList K b c).map L
  let u : Tag K b c ≃ Fin W.length :=
    (tagEquiv K b c).trans (finCongr (by simp [W]))
  refine ⟨W, d, u, r, q, p, ρ, rfl, ?_, hp, hspell, hρ, ?_⟩
  · apply List.ext_getElem
    · simp [W]
    · intro j hj hj'
      simp only [List.getElem_ofFn]
      rfl
  · intro t
    simp only [W, List.get_eq_getElem, List.getElem_map]
    change L ((tagList K b c).get (tagEquiv K b c t)) = L t
    rw [tagEquiv_get]

end Submission.Obl.RankRibbonCutBoundary
