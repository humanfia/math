import Submission.Obl.RankRibbonCutBoundary.Enumeration

namespace Submission.Obl.RankRibbonCutBoundary

/-- Isolate any one spoke as a contiguous block in the cut order. -/
theorem tagBlock_split {K : ℕ} (b : Option (Fin K) → ℕ) (c : Fin K → ℕ)
    (i : Fin K) : ∃ P S : List (Tag K b c),
      tagList K b c = P ++ tagBlock b c i ++ S := by
  classical
  obtain ⟨A, D, hI⟩ := List.mem_iff_append.mp (by simp : i ∈ (List.finRange K).reverse)
  refine ⟨List.ofFn (fun j : Fin (b none) => Sum.inl ⟨none, j⟩) ++
      A.flatMap (tagBlock b c), D.flatMap (tagBlock b c), ?_⟩
  change List.ofFn (fun j : Fin (b none) => Sum.inl ⟨none, j⟩) ++
    (List.finRange K).reverse.flatMap (tagBlock b c) = _
  rw [hI]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-- The location of any item in a contiguous sublist. -/
theorem tagEquiv_sublist {K : ℕ} (b : Option (Fin K) → ℕ) (c : Fin K → ℕ)
    (P T S : List (Tag K b c)) (hs : tagList K b c = P ++ T ++ S)
    (k : Fin T.length) :
    (tagEquiv K b c (T.get k)).val = P.length + k.val := by
  have hh : P.length + k.val < (tagList K b c).length := by
    rw [hs]
    simp only [List.length_append]
    omega
  have hg : (tagList K b c).get ⟨P.length + k.val, hh⟩ = T.get k := by
    simp only [hs, List.get_eq_getElem]
    rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
    rw [List.getElem_append_right (by omega)]
    simp
  have he : tagEquiv K b c (T.get k) = ⟨P.length + k.val, hh⟩ := by
    apply (tagEquiv K b c).symm.injective
    exact (tagEquiv_get K b c _).trans hg.symm
  exact congrArg Fin.val he

/-- Opening and closing positions in a single nested seam block. -/
theorem tagEquiv_seam_positions {K : ℕ} (b : Option (Fin K) → ℕ) (c : Fin K → ℕ)
    (i : Fin K) (P S : List (Tag K b c))
    (hs : tagList K b c = P ++ tagBlock b c i ++ S)
    (j : Fin (c i)) :
    (tagEquiv K b c (Sum.inr ⟨i, (j, false)⟩)).val = P.length + j.val ∧
    (tagEquiv K b c (Sum.inr ⟨i, (j, true)⟩)).val =
      P.length + c i + b (some i) + (c i - 1 - j.val) := by
  have hlen : (tagBlock b c i).length = c i + b (some i) + c i := by
    simp [tagBlock, Nat.add_assoc]
  have hget₀ : (tagBlock b c i).get ⟨j.val, by rw [hlen]; omega⟩ =
      Sum.inr ⟨i, (j, false)⟩ := by
    simp only [tagBlock, List.get_eq_getElem]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
      List.getElem_append_left (by simpa using j.isLt)]
    simp
  have hget₁ : (tagBlock b c i).get
      ⟨c i + b (some i) + (c i - 1 - j.val), by rw [hlen]; omega⟩ =
      Sum.inr ⟨i, (j, true)⟩ := by
    simp only [tagBlock, List.get_eq_getElem]
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_append, List.length_ofFn]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_reverse]
    simp only [List.length_ofFn, List.getElem_ofFn]
    congr 3
    apply Fin.ext
    change c i - 1 - (c i - 1 - j.val) = j.val
    omega
  constructor
  · simpa only [hget₀] using tagEquiv_sublist b c P (tagBlock b c i) S hs
      ⟨j.val, by rw [hlen]; omega⟩
  · have hp := tagEquiv_sublist b c P (tagBlock b c i) S hs
      ⟨c i + b (some i) + (c i - 1 - j.val), by rw [hlen]; omega⟩
    rw [hget₁] at hp
    simpa only [Nat.add_assoc] using hp

/-- Every position inside a spoke block has that spoke as its owner. -/
theorem tagEquiv_interval_owner {K : ℕ} (b : Option (Fin K) → ℕ) (c : Fin K → ℕ)
    (i : Fin K) (P S : List (Tag K b c))
    (hs : tagList K b c = P ++ tagBlock b c i ++ S)
    (x : Fin (tagList K b c).length)
    (hlo : P.length ≤ x.val) (hhi : x.val < P.length + (tagBlock b c i).length) :
    tagOwner ((tagEquiv K b c).symm x) = some i := by
  classical
  apply tagBlock_owner b c i
  change (tagList K b c).get x ∈ tagBlock b c i
  simp only [List.get_eq_getElem, hs]
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right hlo]
  exact List.getElem_mem _

/-- The reflected spoke seams are noncrossing in the exact cut order. -/
theorem seam_noncrossing (K : ℕ) (b : Option (Fin K) → ℕ) (c : Fin K → ℕ)
    (N : ℕ) (u : Tag K b c ≃ Fin N) (τ : Equiv.Perm (Fin N))
    (horder : List.ofFn u.symm = tagList K b c)
    (htau : ∀ t, τ (u t) = u (seamFlip t)) :
    ∀ x y : Fin N, ¬ (x < y ∧ y < τ x ∧ τ x < τ y) := by
  classical
  have hlen : N = (tagList K b c).length := by
    simpa only [List.length_ofFn] using congrArg List.length horder
  subst N
  have hu (t : Tag K b c) : u t = tagEquiv K b c t := by
    apply (tagEquiv K b c).symm.injective
    change (tagList K b c).get (u t) = (tagList K b c).get (tagEquiv K b c t)
    rw [tagEquiv_get]
    have he := congrArg (fun L : List (Tag K b c) => L[(u t).val]?) horder
    have he' : some t = some ((tagList K b c).get (u t)) := by
      simpa only [List.getElem?_ofFn, dif_pos (u t).isLt, Equiv.symm_apply_apply,
        List.getElem?_eq_getElem (u t).isLt, List.get_eq_getElem, Fin.eta] using he
    exact (Option.some.inj he').symm
  intro x y hcross
  obtain ⟨t, rfl⟩ := u.surjective x
  obtain ⟨s, rfl⟩ := u.surjective y
  rw [htau, htau, hu, hu, hu, hu] at hcross
  simp only [Fin.lt_def] at hcross
  cases t with
  | inl z =>
    simp only [seamFlip] at hcross
    omega
  | inr z =>
    rcases z with ⟨i, j, side⟩
    obtain ⟨P, S, hs⟩ := tagBlock_split b c i
    have hpos := tagEquiv_seam_positions b c i P S hs j
    have hj := j.isLt
    cases side with
    | true =>
      simp only [seamFlip, Bool.not_true] at hcross
      omega
    | false =>
      simp only [seamFlip, Bool.not_false] at hcross
      have hlow : P.length ≤ (tagEquiv K b c s).val := by omega
      have hhigh : (tagEquiv K b c s).val < P.length + (tagBlock b c i).length := by
        simp only [tagBlock, List.length_append, List.length_ofFn, List.length_reverse]
        omega
      have howner := tagEquiv_interval_owner b c i P S hs (tagEquiv K b c s) hlow hhigh
      rw [Equiv.symm_apply_apply] at howner
      cases s with
      | inl z =>
        simp only [seamFlip] at hcross
        omega
      | inr z =>
        rcases z with ⟨i', k, side'⟩
        have hii : i' = i := Option.some.inj howner
        subst i'
        have hk := k.isLt
        have hpos' := tagEquiv_seam_positions b c i P S hs k
        cases side' <;> simp only [seamFlip, Bool.not_false, Bool.not_true] at hcross <;> omega

end Submission.Obl.RankRibbonCutBoundary
