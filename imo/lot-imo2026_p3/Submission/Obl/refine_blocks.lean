import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.refine_blocks`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.refine_blocks`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/refine_blocks/`
belong to this obligation.
-/

namespace Submission.Obl.refine_blocks

/-- Successive differences of a list: `diffs [x₀, x₁, …] = [x₁ - x₀, x₂ - x₁, …]`. -/
private def diffs (L : List ℝ) : List ℝ :=
  List.zipWith (fun a b => b - a) L L.tail

private theorem diffs_cons (a b : ℝ) (l : List ℝ) :
    diffs (a :: b :: l) = (b - a) :: diffs (b :: l) := by
  simp [diffs]

private theorem diffs_singleton (a : ℝ) : diffs [a] = [] := by
  simp [diffs]

/-- The list `x`, `x + b₁`, `x + b₁ + b₂`, …, `x + bs.sum`: the points of the
interval from `x` to `x + bs.sum` cut by the entries of `bs`. -/
private def refined : ℝ → List ℝ → List ℝ
  | x, [] => [x]
  | x, b :: bs => x :: refined (x + b) bs

private theorem refined_cons (x b : ℝ) (bs : List ℝ) :
    refined x (b :: bs) = x :: refined (x + b) bs := rfl

private theorem refined_cons' (x b : ℝ) (bs : List ℝ) :
    refined (x + b) bs = (x + b) :: (refined (x + b) bs).tail := by
  cases bs <;> rfl

private theorem refined_length (bs : List ℝ) :
    ∀ (x : ℝ), (refined x bs).length = bs.length + 1 := by
  induction bs with
  | nil => intro x; simp [refined]
  | cons b bs ih => intro x; simp [refined_cons, ih]

private theorem refined_getLast (bs : List ℝ) :
    ∀ (x : ℝ), (refined x bs).getLast? = some (x + bs.sum) := by
  induction bs with
  | nil => intro x; simp [refined]
  | cons b bs ih =>
    intro x
    rw [refined_cons]
    rw [show refined (x + b) bs = (x + b) :: (refined (x + b) bs).tail from refined_cons' x b bs]
    rw [List.getLast?_cons_cons]
    rw [show ((x + b) :: (refined (x + b) bs).tail) = refined (x + b) bs from
      (refined_cons' x b bs).symm]
    rw [ih, List.sum_cons]
    congr 1
    ring

private theorem refined_head (x : ℝ) (bs : List ℝ) :
    (refined x bs).head? = some x := by
  cases bs <;> simp [refined]

private theorem refined_ge (bs : List ℝ) :
    ∀ (x : ℝ), (∀ y ∈ bs, 0 ≤ y) → ∀ z ∈ refined x bs, x ≤ z := by
  induction bs with
  | nil =>
    intro x h z hz
    have hz' : z = x := by simpa [refined] using hz
    linarith
  | cons b bs ih =>
    intro x h z hz
    rw [show refined x (b :: bs) = x :: refined (x + b) bs from refined_cons x b bs] at hz
    rcases List.mem_cons.mp hz with hzx | hz
    · linarith
    · have hb : 0 ≤ b := h b (by simp)
      have h' : ∀ y ∈ bs, 0 ≤ y := fun y hy => h y (by simp [hy])
      have h2 := ih (x + b) h' z hz
      linarith

private theorem refined_gt_head (bs : List ℝ) :
    ∀ (x : ℝ), (∀ y ∈ bs, 0 < y) → ∀ z ∈ (refined x bs).tail, x < z := by
  induction bs with
  | nil => intro x h z hz; simp [refined] at hz
  | cons b bs ih =>
    intro x h z hz
    rw [show refined x (b :: bs) = x :: refined (x + b) bs from refined_cons x b bs] at hz
    simp only [List.tail_cons] at hz
    have hb : 0 < b := h b (by simp)
    have hge : ∀ y ∈ bs, 0 ≤ y := fun y hy => le_of_lt (h y (by simp [hy]))
    have h2 := refined_ge bs (x + b) hge z hz
    linarith

private theorem refined_pairwise (bs : List ℝ) :
    ∀ (x : ℝ), (∀ y ∈ bs, 0 < y) → (refined x bs).Pairwise (· < ·) := by
  induction bs with
  | nil => intro x h; simp [refined]
  | cons b bs ih =>
    intro x h
    rw [show refined x (b :: bs) = x :: refined (x + b) bs from refined_cons x b bs]
    rw [List.pairwise_cons]
    refine ⟨fun y hy => ?_, ?_⟩
    · exact refined_gt_head (b :: bs) x h y hy
    · exact ih (x + b) (fun y hy => h y (by simp [hy]))

/-- `diffs` of a `refined` list returns the block. -/
private theorem diffs_refined (bs : List ℝ) :
    ∀ (x : ℝ), diffs (refined x bs) = bs := by
  induction bs with
  | nil => intro x; rfl
  | cons b bs ih =>
    intro x
    rw [refined_cons]
    conv_lhs => rw [refined_cons' x b bs]
    rw [diffs_cons]
    rw [show ((x + b) :: (refined (x + b) bs).tail) = refined (x + b) bs from
      (refined_cons' x b bs).symm]
    rw [ih]
    congr 1
    ring


/-- Refining a strictly increasing list: at each gap insert the points of `refined`. -/
private def refList : List ℝ → List (List ℝ) → List ℝ
  | [], _ => []
  | [x], _ => [x]
  | x :: y :: l', b :: bs' => refined x b ++ (refList (y :: l') bs').tail
  | x :: y :: l', [] => x :: y :: l'

private theorem refList_cons (x y : ℝ) (l' : List ℝ) (b : List ℝ) (bs' : List (List ℝ)) :
    refList (x :: y :: l') (b :: bs') = refined x b ++ (refList (y :: l') bs').tail := rfl

private theorem refList_nil (bs : List (List ℝ)) : refList [] bs = [] := rfl

private theorem refList_singleton (x : ℝ) (bs : List (List ℝ)) : refList [x] bs = [x] := rfl

private theorem refList_head (l : List ℝ) (bs : List (List ℝ)) :
    (refList l bs).head? = l.head? := by
  cases l with
  | nil => simp [refList_nil]
  | cons x l' =>
    cases l' with
    | nil => simp [refList_singleton]
    | cons y l'' =>
      cases bs with
      | nil => simp [refList]
      | cons b bs' =>
        rw [refList_cons, List.head?_append, refined_head]
        rfl

/-- `refList` of a nonempty list begins with the head of that list. -/
private theorem refList_eq_cons (l : List ℝ) (bs : List (List ℝ)) (h : l ≠ []) :
    refList l bs = l.head h :: (refList l bs).tail := by
  have hh : (refList l bs).head? = some (l.head h) := by
    rw [refList_head]; cases l with
    | nil => contradiction
    | cons x l' => rfl
  cases hW : refList l bs with
  | nil => simp [hW] at hh
  | cons z zs =>
    simp only [hW, List.head?_cons, Option.some.injEq] at hh
    simp [hh]

/-- Inversion of the `Forall₂` invariant at a two-element prefix. -/
private theorem forall₂_zip_tail {x y : ℝ} {l'' : List ℝ} {b : List ℝ} {bs' : List (List ℝ)}
    (h : List.Forall₂ (fun (b : List ℝ) (p : ℝ × ℝ) => b.sum = p.2 - p.1) (b :: bs')
      ((x :: y :: l'').zip (x :: y :: l'').tail)) :
    b.sum = y - x ∧
      List.Forall₂ (fun (b : List ℝ) (p : ℝ × ℝ) => b.sum = p.2 - p.1) bs'
        ((y :: l'').zip (y :: l'').tail) := by
  simp only [List.tail_cons, List.zip_cons_cons] at h
  cases h with
  | cons h1 h2 => exact ⟨h1, h2⟩

private theorem refined_ne_nil (x : ℝ) (bs : List ℝ) : refined x bs ≠ [] := by
  intro h
  have h1 := refined_head x bs
  rw [h] at h1
  simp at h1

private theorem refined_le_sum (bs : List ℝ) :
    ∀ (x : ℝ), (∀ y ∈ bs, 0 ≤ y) → ∀ z ∈ refined x bs, z ≤ x + bs.sum := by
  induction bs with
  | nil =>
    intro x h z hz
    have hz' : z = x := by simpa [refined] using hz
    subst hz'
    simp
  | cons b bs ih =>
    intro x h z hz
    rw [show refined x (b :: bs) = x :: refined (x + b) bs from refined_cons x b bs] at hz
    have hb : 0 ≤ b := h b (by simp)
    have h' : ∀ y ∈ bs, 0 ≤ y := fun y hy => h y (by simp [hy])
    have hs : 0 ≤ bs.sum := List.sum_nonneg h'
    rcases List.mem_cons.mp hz with hzx | hz
    · subst hzx
      rw [List.sum_cons]
      linarith
    · have h2 := ih (x + b) h' z hz
      rw [List.sum_cons]
      linarith

private theorem refined_head_mem (x : ℝ) (bs : List ℝ) : x ∈ refined x bs := by
  cases bs with
  | nil => simp [refined]
  | cons b bs => rw [refined_cons]; exact List.mem_cons_self

private theorem refined_getLast_mem (x : ℝ) (bs : List ℝ) :
    x + bs.sum ∈ refined x bs := by
  induction bs generalizing x with
  | nil => simp [refined]
  | cons b bs ih =>
    rw [refined_cons, List.sum_cons]
    rw [show x + (b + bs.sum) = (x + b) + bs.sum from by ring]
    exact List.mem_cons_of_mem x (ih (x + b))

/-- `refList` is strictly increasing, and every element after its head is above that head. -/
private theorem refList_pairwise (x : ℝ) (l' : List ℝ) (bs : List (List ℝ))
    (hl : (x :: l').Pairwise (· < ·))
    (hF : List.Forall₂ (fun (b : List ℝ) (p : ℝ × ℝ) => b.sum = p.2 - p.1) bs
      ((x :: l').zip (x :: l').tail))
    (hP : ∀ b ∈ bs, ∀ y ∈ b, 0 < y) :
    (refList (x :: l') bs).Pairwise (· < ·) ∧
      ∀ z ∈ (refList (x :: l') bs).tail, x < z := by
  induction l' generalizing x bs with
  | nil =>
    have hbs : bs = [] := by
      have h := hF
      simpa using h
    subst hbs
    simp [refList_singleton]
  | cons y l'' ih =>
    cases bs with
    | nil => simp at hF
    | cons b bs' =>
      obtain ⟨hsum, hF'⟩ := forall₂_zip_tail hF
      have hl' : (y :: l'').Pairwise (· < ·) := by
        rw [List.pairwise_cons] at hl; exact hl.2
      have hxy : x < y := by
        have := (List.pairwise_cons.mp hl).1 y (by simp)
        exact this
      have hP' : ∀ b ∈ bs', ∀ z ∈ b, 0 < z := fun b hb => hP b (by simp [hb])
      have hPb : ∀ z ∈ b, 0 < z := hP b (by simp)
      obtain ⟨ihp, ihh⟩ := ih y bs' hl' hF' hP'
      have hsplit : refList (y :: l'') bs' = y :: (refList (y :: l'') bs').tail := by
        have h := refList_eq_cons (y :: l'') bs' (by simp)
        simpa using h
      rw [refList_cons]
      constructor
      · rw [List.pairwise_append]
        refine ⟨refined_pairwise b x hPb, ?_, ?_⟩
        · rw [hsplit]; exact ihp.tail
        · intro a ha w hw
          have h1 : a ≤ x + b.sum := refined_le_sum b x (fun z hz => le_of_lt (hPb z hz)) a ha
          have h2 : x + b.sum = y := by linarith
          have h3 : y < w := by
            have ihp' : (y :: (refList (y :: l'') bs').tail).Pairwise (· < ·) := by
              rw [← hsplit]; exact ihp
            exact (List.pairwise_cons.mp ihp').1 w hw
          linarith
      · intro z hz
        rw [List.tail_append_of_ne_nil (refined_ne_nil x b)] at hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · exact refined_gt_head b x hPb z hz1
        · exact lt_trans hxy (ihh z hz2)

private theorem refList_length (x : ℝ) (l' : List ℝ) (bs : List (List ℝ))
    (hF : List.Forall₂ (fun (b : List ℝ) (p : ℝ × ℝ) => b.sum = p.2 - p.1) bs
      ((x :: l').zip (x :: l').tail)) :
    (refList (x :: l') bs).length = bs.flatten.length + 1 := by
  induction l' generalizing x bs with
  | nil =>
    have hbs : bs = [] := by
      have h := hF
      simpa using h
    subst hbs
    simp [refList_singleton]
  | cons y l'' ih =>
    cases bs with
    | nil => simp at hF
    | cons b bs' =>
      obtain ⟨hsum, hF'⟩ := forall₂_zip_tail hF
      rw [refList_cons, List.length_append, refined_length, List.length_tail, ih y bs' hF',
        List.flatten_cons, List.length_append]
      omega

private theorem getLast?_cons'' (a : ℝ) (L : List ℝ) :
    (a :: L).getLast? = L.getLast?.or (some a) := by
  cases L with
  | nil => rw [List.getLast?_cons]; rfl
  | cons b L' => rw [List.getLast?_cons_cons]; rfl

private theorem getLast?_append_tail (A W : List ℝ) (hW : W ≠ [])
    (h : W.head? = A.getLast?) : (A ++ W.tail).getLast? = W.getLast? := by
  cases W with
  | nil => contradiction
  | cons w W' =>
    have hw : A.getLast? = some w := by simpa using h.symm
    cases W' with
    | nil =>
      rw [List.tail_cons, List.append_nil, List.getLast?_cons, hw]
      rfl
    | cons c C =>
      rw [List.tail_cons, List.getLast?_append, hw, List.getLast?_cons_cons]
      cases hg : (c :: C).getLast? with
      | none => simp [List.getLast?_eq_none_iff] at hg
      | some v => rfl

private theorem refList_getLast (x : ℝ) (l' : List ℝ) (bs : List (List ℝ))
    (hF : List.Forall₂ (fun (b : List ℝ) (p : ℝ × ℝ) => b.sum = p.2 - p.1) bs
      ((x :: l').zip (x :: l').tail)) :
    (refList (x :: l') bs).getLast? = (x :: l').getLast? := by
  induction l' generalizing x bs with
  | nil =>
    have hbs : bs = [] := by
      have h := hF
      simpa using h
    subst hbs
    simp [refList_singleton]
  | cons y l'' ih =>
    cases bs with
    | nil => simp at hF
    | cons b bs' =>
      obtain ⟨hsum, hF'⟩ := forall₂_zip_tail hF
      rw [refList_cons]
      have hA : (refined x b).getLast? = some y := by
        rw [refined_getLast]; congr 1; linarith
      have hWhead : (refList (y :: l'') bs').head? = some y := by
        rw [refList_head]; rfl
      have hWne : refList (y :: l'') bs' ≠ [] := by
        intro hh; rw [hh] at hWhead; simp at hWhead
      rw [getLast?_append_tail (refined x b) (refList (y :: l'') bs') hWne (by rw [hWhead, hA])]
      rw [ih y bs' hF']
      rw [show (y :: l'').getLast? = (x :: y :: l'').getLast? from by rw [List.getLast?_cons_cons]]

/-- Every element of `x :: l'` occurs in `refList (x :: l') bs`. -/
private theorem refList_mem_l (x : ℝ) (l' : List ℝ) (bs : List (List ℝ))
    (hF : List.Forall₂ (fun (b : List ℝ) (p : ℝ × ℝ) => b.sum = p.2 - p.1) bs
      ((x :: l').zip (x :: l').tail)) :
    ∀ (j : ℕ) (hj : j < (x :: l').length), (x :: l').get ⟨j, hj⟩ ∈ refList (x :: l') bs := by
  induction l' generalizing x bs with
  | nil =>
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp [refList_singleton]
  | cons y l'' ih =>
    intro j hj
    cases bs with
    | nil => simp at hF
    | cons b bs' =>
      obtain ⟨hsum, hF'⟩ := forall₂_zip_tail hF
      rw [refList_cons]
      cases j with
      | zero =>
        refine List.mem_append_left _ ?_
        rw [show refined x b = x :: (refined x b).tail from by cases b <;> rfl]
        exact List.mem_cons_self
      | succ k =>
        have hk : k < (y :: l'').length := by simpa using hj
        have hik := ih y bs' hF' k hk
        have hget : (x :: y :: l'').get ⟨k + 1, hj⟩ = (y :: l'').get ⟨k, hk⟩ := by simp
        rw [hget]
        have hsplit : refList (y :: l'') bs' = y :: (refList (y :: l'') bs').tail := by
          have h := refList_eq_cons (y :: l'') bs' (by simp)
          simpa using h
        rw [hsplit] at hik
        rcases List.mem_cons.mp hik with hy | hik'
        · refine List.mem_append_left _ ?_
          have hylast := refined_getLast_mem x b
          rw [show x + b.sum = y from by linarith] at hylast
          rw [hy]
          exact hylast
        · exact List.mem_append_right _ hik'


/-- `diffs` of a concatenation `A ++ W.tail` where `A` ends where `W` starts. -/
private theorem diffs_append_tail (A W : List ℝ) (hW : W ≠ [])
    (h : W.head? = A.getLast?) : diffs (A ++ W.tail) = diffs A ++ diffs W := by
  induction A with
  | nil =>
    cases W with
    | nil => exact absurd rfl hW
    | cons w W' => simp at h
  | cons a A' ih =>
    cases A' with
    | nil =>
      cases W with
      | nil => exact absurd rfl hW
      | cons w W' =>
        simp only [List.getLast?_cons, List.head?_cons, Option.some.injEq] at h
        subst h
        simp [diffs]
    | cons b B =>
      have hlast : W.head? = (b :: B).getLast? := by simpa using h
      have ih' := ih hlast
      rw [show (a :: b :: B) ++ W.tail = a :: b :: (B ++ W.tail) by simp]
      rw [diffs_cons, diffs_cons]
      rw [show (b :: (B ++ W.tail)) = ((b :: B) ++ W.tail) by simp]
      rw [ih']
      rfl

/-- `diffs` of `refList` returns the concatenation of the blocks. -/
private theorem diffs_refList (x : ℝ) (l' : List ℝ) (bs : List (List ℝ))
    (hF : List.Forall₂ (fun (b : List ℝ) (p : ℝ × ℝ) => b.sum = p.2 - p.1) bs
      ((x :: l').zip (x :: l').tail)) :
    diffs (refList (x :: l') bs) = bs.flatten := by
  induction l' generalizing x bs with
  | nil =>
    have hbs : bs = [] := by
      have h := hF
      simpa using h
    subst hbs
    simp [refList_singleton, diffs]
  | cons y l'' ih =>
    cases bs with
    | nil => simp at hF
    | cons b bs' =>
      obtain ⟨hsum, hF'⟩ := forall₂_zip_tail hF
      rw [refList_cons]
      have hA : (refined x b).getLast? = some y := by
        rw [refined_getLast]; congr 1; linarith
      have hWhead : (refList (y :: l'') bs').head? = some y := by
        rw [refList_head]; rfl
      have hWne : refList (y :: l'') bs' ≠ [] := by
        intro hh; rw [hh] at hWhead; simp at hWhead
      rw [diffs_append_tail (refined x b) (refList (y :: l'') bs') hWne (by rw [hWhead, hA])]
      rw [diffs_refined, ih y bs' hF', List.flatten_cons]

private theorem pairwise_lt_of_le_nodup {l : List ℝ} (h : l.Pairwise (· ≤ ·)) (hn : l.Nodup) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [List.pairwise_cons]
    refine ⟨fun b hb => ?_, ih h.2 (List.nodup_cons.mp hn).2⟩
    have hle : a ≤ b := h.1 b hb
    have hmem : a ∉ l := (List.nodup_cons.mp hn).1
    have hne : a ≠ b := fun he => hmem (he ▸ hb)
    exact lt_of_le_of_ne hle hne

private theorem Pairwise.dropLast_lt {l : List ℝ} (h : l.Pairwise (· < ·)) :
    l.dropLast.Pairwise (· < ·) := by
  rw [List.dropLast_eq_take]
  exact h.take

private theorem nodup_of_pairwise_lt {l : List ℝ} (h : l.Pairwise (· < ·)) : l.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact h.imp (fun {a b} hab => ne_of_lt hab)

private theorem lt_getLast_of_pairwise {l : List ℝ} (h : l.Pairwise (· < ·)) {x : ℝ}
    (hx : l.getLast? = some x) : ∀ z ∈ l.dropLast, z < x := by
  intro z hz
  have hne : l ≠ [] := by intro h0; rw [h0] at hx; simp at hx
  have hlast : l.getLast hne = x := by
    rw [List.getLast?_eq_some_getLast hne] at hx
    exact Option.some.inj hx
  have hdecomp : l.dropLast ++ [x] = l := by
    rw [← hlast]
    exact List.dropLast_append_getLast hne
  rw [← hdecomp, List.pairwise_append] at h
  exact h.2.2 z hz x (by simp)

private theorem head_lt_of_pairwise {l : List ℝ} (h : l.Pairwise (· < ·)) {x : ℝ}
    (hx : l.head? = some x) : ∀ z ∈ l.tail, x < z := by
  intro z hz
  cases l with
  | nil => simp at hx
  | cons a l' =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    exact (List.pairwise_cons.mp h).1 z hz

private theorem length_le_length_flatten {α : Type*} {L : List (List α)}
    (h : ∀ x ∈ L, x ≠ []) : L.length ≤ L.flatten.length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have ha : a ≠ [] := h a (by simp)
    have has : ∀ x ∈ as, x ≠ [] := fun x hx => h x (by simp [hx])
    have h1 : 1 ≤ a.length := by cases a with
      | nil => exact absurd rfl ha
      | cons => simp
    have h2 := ih has
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- Every element of `x :: l'` occurs in `refList (x :: l') bs`. -/
private theorem refList_mem_of_mem (x : ℝ) (l' : List ℝ) (bs : List (List ℝ))
    (hF : List.Forall₂ (fun (b : List ℝ) (p : ℝ × ℝ) => b.sum = p.2 - p.1) bs
      ((x :: l').zip (x :: l').tail)) :
    ∀ y ∈ (x :: l'), y ∈ refList (x :: l') bs := by
  induction l' generalizing x bs with
  | nil =>
    intro y hy
    simp only [List.mem_singleton] at hy
    rw [hy]
    simp [refList_singleton]
  | cons z l'' ih =>
    intro y hy
    cases bs with
    | nil => simp at hF
    | cons b bs' =>
      obtain ⟨hsum, hF'⟩ := forall₂_zip_tail hF
      rw [refList_cons]
      rcases List.mem_cons.mp hy with hyx | hyz
      · rw [hyx]
        exact List.mem_append_left _ (refined_head_mem x b)
      · have h1 := ih z bs' hF' y hyz
        have hsplit : refList (z :: l'') bs' = z :: (refList (z :: l'') bs').tail := by
          have h := refList_eq_cons (z :: l'') bs' (by simp)
          simpa using h
        rw [hsplit] at h1
        rcases List.mem_cons.mp h1 with hz | h1'
        · have hylast := refined_getLast_mem x b
          have hz' : x + b.sum = y := by rw [hsum]; linarith
          rw [hz'] at hylast
          exact List.mem_append_left _ hylast
        · exact List.mem_append_right _ h1'

end Submission.Obl.refine_blocks

theorem Submission.refine_blocks : ∀ (S : Finset ℝ), (↑S ⊆ Set.Ioo (0 : ℝ) 1) → ∀ (blocks : Fin (LiuBangXiangYu.pieceLengths S).length → List ℝ), (∀ i, (blocks i).sum = (LiuBangXiangYu.pieceLengths S).get i) → (∀ i, ∀ x ∈ blocks i, 0 < x) → ∃ B : Finset ℝ, (↑B ⊆ Set.Ioo (0 : ℝ) 1) ∧ Disjoint S B ∧ B.card = (List.ofFn blocks).flatten.length - (LiuBangXiangYu.pieceLengths S).length ∧ List.Perm (LiuBangXiangYu.pieceLengths (S ∪ B)) (List.ofFn blocks).flatten := by
  intro S hS blocks hsum hpos
  classical
  set sl : List ℝ := S.sort (· ≤ ·) with hsl
  set l : List ℝ := 0 :: sl ++ [1] with hl
  -- (1) `pieceLengths S` is the difference list of `l`
  have hpiece : LiuBangXiangYu.pieceLengths S = List.zipWith (fun a b => b - a) l l.tail := by
    rw [hl, hsl]
    simp [LiuBangXiangYu.pieceLengths]
  -- (2) lengths
  have hsl_len : sl.length = S.card := by rw [hsl]; simp
  have hl_len : l.length = S.card + 2 := by rw [hl]; simp [hsl_len]
  have hm_len : (LiuBangXiangYu.pieceLengths S).length = S.card + 1 := by
    rw [hpiece, List.length_zipWith, List.length_tail, hl_len]
    rw [Nat.min_eq_right (by omega : S.card + 2 - 1 ≤ S.card + 2)]
    omega
  -- (3) `l` is strictly increasing, with endpoints `0` and `1`
  have hmeml : ∀ a, a ∈ sl ↔ a ∈ S := by
    intro a; rw [hsl]; exact Finset.mem_sort (s := S) (r := (· ≤ ·))
  have hsl_nodup : sl.Nodup := by rw [hsl]; exact Finset.sort_nodup _ _
  have hsl_sorted : sl.Pairwise (· ≤ ·) := by rw [hsl]; exact Finset.pairwise_sort _ _
  have hsl_lt : sl.Pairwise (· < ·) :=
    Submission.Obl.refine_blocks.pairwise_lt_of_le_nodup hsl_sorted hsl_nodup
  have h0lt : ∀ a ∈ sl, 0 < a := fun a ha => (hS ((hmeml a).mp ha)).1
  have hlt1 : ∀ a ∈ sl, a < 1 := fun a ha => (hS ((hmeml a).mp ha)).2
  have hl_inc : l.Pairwise (· < ·) := by
    rw [hl, List.pairwise_append]
    refine ⟨?_, by simp, ?_⟩
    · rw [List.pairwise_cons]
      exact ⟨h0lt, hsl_lt⟩
    · intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      rcases List.mem_cons.mp ha with rfl | ha
      · norm_num
      · exact hlt1 a ha
  have hl_head : l.head? = some 0 := by rw [hl]; rfl
  have hl_last : l.getLast? = some 1 := by
    rw [hl, List.getLast?_append]
    rw [show ([1] : List ℝ).getLast? = some 1 from by rw [List.getLast?_cons]; rfl]
    rfl
  have hlW : l = 0 :: (sl ++ [1]) := by rw [hl]; rfl
  -- (4) the Forall₂ invariant
  have hbs_len : (List.ofFn blocks).length = (l.zip l.tail).length := by
    rw [List.length_ofFn, List.length_zip, List.length_tail, hl_len]
    omega
  have hget : ∀ (i : ℕ) (h : i < (LiuBangXiangYu.pieceLengths S).length),
      (LiuBangXiangYu.pieceLengths S)[i] =
        l[i + 1]'(by omega) - l[i]'(by omega) := by
    intro i h
    have hzip : i < (List.zipWith (fun a b => b - a) l l.tail).length := by
      rw [List.length_zipWith, List.length_tail, Nat.min_eq_right (by omega : l.length - 1 ≤ l.length)]
      omega
    have h1 : (List.zipWith (fun a b => b - a) l l.tail)[i]'hzip = l[i + 1]'(by omega) - l[i]'(by omega) := by
      rw [List.getElem_zipWith]
      simp only [List.getElem_tail]
    exact h1
  have hF : List.Forall₂ (fun (b : List ℝ) (p : ℝ × ℝ) => b.sum = p.2 - p.1)
      (List.ofFn blocks) (l.zip l.tail) := by
    rw [List.forall₂_iff_get]
    refine ⟨hbs_len, ?_⟩
    intro i h1 h2
    have hfin : i < (LiuBangXiangYu.pieceLengths S).length := by
      have hh := h1
      rw [List.length_ofFn] at hh
      exact hh
    have hofn : ((List.ofFn blocks).get ⟨i, h1⟩).sum = (blocks ⟨i, hfin⟩).sum := by
      rw [List.get_eq_getElem, List.getElem_ofFn]
    rw [hofn, hsum ⟨i, hfin⟩]
    show (LiuBangXiangYu.pieceLengths S)[i] = ((l.zip l.tail)[i]'h2).2 - ((l.zip l.tail)[i]'h2).1
    rw [List.getElem_zip]
    simp only [List.getElem_tail]
    exact hget i hfin
  have hP : ∀ b ∈ (List.ofFn blocks), ∀ y ∈ b, 0 < y := by
    intro b hb y hy
    rw [List.mem_ofFn] at hb
    obtain ⟨i, rfl⟩ := hb
    exact hpos i y hy
  have hpiece_pos : ∀ (i : Fin (LiuBangXiangYu.pieceLengths S).length),
      0 < (LiuBangXiangYu.pieceLengths S).get i := by
    intro i
    have hi1 : i.val + 1 < l.length := by rw [hl_len]; rw [hm_len] at i; omega
    have hi0 : i.val < l.length := by omega
    have hlt : l[i.val] < l[i.val + 1] := hl_inc.rel_getElem_of_lt hi0 hi1 (by omega)
    rw [List.get_eq_getElem, hget i.val i.isLt]
    exact sub_pos.mpr hlt
  have hne : ∀ b ∈ (List.ofFn blocks), b ≠ [] := by
    intro b hb hnil
    rw [List.mem_ofFn] at hb
    obtain ⟨i, rfl⟩ := hb
    have h1 := hsum i
    rw [hnil] at h1
    simp only [List.sum_nil] at h1
    have h2 := hpiece_pos i
    linarith
  -- (5) build the refined list
  have hF' : List.Forall₂ (fun (b : List ℝ) (p : ℝ × ℝ) => b.sum = p.2 - p.1)
      (List.ofFn blocks) ((0 :: (sl ++ [1])).zip (0 :: (sl ++ [1])).tail) := by
    rw [← hlW]; exact hF
  have hl_inc' : (0 :: (sl ++ [1])).Pairwise (· < ·) := by rw [← hlW]; exact hl_inc
  set W : List ℝ := Submission.Obl.refine_blocks.refList (0 :: (sl ++ [1])) (List.ofFn blocks) with hW
  have hWpair : W.Pairwise (· < ·) := by
    rw [hW]
    exact (Submission.Obl.refine_blocks.refList_pairwise 0 (sl ++ [1]) (List.ofFn blocks) hl_inc' hF' hP).1
  have hWtail_gt : ∀ z ∈ W.tail, (0 : ℝ) < z := by
    rw [hW]
    exact (Submission.Obl.refine_blocks.refList_pairwise 0 (sl ++ [1]) (List.ofFn blocks) hl_inc' hF' hP).2
  have hWhead : W.head? = some 0 := by
    rw [hW, Submission.Obl.refine_blocks.refList_head]
    rfl
  have hWlen : W.length = (List.ofFn blocks).flatten.length + 1 := by
    rw [hW]
    exact Submission.Obl.refine_blocks.refList_length 0 (sl ++ [1]) (List.ofFn blocks) hF'
  have hWlast : W.getLast? = some 1 := by
    rw [hW, Submission.Obl.refine_blocks.refList_getLast 0 (sl ++ [1]) (List.ofFn blocks) hF']
    rw [← hlW]; exact hl_last
  have hWdiffs : Submission.Obl.refine_blocks.diffs W = (List.ofFn blocks).flatten := by
    rw [hW]
    exact Submission.Obl.refine_blocks.diffs_refList 0 (sl ++ [1]) (List.ofFn blocks) hF'
  -- blocks are nonempty, so there is at least one cut to describe
  have hfl_ge : (List.ofFn blocks).length ≤ (List.ofFn blocks).flatten.length :=
    Submission.Obl.refine_blocks.length_le_length_flatten hne
  have hm1 : 1 ≤ (List.ofFn blocks).length := by
    rw [List.length_ofFn, hm_len]; omega
  have hfl1 : 1 ≤ (List.ofFn blocks).flatten.length := le_trans hm1 hfl_ge
  have hWlen2 : 2 ≤ W.length := by rw [hWlen]; omega
  -- (6) `W = 0 :: interior ++ [1]`
  have hW0 : W = 0 :: W.tail := by
    cases hWh : W with
    | nil => rw [hWh] at hWhead; simp at hWhead
    | cons w W' =>
      rw [hWh] at hWhead
      simp only [List.head?_cons, Option.some.injEq] at hWhead
      rw [hWhead]
      simp
  have hWtail_ne : W.tail ≠ [] := by
    intro h
    have h1 : W.tail.length = 0 := by simp [h]
    rw [List.length_tail] at h1
    omega
  have hWtail_last : W.tail.getLast? = some 1 := by
    have h1 : W.tail.getLast?.or (some 0) = some 1 := by
      rw [← Submission.Obl.refine_blocks.getLast?_cons'']
      rw [← hW0]; exact hWlast
    cases h2 : W.tail.getLast? with
    | none => rw [h2] at h1; simp at h1
    | some v => rw [h2] at h1; simp only [Option.or] at h1; rw [Option.some.injEq] at h1; rw [h1]
  set interior : List ℝ := W.tail.dropLast with hinterior
  have htail_eq : W.tail = interior ++ [1] := by
    have hlast : W.tail.getLast hWtail_ne = 1 := by
      rw [List.getLast?_eq_some_getLast hWtail_ne] at hWtail_last
      exact Option.some.inj hWtail_last
    have h2 : W.tail.dropLast ++ [1] = W.tail := by
      rw [← hlast]
      exact List.dropLast_append_getLast hWtail_ne
    rw [hinterior]
    exact h2.symm
  have hWdecomp : W = 0 :: (interior ++ [1]) := by
    rw [hW0, htail_eq]
  -- (7) properties of the interior
  have hInt_nodup : interior.Nodup := by
    rw [hinterior]
    exact Submission.Obl.refine_blocks.nodup_of_pairwise_lt
      (Submission.Obl.refine_blocks.Pairwise.dropLast_lt hWpair.tail)
  have hInt_le : interior.Pairwise (· ≤ ·) := by
    rw [hinterior]
    exact (Submission.Obl.refine_blocks.Pairwise.dropLast_lt hWpair.tail).imp
      (fun {a b} h => le_of_lt h)
  have hInt_len : interior.length = (List.ofFn blocks).flatten.length - 1 := by
    rw [hinterior, List.length_dropLast, List.length_tail, hWlen]
    omega
  have hInt_mem_Ioo : ∀ z ∈ interior, z ∈ Set.Ioo (0 : ℝ) 1 := by
    intro z hz
    have hzWtail : z ∈ W.tail := by
      rw [htail_eq]
      exact List.mem_append_left _ hz
    have hz1 : z < 1 := by
      rw [hinterior] at hz
      exact Submission.Obl.refine_blocks.lt_getLast_of_pairwise hWpair.tail hWtail_last z hz
    exact ⟨hWtail_gt z hzWtail, hz1⟩
  -- (8) `S` sits in the interior
  have hl_get_succ : ∀ (k : ℕ) (hk : k < sl.length),
      (0 :: (sl ++ [1]))[k + 1]'(by simp; omega) = sl[k]'hk := by
    intro k hk
    simp [List.getElem_append_left hk]
  have hS_sub : S ⊆ interior.toFinset := by
    intro s hs
    rw [List.mem_toFinset]
    have hmem_sl : s ∈ sl := (hmeml s).mpr hs
    have hmemW : s ∈ W := by
      rw [hW]
      apply Submission.Obl.refine_blocks.refList_mem_of_mem 0 (sl ++ [1]) (List.ofFn blocks) hF'
      rw [← hlW]
      exact List.mem_cons_of_mem 0 (List.mem_append_left [1] hmem_sl)
    have hs_ne0 : s ≠ 0 := by have := (hS hs).1; linarith
    have hs_ne1 : s ≠ 1 := by have := (hS hs).2; linarith
    have hs_tail : s ∈ W.tail := by
      rw [hW0] at hmemW
      rcases List.mem_cons.mp hmemW with h | h
      · exact absurd h hs_ne0
      · exact h
    rw [htail_eq] at hs_tail
    rcases List.mem_append.mp hs_tail with h | h
    · exact h
    · rw [List.mem_singleton] at h
      exact absurd h hs_ne1
  -- (9) the answer
  have hB_eq : S ∪ (interior.toFinset \ S) = interior.toFinset := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact hS_sub h
      · exact h
    · intro h
      by_cases hx : x ∈ S
      · exact Or.inl hx
      · exact Or.inr ⟨h, hx⟩
  refine ⟨interior.toFinset \ S, ?_, Finset.disjoint_sdiff, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_sdiff, List.mem_toFinset] at hx
    exact hInt_mem_Ioo x hx.1
  · rw [Finset.card_sdiff_of_subset hS_sub, List.toFinset_card_of_nodup hInt_nodup, hInt_len]
    omega
  · have hpieceU : LiuBangXiangYu.pieceLengths (S ∪ (interior.toFinset \ S))
        = Submission.Obl.refine_blocks.diffs
            ((0 : ℝ) :: (S ∪ (interior.toFinset \ S)).sort (· ≤ ·) ++ [1]) := by
      simp [LiuBangXiangYu.pieceLengths, Submission.Obl.refine_blocks.diffs]
    have hsort_eq : (S ∪ (interior.toFinset \ S)).sort (· ≤ ·) = interior := by
      rw [hB_eq]
      exact (List.toFinset_sort (r := (· ≤ ·)) hInt_nodup).mpr hInt_le
    rw [hpieceU, hsort_eq]
    have hWeq : ((0 : ℝ) :: interior) ++ [1] = W := by
      rw [hWdecomp]
      rfl
    rw [hWeq, hWdiffs]
