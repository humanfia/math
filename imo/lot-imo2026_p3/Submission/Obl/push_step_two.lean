import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.push_step_two`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.push_step_two`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/push_step_two/`
belong to this obligation.
-/

namespace Submission.Obl.push_step_two

noncomputable section

open LiuBangXiangYu

/-! ## Alternating sums of lists -/

/-- Alternating sum `a₀ - a₁ + a₂ - ⋯` of a list of reals. -/
def altSum : List ℝ → ℝ
  | [] => 0
  | a :: rest => a - altSum rest

@[simp] lemma altSum_nil : altSum [] = 0 := rfl

@[simp] lemma altSum_cons (a : ℝ) (rest : List ℝ) : altSum (a :: rest) = a - altSum rest := rfl

lemma altSum_append (A B : List ℝ) :
    altSum (A ++ B) = altSum A + (-1 : ℝ) ^ A.length * altSum B := by
  induction A with
  | nil => simp
  | cons a A ih =>
      simp only [List.cons_append, altSum_cons, ih, List.length_cons]
      rw [pow_succ]
      ring

/-- The descending sort of a list. -/
def sortD (L : List ℝ) : List ℝ := L.mergeSort (· ≥ ·)

lemma sortD_perm (L : List ℝ) : List.Perm (sortD L) L := List.mergeSort_perm L _

lemma sortD_sorted (L : List ℝ) : (sortD L).SortedGE := by
  simpa [sortD] using List.sortedGE_mergeSort (l := L)

/-- The alternating sum of the descending sort. -/
def alt (L : List ℝ) : ℝ := altSum (sortD L)

lemma alt_perm {A B : List ℝ} (h : List.Perm A B) : alt A = alt B := by
  have h1 : List.Perm (sortD A) (sortD B) :=
    (sortD_perm A).trans (h.trans (sortD_perm B).symm)
  show altSum (sortD A) = altSum (sortD B)
  rw [List.Perm.eq_of_sortedGE (sortD_sorted A) (sortD_sorted B) h1]

lemma sortedGE_cons {a : ℝ} {S : List ℝ} (hS : S.SortedGE) (ha : ∀ x ∈ S, a ≥ x) :
    (a :: S).SortedGE := by
  rw [List.sortedGE_iff_pairwise] at *
  exact List.pairwise_cons.mpr ⟨ha, hS⟩

lemma sortedGE_append {A B : List ℝ} (hA : A.SortedGE) (hB : B.SortedGE)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a ≥ b) : (A ++ B).SortedGE := by
  rw [List.sortedGE_iff_pairwise] at *
  exact List.pairwise_append.mpr ⟨hA, hB, hAB⟩

/-- Appending an element that dominates the list. -/
lemma sortD_append_singleton_of_forall_le {L : List ℝ} {A : ℝ} (h : ∀ x ∈ L, x ≤ A) :
    sortD (L ++ [A]) = A :: sortD L := by
  have hS : (sortD L).SortedGE := sortD_sorted L
  have hmem : ∀ x ∈ sortD L, x ≤ A := fun x hx => h x ((sortD_perm L).mem_iff.mp hx)
  have hsorted : (A :: sortD L).SortedGE := sortedGE_cons hS hmem
  have hp1 : List.Perm (A :: sortD L) (sortD L ++ [A]) :=
    (List.perm_append_singleton A (sortD L)).symm
  have hp2 : List.Perm (sortD L ++ [A]) (L ++ [A]) :=
    List.Perm.append_right [A] (sortD_perm L)
  have hperm : List.Perm (sortD (L ++ [A])) (A :: sortD L) :=
    (sortD_perm (L ++ [A])).trans (hp2.symm.trans hp1.symm)
  exact List.Perm.eq_of_sortedGE (sortD_sorted (L ++ [A])) hsorted hperm

lemma alt_append_singleton_of_forall_le {L : List ℝ} {A : ℝ} (h : ∀ x ∈ L, x ≤ A) :
    alt (L ++ [A]) = A - alt L := by
  show altSum (sortD (L ++ [A])) = A - altSum (sortD L)
  rw [sortD_append_singleton_of_forall_le h]
  simp

/-! ## Inserting one element into the descending sort -/

lemma sortD_append_singleton_eq (L : List ℝ) (t : ℝ) :
    sortD (L ++ [t]) = (sortD L).filter (fun x => decide (t ≤ x)) ++ [t] ++
        (sortD L).filter (fun x => !decide (t ≤ x)) := by
  set S := sortD L with hSdef
  set U := S.filter (fun x => decide (t ≤ x)) with hUdef
  set V := S.filter (fun x => !decide (t ≤ x)) with hVdef
  have hS : S.SortedGE := sortD_sorted L
  have hUp : U.Pairwise (· ≥ ·) := hS.pairwise.filter _
  have hVp : V.Pairwise (· ≥ ·) := hS.pairwise.filter _
  have hUle : ∀ x ∈ U, t ≤ x := by
    intro x hx
    have h1 := (List.mem_filter.mp hx).2
    simpa using h1
  have hVlt : ∀ x ∈ V, x < t := by
    intro x hx
    have h1 := (List.mem_filter.mp hx).2
    have h2 : decide (t ≤ x) = false := by simpa using h1
    have h3 : ¬ (t ≤ x) := by simpa using h2
    linarith
  have hsorted : (U ++ [t] ++ V).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.append_assoc]
    refine List.pairwise_append.mpr ⟨hUp, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨by simp, hVp, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at ha
      subst ha
      exact le_of_lt (hVlt b hb)
    · intro a ha b hb
      rw [List.mem_append] at hb
      rcases hb with hb | hb
      · simp only [List.mem_singleton] at hb
        subst hb
        exact hUle a ha
      · exact le_of_lt (lt_of_lt_of_le (hVlt b hb) (hUle a ha))
  have hpermUV : List.Perm (U ++ V) S := List.filter_append_perm (fun x => decide (t ≤ x)) S
  have hperm : List.Perm (U ++ [t] ++ V) (L ++ [t]) := by
    have h1 : List.Perm (U ++ [t] ++ V) ((U ++ V) ++ [t]) := by
      rw [List.append_assoc U [t] V, List.append_assoc U V [t]]
      exact List.Perm.append_left U (List.perm_append_comm (l₁ := [t]) (l₂ := V))
    have h2 : List.Perm ((U ++ V) ++ [t]) (S ++ [t]) := List.Perm.append_right [t] hpermUV
    have h3 : List.Perm (S ++ [t]) (L ++ [t]) := List.Perm.append_right [t] (sortD_perm L)
    exact h1.trans (h2.trans h3)
  have hperm' : List.Perm (sortD (L ++ [t])) (U ++ [t] ++ V) :=
    (sortD_perm (L ++ [t])).trans hperm.symm
  exact List.Perm.eq_of_sortedGE (sortD_sorted (L ++ [t])) hsorted hperm'

lemma sortD_append_two_eq {L : List ℝ} {A t : ℝ}
    (hmax : ∀ x ∈ L, x ≤ A - t) (htt : t ≤ A - t) :
    sortD (L ++ [t, A - t]) =
      (A - t) :: ((sortD L).filter (fun x => decide (t ≤ x)) ++ [t] ++
        (sortD L).filter (fun x => !decide (t ≤ x))) := by
  have h1 : L ++ [t, A - t] = (L ++ [t]) ++ [A - t] := by simp
  rw [h1, sortD_append_singleton_of_forall_le (L := L ++ [t]) (A := A - t) ?_]
  · rw [sortD_append_singleton_eq]
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hmax x hx
    · simp only [List.mem_singleton] at hx
      subst hx
      exact htt

lemma altSum_append_insert (U V : List ℝ) (t : ℝ) :
    altSum (U ++ [t] ++ V) = altSum U + (-1 : ℝ) ^ U.length * (t - altSum V) := by
  rw [List.append_assoc, altSum_append, altSum_append]
  simp only [altSum_cons, altSum_nil, List.length_cons, List.length_append, List.length_nil]
  rw [pow_succ]
  ring

lemma alt_append_two_eq {L : List ℝ} {A t : ℝ}
    (hmax : ∀ x ∈ L, x ≤ A - t) (htt : t ≤ A - t) :
    alt (L ++ [t, A - t]) =
      (A - t) - (altSum ((sortD L).filter (fun x => decide (t ≤ x))) +
        (-1 : ℝ) ^ ((sortD L).filter (fun x => decide (t ≤ x))).length *
          (t - altSum ((sortD L).filter (fun x => !decide (t ≤ x))))) := by
  show altSum (sortD (L ++ [t, A - t])) = _
  rw [sortD_append_two_eq hmax htt]
  simp only [altSum_cons]
  rw [altSum_append_insert]

/-! ## Bounds for the alternating sum of a descending sorted list -/

lemma sum_nonneg_of_forall {l : List ℝ} (h0 : ∀ y ∈ l, 0 ≤ y) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.sum_cons]
      have h1 : 0 ≤ t.sum := ih (fun y hy => h0 y ((List.mem_cons_of_mem _ hy)))
      have h2 : 0 ≤ a := h0 a (by simp)
      linarith

lemma le_sum_of_mem {l : List ℝ} {x : ℝ} (h0 : ∀ y ∈ l, 0 ≤ y) (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · have h1 : 0 ≤ t.sum := sum_nonneg_of_forall (fun y hy => h0 y ((List.mem_cons_of_mem _ hy)))
        linarith
      · have h1 : x ≤ t.sum := ih (fun y hy => h0 y ((List.mem_cons_of_mem _ hy))) hmem
        have h2 : 0 ≤ a := h0 a (by simp)
        linarith

lemma altSum_facts : ∀ (U : List ℝ), U.SortedGE → (∀ x ∈ U, 0 ≤ x) →
    (0 ≤ altSum U) ∧ (altSum U ≤ U.head?.getD 0) ∧
    (Even U.length → altSum U ≤ U.head?.getD 0 - U.getLast?.getD 0) ∧
    (¬ Even U.length → U.getLast?.getD 0 ≤ altSum U) := by
  intro U
  induction U with
  | nil => intro _ _; refine ⟨by simp, by simp, ?_, ?_⟩ <;> simp
  | cons a rest ih =>
      intro hU h0
      have h0a : 0 ≤ a := h0 a (by simp)
      have h0rest : ∀ x ∈ rest, 0 ≤ x := fun x hx => h0 x (by simp [hx])
      rcases rest with _ | ⟨b, t⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simpa using h0a
        · simp
        · intro hE
          exact absurd (by simpa using hE : Even 1) Nat.not_even_one
        · intro hO
          simpa using h0a
      · have hU' : (b :: t).SortedGE := by
          rw [List.sortedGE_iff_pairwise] at hU ⊢
          exact (List.pairwise_cons.mp hU).2
        have htail : ∀ x ∈ (b :: t), a ≥ x := by
          rw [List.sortedGE_iff_pairwise] at hU
          exact (List.pairwise_cons.mp hU).1
        have hab : a ≥ b := htail b (by simp)
        obtain ⟨h1, h2, h3, h4⟩ := ih hU' h0rest
        have halt : altSum (a :: b :: t) = a - altSum (b :: t) := by simp
        have hhead : (a :: b :: t).head?.getD 0 = a := by simp
        have hlast : (a :: b :: t).getLast?.getD 0 = (b :: t).getLast?.getD 0 := by simp
        have hbhead : (b :: t).head?.getD 0 = b := by simp
        have hb2 : altSum (b :: t) ≤ b := by simpa [hbhead] using h2
        have hlen : (a :: b :: t).length = (b :: t).length + 1 := rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [halt]; linarith
        · rw [halt, hhead]; linarith
        · intro hE
          rw [halt, hhead, hlast]
          have hE' : ¬ Even (b :: t).length := by
            rw [hlen] at hE
            exact Nat.even_add_one.mp hE
          have h4' := h4 hE'
          linarith
        · intro hO
          rw [halt, hlast]
          have hE' : Even (b :: t).length := by
            by_contra hn
            exact hO (by rw [hlen]; exact Nat.even_add_one.mpr hn)
          have h3' : altSum (b :: t) ≤ b - (b :: t).getLast?.getD 0 := by
            simpa [hbhead] using h3 hE'
          linarith

lemma altSum_le_of_forall_le (U : List ℝ) (hU : U.SortedGE) (h0 : ∀ x ∈ U, 0 ≤ x)
    {M : ℝ} (hM : ∀ x ∈ U, x ≤ M) (hM0 : 0 ≤ M) : altSum U ≤ M := by
  obtain ⟨-, h2, -, -⟩ := altSum_facts U hU h0
  cases U with
  | nil => simpa using hM0
  | cons a rest =>
      have hhead : (a :: rest).head?.getD 0 = a := by simp
      rw [hhead] at h2
      exact le_trans h2 (hM a (by simp))

lemma altSum_even_le (U : List ℝ) (hU : U.SortedGE) (h0 : ∀ x ∈ U, 0 ≤ x)
    {M t : ℝ} (hM : ∀ x ∈ U, x ≤ M) (ht : ∀ x ∈ U, t ≤ x) (htM : t ≤ M)
    (hE : Even U.length) : altSum U ≤ M - t := by
  obtain ⟨-, -, h3, -⟩ := altSum_facts U hU h0
  cases U with
  | nil => simp; linarith
  | cons a rest =>
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil a rest
      have hhead : (a :: rest).head?.getD 0 = a := by simp
      have hlast : (a :: rest).getLast?.getD 0 = (a :: rest).getLast hne := by
        rw [List.getLast?_eq_some_getLast hne]; simp
      have h3' := h3 hE
      rw [hhead, hlast] at h3'
      have h1 : a ≤ M := hM a (by simp)
      have h2 : t ≤ (a :: rest).getLast hne := ht _ (List.getLast_mem hne)
      linarith

/-! ## The key estimate: appending two pieces never lowers the alternating sum -/

lemma alt_le_alt_append_two {L : List ℝ} {A t : ℝ}
    (h0 : ∀ x ∈ L, 0 ≤ x) (hmax : ∀ x ∈ L, x ≤ A / 2)
    (ht0 : 0 < t) (ht : t ≤ A / 2) :
    alt L ≤ alt (L ++ [t, A - t]) := by
  have hmax' : ∀ x ∈ L, x ≤ A - t := by
    intro x hx
    have h := hmax x hx
    linarith
  have htt : t ≤ A - t := by linarith
  set S := sortD L with hSdef
  set U := S.filter (fun x => decide (t ≤ x)) with hUdef
  set V := S.filter (fun x => !decide (t ≤ x)) with hVdef
  have hS : S.SortedGE := sortD_sorted L
  have hSL : List.Perm S L := sortD_perm L
  have h0S : ∀ x ∈ S, 0 ≤ x := fun x hx => h0 x (hSL.mem_iff.mp hx)
  have hmaxS : ∀ x ∈ S, x ≤ A / 2 := fun x hx => hmax x (hSL.mem_iff.mp hx)
  have hUp : U.Pairwise (· ≥ ·) := hS.pairwise.filter _
  have hUnonneg : ∀ x ∈ U, 0 ≤ x := fun x hx => h0S x (List.mem_filter.mp hx).1
  have hUmax : ∀ x ∈ U, x ≤ A / 2 := fun x hx => hmaxS x (List.mem_filter.mp hx).1
  have hUle : ∀ x ∈ U, t ≤ x := by
    intro x hx
    have h1 := (List.mem_filter.mp hx).2
    simpa using h1
  have hVlt : ∀ x ∈ V, x < t := by
    intro x hx
    have h1 := (List.mem_filter.mp hx).2
    have h2 : decide (t ≤ x) = false := by simpa using h1
    have h3 : ¬ (t ≤ x) := by simpa using h2
    linarith
  have hVp : V.Pairwise (· ≥ ·) := hS.pairwise.filter _
  have hsplit : S = U ++ V := by
    have hsorted : (U ++ V).SortedGE := by
      rw [List.sortedGE_iff_pairwise]
      exact List.pairwise_append.mpr ⟨hUp, hVp, fun a ha b hb =>
        le_of_lt (lt_of_lt_of_le (hVlt b hb) (hUle a ha))⟩
    have hpermUV : List.Perm (U ++ V) S := List.filter_append_perm (fun x => decide (t ≤ x)) S
    exact (List.Perm.eq_of_sortedGE hsorted hS hpermUV).symm
  have hLalt : altSum S = altSum U + (-1 : ℝ) ^ U.length * altSum V := by
    rw [hsplit, altSum_append]
  have hGalt : alt (L ++ [t, A - t]) =
      (A - t) - (altSum U + (-1 : ℝ) ^ U.length * (t - altSum V)) := by
    rw [alt_append_two_eq hmax' htt]
  have hbound1 : altSum U ≤ A / 2 :=
    altSum_le_of_forall_le U hUp.sortedGE hUnonneg hUmax (by linarith)
  have hbound2 : Even U.length → altSum U ≤ A / 2 - t := fun hE =>
    altSum_even_le U hUp.sortedGE hUnonneg hUmax hUle (by linarith) hE
  show altSum S ≤ alt (L ++ [t, A - t])
  by_cases hE : Even U.length
  · have hsign : (-1 : ℝ) ^ U.length = 1 := hE.neg_one_pow
    have hb := hbound2 hE
    rw [hGalt, hLalt, hsign]
    linarith
  · have hsign : (-1 : ℝ) ^ U.length = -1 := by
      rw [neg_one_pow_eq_ite]
      simp [hE]
    rw [hGalt, hLalt, hsign]
    linarith

/-! ## First-player share: even positions of the descending sort -/

/-- Even and odd position sums of a list, as a pair. -/
def eoSum : List ℝ → ℝ × ℝ
  | [] => (0, 0)
  | a :: rest => (a + (eoSum rest).2, (eoSum rest).1)

@[simp] lemma eoSum_nil : eoSum [] = (0, 0) := rfl

@[simp] lemma eoSum_cons (a : ℝ) (rest : List ℝ) :
    eoSum (a :: rest) = (a + (eoSum rest).2, (eoSum rest).1) := rfl

lemma eoSum_fst_add_snd (S : List ℝ) : (eoSum S).1 + (eoSum S).2 = S.sum := by
  induction S with
  | nil => simp
  | cons a rest ih =>
      simp only [eoSum_cons, List.sum_cons]
      have := ih
      linarith

lemma eoSum_fst_sub_snd (S : List ℝ) : (eoSum S).1 - (eoSum S).2 = altSum S := by
  induction S with
  | nil => simp
  | cons a rest ih =>
      simp only [eoSum_cons, altSum_cons]
      have := ih
      linarith

lemma zipIdx_even_sum (S : List ℝ) (i : ℕ) :
    (((S.zipIdx i).filter (fun p : ℝ × ℕ => p.2 % 2 = 0)).map (fun p => p.1)).sum =
      if i % 2 = 0 then (eoSum S).1 else (eoSum S).2 := by
  induction S generalizing i with
  | nil => simp
  | cons a t ih =>
      rw [List.zipIdx_cons]
      by_cases hi : i % 2 = 0
      · have h1 : ¬ ((i + 1) % 2 = 0) := by omega
        rw [List.filter_cons, if_pos (by simp [hi])]
        simp only [List.map_cons, List.sum_cons]
        rw [ih (i + 1), if_neg h1]
        simp [eoSum_cons, hi]
      · have h1 : (i + 1) % 2 = 0 := by omega
        rw [List.filter_cons, if_neg (by simp [hi])]
        rw [ih (i + 1), if_pos h1]
        simp [eoSum_cons, hi]

lemma firstPlayerShare_eq_eoSum (L : List ℝ) : firstPlayerShare L = (eoSum (sortD L)).1 := by
  have h : firstPlayerShare L =
      ((((sortD L).zipIdx).filter (fun p : ℝ × ℕ => p.2 % 2 = 0)).map (fun p => p.1)).sum := rfl
  rw [h, zipIdx_even_sum (sortD L) 0]
  simp

lemma two_mul_firstPlayerShare (L : List ℝ) :
    2 * firstPlayerShare L = L.sum + alt L := by
  rw [firstPlayerShare_eq_eoSum]
  have h1 : (eoSum (sortD L)).1 + (eoSum (sortD L)).2 = (sortD L).sum := eoSum_fst_add_snd _
  have h2 : (eoSum (sortD L)).1 - (eoSum (sortD L)).2 = altSum (sortD L) := eoSum_fst_sub_snd _
  have h3 : (sortD L).sum = L.sum := (sortD_perm L).sum_eq
  show 2 * (eoSum (sortD L)).1 = L.sum + altSum (sortD L)
  linarith

lemma sum_map_mul (l : List ℝ) (c : ℝ) : (l.map (fun x => x * c)).sum = l.sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma eoSum_map_mul (S : List ℝ) (c : ℝ) :
    (eoSum (S.map (fun x => x * c))).1 = (eoSum S).1 * c ∧
    (eoSum (S.map (fun x => x * c))).2 = (eoSum S).2 * c := by
  induction S with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, eoSum_cons]
      exact ⟨by rw [ih.2]; ring, by rw [ih.1]⟩

lemma firstPlayerShare_map_mul {c : ℝ} (hc : 0 < c) (L : List ℝ) :
    firstPlayerShare (L.map (fun x => x * c)) = c * firstPlayerShare L := by
  rw [firstPlayerShare_eq_eoSum, firstPlayerShare_eq_eoSum]
  have hsorted : ((sortD L).map (fun x => x * c)).SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    exact List.Pairwise.map (fun x => x * c) (fun a b hab => by nlinarith)
      (List.sortedGE_iff_pairwise.mp (sortD_sorted L))
  have hperm1 : List.Perm (sortD (L.map (fun x => x * c))) ((sortD L).map (fun x => x * c)) := by
    have hp : List.Perm (sortD (L.map (fun x => x * c))) (L.map (fun x => x * c)) := sortD_perm _
    have hm : List.Perm ((sortD L).map (fun x => x * c)) (L.map (fun x => x * c)) :=
      List.Perm.map (fun x => x * c) (sortD_perm L)
    exact hp.trans hm.symm
  have heq : sortD (L.map (fun x => x * c)) = (sortD L).map (fun x => x * c) :=
    List.Perm.eq_of_sortedGE (sortD_sorted _) hsorted hperm1
  rw [heq]
  rw [(eoSum_map_mul (sortD L) c).1]
  ring

lemma flatten_map_map (l : List (List ℝ)) (g : ℝ → ℝ) :
    (l.map (List.map g)).flatten = l.flatten.map g := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

lemma flatten_ofFn_map {k : ℕ} (f : Fin k → List ℝ) (g : ℝ → ℝ) :
    (List.ofFn (fun i => (f i).map g)).flatten = (List.ofFn f).flatten.map g := by
  have h1 : List.ofFn (fun i => List.map g (f i)) = (List.ofFn f).map (List.map g) := by
    rw [List.map_ofFn]
    rfl
  rw [h1]
  exact flatten_map_map (List.ofFn f) g

end

end Submission.Obl.push_step_two

open LiuBangXiangYu Submission.Obl.push_step_two

theorem Submission.push_step_two : ∀ (m : ℕ), 0 < m → ∀ (G : Fin m → List ℝ), (∀ (j : Fin m), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m - 1)) → (∀ (j : Fin m) (x : ℝ), x ∈ G j → 0 < x) → (List.ofFn G).flatten.length ≤ 2 * m - 1 → (∀ (j : Fin m), (j : ℕ) = m - 1 → (G j).length = 2) → (∀ (m' : ℕ), 0 < m' → m' < m → ∀ (G' : Fin m' → List ℝ), (∀ (j : Fin m'), (G' j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ m' - 1)) → (∀ (j : Fin m') (x : ℝ), x ∈ G' j → 0 < x) → (List.ofFn G').flatten.length ≤ 2 * m' - 1 → (1 + ((2 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length) + (-1 : ℝ) ^ (2 * m' - (List.ofFn G').flatten.length - 1)) / (3 * ((2 : ℝ) ^ m' - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten) → (1 + ((2 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length) + (-1 : ℝ) ^ (2 * m - (List.ofFn G).flatten.length - 1)) / (3 * ((2 : ℝ) ^ m - 1))) / 2 ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro m hm G hsum hpos hlen hlast IH
  cases m with
  | zero => omega
  | succ n =>
    set T : List ℝ := G (Fin.last n) with hTdef
    set Lf : List (List ℝ) := List.ofFn (fun i : Fin n => G (Fin.castSucc i)) with hLfdef
    set L : List ℝ := Lf.flatten with hLdef
    have hTlen : T.length = 2 := by
      rw [hTdef]
      exact hlast (Fin.last n) (by simp)
    have hdec : List.ofFn G = Lf ++ [T] := by
      rw [hLfdef, hTdef]
      exact List.ofFn_succ_last
    have hflat : (List.ofFn G).flatten = L ++ T := by
      rw [hdec, hLdef, List.flatten_append, List.flatten_singleton]
    obtain ⟨t1, t2, hT⟩ := List.length_eq_two.mp hTlen
    have hTsum : t1 + t2 = (2:ℝ)^n / ((2:ℝ)^(n+1) - 1) := by
      have h1 : T.sum = (2:ℝ)^n / ((2:ℝ)^(n+1) - 1) := by
        rw [hTdef]
        simpa using hsum (Fin.last n)
      rw [hT] at h1
      simpa using h1
    have hposL : ∀ x ∈ L, 0 < x := by
      intro x hx
      rw [hLdef, List.mem_flatten] at hx
      obtain ⟨bs, hbs, hxb⟩ := hx
      rw [hLfdef, List.mem_ofFn] at hbs
      obtain ⟨i, rfl⟩ := hbs
      exact hpos (Fin.castSucc i) x hxb
    have hLnonneg : ∀ x ∈ L, 0 ≤ x := fun x hx => le_of_lt (hposL x hx)
    have hDpos : (0:ℝ) < (2:ℝ)^(n+1) - 1 := by
      have h2 : (2:ℝ)^(n+1) = (2:ℝ)^n * 2 := by rw [pow_succ]
      have h3 : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
      rw [h2]; nlinarith
    have hLe : ∀ x ∈ L, x ≤ ((2:ℝ)^n / ((2:ℝ)^(n+1) - 1)) / 2 := by
      intro x hx
      rw [hLdef, List.mem_flatten] at hx
      obtain ⟨bs, hbs, hxb⟩ := hx
      rw [hLfdef, List.mem_ofFn] at hbs
      obtain ⟨i, rfl⟩ := hbs
      have h0 : ∀ y ∈ G (Fin.castSucc i), 0 ≤ y := fun y hy => le_of_lt (hpos _ y hy)
      have h1 : x ≤ (G (Fin.castSucc i)).sum := le_sum_of_mem h0 hxb
      have h2 : (G (Fin.castSucc i)).sum = (2:ℝ)^((i:ℕ)) / ((2:ℝ)^(n+1) - 1) := by
        simpa using hsum (Fin.castSucc i)
      have hi : (i:ℕ) < n := i.isLt
      have h3 : (2:ℝ)^((i:ℕ)) ≤ (2:ℝ)^n / 2 := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
        calc (2:ℝ)^((i:ℕ)) * 2 = (2:ℝ)^((i:ℕ)+1) := by rw [pow_succ]
          _ ≤ (2:ℝ)^n := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
      rw [h2] at h1
      have h4 : (2:ℝ)^((i:ℕ)) / ((2:ℝ)^(n+1) - 1) ≤ ((2:ℝ)^n / 2) / ((2:ℝ)^(n+1) - 1) :=
        div_le_div_of_nonneg_right h3 (le_of_lt hDpos)
      have h5 : ((2:ℝ)^n / 2) / ((2:ℝ)^(n+1) - 1) = ((2:ℝ)^n / ((2:ℝ)^(n+1) - 1)) / 2 := by ring
      linarith
    have hkey : alt L ≤ alt (L ++ [t1, t2]) := by
      have hmin_pos : 0 < min t1 t2 := by
        have hm1 : t1 ∈ T := by rw [hT]; simp
        have hm2 : t2 ∈ T := by rw [hT]; simp
        have h1 : 0 < t1 := hpos (Fin.last n) t1 (by rw [← hTdef]; exact hm1)
        have h2 : 0 < t2 := hpos (Fin.last n) t2 (by rw [← hTdef]; exact hm2)
        exact lt_min h1 h2
      have hmin_le : min t1 t2 ≤ (t1 + t2) / 2 := by
        have hmaxge : min t1 t2 ≤ max t1 t2 := min_le_max
        have h' : min t1 t2 + max t1 t2 = t1 + t2 := min_add_max t1 t2
        linarith
      have hLe' : ∀ x ∈ L, x ≤ (t1 + t2) / 2 := by
        intro x hx
        rw [hTsum]
        exact hLe x hx
      have hmain := alt_le_alt_append_two (L := L) (A := t1 + t2) (t := min t1 t2)
        hLnonneg hLe' hmin_pos hmin_le
      have hperm2 : List.Perm (L ++ [min t1 t2, t1 + t2 - min t1 t2]) (L ++ [t1, t2]) := by
        rcases le_total t1 t2 with hle | hle
        · have hmin : min t1 t2 = t1 := min_eq_left hle
          rw [hmin]
          have hsub : t1 + t2 - t1 = t2 := by ring
          rw [hsub]
        · have hmin : min t1 t2 = t2 := min_eq_right hle
          rw [hmin]
          have hsub : t1 + t2 - t2 = t1 := by ring
          rw [hsub]
          exact List.Perm.append_left L (List.Perm.swap t1 t2 [])
      have hEq := alt_perm hperm2
      rw [hEq] at hmain
      exact hmain
    have hflatG : (List.ofFn G).flatten = L ++ [t1, t2] := by
      rw [hflat, hT]
    have hN2 : (List.ofFn G).flatten.length = L.length + 2 := by
      rw [hflatG, List.length_append]
      simp
    have hn1 : 0 < n := by
      have h := hlen
      rw [hN2] at h
      omega
    have hshare : firstPlayerShare L + (t1 + t2) / 2 ≤ firstPlayerShare (List.ofFn G).flatten := by
      rw [hflatG]
      have bG := two_mul_firstPlayerShare (L ++ [t1, t2])
      have bL := two_mul_firstPlayerShare L
      have hsum2 : (L ++ [t1, t2]).sum = L.sum + (t1 + t2) := by simp
      linarith
    have hD'pos : (0:ℝ) < (2:ℝ)^n - 1 := by
      have h2 : (2:ℝ)^1 ≤ (2:ℝ)^n := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn1
      norm_num at h2
      linarith
    set c : ℝ := ((2:ℝ)^(n+1) - 1) / ((2:ℝ)^n - 1) with hcdef
    have hcpos : 0 < c := by rw [hcdef]; exact div_pos hDpos hD'pos
    set G' : Fin n → List ℝ := fun i => (G (Fin.castSucc i)).map (fun x => x * c) with hG'def
    have hG'sum : ∀ i : Fin n, (G' i).sum = (2:ℝ)^((i:ℕ)) / ((2:ℝ)^n - 1) := by
      intro i
      have h1 : (G' i).sum = (G (Fin.castSucc i)).sum * c := by
        rw [hG'def]
        exact sum_map_mul _ _
      have h2 : (G (Fin.castSucc i)).sum = (2:ℝ)^((i:ℕ)) / ((2:ℝ)^(n+1) - 1) := by
        simpa using hsum (Fin.castSucc i)
      have hA : ((2:ℝ)^n - 1) ≠ 0 := ne_of_gt hD'pos
      have hB : ((2:ℝ)^(n+1) - 1) ≠ 0 := ne_of_gt hDpos
      rw [h1, h2, hcdef]
      field_simp
    have hG'pos : ∀ i : Fin n, ∀ x ∈ G' i, 0 < x := by
      intro i x hx
      rw [hG'def] at hx
      simp only [List.mem_map] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      rw [← hyx]
      exact mul_pos (hpos _ y hy) hcpos
    have hG'flat : (List.ofFn G').flatten = L.map (fun x => x * c) := by
      rw [hG'def, hLdef, hLfdef]
      exact flatten_ofFn_map (fun i : Fin n => G (Fin.castSucc i)) (fun x => x * c)
    have hG'len : (List.ofFn G').flatten.length ≤ 2 * n - 1 := by
      rw [hG'flat, List.length_map]
      have h := hlen
      rw [hN2] at h
      omega
    have hG'lenEq : (List.ofFn G').flatten.length = L.length := by
      rw [hG'flat, List.length_map]
    have hIH := IH n hn1 (by omega : n < n + 1) G' hG'sum hG'pos hG'len
    have hscaled : firstPlayerShare (List.ofFn G').flatten = c * firstPlayerShare L := by
      rw [hG'flat]
      exact firstPlayerShare_map_mul hcpos L
    set Fin_ : ℝ := (2:ℝ)^(2*(n+1) - (List.ofFn G).flatten.length) +
      (-1:ℝ)^(2*(n+1) - (List.ofFn G).flatten.length - 1) with hFdef
    have hIH'' : (1 + Fin_ / (3 * ((2:ℝ)^n - 1))) / 2 ≤ c * firstPlayerShare L := by
      rw [← hscaled]
      have e1 : 2 * n - (List.ofFn G').flatten.length = 2 * (n+1) - (List.ofFn G).flatten.length := by
        rw [hG'lenEq, hN2]; omega
      have e2 : 2 * n - (List.ofFn G').flatten.length - 1 =
          2 * (n+1) - (List.ofFn G).flatten.length - 1 := by rw [e1]
      rw [e1] at hIH
      exact hIH
    have harith : (1/c) * ((1 + Fin_ / (3 * ((2:ℝ)^n - 1))) / 2) + (t1 + t2) / 2 =
        (1 + Fin_ / (3 * ((2:ℝ)^(n+1) - 1))) / 2 := by
      have hB : ((2:ℝ)^(n+1) - 1) ≠ 0 := ne_of_gt hDpos
      have hA : ((2:ℝ)^n - 1) ≠ 0 := ne_of_gt hD'pos
      rw [hTsum, hcdef]
      field_simp
      ring
    have hmain : (1/c) * ((1 + Fin_ / (3 * ((2:ℝ)^n - 1))) / 2) ≤ firstPlayerShare L := by
      have h1 : 0 < 1/c := by positivity
      have h2 : (1/c) * ((1 + Fin_ / (3 * ((2:ℝ)^n - 1))) / 2) ≤ (1/c) * (c * firstPlayerShare L) :=
        mul_le_mul_of_nonneg_left hIH'' (le_of_lt h1)
      have h3 : (1/c) * (c * firstPlayerShare L) = firstPlayerShare L := by
        field_simp
      linarith
    have hfinal : (1 + Fin_ / (3 * ((2:ℝ)^(n+1) - 1))) / 2 ≤
        firstPlayerShare (List.ofFn G).flatten := by
      have h1 := hshare
      have h2 := hmain
      rw [← harith]
      linarith
    rw [hFdef] at hfinal
    exact hfinal
