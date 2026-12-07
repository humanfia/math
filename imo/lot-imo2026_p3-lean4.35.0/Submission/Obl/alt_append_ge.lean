import Mathlib
import ChallengeDeps
import Submission.Obl.push_step_two
import Submission.Obl.alt_t_eq_two
set_option linter.unusedVariables false

/-!
# `Submission.alt_append_ge`

Lemma A of the parent's proof: for lists `A`, `B` of nonnegative reals, the
alternating sum of the non-increasing sort of `A ++ B` is at least the
alternating sum of `A` minus that of `B`.

The proof follows `PROOF.md` §1 of the split of `o080`:

* a one-insertion bound `alt (X ++ [z]) ≥ alt X - z` (lib, `o079`);
* a two-insertion bound `|alt (X ++ [v,u]) - alt X| ≤ u - v` for `0 ≤ v ≤ u`,
  obtained from an explicit computation of the descending sort after inserting
  two elements (four parity cases on the sizes of the middle blocks);
* an induction on the non-increasing sort of `B` peeling two elements at a time.

Helper declarations live in the namespace `Submission.Obl.alt_append_ge`.
-/

namespace Submission.Obl.alt_append_ge

open Submission.Obl.push_step_two

noncomputable section

/-! ## Bridging `altSum` with Mathlib's `List.alternatingSum` -/

lemma altSum_eq_alternatingSum : ∀ l : List ℝ, altSum l = l.alternatingSum
  | [] => rfl
  | [a] => by rw [altSum_cons, altSum_nil, sub_zero, List.alternatingSum_singleton]
  | a :: b :: t => by
      rw [altSum_cons, altSum_cons, altSum_eq_alternatingSum t, List.alternatingSum_cons_cons]
      ring

/-! ## Sorting lemmas -/

lemma sortD_eq_of_perm {A B : List ℝ} (h : List.Perm A B) : sortD A = sortD B :=
  List.Perm.eq_of_sortedGE (sortD_sorted A) (sortD_sorted B)
    ((sortD_perm A).trans (h.trans (sortD_perm B).symm))

lemma sortD_cons_of_forall_le {L : List ℝ} {a : ℝ} (h : ∀ x ∈ L, x ≤ a) :
    sortD (a :: L) = a :: sortD L := by
  have h1 : List.Perm (a :: L) (L ++ [a]) := (List.perm_append_singleton a L).symm
  rw [sortD_eq_of_perm h1, sortD_append_singleton_of_forall_le h]

lemma alt_cons_of_forall_le {L : List ℝ} {a : ℝ} (h : ∀ x ∈ L, x ≤ a) :
    alt (a :: L) = a - alt L := by
  show altSum (sortD (a :: L)) = a - altSum (sortD L)
  rw [sortD_cons_of_forall_le h]
  rfl

lemma alt_nonneg {L : List ℝ} (h : ∀ x ∈ L, 0 ≤ x) : 0 ≤ alt L := by
  have hS : (sortD L).SortedGE := sortD_sorted L
  have h0 : ∀ x ∈ sortD L, 0 ≤ x := fun x hx => h x ((sortD_perm L).mem_iff.mp hx)
  show 0 ≤ altSum (sortD L)
  exact (altSum_facts (sortD L) hS h0).1

/-! ## The arithmetic core of the two-insertion estimate -/

/-- For a non-increasing list `M` of nonnegative reals all of whose entries lie in
`[v, u]`, the quantity `u - 2 * altSum M - (-1)^|M| * v` is bounded by `u - v` in
absolute value.  This is the four-parity-case estimate of `PROOF.md` §1(b). -/
lemma abs_range_aux {M : List ℝ} {v u : ℝ}
    (hM : M.SortedGE) (h0 : ∀ x ∈ M, 0 ≤ x)
    (hv : 0 ≤ v) (hvu : v ≤ u)
    (hle : ∀ x ∈ M, x ≤ u) (hge : ∀ x ∈ M, v ≤ x) :
    |u - 2 * altSum M - (-1 : ℝ) ^ M.length * v| ≤ u - v := by
  rcases Nat.even_or_odd M.length with hE | hO
  · have hs : (-1 : ℝ) ^ M.length = 1 := hE.neg_one_pow
    rw [hs]
    have h1 : 0 ≤ altSum M := (altSum_facts M hM h0).1
    have h2 : altSum M ≤ u - v := altSum_even_le M hM h0 hle hge hvu hE
    rw [abs_le]
    constructor <;> linarith
  · have hs : (-1 : ℝ) ^ M.length = -1 := hO.neg_one_pow
    rw [hs]
    have hne : M ≠ [] := by rintro rfl; simp at hO
    have hmem : M.getLast? = some (M.getLast hne) := List.getLast?_eq_some_getLast hne
    have hlast : v ≤ M.getLast?.getD 0 := by
      rw [hmem]
      exact hge _ (List.getLast_mem hne)
    have h4 : M.getLast?.getD 0 ≤ altSum M := (altSum_facts M hM h0).2.2.2 (Nat.not_even_iff_odd.mpr hO)
    have h2 : altSum M ≤ u := altSum_le_of_forall_le M hM h0 hle (by linarith)
    rw [abs_le]
    constructor <;> linarith

/-! ## Inserting two elements into the descending sort -/

lemma filter_and_swap {l : List ℝ} {p q : ℝ → Bool} {x : ℝ}
    (hx : x ∈ l.filter (fun y => p y && q y)) : p x = true ∧ q x = true := by
  have h1 := (List.mem_filter.mp hx).2
  rwa [Bool.and_eq_true] at h1

/-- Inserting two elements `v ≤ u` into a list of nonnegative reals changes the
alternating sum of the descending sort by at most `u - v`. -/
lemma abs_alt_append_two_sub_le {X : List ℝ} {v u : ℝ}
    (hX : ∀ x ∈ X, 0 ≤ x) (hv : 0 ≤ v) (hvu : v ≤ u) :
    |alt (X ++ [v, u]) - alt X| ≤ u - v := by
  set S := sortD X with hSdef
  set U := S.filter (fun x => decide (u ≤ x)) with hUdef
  set M := S.filter (fun x => decide (v ≤ x) && !decide (u ≤ x)) with hMdef
  set V := S.filter (fun x => !decide (v ≤ x)) with hVdef
  have hS : S.SortedGE := sortD_sorted X
  have h0S : ∀ x ∈ S, 0 ≤ x := fun x hx => hX x ((sortD_perm X).mem_iff.mp hx)
  have hUp : U.Pairwise (· ≥ ·) := hS.pairwise.filter _
  have hMp : M.Pairwise (· ≥ ·) := hS.pairwise.filter _
  have hVp : V.Pairwise (· ≥ ·) := hS.pairwise.filter _
  have hMnonneg : ∀ x ∈ M, 0 ≤ x := fun x hx => h0S x (List.mem_filter.mp hx).1
  have hUge : ∀ x ∈ U, u ≤ x := by
    intro x hx
    have h1 := (List.mem_filter.mp hx).2
    simpa using h1
  have hMge : ∀ x ∈ M, v ≤ x := by
    intro x hx
    exact of_decide_eq_true (filter_and_swap hx).1
  have hMlt : ∀ x ∈ M, x < u := by
    intro x hx
    have h2 : (!decide (u ≤ x)) = true := (filter_and_swap hx).2
    have h3 : decide (u ≤ x) = false := by simpa using h2
    have h4 : ¬ (u ≤ x) := by simpa using h3
    linarith
  have hVlt : ∀ x ∈ V, x < v := by
    intro x hx
    have h1 := (List.mem_filter.mp hx).2
    have h2 : decide (v ≤ x) = false := by simpa using h1
    have h3 : ¬ (v ≤ x) := by simpa using h2
    linarith
  -- the two filtered pieces `U ++ M` and `V` reassemble `S`
  have hpred : (fun x : ℝ => decide (u ≤ x) && decide (v ≤ x)) = (fun x : ℝ => decide (u ≤ x)) := by
    funext x
    by_cases h : u ≤ x
    · simp [h, le_trans hvu h]
    · simp [h]
  have hpred' : (fun x : ℝ => !decide (u ≤ x) && decide (v ≤ x)) =
      (fun x : ℝ => decide (v ≤ x) && !decide (u ≤ x)) := by
    funext x
    exact Bool.and_comm _ _
  have hWU : (S.filter (fun x => decide (v ≤ x))).filter (fun x => decide (u ≤ x)) = U := by
    rw [hUdef, List.filter_filter, hpred]
  have hWM : (S.filter (fun x => decide (v ≤ x))).filter (fun x => !decide (u ≤ x)) = M := by
    rw [hMdef, List.filter_filter, hpred']
  have hSV : S = S.filter (fun x => decide (v ≤ x)) ++ V := by
    have hperm2 : List.Perm (S.filter (fun x => decide (v ≤ x)) ++ V) S := by
      have h := List.filter_append_perm (fun x => decide (v ≤ x)) S
      rw [← hVdef] at h
      exact h
    have hsorted : (S.filter (fun x => decide (v ≤ x)) ++ V).SortedGE := by
      rw [List.sortedGE_iff_pairwise]
      refine List.pairwise_append.mpr ⟨hS.pairwise.filter _, hVp, ?_⟩
      intro a ha b hb
      have hva : v ≤ a := by simpa using (List.mem_filter.mp ha).2
      exact le_of_lt (lt_of_lt_of_le (hVlt b hb) hva)
    exact (List.Perm.eq_of_sortedGE hsorted hS hperm2).symm
  have hMU : S.filter (fun x => decide (v ≤ x)) = U ++ M := by
    have hUVsorted : (S.filter (fun x => decide (v ≤ x))).SortedGE :=
      (hS.pairwise.filter _).sortedGE
    have hperm1 : List.Perm (U ++ M) (S.filter (fun x => decide (v ≤ x))) := by
      have h := List.filter_append_perm (fun x => decide (u ≤ x)) (S.filter (fun x => decide (v ≤ x)))
      rw [hWU, hWM] at h
      exact h
    have hsorted : (U ++ M).SortedGE := by
      rw [List.sortedGE_iff_pairwise]
      refine List.pairwise_append.mpr ⟨hUp, hMp, ?_⟩
      intro a ha b hb
      exact le_of_lt (lt_of_lt_of_le (hMlt b hb) (hUge a ha))
    exact (List.Perm.eq_of_sortedGE hsorted hUVsorted hperm1).symm
  have hsplit : S = (U ++ M) ++ V := by rw [hSV, hMU]
  -- sortedness of the target list
  have hsingle_u : ([u] : List ℝ).SortedGE := by rw [List.sortedGE_iff_pairwise]; simp
  have hsingle_v : ([v] : List ℝ).SortedGE := by rw [List.sortedGE_iff_pairwise]; simp
  have hUu : (U ++ [u]).SortedGE :=
    sortedGE_append hUp.sortedGE hsingle_u (fun a ha b hb => by
      have hb' : b = u := by simpa using hb
      exact le_trans (le_of_eq hb') (hUge a ha))
  have hMv : (M ++ [v]).SortedGE :=
    sortedGE_append hMp.sortedGE hsingle_v (fun a ha b hb => by
      have hb' : b = v := by simpa using hb
      exact le_trans (le_of_eq hb') (hMge a ha))
  have hUuMv : ((U ++ [u]) ++ (M ++ [v])).SortedGE :=
    sortedGE_append hUu hMv (fun a ha b hb => by
      have ha' : u ≤ a := by
        rcases List.mem_append.mp ha with ha | ha
        · exact hUge a ha
        · rw [List.mem_singleton] at ha; exact le_of_eq ha.symm
      have hb' : b ≤ u := by
        rcases List.mem_append.mp hb with hb | hb
        · exact le_of_lt (hMlt b hb)
        · rw [List.mem_singleton] at hb; exact (le_of_eq hb).trans hvu
      linarith)
  have hSortedT : ((((U ++ [u]) ++ M) ++ [v]) ++ V).SortedGE := by
    have harr : ((((U ++ [u]) ++ M) ++ [v]) ++ V) = (U ++ [u]) ++ (M ++ [v]) ++ V := by
      simp only [List.append_assoc]
    rw [harr]
    exact sortedGE_append hUuMv hVp.sortedGE (fun a ha b hb => by
      have ha' : v ≤ a := by
        rcases List.mem_append.mp ha with ha | ha
        · rcases List.mem_append.mp ha with ha | ha
          · exact le_trans hvu (hUge a ha)
          · rw [List.mem_singleton] at ha; exact hvu.trans (le_of_eq ha.symm)
        · rcases List.mem_append.mp ha with ha | ha
          · exact hMge a ha
          · rw [List.mem_singleton] at ha; exact le_of_eq ha.symm
      exact le_of_lt (lt_of_lt_of_le (hVlt b hb) ha'))
  -- permutation with `X ++ [v, u]`
  have hPermT : List.Perm ((((U ++ [u]) ++ M) ++ [v]) ++ V) (X ++ [v, u]) := by
    have step1 : List.Perm ((((U ++ [u]) ++ M) ++ [v]) ++ V) ((((U ++ [u]) ++ M) ++ V) ++ [v]) := by
      have h := List.Perm.append_left (((U ++ [u]) ++ M)) (List.perm_append_comm (l₁ := [v]) (l₂ := V))
      simpa only [List.append_assoc] using h
    have step2 : List.Perm ((((U ++ [u]) ++ M) ++ V) ++ [v]) ((((U ++ M) ++ V) ++ [u]) ++ [v]) := by
      have h0 : List.Perm ([u] ++ (M ++ V)) ((M ++ V) ++ [u]) := List.perm_append_comm
      have h1 : List.Perm (U ++ ([u] ++ (M ++ V))) (U ++ ((M ++ V) ++ [u])) :=
        List.Perm.append_left U h0
      have h2 : List.Perm ((U ++ ([u] ++ (M ++ V))) ++ [v]) ((U ++ ((M ++ V) ++ [u])) ++ [v]) :=
        List.Perm.append_right [v] h1
      simpa only [List.append_assoc, List.singleton_append, List.cons_append] using h2
    have step3 : List.Perm ((((U ++ M) ++ V) ++ [u]) ++ [v]) (S ++ [u, v]) := by
      have h : List.Perm (((U ++ M) ++ V)) S := by rw [hsplit]
      have h4 : List.Perm ((((U ++ M) ++ V)) ++ [u, v]) (S ++ [u, v]) :=
        List.Perm.append_right [u, v] h
      simpa only [List.append_assoc, List.singleton_append] using h4
    have step4 : List.Perm (S ++ [u, v]) (S ++ [v, u]) :=
      List.Perm.append_left S (List.Perm.swap v u [])
    have step5 : List.Perm (S ++ [v, u]) (X ++ [v, u]) :=
      List.Perm.append_right [v, u] (sortD_perm X)
    exact step1.trans (step2.trans (step3.trans (step4.trans step5)))
  have hYeq : sortD (X ++ [v, u]) = ((((U ++ [u]) ++ M) ++ [v]) ++ V) :=
    List.Perm.eq_of_sortedGE (sortD_sorted _) hSortedT ((sortD_perm _).trans hPermT.symm)
  -- the two alternating sums
  have hXalt : alt X = altSum U + (-1 : ℝ) ^ U.length * (altSum M + (-1 : ℝ) ^ M.length * altSum V) := by
    show altSum S = _
    rw [show S = U ++ (M ++ V) from by rw [hsplit]; simp only [List.append_assoc]]
    rw [altSum_append, altSum_append]
  have hYalt : alt (X ++ [v, u]) =
      altSum U + (-1 : ℝ) ^ U.length *
        (u - (altSum M + (-1 : ℝ) ^ M.length * (v - altSum V))) := by
    show altSum (sortD (X ++ [v, u])) = _
    rw [hYeq]
    rw [show ((((U ++ [u]) ++ M) ++ [v]) ++ V) = U ++ [u] ++ (M ++ [v] ++ V) from by
      simp only [List.append_assoc]]
    rw [altSum_append_insert]
    rw [altSum_append_insert]
  have hdiff : alt (X ++ [v, u]) - alt X =
      (-1 : ℝ) ^ U.length * (u - 2 * altSum M - (-1 : ℝ) ^ M.length * v) := by
    rw [hYalt, hXalt]; ring
  have habs := abs_range_aux hMp.sortedGE hMnonneg hv hvu
    (fun x hx => le_of_lt (hMlt x hx)) hMge
  rw [hdiff, abs_mul, abs_neg_one_pow, one_mul]
  exact habs

/-! ## Lemma A: peeling the non-increasing sort of `B` two elements at a time -/

lemma alt_sub_le_of_sortedGE : ∀ (Bs : List ℝ), Bs.SortedGE → (∀ x ∈ Bs, 0 ≤ x) →
    ∀ (A : List ℝ), (∀ x ∈ A, 0 ≤ x) → alt A - altSum Bs ≤ alt (A ++ Bs)
  | [], _, _, A, _ => by simp
  | [z], _, h0, A, hA => by
      have hz0 : 0 ≤ z := h0 z (by simp)
      have h1 : alt A - z ≤ alt (A ++ [z]) :=
        Submission.Obl.alt_t_eq_two.alt_append_singleton_ge_sub hA hz0
      simpa using h1
  | u :: v :: rest, hs, h0, A, hA => by
      have huv : v ≤ u := by
        have hp := List.sortedGE_iff_pairwise.mp hs
        exact (List.pairwise_cons.mp hp).1 v (by simp)
      have hrest_sorted : rest.SortedGE := by
        have hp := List.sortedGE_iff_pairwise.mp hs
        have h2 : (v :: rest).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hp).2
        exact List.sortedGE_iff_pairwise.mpr (List.pairwise_cons.mp h2).2
      have hv0 : 0 ≤ v := h0 v (by simp)
      have hrest0 : ∀ x ∈ rest, 0 ≤ x := fun x hx => h0 x (by simp [hx])
      have hX' : ∀ x ∈ A ++ [v, u], 0 ≤ x := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hA x hx
        · rw [List.mem_cons] at hx
          rcases hx with hx | hx
          · rw [hx]; exact hv0
          · rw [List.mem_singleton] at hx; rw [hx]; linarith
      have hb := abs_alt_append_two_sub_le hA hv0 huv
      rw [abs_le] at hb
      have ih := alt_sub_le_of_sortedGE rest hrest_sorted hrest0 (A ++ [v, u]) hX'
      have hperm : List.Perm ((A ++ [v, u]) ++ rest) (A ++ (u :: v :: rest)) := by
        have h1 : List.Perm ([v, u] : List ℝ) [u, v] := List.Perm.swap u v []
        have h2 : List.Perm (A ++ [v, u]) (A ++ [u, v]) := List.Perm.append_left A h1
        have h3 : List.Perm ((A ++ [v, u]) ++ rest) ((A ++ [u, v]) ++ rest) :=
          List.Perm.append_right rest h2
        simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h3
      have halt_eq : alt ((A ++ [v, u]) ++ rest) = alt (A ++ (u :: v :: rest)) := alt_perm hperm
      have hsum : altSum (u :: v :: rest) = (u - v) + altSum rest := by
        rw [altSum_cons, altSum_cons]; ring
      rw [hsum]
      linarith [hb.1, ih, halt_eq]

end

end Submission.Obl.alt_append_ge

open Submission.Obl.push_step_two
open Submission.Obl.alt_append_ge

/-! ## The obligation -/

theorem Submission.alt_append_ge : ∀ (A B : List ℝ), (∀ (x : ℝ), x ∈ A → 0 ≤ x) → (∀ (x : ℝ), x ∈ B → 0 ≤ x) → List.alternatingSum (A.mergeSort (· ≥ ·)) - List.alternatingSum (B.mergeSort (· ≥ ·)) ≤ List.alternatingSum ((A ++ B).mergeSort (· ≥ ·)) := by
  intro A B hA hB
  have h1 : List.alternatingSum (A.mergeSort (· ≥ ·)) = alt A := by
    rw [← altSum_eq_alternatingSum]
    simp only [alt, sortD]
  have h2 : List.alternatingSum (B.mergeSort (· ≥ ·)) = alt B := by
    rw [← altSum_eq_alternatingSum]
    simp only [alt, sortD]
  have h3 : List.alternatingSum ((A ++ B).mergeSort (· ≥ ·)) = alt (A ++ B) := by
    rw [← altSum_eq_alternatingSum]
    simp only [alt, sortD]
  rw [h1, h2, h3]
  have hBs : (sortD B).SortedGE := sortD_sorted B
  have hB0 : ∀ x ∈ sortD B, 0 ≤ x := fun x hx => hB x ((sortD_perm B).mem_iff.mp hx)
  have hmain := alt_sub_le_of_sortedGE (sortD B) hBs hB0 A hA
  have hAB : alt (A ++ sortD B) = alt (A ++ B) :=
    alt_perm (List.Perm.append_left A (sortD_perm B))
  rw [hAB] at hmain
  exact hmain
