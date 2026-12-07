import Submission.Obl.RankGraphPrivateSegment.Basic
import Submission.Obl.RankGraphPrivateSegment.Selection

set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSegment

open Submission.Obl.RankGraphFoldReduction.Core
open Submission.Lib.FixedPriceRankInfrastructure

variable {α E O : Type*} [DecidableEq α]

/-- Selection on darts depends only on the underlying label index. -/
def exteriorDart (l : E → Letter α) (A : Finset α) (d : Letter E) : Bool :=
  decide ((l d.1).1 ∉ A)

/-- The complete traversal of one subdivided arc in a specified orientation. -/
abbrev arcDarts (arcs : O → List E) (d : Letter O) : Word E :=
  orientedWord (fun e => positive (arcs e)) d

@[simp] theorem exterior_labels_length (l : E → Letter α) (A : Finset α) (P : Word E) :
    ((labels l P).filter (fun d => decide (d.1 ∉ A))).length =
      (P.filter (exteriorDart l A)).length := by
  simp only [labels, List.filter_map, Function.comp_def,
    orientedLetter_fst, List.length_map]
  rfl

@[simp] theorem exterior_inverse_length (l : E → Letter α) (A : Finset α) (P : Word E) :
    ((inverseWord P).filter (exteriorDart l A)).length =
      (P.filter (exteriorDart l A)).length := by
  simp [inverseWord, List.filter_map, Function.comp_def, exteriorDart, Submission.Obl.RankGraphFoldReduction.Core.flip,
    List.filter_reverse]
  rfl

@[simp] theorem exterior_positive_length (l : E → Letter α) (A : Finset α) (L : List E) :
    ((positive L).filter (exteriorDart l A)).length = exteriorCount A (L.map l) := by
  simp [positive, List.filter_map, Function.comp_def, exteriorDart, exteriorCount]

/-- Column saturation gives occurrence saturation for either orientation of each arc. -/
theorem arcDarts_saturated (arcs : O → List E) (l : E → Letter α) (A : Finset α)
    (hs : ∀ e, (wordSupport ((arcs e).map l) \ A).card ≤ 30 →
      wordSupport ((arcs e).map l) ⊆ A) (d : Letter O) :
    ((arcDarts arcs d).filter (exteriorDart l A)).length ≤ 30 →
      (arcDarts arcs d).filter (exteriorDart l A) = [] := by
  intro h
  have hd := exteriorCount_zero_or_gt_thirty A ((arcs d.1).map l) (hs d.1)
  have hlen : ((arcDarts arcs d).filter (exteriorDart l A)).length =
      exteriorCount A ((arcs d.1).map l) := by
    rcases d with ⟨e, b⟩
    cases b <;> simp [arcDarts, orientedWord]
  apply List.length_eq_zero_iff.mp
  rw [hlen] at h ⊢
  omega

/-- Concatenations of complete saturated arc traversals cannot have exterior count one. -/
theorem complete_traversals_count_ne_one (arcs : O → List E) (l : E → Letter α)
    (A : Finset α)
    (hs : ∀ e, (wordSupport ((arcs e).map l) \ A).card ≤ 30 →
      wordSupport ((arcs e).map l) ⊆ A) (B : Word O) :
    (((B.map (arcDarts arcs)).flatten).filter (exteriorDart l A)).length ≠ 1 := by
  intro hc
  have hsat : SaturatedBlocks (exteriorDart l A) 30 (B.map (arcDarts arcs)) := by
    intro b hb
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb
    exact arcDarts_saturated arcs l A hs d
  have hn := filter_flatten_eq_nil_of_le (exteriorDart l A) 30 hsat (by omega)
  simp [hn] at hc

/-- A long subword contains an exterior-ended interval from a single old arc. -/
theorem select_arc_interval (arcs : O → List E) (l : E → Letter α) (A : Finset α)
    (hs : ∀ e, (wordSupport ((arcs e).map l) \ A).card ≤ 30 →
      wordSupport ((arcs e).map l) ⊆ A) (B : Word O)
    {Q : Word E} (hq : Q <:+: (B.map (arcDarts arcs)).flatten)
    (hc : 88 ≤ (Q.filter (exteriorDart l A)).length) :
    ∃ (d : Letter O) (I : Word E), d ∈ B ∧ I <:+: arcDarts arcs d ∧ I <:+: Q ∧
      31 ≤ (I.filter (exteriorDart l A)).length ∧ 31 ≤ I.length ∧
      (∀ e, I.head? = some e → (l e.1).1 ∉ A) ∧
      (∀ e, I.getLast? = some e → (l e.1).1 ∉ A) := by
  have hsat : SaturatedBlocks (exteriorDart l A) 30 (B.map (arcDarts arcs)) := by
    intro b hb
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb
    exact arcDarts_saturated arcs l A hs d
  obtain ⟨b, hb, J, hJb, hJQ, hJ⟩ :=
    infix_long_block_overlap (exteriorDart l A) 30 hsat hq (by omega)
  obtain ⟨d, hdB, rfl⟩ := List.mem_map.mp hb
  obtain ⟨pre, I, post, heq, hfilter, hhead, hlast, _, _⟩ :=
    exists_trimmed_filter (exteriorDart l A) J (by omega)
  have hIJ : I <:+: J := ⟨pre, post, heq.symm⟩
  have hcount : 31 ≤ (I.filter (exteriorDart l A)).length := by rw [hfilter]; omega
  refine ⟨d, I, hdB, hIJ.trans hJb, hIJ.trans hJQ, hcount,
    hcount.trans (List.length_filter_le _ _), ?_, ?_⟩
  · intro e he
    exact of_decide_eq_true (hhead e he)
  · intro e he
    exact of_decide_eq_true (hlast e he)

/-- The list-level selection result used between arc decomposition and graph isolation. -/
theorem saturated_arc_selection (arcs : O → List E) (l : E → Letter α) (A : Finset α)
    (hs : ∀ e, (wordSupport ((arcs e).map l) \ A).card ≤ 30 →
      wordSupport ((arcs e).map l) ⊆ A) (C : Word O) (P : Word E)
    (hP : P = (C.map (arcDarts arcs)).flatten) :
    ((labels l P).filter (fun d => decide (d.1 ∉ A))).length ≠ 1 ∧
    ∀ pre Q post : Word α, labels l P = pre ++ Q ++ post →
      88 ≤ (Q.filter (fun d => decide (d.1 ∉ A))).length →
      ∃ (R₁ I R₂ : Word E) (d : Letter O),
        (R₁ ++ I ++ R₂) <:+: P ∧ labels l (R₁ ++ I ++ R₂) = Q ∧
        I <:+: arcDarts arcs d ∧ 31 ≤ I.length ∧
        (∀ e, (labels l I).head? = some e → e.1 ∉ A) ∧
        (∀ e, (labels l I).getLast? = some e → e.1 ∉ A) := by
  constructor
  · rw [exterior_labels_length, hP]
    exact complete_traversals_count_ne_one arcs l A hs C
  · intro pre Q post hQ hc
    have hQP : Q <:+: labels l P := ⟨pre, post, hQ.symm⟩
    obtain ⟨T, hTP, hQT⟩ := List.infix_map_iff.mp hQP
    have hT : T <:+: (C.map (arcDarts arcs)).flatten := hP ▸ hTP
    have hTc : 88 ≤ (T.filter (exteriorDart l A)).length := by
      rw [← exterior_labels_length]
      simpa only [labels, ← hQT] using hc
    obtain ⟨d, I, _, hId, hIT, _, hIlen, hIhead, hIlast⟩ :=
      select_arc_interval arcs l A hs C hT hTc
    obtain ⟨R₁, R₂, hR⟩ := hIT
    refine ⟨R₁, I, R₂, d, hR ▸ hTP, ?_, hId, hIlen, ?_, ?_⟩
    · rw [hR]
      exact hQT.symm
    · intro e he
      change (I.map (orientedLetter l)).head? = some e at he
      rw [List.head?_map, Option.map_eq_some_iff] at he
      obtain ⟨f, hf, rfl⟩ := he
      simpa only [orientedLetter_fst] using hIhead f hf
    · intro e he
      change (I.map (orientedLetter l)).getLast? = some e at he
      rw [List.getLast?_map, Option.map_eq_some_iff] at he
      obtain ⟨f, hf, rfl⟩ := he
      simpa only [orientedLetter_fst] using hIlast f hf

theorem arcDarts_eq (arcs : O → List E) (d : Letter O) :
    arcDarts arcs d = if d.2 then (arcs d.1).map (fun e => (e, true))
      else (arcs d.1).reverse.map (fun e => (e, false)) := by
  rcases d with ⟨e, b⟩
  cases b <;> simp only [arcDarts, orientedWord, positive, Bool.false_eq_true,
    ↓reduceIte, inverseWord, List.map_reverse, List.map_map,
    Function.comp_def, Submission.Obl.RankGraphFoldReduction.Core.flip, Bool.not_true]

/-- A direct adapter to the raw finite statement used by the graph glue. -/
theorem block_selection_of_saturation (arcs : O → List E) (l : E → Letter α)
    (A : Finset α)
    (hs : ∀ e, (((arcs e).map (fun f => (l f).1)).toFinset \ A).card ≤ 30 →
      ((arcs e).map (fun f => (l f).1)).toFinset ⊆ A)
    (C : Word O) (P : Word E)
    (hP : P = (C.map (fun d => if d.2 then (arcs d.1).map (fun f => (f, true))
      else (arcs d.1).reverse.map (fun f => (f, false)))).flatten) :
    ((readWalk (fun e => [l e]) P).filter (fun d => decide (d.1 ∉ A))).length ≠ 1 ∧
    ∀ pre Q post : Word α, readWalk (fun e => [l e]) P = pre ++ Q ++ post →
      88 ≤ (Q.filter (fun d => decide (d.1 ∉ A))).length →
      ∃ (R₁ I R₂ : Word E) (d : Letter O),
        (R₁ ++ I ++ R₂) <:+: P ∧ readWalk (fun e => [l e]) (R₁ ++ I ++ R₂) = Q ∧
        I <:+: (if d.2 then (arcs d.1).map (fun f => (f, true))
          else (arcs d.1).reverse.map (fun f => (f, false))) ∧ 31 ≤ I.length ∧
        (∀ e, (readWalk (fun e => [l e]) I).head? = some e → e.1 ∉ A) ∧
        (∀ e, (readWalk (fun e => [l e]) I).getLast? = some e → e.1 ∉ A) := by
  have hs' : ∀ e, (wordSupport ((arcs e).map l) \ A).card ≤ 30 →
      wordSupport ((arcs e).map l) ⊆ A := by
    simpa only [wordSupport, List.map_map, Function.comp_def] using hs
  have hP' : P = (C.map (arcDarts arcs)).flatten := by
    have hdarts : arcDarts arcs = fun d => if d.2 then
        (arcs d.1).map (fun f => (f, true)) else
        (arcs d.1).reverse.map (fun f => (f, false)) := funext (arcDarts_eq arcs)
    rw [hdarts]
    exact hP
  simpa only [arcDarts_eq, labels_eq_readWalk] using
    saturated_arc_selection arcs l A hs' C P hP'

end Submission.Obl.RankGraphPrivateSegment
