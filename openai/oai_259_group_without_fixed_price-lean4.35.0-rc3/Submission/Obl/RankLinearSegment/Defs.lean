import Mathlib
import Submission.Obl.RankLinearSegment.Lists

namespace Submission.Obl.RankLinearSegment

variable {n : ℕ} {G : Type*} [Group G]

abbrev value (x : Fin n → G) (W : List (Fin n × Bool)) : G :=
  (W.map (fun d => if d.2 then x d.1 else (x d.1)⁻¹)).prod

abbrev outside (A : Finset (Fin n)) (W : List (Fin n × Bool)) :=
  W.filter (fun d => decide (d.1 ∉ A))

abbrev Coeff (A : Finset (Fin n)) (W : List (Fin n × Bool)) : Prop :=
  ∀ d ∈ W, d.1 ∈ A

abbrev Reduced (x : Fin n → G) (A : Finset (Fin n)) (W : List (Fin n × Bool)) : Prop :=
  ∀ before inside after u b,
    W = before ++ [(u, b)] ++ inside ++ [(u, !b)] ++ after →
    u ∉ A → Coeff A inside → value x inside ≠ 1

abbrev Cyclic (x : Fin n → G) (A : Finset (Fin n)) (W : List (Fin n × Bool)) : Prop :=
  ∀ pre post, W = pre ++ post → Reduced x A (post ++ pre)

abbrev Segment (x : Fin n → G) (A : Finset (Fin n)) (W : List (Fin n × Bool)) : Prop :=
  ∃ pre Q post z : List (Fin n × Bool),
    W = pre ++ Q ++ post ∧ 88 ≤ (outside A Q).length ∧
    ((outside A Q).map Prod.fst).Nodup ∧
    (∀ d, Q.head? = some d → d.1 ∉ A) ∧
    (∀ d, Q.getLast? = some d → d.1 ∉ A) ∧
    1 ≤ z.length ∧ z.length ≤ 12 ∧ value x z = value x Q

abbrev CyclicProperty (x : Fin n → G) (A : Finset (Fin n)) : Prop :=
  ∀ P tail : List (Fin n × Bool), value x (P ++ tail) = 1 →
    Cyclic x A (P ++ tail) → 0 < (outside A (P ++ tail)).length →
    (outside A tail).length ≤ 1 → Segment x A P

@[simp] theorem value_append (x : Fin n → G) (U V : List (Fin n × Bool)) :
    value x (U ++ V) = value x U * value x V := by
  simp only [value, List.map_append, List.prod_append]

@[simp] theorem value_singleton (x : Fin n → G) (u : Fin n) (b : Bool) :
    value x [(u,b)] = if b then x u else (x u)⁻¹ := by
  simp [value]

@[simp] theorem outside_append (A : Finset (Fin n)) (U V : List (Fin n × Bool)) :
    outside A (U ++ V) = outside A U ++ outside A V := List.filter_append U V

lemma outside_eq_nil {A : Finset (Fin n)} {W : List (Fin n × Bool)}
    (h : Coeff A W) : outside A W = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro d hd
  simp [h d hd]

lemma segment_of_infix {x : Fin n → G} {A : Finset (Fin n)}
    {U W : List (Fin n × Bool)} (h : U <:+: W) (hs : Segment x A U) : Segment x A W := by
  obtain ⟨L, R, rfl⟩ := h
  obtain ⟨pre, Q, post, z, hU, hs⟩ := hs
  refine ⟨L ++ pre, Q, post ++ R, z, ?_, hs⟩
  simp only [hU, List.append_assoc]

lemma reduced_of_infix {x : Fin n → G} {A : Finset (Fin n)}
    {U W : List (Fin n × Bool)} (h : U <:+: W) (hr : Reduced x A W) : Reduced x A U := by
  obtain ⟨L, R, rfl⟩ := h
  intro before inside after u b he hu hi
  apply hr (L ++ before) inside (after ++ R) u b _ hu hi
  simp only [he, List.append_assoc]

end Submission.Obl.RankLinearSegment
