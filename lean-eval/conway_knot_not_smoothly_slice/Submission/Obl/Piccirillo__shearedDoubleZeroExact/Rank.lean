import Mathlib

/-! Rank certificates for an ordered filtration of a finite based differential. -/
namespace Submission.Obl.Piccirillo__shearedDoubleZeroExact

noncomputable section
open Matrix
open scoped Classical

variable {E : Type} [Finite E]
structure GradedMatrix (E : Type) where
  entry : E → E → ℚ
  h : E → ℤ
  q : E → ℤ

namespace GradedMatrix
variable (D : GradedMatrix E)

def InGrade (P : E → Prop) (h : ℤ) (a : E) := P a ∧ D.h a = h ∧ D.q a = 1

structure Minor (P : E → Prop) (h : ℤ) (I : Type) [Fintype I] [DecidableEq I] where
  src : I → E
  dst : I → E
  src_mem : ∀ i, D.InGrade P h (src i)
  dst_mem : ∀ i, D.InGrade P (h+1) (dst i)
  nonsingular : Matrix.det (fun i j => D.entry (src j) (dst i)) ≠ 0

def Enough (P : E → Prop) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J),
    Nonempty (D.Minor P (-1) I) ∧ Nonempty (D.Minor P 0 J) ∧
      Nat.card {a // D.InGrade P 0 a} ≤ Fintype.card I + Fintype.card J

omit [Finite E] in
theorem empty (P : E → Prop) (hempty : ∀ a, ¬D.InGrade P 0 a) : D.Enough P := by
  let : IsEmpty {a // D.InGrade P 0 a} := ⟨fun a => hempty a.val a.property⟩
  have m (h : ℤ) : D.Minor P h Empty :=
    ⟨Empty.elim, Empty.elim, (fun i => nomatch i), (fun i => nomatch i), by exact (det_isEmpty (A := Matrix.of fun i j : Empty => D.entry j.elim i.elim)).trans_ne one_ne_zero⟩
  exact ⟨Empty, Empty, inferInstance, inferInstance, inferInstance, inferInstance, ⟨m _⟩, ⟨m _⟩, by simp⟩

variable {D}

private def Minor.glue {P L H : E → Prop} {h : ℤ}
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : D.Minor L h I) (b : D.Minor H h J)
    (hl : ∀ e, L e → P e) (hh : ∀ e, H e → P e)
    (tri : ∀ x y, H x → L y → D.entry x y = 0) : D.Minor P h (I ⊕ J) where
  src := Sum.elim a.src b.src
  dst := Sum.elim a.dst b.dst
  src_mem := fun i => by
    cases i with
    | inl i => exact ⟨hl _ (a.src_mem i).1, (a.src_mem i).2⟩
    | inr i => exact ⟨hh _ (b.src_mem i).1, (b.src_mem i).2⟩
  dst_mem := fun i => by
    cases i with
    | inl i => exact ⟨hl _ (a.dst_mem i).1, (a.dst_mem i).2⟩
    | inr i => exact ⟨hh _ (b.dst_mem i).1, (b.dst_mem i).2⟩
  nonsingular := by
    let A : Matrix I I ℚ := fun i j => D.entry (a.src j) (a.dst i)
    let B : Matrix J J ℚ := fun i j => D.entry (b.src j) (b.dst i)
    let C : Matrix J I ℚ := fun i j => D.entry (a.src j) (b.dst i)
    have eqn : (fun i j => D.entry (Sum.elim a.src b.src j) (Sum.elim a.dst b.dst i) :
        Matrix (I ⊕ J) (I ⊕ J) ℚ) = fromBlocks A 0 C B := by
      ext (i|i) (j|j) <;> first | rfl | exact tri _ _ (b.src_mem j).1 (a.dst_mem i).1
    rw [eqn, det_fromBlocks_zero₁₂]
    exact mul_ne_zero a.nonsingular b.nonsingular

theorem cut {P L H : E → Prop} (part : ∀ e, P e ↔ L e ∨ H e)
    (tri : ∀ x y, H x → L y → D.entry x y = 0)
    (lo : D.Enough L) (hi : D.Enough H) : D.Enough P := by
  obtain ⟨I,J,fi,fj,di,dj,⟨a⟩,⟨b⟩,hc⟩ := lo
  obtain ⟨K,T,fk,ft,dk,dt,⟨c⟩,⟨d⟩,hd⟩ := hi
  let hl := fun e he => (part e).mpr (Or.inl he)
  let hh := fun e he => (part e).mpr (Or.inr he)
  refine ⟨I ⊕ K, J ⊕ T, inferInstance, inferInstance, inferInstance, inferInstance, ⟨a.glue c hl hh tri⟩, ⟨b.glue d hl hh tri⟩, ?_⟩
  let f (a : {a // D.InGrade P 0 a}) :
      {a // D.InGrade L 0 a} ⊕ {a // D.InGrade H 0 a} :=
    if he : L a.val then .inl ⟨a.val, he, a.property.2⟩
    else .inr ⟨a.val, ((part a.val).mp a.property.1).resolve_left he, a.property.2⟩
  have pull (a) : Sum.elim Subtype.val Subtype.val (f a) = a.val := by dsimp [f]; split <;> rfl
  have count := Nat.card_le_card_of_injective f (fun x y hxy =>
      Subtype.ext <| (pull x).symm.trans ((congrArg _ hxy).trans (pull y)))
  rw [Nat.card_sum] at count
  simp only [Fintype.card_sum]
  omega

/-- A block in which crossing a distinguished bit gives each index a unique
partner in both directions. The two complementary parts of the middle basis
give diagonal incoming and outgoing minors. -/
theorem pair {P : E → Prop} (bit : E → Bool)
    (up : ∀ a, P a → bit a = false → ∃ z, P z ∧ bit z = true ∧
      D.h z = D.h a + 1 ∧ D.q z = D.q a ∧ D.entry a z ≠ 0)
    (down : ∀ z, P z → bit z = true → ∃ a, P a ∧ bit a = false ∧
      D.h z = D.h a + 1 ∧ D.q z = D.q a ∧ D.entry a z ≠ 0)
    (uniqSrc : ∀ a a' z, P a → P a' → P z → bit a = false → bit a' = false →
      bit z = true → D.entry a z ≠ 0 → D.entry a' z ≠ 0 → a = a')
    (uniqDst : ∀ a z z', P a → P z → P z' → bit a = false → bit z = true →
      bit z' = true → D.entry a z ≠ 0 → D.entry a z' ≠ 0 → z = z') : D.Enough P := by
  let M := {a // D.InGrade P 0 a}
  let T (a : M) := bit a.val = true
  let I := {a : M // T a}
  let J := {a : M // ¬T a}
  let : Fintype I := Fintype.ofFinite _
  let : Fintype J := Fintype.ofFinite _
  have src (i : I) := down i.val.val i.val.property.1 i.property
  have low (j : J) : bit j.val.val = false := Bool.eq_false_iff.mpr j.property
  have dst (j : J) := up j.val.val j.val.property.1 (low j)
  choose s hs using src
  choose t ht using dst
  refine ⟨I,J,inferInstance,inferInstance,inferInstance,inferInstance,⟨⟨s,fun i => i.val.val,?_,fun i => ?_,?_⟩⟩,
    ⟨⟨fun j => j.val.val,t,fun j => j.val.property,?_,?_⟩⟩,?_⟩
  · intro i
    obtain ⟨hp,_,hh,hq,_⟩ := hs i
    exact ⟨hp, by have := i.val.property.2.1; omega, hq.symm.trans i.val.property.2.2⟩
  · simpa using i.val.property
  · have e : (fun i j => D.entry (s j) i.val.val : Matrix I I ℚ) =
        diagonal (fun i => D.entry (s i) i.val.val) := by
      ext i j
      by_cases h : i = j
      · subst j; simp
      rw [diagonal_apply_ne _ h]
      by_contra hn
      exact h <| Subtype.ext <| Subtype.ext <| uniqDst _ _ _ (hs j).1 i.val.property.1
        j.val.property.1 (hs j).2.1 i.property j.property hn (hs j).2.2.2.2
    rw [e,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hs i).2.2.2.2)
  · intro j
    obtain ⟨hp,_,hh,hq,_⟩ := ht j
    exact ⟨hp, by rw [hh, j.val.property.2.1], hq.trans j.val.property.2.2⟩
  · have e : (fun i j => D.entry j.val.val (t i) : Matrix J J ℚ) =
        diagonal (fun i => D.entry i.val.val (t i)) := by
      ext i j
      by_cases h : i = j
      · subst j; simp
      rw [diagonal_apply_ne _ h]
      by_contra hn
      exact h <| Subtype.ext <| Subtype.ext <| uniqSrc _ _ _ i.val.property.1 j.val.property.1
        (ht i).1 (low i) (low j) (ht i).2.1 (ht i).2.2.2.2 hn
    rw [e,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => (ht j).2.2.2.2)
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl T)).symm.le

end GradedMatrix
end
end Submission.Obl.Piccirillo__shearedDoubleZeroExact
