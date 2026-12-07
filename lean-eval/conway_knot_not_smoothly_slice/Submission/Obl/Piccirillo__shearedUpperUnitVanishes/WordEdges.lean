-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/WordEdges.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.WordObservation

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColoredWord
open ColorBundle
open scoped Classical
noncomputable section

variable {n : ℕ}

def prefixDegree (z : Fin n → Leaf) (j : Fin n) : ℤ :=
  degree ((List.ofFn z).take j.val)

def term (z a : Fin n → Leaf) (j : Fin n) : ℂ :=
  if ∀ k ≠ j, z k = a k then paritySign (prefixDegree a j) * (z j).value (a j) else 0

private theorem off_zero (z a : Fin (n+1) → Leaf) :
    (∀ k ≠ 0, z k = a k) ↔ (fun k : Fin n => z k.succ) = (fun k => a k.succ) := by
  refine ⟨fun h => funext (fun k => h k.succ (Fin.succ_ne_zero k)),?_⟩
  intro h k
  exact Fin.cases (fun hk => False.elim (hk rfl)) (fun i _ => congrFun h i) k

private theorem off_succ (z a : Fin (n+1) → Leaf) (j : Fin n) :
    (∀ k ≠ j.succ, z k = a k) ↔ z 0 = a 0 ∧ (∀ k ≠ j, z k.succ = a k.succ) := by
  refine ⟨fun h => ⟨h 0 (Fin.succ_ne_zero j).symm,fun k hk => h k.succ (mt Fin.succ_inj.mp hk)⟩,?_⟩
  rintro ⟨h₀,h⟩ k
  exact Fin.cases (fun _ => h₀) (fun i hi => h i (fun e => hi (congrArg Fin.succ e))) k

private theorem term_zero (z a : Fin (n+1) → Leaf) :
    term z a 0 = (z 0).value (a 0) *
      Observation.delta (List.ofFn fun j : Fin n => z j.succ) (List.ofFn fun j => a j.succ) := by
  simp only [term,off_zero,Observation.delta,List.ofFn_inj,prefixDegree, Fin.val_zero,List.take_zero,degree,
    List.map_nil,List.sum_nil,paritySign,Int.zero_emod,ite_true,one_mul]
  split <;> simp

private theorem term_succ (z a : Fin (n+1) → Leaf) (j : Fin n) :
    term z a j.succ =
      (if z 0 = a 0 then paritySign (z 0).hom else 0) *
        term (fun k : Fin n => z k.succ) (fun k => a k.succ) j := by
  have hp : prefixDegree a j.succ = (a 0).hom + prefixDegree (fun k => a k.succ) j := by
    rw [prefixDegree,List.ofFn_succ]
    rfl
  simp only [term,off_succ,hp,paritySign_mul]
  split_ifs <;> simp_all [mul_assoc]

/-- Every edge of the scan-order cube occurs once in the tensor differential. -/
theorem value_eq_sum (z a : Fin n → Leaf) :
    value (List.ofFn z) (List.ofFn a) = ∑ j, term z a j := by
  induction n with
  | zero =>
    simp [List.ofFn_zero,value]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ (f := a),value,Fin.sum_univ_succ,term_zero,ih]
    simp_rw [term_succ,← Finset.mul_sum]

theorem degree_counts (xs : List Leaf) :
    degree xs = ((xs.countP Leaf.bit : ℕ) : ℤ) - ((xs.countP Leaf.negative : ℕ) : ℤ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [degree_cons,ih,List.countP_cons,List.countP_cons]
    cases h : x.bit <;> cases g : x.negative <;> simp [Leaf.hom,h,g] <;> omega

/-- Count a Boolean predicate on the ordered prefix of a finite list. -/
theorem count_before {A : Type} (f : Fin n → A) (p : A → Bool) (j : Fin n) :
    ((List.ofFn f).take j.val).countP p = Nat.card {k : Fin n // k < j ∧ p (f k) = true} := by
  let list := (List.ofFn f).take j.val
  have el : list.length = j.val := by simp [list]
  let E : {i : Fin list.length // p (list.get i) = true} ≃ {k : Fin n // k < j ∧ p (f k) = true} := {
    toFun := fun t => ⟨⟨t.val.val,by omega⟩,by change t.val.val < j.val; omega,by
      have hh := t.property
      simpa [list,List.get_eq_getElem] using hh⟩
    invFun := fun t => ⟨⟨t.val.val,by have := t.property.1; change t.val.val < j.val at this; omega⟩,by
      simpa [list,List.get_eq_getElem] using t.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [← Nat.card_congr E]
  change list.countP p = _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simpa using List.countP_ofFn list.get p

theorem prefix_degree_counts (z : Fin n → Leaf) (j : Fin n) :
    prefixDegree z j = ((Nat.card {k : Fin n // k < j ∧ (z k).bit = true} : ℕ) : ℤ) -
      ((Nat.card {k : Fin n // k < j ∧ (z k).negative = true} : ℕ) : ℤ) := by
  rw [prefixDegree,degree_counts,count_before,count_before]

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColoredWord
